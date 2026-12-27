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
private def s26125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976278524854279) (lf 57349) (lf 57349)) (node (lf 12416508069) (lf 8043618184630142189620) (lf 12416508069) (lf 12416508069)) (node (lf 14698520779) (lf 134703463465030) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792259289136) (lf 114361558171728) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 221195) (lf 918836587625283642) (lf 221195) (lf 221195)) (node (lf 62125695688749) (lf 8486421110491804434490) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 1941725)) (node (node (lf 46730922074117) (lf 1080990361923141643) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515703) (lf 8412724223781565628506) (lf 1515703) (lf 1515703)) (node (lf 1810651) (lf 6493992586751244533782) (lf 1810651) (lf 1810651)) (lf 3178789)) (node (node (lf 2214846491) (lf 9150395803058917769260) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 134704671129620) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 114356189265952) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163))) (node (node (node (lf 1597573) (lf 981879282806915083) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 8265096207105371308084) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 1103496271203270726) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 972891882009526342) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 1144016568994218042) (lf 647199) (lf 647199)) (node (lf 1974449) (lf 8486511182484352008250) (lf 1974449) (lf 1974449)) (node (lf 1531270608053633044) (lf 972867688861040652) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2105599)) (node (node (lf 1237015) (lf 8412490000317058220056) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 8855473108646722584676) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 936849887629803542) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 1297054836638023696) (lf 8855274919476792344620) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369543875) (lf 1103475377529241626) (lf 15369543875) (lf 15369543875)) (node (lf 15235375275) (lf 1071975469576732708) (lf 15235375275) (lf 15235375275)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 954862082686615559) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 9371954894725486215220) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 8486457149184428113996) (lf 1482805) (lf 1482805)) (node (lf 16577519767) (lf 972885281047347212) (lf 16577519767) (lf 16577519767)) (lf 3514795)) (node (node (lf 18143619768329) (lf 8264979098121896673304) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672799) (lf 134702523547656) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789603) (lf 84668703834138) (lf 15369789603) (lf 15369789603)) (lf 3342661)) (node (node (lf 8338730055520019054755) (lf 9371900847131911159852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229558850871302) (lf 1103489671851704356) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1957999) (lf 118759605223466) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 1122439) (lf 1144013270459334708) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 8855392018564662329398) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 118759604944904) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16577781943)) (node (node (lf 1204243) (lf 1026943869403299936) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8412697198885266473044) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 972874286467776532) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 8855464059666025971736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866527) (lf 1103478675124649996) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820014244) (lf 118758664650784) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211601)) (node (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366537) (lf 1103478677137915946) (lf 14027366537) (lf 14027366537)) (node (lf 140203907735727) (lf 104465953439806) (lf 140203907735727) (lf 140203907735727)) (lf 126452897726475)))) (node (node (node (node (lf 548869) (lf 810742494416699399) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 8855274923874838855732) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 134706147819630) (lf 14698504387) (lf 14698504387)) (node (lf 141303419117745) (lf 130854232637534) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887652990688889487364) (lf 981886982408585274) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795126800) (lf 8043735281518988918842) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 666609717644263436) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640414)) (node (node (lf 10268876947) (lf 1117024657037197319) (lf 10268876947) (lf 10268876947)) (node (lf 1515701) (lf 9150612001129799385178) (lf 1515701) (lf 1515701)) (node (lf 14832804045) (lf 972867689532129302) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 2080595991) (lf 7822239236948668891180) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1103472078725873686) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 765702103586127908) (lf 62129454243941) (lf 62129454243941)) (lf 3440993))) (node (node (node (lf 1335443) (lf 1035922479140667403) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 9150539922645040398388) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1103512763877933126) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 1071965570348073030) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 1035940071326973963) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 8486529196882861523002) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 7453250294686092181516) (lf 119311307415701) (lf 119311307415701)) (lf 17248952545)) (node (node (lf 10256524826167014998022) (lf 6862999526919656341528) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104466155454634) (lf 9372063007504822370404) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709890961617) (lf 1071957876451164182) (lf 123709890961617) (lf 123709890961617)) (lf 3522869)) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 134701985955872) (lf 15369609413) (lf 15369609413)) (node (lf 129757540335786) (lf 882806693175001126) (lf 129757540335786) (lf 129757540335786)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 981883680853491723) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9371972909123995729972) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7674521149379438624776) (lf 7449731143) (lf 7449731143)) (lf 8121147447)) (node (node (lf 3288473609) (lf 1144030862041055243) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 8486484170782192386124) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004269683425430) (lf 972888579582279692) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3211529)) (node (node (lf 119307280507029) (lf 9150422813661565763608) (lf 119307280507029) (lf 119307280507029)) (node (lf 96114251522628260181950494) (lf 1103492968507588616) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859779) (lf 891813891624452122) (lf 1859779) (lf 1859779)) (lf 3260743)) (node (node (lf 10773348923200854310916) (lf 8855419034664868462636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 134701181026340) (lf 15503777987) (lf 15503777987)) (node (lf 69826572574767) (lf 972886382572257322) (lf 69826572574767) (lf 69826572574767)) (lf 3473785))) (node (node (node (lf 1122313) (lf 918834388602028086) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 8855464076158700388406) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 936823496263729160) (lf 123709085573325) (lf 123709085573325)) (lf 206716307161192)) (node (node (lf 10134659219) (lf 1080987064931844192) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8855446078252865290324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 7453376399873705295892) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 14698111123) (lf 9150620972045170425880) (lf 14698111123) (lf 14698111123)) (node (lf 17248542905) (lf 134704671064076) (lf 17248542905) (lf 17248542905)) (node (lf 57731273252903) (lf 108863999754272) (lf 57731273252903) (lf 57731273252903)) (lf 3391829)) (node (node (lf 10846928735012479320070) (lf 9372062976718496792620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882010476680) (lf 134701583761450) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 17114718415) (lf 107764488323140) (lf 17114718415) (lf 17114718415)) (lf 810731499300257803)))) (node (node (node (node (lf 548875) (lf 837764092583575563) (lf 548875) (lf 548875)) (node (lf 12416589961) (lf 8043699249423435006004) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 134704671473726) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107209818288) (lf 972891881472655422) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758505101) (lf 1026922976333217803) (lf 13758505101) (lf 13758505101)) (node (lf 1450159) (lf 8855392020763685584954) (lf 1450159) (lf 1450159)) (node (lf 1728707) (lf 6493929530858903093260) (lf 1728707) (lf 1728707)) (lf 140204310388927)) (node (node (lf 10268876933) (lf 1144050653854679160) (lf 10268876933) (lf 10268876933)) (node (lf 16711622837) (lf 9150666044325327929434) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 7305676347593705472022) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 6375596055) (lf 9150404810258172526636) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1103486372377247766) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 118759605174308) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391845))) (node (node (node (lf 1089541) (lf 1144008871808172039) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 8486484157588052852788) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 134704671621200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1071975472126869578) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 1008922871206674439) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 8855473085556978401338) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 972874285930905612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 10671562903) (lf 8264952076524132401176) (lf 10671562903) (lf 10671562903)) (node (lf 483381) (lf 9372063014101892137072) (lf 483381) (lf 483381)) (node (lf 140752589652176) (lf 8781541974282720559126) (lf 140752589652176) (lf 140752589652176)) (lf 3211583)) (node (node (lf 11476967587) (lf 8855355984270085161004) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 134704133701664) (lf 15369543813) (lf 15369543813)) (node (lf 1941709) (lf 118759605190694) (lf 1941709) (lf 1941709)) (lf 3441009))) (node (node (node (lf 11074183301) (lf 1026919680147488820) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 9150666023434607001652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 936823494652723208) (lf 16040730831) (lf 16040730831)) (lf 17114800375)) (node (node (lf 5436219409) (lf 1026940568519524363) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 8486529206778466173004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777877) (lf 7674521155976508391444) (lf 1777877) (lf 1777877)) (lf 3326217)) (node (node (lf 119307280490633) (lf 8412634115505134338072) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 134699302060040) (lf 17114325179) (lf 17114325179)) (node (lf 1603338648727339076) (lf 7453376403172240179226) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244363)) (node (node (lf 99517413499043) (lf 8486511174787770613804) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503843527) (lf 134702523793446) (lf 15503843527) (lf 15503843527)) (node (lf 110621361578709332299202606) (lf 891813893100847152) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3219847))) (node (node (node (lf 1188963496369373188) (lf 1026920779659116598) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040468655) (lf 9371981917422762115126) (lf 16040468655) (lf 16040468655)) (node (lf 16174948557) (lf 6051198665889813790732) (lf 16174948557) (lf 16174948557)) (lf 1153058410315284664)) (node (node (lf 10403111059) (lf 1035953267681312868) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8855464092651374805076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 972891878654083092) (lf 121510733373595) (lf 121510733373595)) (lf 3162395)) (node (node (lf 14832328845) (lf 6862999537914772619308) (lf 14832328845) (lf 14832328845)) (node (lf 140750240546992) (lf 1103472078591655956) (lf 140750240546992) (lf 140750240546992)) (node (lf 108203214782563847118798918) (lf 12348882976) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067)) (node (node (lf 88859811120685952352403462) (lf 8043600170231632674868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103490772168654896) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 936857586492899398) (lf 1974385) (lf 1974385)) (lf 954846689523597323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688062918700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 8855355988668131672116) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 134704671522884) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 7674755370644922777670) (lf 974931) (lf 974931))) (node (node (lf 13758734477) (lf 1080966172666970123) (lf 13758734477) (lf 13758734477)) (node (lf 16174686381) (lf 8412697184591615311930) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 6272586616372495335436) (lf 46734814781461) (lf 46734814781461)) (lf 140754603065534)) (node (node (lf 12147925125) (lf 6862963498122637312024) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 9150612004428334268512) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 972874286601994262) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211569)) (node (node (lf 12819095703) (lf 8043618180232095678508) (lf 12819095703) (lf 12819095703)) (node (lf 11953940561512599404548) (lf 1103496267982045206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906463915) (lf 972886382169604132) (lf 15906463915) (lf 15906463915)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 837768495797583924) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 8412724202890844700724) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 16443441256) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450)) (node (node (lf 1695919) (lf 1026937269984591883) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 9372026955618059157562) (lf 12282388627) (lf 12282388627)) (node (lf 16577667271) (lf 909828289194442764) (lf 16577667271) (lf 16577667271)) (lf 3318163)) (node (node (lf 6715326495144419672198) (lf 9150395792063801491480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 134699301470216) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806307) (lf 972891878788300822) (lf 6778806307) (lf 6778806307)) (lf 3350935)) (node (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 134706147213344) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 7674737338654227218470) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 73735) (lf 1080962874132037643) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 7822257256844736544822) (lf 3288719403) (lf 3288719403)) (node (lf 1071971074416656582) (lf 855785093397463048) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17114783975)) (node (node (lf 11879456905) (lf 1117012562409111559) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 9150621000632472748108) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040025) (lf 972867689397911572) (lf 2040025) (lf 2040025)) (lf 3162383)) (node (node (lf 972878684850651272) (lf 8412697165899917639704) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325167) (lf 134699569905676) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260036) (lf 101166075904032) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440973)) (node (node (lf 15369347237) (lf 8855464070661142249516) (lf 15369347237) (lf 15369347237)) (node (lf 14564335815) (lf 134704671277094) (lf 14564335815) (lf 14564335815)) (node (lf 16175194319) (lf 8781541988576371720240) (lf 16175194319) (lf 16175194319)) (lf 3408255))) (node (node (node (lf 10268844169) (lf 1116992772206690358) (lf 10268844169) (lf 10268844169)) (node (lf 12819226791) (lf 7822338323837052616762) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 828743704692031500) (lf 16174948497) (lf 16174948497)) (lf 2105581)) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9150621005030519259220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 936831191234117654) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178785)) (node (node (lf 14765211788) (lf 8264952087519248678956) (lf 14765211788) (lf 14765211788)) (node (lf 1597507) (lf 1103486372243030036) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 909835981346619424) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 15503646887) (lf 9150404814656219037748) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 134701986332720) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454063665) (lf 936859785516154954) (lf 62129454063665) (lf 62129454063665)) (lf 1026904284635267079))))) (node (node (node (node (node (lf 90117) (lf 1116976279532273688) (lf 90117) (lf 90117)) (node (lf 11208532105) (lf 8264979113515059462196) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 134704134553680) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419363537) (lf 14497022056) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 352267) (lf 918836583665713163) (lf 352267) (lf 352267)) (node (lf 62125695672337) (lf 8855355991966666555450) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933443) (lf 7674512144379207122956) (lf 5704933443) (lf 5704933443)) (lf 140753864851676)) (node (node (lf 46732801155093) (lf 1117019160485757030) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 9150593986731289870426) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 828752501456273430) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 2214846487) (lf 9371756731943835041836) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 134700107366420) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 130856380121120) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342687))) (node (node (node (lf 1204359) (lf 1008900883591462956) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 8412670159695316156468) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 134704671539270) (lf 130306155323595) (lf 130306155323595)) (node (lf 1666396739890462770) (lf 936857580453101638) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 1144016568389681163) (lf 647215) (lf 647215)) (node (lf 16174686353) (lf 8855446063959214129210) (lf 16174686353) (lf 16174686353)) (node (lf 186922681532436) (lf 738667311682322444) (lf 186922681532436) (lf 186922681532436)) (lf 17249018097)) (node (node (lf 30238247673875) (lf 8855211858086892765208) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276699) (lf 9371981942711529554020) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 118759605059606) (lf 193520556818512) (lf 193520556818512)) (lf 3391797)) (node (node (lf 10625756950164884619280) (lf 9150422824656682041388) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289283) (lf 134701180551200) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857723248842) (lf 828755801064947750) (lf 130857723248842) (lf 130857723248842)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 954862086109429812) (lf 4630814725) (lf 4630814725)) (node (lf 3288702989) (lf 8486529193584326639668) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 828743704423596040) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 3288473613) (lf 1117009263874179083) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 8855392030659290234956) (lf 3557072917) (lf 3557072917)) (node (lf 135254427451590) (lf 7453376395475658784780) (lf 135254427451590) (lf 135254427451590)) (lf 3547567)) (node (node (lf 18143619751945) (lf 8412553050711841521688) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732412989545260630046) (lf 1103486371437723656) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892579) (lf 828753601236353050) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 1351717) (lf 8265123224305089069100) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1103490771363348516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574823) (lf 972885283060613162) (lf 69826572574823) (lf 69826572574823)) (lf 3408249))) (node (node (node (lf 1237127) (lf 1144013269854748683) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 9371900852629469298742) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 101164197330952) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023607)) (node (node (lf 1543675923) (lf 1026943867054456843) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8855419056655101018196) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 891813891221798932) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 12550660251) (lf 9150611964845915668504) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 134702523580428) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 118759067353120) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 8412526040113556504708) (lf 9371981911925203976236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564237449) (lf 1103490771766001706) (lf 14564237449) (lf 14564237449)) (node (lf 17114718439) (lf 104465953521726) (lf 17114718439) (lf 17114718439)) (lf 774702707851493400)))) (node (node (node (node (lf 548871) (lf 810742494416699403) (lf 548871) (lf 548871)) (node (lf 12416589989) (lf 9150422829054728552500) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300482) (lf 1103489673596534846) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1153054011731837136) (lf 130854232637544) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887797105876965343236) (lf 981886979388424203) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660497424) (lf 8265096210403906191418) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739)) (lf 1720444884563640382)) (node (node (lf 99516071190675) (lf 1117024658043895920) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 9371972930014716657754) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 828753600967917590) (lf 1810645) (lf 1810645)) (lf 3260711)) (node (node (lf 4228112411) (lf 8043600165833586163756) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1103473178237517846) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 972874287541518372) (lf 66527500755045) (lf 66527500755045)) (lf 3490145))) (node (node (node (lf 1597587) (lf 1080958476085461003) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 9371900851529957670964) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 1103496271471706186) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 972891882277961802) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 1117004865827602443) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 8855464078357723643962) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 972870987395973132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105585)) (node (node (lf 10256632915856606773254) (lf 7527082313574408159256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155454618) (lf 9150666050922397696102) (lf 104466155454618) (lf 104466155454618)) (node (lf 141302345441489) (lf 7453376400973216923670) (lf 141302345441489) (lf 141302345441489)) (lf 3359031)) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 134702925594656) (lf 13758931077) (lf 13758931077)) (node (lf 130857051963562) (lf 891813892429758502) (lf 130857051963562) (lf 130857051963562)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 1008905279020367879) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 8855473082258443518004) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 675614717875765256) (lf 7449862223) (lf 7449862223)) (lf 8523800679)) (node (node (lf 5435957257) (lf 1008926172358901850) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 8855419052257054507084) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254427353238) (lf 972891878117212172) (lf 135254427353238) (lf 135254427353238)) (lf 3227913)) (node (node (lf 101715094462601) (lf 9371783742546483036184) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 1103496267042521096) (lf 12819325111) (lf 12819325111)) (node (lf 1859747) (lf 909828290133966874) (lf 1859747) (lf 1859747)) (lf 3293511)) (node (node (lf 11611185315) (lf 9150566939844758159404) (lf 11611185315) (lf 11611185315)) (node (lf 1695943) (lf 134701181108260) (lf 1695943) (lf 1695943)) (node (lf 69826438291535) (lf 972888581595545642) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 9739988966106397196292) (lf 954863185621057590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 9150611981338590085174) (lf 11879702699) (lf 11879702699)) (node (lf 15101206735) (lf 5534689831825006821388) (lf 15101206735) (lf 15101206735)) (lf 25233924214)) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 9150593983432754987092) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 891794096388620308) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 14698373275) (lf 9150666008041444212760) (lf 14698373275) (lf 14698373275)) (node (lf 17248542897) (lf 134699570495500) (lf 17248542897) (lf 17248542897)) (node (lf 61029808365607) (lf 114361557975072) (lf 61029808365607) (lf 61029808365607)) (lf 3424597)) (node (node (lf 10847144907794593103878) (lf 6863008549512073887796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362498449544) (lf 134702523875376) (lf 114362498449544) (lf 114362498449544)) (node (lf 17114718383) (lf 107764488405060) (lf 17114718383) (lf 17114718383)) (lf 819738704125280280)))) (node (node (node (node (lf 286739) (lf 918828891043889196) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 8265060178308352278580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 134702925856830) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731607728) (lf 118760007254078) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11610988677) (lf 1035930177937129530) (lf 11610988677) (lf 11610988677)) (node (lf 16174686383) (lf 9150539925943575281722) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 7305586270103599759372) (lf 1728659) (lf 1728659)) (lf 140754603131118)) (node (node (lf 12147957909) (lf 1144050653250650123) (lf 12147957909) (lf 12147957909)) (node (lf 1515673) (lf 9372063002007264231514) (lf 1515673) (lf 1515673)) (node (lf 53332690034719) (lf 7674611229068567592982) (lf 53332690034719) (lf 53332690034719)) (lf 3195179)) (node (node (lf 6375858207) (lf 9371765739143089799212) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 1103489670912180246) (lf 55531042021443) (lf 55531042021443)) (node (lf 1621361844068098150) (lf 101166076379172) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3424613))) (node (node (node (lf 872488965) (lf 1144008871808172043) (lf 872488965) (lf 872488965)) (node (lf 837765199746654370) (lf 8855419039062914973748) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707854107422429315212) (lf 134704133898320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 118761215213648) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 1008922873824018516) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 9150620990736868098106) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 792710507210866700) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195139)) (node (node (lf 12282175639) (lf 8412526029114077249560) (lf 12282175639) (lf 12282175639)) (node (lf 483373) (lf 1103458883646619656) (lf 483373) (lf 483373)) (node (lf 1153045214430691536) (lf 7674755344256643710998) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3244351)) (node (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 16443441184) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941677) (lf 101166210596902) (lf 1941677) (lf 1941677)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 1026919677798285323) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 9372026952319524274228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 828752500516749320) (lf 13893198023) (lf 13893198023)) (lf 16712130791)) (node (node (lf 9731940489) (lf 1035947770123173978) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296204436) (lf 8855464088253328293964) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885013) (lf 972859992816402452) (lf 16711885013) (lf 16711885013)) (lf 3195149)) (node (node (lf 119309428007061) (lf 8855355973274968883224) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 1103512759717183496) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339044) (lf 7674737332057157451802) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342667)) (node (node (lf 125905692565667) (lf 8855446056262632734764) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027382981) (lf 1103489671985922086) (lf 14027382981) (lf 14027382981)) (node (lf 13503584176538181550126) (lf 118759605272624) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479))) (node (node (node (lf 1188963496839159814) (lf 1026920777309929483) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745452199) (lf 9150666024534118629430) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 6124985642184786214924) (lf 14027432081) (lf 14027432081)) (lf 1121531563521802424)) (node (node (lf 12013723795) (lf 1035953265466703883) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9150611997831264501844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960977617098) (lf 936830092662407188) (lf 120960977617098) (lf 120960977617098)) (lf 3195163)) (node (node (lf 14832279693) (lf 7527082324569524437036) (lf 14832279693) (lf 14832279693)) (node (lf 17181425848) (lf 1103473178103300116) (lf 17181425848) (lf 17181425848)) (node (lf 108203214782563847118798886) (lf 130854232637472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 12282290339) (lf 8264961099116549947444) (lf 12282290339) (lf 12282290339)) (node (lf 12175202411205714526218) (lf 1103492971191943216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856913489) (lf 118760544862278) (lf 62129856913489) (lf 62129856913489)) (lf 981868290710913048)))) (node (node (node (node (lf 1106053) (lf 954857684640038923) (lf 1106053) (lf 1106053)) (node (lf 101166882275464) (lf 9150503893848021368884) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 134703328510020) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 972888583474593862) (lf 974899) (lf 974899))) (node (node (lf 918828891648401540) (lf 1116994971229945914) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 972862191302819852) (lf 186922681647172) (lf 186922681647172)) (lf 140204243271870)) (node (node (lf 14295408773) (lf 7527046284777389129752) (lf 14295408773) (lf 14295408773)) (node (lf 4228341787) (lf 8855473106447699329120) (lf 4228341787) (lf 4228341787)) (node (lf 12913288357932668928030) (lf 855785094336987158) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244337)) (node (node (lf 104464276209814) (lf 8264979109117012951084) (lf 104464276209814) (lf 104464276209814)) (node (lf 11953940565910645915652) (lf 134704671146006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040878283) (lf 8781541981979301953572) (lf 16040878283) (lf 16040878283)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 837768490630152203) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 8486511179185817124916) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 134706148081774) (lf 5436465223) (lf 5436465223)) (lf 2040053)) (node (node (lf 927837191354318982) (lf 1035944471588290644) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550824099) (lf 9372062984415078187066) (lf 12550824099) (lf 12550824099)) (node (lf 14564253847) (lf 936849886958714892) (lf 14564253847) (lf 14564253847)) (lf 3326211)) (node (node (lf 1253401) (lf 9371756720948718764056) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 1103472077786349576) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 936831192845123606) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 1468216364241534982) (lf 1103473179177041956) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15906676941) (lf 972874287944171562) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 188423) (lf 1116991672695062580) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8412553067204515938358) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 882806691161735176) (lf 1712209) (lf 1712209)) (lf 2089207)) (node (node (lf 14026940553) (lf 1117012563415990362) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 9371981929517390020684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777817) (lf 828753600833699860) (lf 1777817) (lf 1777817)) (lf 3211535)) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1103472078054785036) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 101166210138144) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457357)) (node (node (lf 12148056197) (lf 9150611975841031946284) (lf 12148056197) (lf 12148056197)) (node (lf 14027382921) (lf 134701315244070) (lf 14027382921) (lf 14027382921)) (node (lf 16175194287) (lf 972888581998198832) (lf 16175194287) (lf 16175194287)) (lf 3441023))) (node (node (node (lf 1187977) (lf 1116992771199516683) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 8043699252721969889338) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 7010429357724455305228) (lf 132506252353681) (lf 132506252353681)) (lf 2105565)) (node (node (lf 7748434236364146507923) (lf 1144039658738401380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 9150666041026793046100) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 82469680578582) (lf 15101305051) (lf 15101305051)) (lf 3244321)) (node (node (lf 120956615032972) (lf 8412526040109193527340) (lf 120956615032972) (lf 120956615032972)) (node (lf 4765294659) (lf 1103489670777962516) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1071965570347876384) (lf 135805189808295) (lf 135805189808295)) (lf 3162463)) (node (node (lf 127005875298467) (lf 9371765743541136310324) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 134701986414640) (lf 13893214411) (lf 13893214411)) (node (lf 1657386792662138960) (lf 118760813297738) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1026904286984699928))))) (node (node (node (node (node (lf 155653) (lf 1116976278524854283) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 8412553066105004310580) (lf 12416589991) (lf 12416589991)) (node (lf 13893198019) (lf 16443441336) (lf 13893198019) (lf 13893198019)) (node (lf 132507191877809) (lf 130856380727406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 614411) (lf 954865384644313146) (lf 614411) (lf 614411)) (node (lf 1369121227842879504) (lf 9150503897146556252218) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933395) (lf 972858892767887372) (lf 5704933395) (lf 5704933395)) (lf 2089087)) (node (node (lf 46732801122309) (lf 1117019159478976523) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622839) (lf 8486529214475047567450) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 7305649325995941199894) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 4228128799) (lf 6863008545114027376684) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1103512760522489876) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 828753601907441700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375457))) (node (node (node (lf 1335431) (lf 1008900880973791243) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 8486457135990288580660) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 134703462727750) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 8781587036667273412678) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 981896878013235276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 9150593969139103825978) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530389) (lf 828753600296828940) (lf 119311307530389) (lf 119311307530389)) (lf 17249018081)) (node (node (lf 30238650343447) (lf 9150359763266782461976) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 9150666049822886068324) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 101165136855062) (lf 193520556818464) (lf 193520556818464)) (lf 3473717)) (node (node (lf 1297089471455674384) (lf 9371783753541599313964) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377182403) (lf 134701314785312) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857723248810) (lf 828759099599880230) (lf 130857723248810) (lf 130857723248810)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 954862082686615563) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 8855464075059188760628) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7674512142180183867400) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 5435957261) (lf 1144030862041055239) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 9371900864724097204300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118761350283414) (lf 972886380558991372) (lf 118761350283414) (lf 118761350283414)) (lf 3383707)) (node (node (lf 84122774184073) (lf 8486340027006813945880) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070832476190) (lf 1103489669972656136) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007363) (lf 828755800259641370) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 55528357404707) (lf 8412697176895033917484) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893165251) (lf 1103496268921569316) (lf 13893165251) (lf 13893165251)) (node (lf 62129856897071) (lf 7453376411968333201450) (lf 62129856897071) (lf 62129856897071)) (lf 3424633))) (node (node (node (lf 1368199) (lf 837769595309211702) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 8412697182392592056374) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 101164197412872) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2039929)) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8412724220483030745172) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 118759605043220) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 14698143899) (lf 9371972893730832941080) (lf 14698143899) (lf 14698143899)) (node (lf 9371806279240076607646) (lf 1103490769752735756) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029942616135) (lf 104465953177632) (lf 61029942616135) (lf 61029942616135)) (lf 3342673)) (node (node (lf 1368103) (lf 9150666019036560490540) (lf 1368103) (lf 1368103)) (node (lf 14564335753) (lf 1103496269324222506) (lf 14564335753) (lf 14564335753)) (node (lf 16040911055) (lf 909834889216999492) (lf 16040911055) (lf 16040911055)) (lf 810731499300257799)))) (node (node (node (node (lf 155659) (lf 819749699241558060) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 9371783757939645825076) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 1103490773108179006) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837104) (lf 7674737351848366751806) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9731940485) (lf 1008908580172857402) (lf 9731940485) (lf 9731940485)) (node (lf 1369155862660481040) (lf 8412670162993851039802) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14295916691) (lf 6051207673089068548108) (lf 14295916691) (lf 14295916691)) (lf 1720444884563509310)) (node (node (lf 12147925139) (lf 1117024657037197323) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 8855473103149164445786) (lf 16711622837) (lf 16711622837)) (node (lf 1810637) (lf 972868789043773462) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1103475377260806166) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 792723701350400036) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 1597603) (lf 1116987274648551468) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 8265123228703135580212) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 134704671572042) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 936859779476357194) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 981901273039798279) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 9150611983537613340730) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 765688908775505932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105569)) (node (node (lf 10268893331) (lf 7822230218754297856024) (lf 10268893331) (lf 10268893331)) (node (lf 104466155389082) (lf 9372026979807314968678) (lf 104466155389082) (lf 104466155389082)) (node (lf 1153045214430691536) (lf 7674737329858134196246) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3522871)) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 134703328296992) (lf 15369674949) (lf 15369674949)) (node (lf 1974509) (lf 909828290939273254) (lf 1974509) (lf 1974509)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 9150620987438333214772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 828747002958528520) (lf 14027448523) (lf 14027448523)) (lf 8523800631)) (node (node (lf 3288604689) (lf 1008926169741606923) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319140) (lf 8486511192379956658252) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254024700054) (lf 1071975467966119948) (lf 135254024700054) (lf 135254024700054)) (lf 3260681)) (node (node (lf 119307280507017) (lf 7822338305145354944536) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325103) (lf 134704671031304) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 118759605092378) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 12148056227) (lf 9371927868729675431980) (lf 12148056227) (lf 12148056227)) (node (lf 1892551) (lf 1103512761596231716) (lf 1892551) (lf 1892551)) (node (lf 69826438291503) (lf 972891880130478122) (lf 69826438291503) (lf 69826438291503)) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 981884783385329718) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 9371972910223507357750) (lf 11879702695) (lf 11879702695)) (node (lf 16174948559) (lf 5682263784414951669772) (lf 16174948559) (lf 16174948559)) (lf 25233924200)) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 9371954912317672259668) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224209946) (lf 8781541973183208931348) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 981886983952621714) (lf 9372062965723380514840) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17248493745) (lf 1103464382010146836) (lf 17248493745) (lf 17248493745)) (node (lf 56631493189671) (lf 14497021984) (lf 56631493189671) (lf 56631493189671)) (lf 3473749)) (node (node (lf 10847144912192639614982) (lf 7527091336166825705524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760544960648) (lf 1103486374122078256) (lf 118760544960648) (lf 118760544960648)) (node (lf 140203773452495) (lf 1071964475802632260) (lf 140203773452495) (lf 140203773452495)) (lf 837753102634795032)))) (node (node (node (node (lf 548883) (lf 918828887084204043) (lf 548883) (lf 548883)) (node (lf 101166882275492) (lf 8412634130898297126964) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 134702925938750) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011597390000) (lf 118760007335998) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 13758472325) (lf 1035930175722176523) (lf 13758472325) (lf 13758472325)) (node (lf 1450157) (lf 9371900854828492554298) (lf 1450157) (lf 1450157)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (lf 1153061708850118846)) (node (node (lf 14295441557) (lf 6641602569237720039448) (lf 14295441557) (lf 14295441557)) (node (lf 2039993) (lf 8486529217773582450784) (lf 2039993) (lf 2039993)) (node (lf 69825498701903) (lf 972870988067061782) (lf 69825498701903) (lf 69825498701903)) (lf 3244331)) (node (node (lf 10671579287) (lf 7527109346167288709164) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1103490770423824406) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040960203) (lf 101166076461092) (lf 16040960203) (lf 16040960203)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 819754097288069172) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1103512764549021776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 1071975472529522768) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 1008922871206674443) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 9371981919621785370682) (lf 12550856883) (lf 12550856883)) (node (lf 14564352199) (lf 882806691430170636) (lf 14564352199) (lf 14564352199)) (lf 3227907)) (node (node (lf 12282159251) (lf 8486313005409049673752) (lf 12282159251) (lf 12282159251)) (node (lf 434221) (lf 1103463281693196296) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 972888580253368342) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 15235063971) (lf 9371864818334892130348) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 16442441760) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177957) (lf 101166210678822) (lf 16175177957) (lf 16175177957)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1035926879402246196) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 9372062981116543303732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 828753600028393480) (lf 16040714443) (lf 16040714443)) (lf 2040055)) (node (node (lf 11879456909) (lf 1035947767908483083) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9150611993433217990732) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 101165002129428) (lf 14564368537) (lf 14564368537)) (lf 3244301)) (node (node (lf 119309428007049) (lf 9371864807339775852568) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292319) (lf 1103463281961631756) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 8781541976481743814682) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437)) (node (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 14564253893) (lf 1103490771497566246) (lf 14564253893) (lf 14564253893)) (node (lf 16175194343) (lf 7453376415266868084784) (lf 16175194343) (lf 16175194343)) (lf 3359103))) (node (node (node (lf 1122437) (lf 1035927978913873974) (lf 1122437) (lf 1122437)) (node (lf 12819226795) (lf 9372026953419035902006) (lf 12819226795) (lf 12819226795)) (node (lf 16175079633) (lf 6272559594774731063308) (lf 16175079633) (lf 16175079633)) (lf 1153058410180837560)) (node (node (lf 14161207443) (lf 1080989263955099748) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371972926716181774420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960977617050) (lf 1071975468502990868) (lf 120960977617050) (lf 120960977617050)) (lf 3244315)) (node (node (lf 10335977612) (lf 7822230229749414133804) (lf 10335977612) (lf 10335977612)) (node (lf 17181425840) (lf 1103478675661520916) (lf 17181425840) (lf 17181425840)) (node (lf 131407143526567) (lf 118760006991904) (lf 131407143526567) (lf 131407143526567)) (lf 3440987)) (node (node (lf 15503515811) (lf 8412535051706494795828) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500821782538) (lf 1103496269726875696) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129856913457) (lf 108864000032838) (lf 62129856913457) (lf 62129856913457)) (lf 1008889888475185176)))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 9371864822732938641460) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920055308) (lf 134703328591940) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 909835982688829510) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 1116994970222805003) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 9371927876426256826426) (lf 16174686381) (lf 16174686381)) (node (lf 186922681647124) (lf 101164465258508) (lf 186922681647124) (lf 186922681647124)) (lf 17249067249)) (node (node (lf 14295670933) (lf 8043555118842196099096) (lf 14295670933) (lf 14295670933)) (node (lf 34638576050203) (lf 9150621011627589025888) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 882806692101259286) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309873)) (node (node (lf 53328528793625) (lf 8412553061706957799468) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758931139) (lf 134700241502230) (lf 13758931139) (lf 13758931139)) (node (lf 16040878251) (lf 972888581192892452) (lf 16040878251) (lf 16040878251)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 918833285130780679) (lf 2483134469) (lf 2483134469)) (node (lf 3020251149) (lf 8855446060660679245876) (lf 3020251149) (lf 3020251149)) (node (lf 6376005711) (lf 16442523742) (lf 6376005711) (lf 6376005711)) (lf 2007269)) (node (node (lf 1187857) (lf 1035944469373550603) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8043735291414593568844) (lf 12550824083) (lf 12550824083)) (node (lf 16577667223) (lf 118759604977676) (lf 16577667223) (lf 16577667223)) (lf 3350935)) (node (node (lf 18143619768341) (lf 7527109335172172431384) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705567) (lf 1103473177297993736) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 8781587010278994346006) (lf 1876195) (lf 1876195)) (lf 3195205)) (node (node (lf 12013887651) (lf 8855392013067104190508) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1103475378200330276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 792726999885283370) (lf 15906676909) (lf 15906676909)) (lf 3506547))) (node (node (node (lf 319495) (lf 1116991671687872523) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 8412670160794827784246) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 891813890416492552) (lf 62128917192781) (lf 62128917192781)) (lf 17114783927)) (node (node (lf 14027202705) (lf 1117012562409111563) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 9150666036628746534988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711884953) (lf 747678908312502292) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 10404224882845061103626) (lf 9150593950447406153752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911309487) (lf 1103473177566429196) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099004218327990436) (lf 91266444738592) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490125)) (node (node (lf 15369412773) (lf 9371972904725949218860) (lf 15369412773) (lf 15369412773)) (node (lf 14564253833) (lf 134701315325990) (lf 14564253833) (lf 14564253833)) (node (lf 140203907735783) (lf 1071975470382039088) (lf 140203907735783) (lf 140203907735783)) (lf 3473791))) (node (node (node (lf 1253513) (lf 1144014369970962486) (lf 1253513) (lf 1253513)) (node (lf 16040583343) (lf 8265060181606887161914) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906966672) (lf 7231790286609372577804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007277)) (node (node (lf 1220629) (lf 1144039658134208523) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9372026969911710318676) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 82470351667222) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 14765162636) (lf 8486313016404165951532) (lf 14765162636) (lf 14765162636)) (node (lf 5033730115) (lf 1103490770289606676) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 118760812396576) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244383)) (node (node (lf 8486322024707295297670) (lf 7527109350565335220276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 1103512762401538096) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792662138928) (lf 111063023288394) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1035911486239457304))))) (node (node (node (node (node (lf 286725) (lf 1143997877296545816) (lf 286725) (lf 286725)) (node (lf 11879637129) (lf 8486340042399976734772) (lf 11879637129) (lf 11879637129)) (node (lf 14698537163) (lf 16443179112) (lf 14698537163) (lf 14698537163)) (node (lf 132507057660081) (lf 12348883038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 954865381221548043) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 9371864826031473524794) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745107) (lf 666609716973174796) (lf 1745107) (lf 1745107)) (lf 69826438225983)) (node (node (lf 10182836929063844724740) (lf 1144040757645852683) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 8855464095949909688410) (lf 12416639129) (lf 12416639129)) (node (lf 1843421) (lf 7674584207470803320854) (lf 1843421) (lf 1843421)) (lf 3211559)) (node (node (lf 6375612447) (lf 7527091331768779194412) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 134700240994326) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 972870989006585892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 1597575) (lf 1026915279751708683) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 8855392017465150701620) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 134703462809670) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1071975471858434118) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 9371954898024021098554) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 828755799320117260) (lf 121510599237781) (lf 121510599237781)) (lf 2105593)) (node (node (lf 84022336846697872777953286) (lf 9371720692151699734552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 9372026978707803340900) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556703776) (lf 101165136936982) (lf 193520556703776) (lf 193520556703776)) (lf 3506485)) (node (node (lf 10625756950164884619280) (lf 7822338316140471222316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295867589) (lf 134701583253536) (lf 14295867589) (lf 14295867589)) (node (lf 130857723052202) (lf 855785095410728998) (lf 130857723052202) (lf 130857723052202)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 981883683873701940) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 9150611980239078457396) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 828744803935240200) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 2214731785) (lf 1144030862645379156) (lf 2214731785) (lf 2214731785)) (node (lf 101716973740181) (lf 8412697194487219961932) (lf 101716973740181) (lf 101716973740181)) (node (lf 135254427451542) (lf 8781541968785162420236) (lf 135254427451542) (lf 135254427451542)) (lf 3178761)) (node (node (lf 101715094462613) (lf 8855274908481676066840) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070564040734) (lf 1103490769484300296) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007331) (lf 972870988335497242) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 55528894341157) (lf 8486484153190006341676) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 134704671260708) (lf 1630403) (lf 1630403)) (node (lf 69826572574799) (lf 7674737340853250474026) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))) (node (node (node (lf 1630343) (lf 837769590141796363) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 1071957875511640072) (lf 14027448525) (lf 14027448525)) (lf 206716307161192)) (node (node (lf 1812127763) (lf 1035951066443415563) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 8486511196778003169364) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 101165002719252) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 12550627475) (lf 8855473066865280729112) (lf 12550627475) (lf 12550627475)) (node (lf 12819308721) (lf 1103496267310956556) (lf 12819308721) (lf 12819308721)) (node (lf 61029942616103) (lf 107764488110112) (lf 61029942616103) (lf 61029942616103)) (lf 3375445)) (node (node (lf 56628540203047) (lf 9372026947921477763116) (lf 56628540203047) (lf 56628540203047)) (node (lf 118761216065732) (lf 134704671309866) (lf 118761216065732) (lf 118761216065732)) (node (lf 16040911023) (lf 936856486981271620) (lf 16040911023) (lf 16040911023)) (lf 810731504870522904)))) (node (node (node (node (lf 286731) (lf 837764092583575559) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 7822338320538517733428) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 1103496270666399806) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367919390896) (lf 891817186803892286) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11611021453) (lf 1026922976333217799) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 8486457139288823463994) (lf 11879702701) (lf 11879702701)) (node (lf 1794259) (lf 6272568601973985820684) (lf 1794259) (lf 1794259)) (lf 141304358887615)) (node (node (lf 14295408787) (lf 1144046255808168048) (lf 14295408787) (lf 14295408787)) (node (lf 12416622745) (lf 9150621008329054142554) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 6494019608349008805910) (lf 53332690034767) (lf 53332690034767)) (lf 3326247)) (node (node (lf 4228112407) (lf 8855256905078282829868) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1103478675795738646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 891813892295540772) (lf 66528037642341) (lf 66528037642341)) (lf 3375461))) (node (node (node (lf 873787397950718084) (lf 1116987273641295883) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550791339) (lf 8412697181293080428596) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 134703731245130) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 118760812560458) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 981901276059746388) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 9371972912422530613306) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 765688909446594572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162371)) (node (node (lf 100615985504407) (lf 8043591147639215128600) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816283967642) (lf 9372063008604333998182) (lf 102816283967642) (lf 102816283967642)) (node (lf 140752589652184) (lf 972886381230080022) (lf 140752589652184) (lf 140752589652184)) (lf 3391803)) (node (node (lf 11208532131) (lf 8486421102795223040044) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 134703730999328) (lf 14295801989) (lf 14295801989)) (node (lf 1941733) (lf 936849888703545382) (lf 1941733) (lf 1941733)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 1008905279020367883) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 9371981916323250487348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448519) (lf 101164196823048) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 5436088337) (lf 1026940570868416602) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319124) (lf 8855446073854818779212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272277) (lf 828744804740546580) (lf 15101272277) (lf 15101272277)) (lf 3293449)) (node (node (lf 119309428007063) (lf 8043699234030272217112) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819325087) (lf 134699301978120) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 972885281986871322) (lf 57731139018789) (lf 57731139018789)) (lf 3195211)) (node (node (lf 15369281699) (lf 8412724198492798189612) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 1103478676869480486) (lf 15503777987) (lf 15503777987)) (node (lf 13503584177088541343790) (lf 1071975469979385898) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 1008906381149601846) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819243183) (lf 8855473083357955145782) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 666609712812425228) (lf 15101206733) (lf 15101206733)) (lf 1153058410315284696)) (node (node (lf 14161191059) (lf 1144037459715145824) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8486529211176512684116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 972888580119150612) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 10403094669) (lf 6715425585324827770924) (lf 10403094669) (lf 10403094669)) (node (lf 12752191664) (lf 134700106776596) (lf 12752191664) (lf 12752191664)) (node (lf 61029808136231) (lf 12348801056) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 10847144912193109417990) (lf 7822239241346715402292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118761216065672) (lf 1103489672657010736) (lf 118761216065672) (lf 118761216065672)) (node (lf 9372026984762097385646) (lf 909835988728627270) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 918817895927611416)))) (node (node (node (node (lf 548899) (lf 954857684640038919) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 8486421107193269551156) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 1103490773510832196) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974947) (lf 936856481612562500) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 1080966174210916410) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 8265123232001670463546) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 972859992279531532) (lf 14698569875) (lf 14698569875)) (lf 140754603131070)) (node (node (lf 99516071190661) (lf 6715389545532692463640) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622809) (lf 8855464099248444571744) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 7305703369191469744150) (lf 69825498701855) (lf 69825498701855)) (lf 3178801)) (node (node (lf 12819095707) (lf 7822257251347178405932) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128261) (lf 1103492969447112726) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040960171) (lf 7453376408669798318116) (lf 16040960171) (lf 16040960171)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 819754091852234763) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9371927873127721943092) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 16443441246) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 1695903) (lf 1026937272333533268) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 9150666026733141884986) (lf 12282388643) (lf 12282388643)) (node (lf 14564352151) (lf 891813890684928012) (lf 14564352151) (lf 14564352151)) (lf 3252619)) (node (node (lf 12282224791) (lf 8855247886883911794712) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1103464381204840456) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 909809594409762838) (lf 6913040483) (lf 6913040483)) (lf 3326271)) (node (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 16442523680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177933) (lf 1071957877524906022) (lf 16175177933) (lf 16175177933)) (lf 3506545))) (node (node (node (lf 1105927) (lf 1035926877187244043) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7527109351664846848054) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 828755799051681800) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 14026940557) (lf 1080983766396960858) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 8855473095452583051340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843417) (lf 936830091722489876) (lf 1843417) (lf 1843417)) (lf 3326221)) (node (node (lf 972878684850667656) (lf 9371900836136794882072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325175) (lf 1103464381473275916) (lf 17114325175) (lf 17114325175)) (node (lf 1603338648727093284) (lf 972888580521803802) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391821)) (node (node (lf 11611185285) (lf 9371954890327439704108) (lf 11611185285) (lf 11611185285)) (node (lf 13356277897) (lf 1103496269055787046) (lf 13356277897) (lf 13356277897)) (node (lf 17114734831) (lf 972886382974910512) (lf 17114734831) (lf 17114734831)) (lf 3383707))) (node (node (node (lf 10268844169) (lf 1080963975187660854) (lf 10268844169) (lf 10268844169)) (node (lf 16040452267) (lf 9372062982216054931510) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 6493920523659648335884) (lf 15101206673) (lf 15101206673)) (lf 2105589)) (node (node (lf 12013756563) (lf 1080989262411497483) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8855473099850629562452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960977551514) (lf 101165136347158) (lf 120960977551514) (lf 120960977551514)) (lf 3326235)) (node (node (lf 14765211796) (lf 8043591158634331406380) (lf 14765211796) (lf 14765211796)) (node (lf 17181376688) (lf 134702523645972) (lf 17181376688) (lf 17181376688)) (node (lf 135805726941351) (lf 104460584468512) (lf 135805726941351) (lf 135805726941351)) (lf 3473755)) (node (node (lf 12282355879) (lf 8855256909476329340980) (lf 12282355879) (lf 12282355879)) (node (lf 12175256455500754599946) (lf 134704671359024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856716849) (lf 1071965575314260038) (lf 62129856716849) (lf 62129856716849)) (lf 1008889885857349643)))) (node (node (node (node (lf 1335429) (lf 981879285827190828) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 8043735278220454035508) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 1103492972668338246) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 8781560015069509140550) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 1144016568389681159) (lf 647185) (lf 647185)) (node (lf 1450129) (lf 8412724206189379584058) (lf 1450129) (lf 1450129)) (node (lf 1531270608053633044) (lf 118756651302924) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249067233)) (node (node (lf 7822230218758660702340) (lf 8264916047727113371672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584834533905444192282) (lf 9150666047623862812768) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843297) (lf 891813891356016662) (lf 1843297) (lf 1843297)) (lf 3326257)) (node (node (lf 53328528744465) (lf 8486340038001930223660) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295802051) (lf 134700241584150) (lf 14295802051) (lf 14295802051)) (node (lf 16040681643) (lf 972891879727824932) (lf 16040681643) (lf 16040681643)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 918833285130780683) (lf 4630618117) (lf 4630618117)) (node (lf 3288703013) (lf 9150593965840568942644) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 134706147213416) (lf 7449747535) (lf 7449747535)) (lf 2007253)) (node (node (lf 1140957193) (lf 1080980467862077524) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 8412670172889455689804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14161600663) (lf 972881982512414732) (lf 14161600663) (lf 14161600663)) (lf 3482023)) (node (node (lf 13745439023113) (lf 7822257240352062128152) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 1103478674856214536) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 1071975468637208598) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 15235113123) (lf 9150539918246993887276) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558381068294) (lf 1103478676735262756) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906480301) (lf 891813892698193962) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 581639) (lf 1144013269854748679) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8486457137089800208438) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192721) (lf 936849886690279432) (lf 62128917192721) (lf 62128917192721)) (lf 2023655)) (node (node (lf 936845489248239752) (lf 1144034161180262490) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107957911) (lf 9372062994310682837068) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 972870987932844052) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 10404368998033136959498) (lf 8486529178191163850776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911309471) (lf 1103475376589717516) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074083391570215076) (lf 101166478606368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833)) (node (node (lf 15369281669) (lf 8855473077860397006892) (lf 15369281669) (lf 15369281669)) (node (lf 14564335813) (lf 1103512761730449446) (lf 14564335813) (lf 14564335813)) (node (lf 140203907735759) (lf 882809992917844030) (lf 140203907735759) (lf 140203907735759)) (lf 3506559))) (node (node (node (lf 106507) (lf 1144014369366392843) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8412634134196832010298) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (lf 2007261)) (node (node (lf 46730922074131) (lf 1080990363466727526) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614297269) (lf 9372062998708729348180) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 6272631657866327261206) (lf 14832853197) (lf 14832853197)) (lf 3326241)) (node (node (lf 1302559) (lf 8855247897879028072492) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1103496267847827476) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 118761215098912) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277151)) (node (node (lf 11879637157) (lf 7822257255745224917044) (lf 11879637157) (lf 11879637157)) (node (lf 13758980291) (lf 134703329247300) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792661942320) (lf 118761215950928) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1080947482513244184))))))
set_option maxRecDepth 524288 in
private def p26125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e343c547798f1a1de23b7c78d0edd1d763c6875c8f3b1ed43ce475b8f6a1d6a3cac7b50f291aee3eb86ba8f371f5c3cd47398e721eaa3d2c7390f491e0e39c87828ecb1ce43b247418e721d023c0c7810f511e8e3c087a28e071e04381477f8f4e1dfa37ec7a70df91ace3e886b28e7b1f4439e46238f7a188a35dc7b90c45006635d80188d6b1ad400c46b38d660062357c6af003101ae063805900d53d2e18e818b04c60d0a74dc05d1d353ac6073805b1d613d160c08f449e931a8c33746758c7619d22adc63d0ab50b4632082d088ef019423b41fd80ca07f2256c63f095904e603181388ab318f42ac45618c7a15822aec63d0ab9157e31e855e896718fc25944af8c7e12ba255c63f095512c631f84b0859f190416742d38c820b4a166c641059919c631d86708ce718ec3394eeb828e3baa72cc6411cb138de0328e369e8f09f476b406b9dd201aa7a2c08101ca05727a1c549005d3d0628681769e7f0974066828480e703240394f3d8b66094279dc5d70d3a1a6279cc6ed0e6b1e0439a4f378cf60dc23a9c7390ea51bc63e786f09e6b01fc0618241007a0222799c02b076d3cc6075802e9e5f0f342644f2d8bf21192795c54f164107ae02e81ea8dbf135c29740a58dbe0292794c0dd1e4f113c05d4f2581b202ea791c45701753c863a186c69e3f0a4405d4f1d8bee0a2a771cee3034d3ade75b80a49d37098474d4f1b81ba3ae23a7c7d10e9d3ae613580ba8db3016405286d90f9e1b1c03780071d391d1e0528eb902511b7605286d90dba1f3c3df86c70e8e01b400483ba9df3029436c86dd0f9e1efc36387471df20eea78cc2e906c93c5e032826d01753b5676a81a68e1b0b5c3864f1588e602ea789c0c908821ada788c43900b23b0a1dec05907793c3e06484470ad21ada786c0a50db21f3c3af84629e17111c35b4f0980b2002403646e38dc6029277dc0591df50d2634383489e0f01640a081289c9f14847274f059da61d8a35bc0590d6d3c0e35e83c09e031b6405246cb8d961efc77fc71b05153bf615083749df7029436c87cf0d8e01ba74ece9d03d53be6004806e8f771f4c3dd86229ddf01647774ef79da61c6a77ac1411de7031c778c05900e53bbe01b806a9d83016401c806c9d531484232470d80b21bb43c0870d03d2004c0038ea88ddb016436786ed1d813ade75b81ee9d5700640528eab0d651cfe3df873e9ddb06c41284eeb81d20b8a3a6c7390e991b6e36d80a49c9f02942328e4f0db13ba676a81a09dcf016405f808900da3b9676986d48e5f1f4c3974ee38dd21bea36bc7650e721b5a770c3cd09993b7e2408e908d831b043b74edd8c8a19a276dc7d90ee71f4c3b947c58f8e1f12370c6e101491da63e987689db3065c1b24e418b163902214c42901351f563eb87d51d113b5e22880ba85c7018c0cc82e302711c463e787108e131efc3844ed58df63b4e3df86ca9da305040d04ebd80b6029475c812a9d5f02dc1b246b1843e1c443588eae8e271c4c75e82869d9f17d414546d38fa21b4a766ce390f1d3a8e2a986231d461e3a762c7d10e253ade75b87089d6701747624705809e026a35ec74d014a1af437146b98e0a1c3435886b90d8e1d2c7594ecb8dba029235bc0a50db21b7435886b70d8e1d1c759ceb300dd3b263df87469d8f1c343c0874a9d8b06b40f54ec386fe0f0a760c06b000a049a144c28901493afe04482850da63af63e887189d77113405d4eb59d6a0292374c7bf0dd13ae63748eb78f7e1b7275ac6df1cb6049a144c6e105121c7635c871c9d6700241de46e78f9e1b9a74ac06b014a3a543634ea59d4a1c12758c189024d3abe38b82849d5b1f3c38246f38fa21bca3a1c7cf0e853aae3e886da8e1703340d080a51d2a1be2375c6eb0f4e1c2a754c12700d63a9e3738ea58f9e1b1a372c7d10dc93a8e3eb87b89d43033474b4e9f8d721c3274ec70d014a1ae43704e9b835a07a274cc0f102d93a5e14280a50e2e3a563e786d88fbb02a405583648f671f742fe86bf8d7e1eca749c1dd1cc538f63228e3c8e5b18fc1d3850909551b0e361872c837706e40dd86389ce314347384e91893a3a3e3b7866b0d831b043e54e8d9cfa1b1636287d480f301e40ab4e8b812210d2744c6450d193a1e3e187238fa61c8a742c6411d091b1636287c10cd53a1615682ce9d0719143354e819caa00ba73fc76b093939f6326868c8e571f5c3954e7b8a4639e63b487d30f0d135631f848709aa142c08a84ac9cef195473ac4d90d4e19ba3b5c7c70ed51dc63eb87708cdf18ec3374e73854a0a4c05d4e71812205e2737c6271c8939b613a82329cd716c427f8401085d39a634485fb1ccf1f543eb87ac9ccb148c3e287c70f11132e1c484ca9cc7190418482cc95a72b4c56bcad70b12163c56c4ad795ba162c56b4ad395aa2b4c2c68ad09cc30a1c38287cf0e2d397e35086829cbb1d2472dc7a70dd5396615782cc9caf02cc0174e55836606d431c46758d4e19d23bdc7cf0ef5394e31d86749ca311843a18e4f8f9e1d7a726c2710bdd132e229840a898b132c31784c49c970e0c20f8e49889a102a723c5bf0c52391628686829c8706dc1194e418cd2154c71fc7c30f231f4c3c844778af238da235c46b08ee02ea71ec6691c771a2c3e08e398fae1f52246c6490cd5122e245848d005d38de0db827303f9) (q (ReplayFast.packedGroup 6 0x3fc446a8feb0a42353c27e848909ea12a40b78c9e9a9f020403f84d11a9d3fae22d847b120e19147f5866a9fe311ec4838645010202142888fb909d9353e660816f1a9d3fb673588bd07223fb42438fef8a1612aa7f6ce6b09a222f27f5c7c11c721a242e085f3120216b4355860a9fd323547e1c51109d9177e040808508fe12242ef4e6b81fa39fc73588d49cff02040428faf090239fc3ba4e6b81fa11ec48386451f86116c3b484a307223f9c73588a89fcf0e4422e8395120223cc7f0c5b50c113f7615d8409005d3f6e23d8e83120d3f6635582a106ed3f0e3e1866a9f831aac341447b8d4211ea7dbc5410a7e00ba654c45b0a45184624484f288f71844473847b11aa13ec65485ad1fb613cc3178fc099531844473847b11aa13ec7e1447b9f6e3f0c7db8ca9120211ec3bb875b0eea1f1430888e7010a01fc2d788f30b623f04454862f08363f741ca88bc9f6f184428388e6995311ec2d687750c22239c65485050a0622a445e84810bae1a4c3168fb6995316b42eb86930bc3189434145df89de235223dcca908f618bc2eb869288f702040428fe1117a3ebc46a8ca90c22239c7ea87e109ea059423d86930c4a3f6223dc5e10bbe02ec23d85309fc318fc7eccca90c22239c7ea86831fb216e446a882909ea0ccc0b588949fbb190c32889051fc219a2654c61111ce3f547ec88d51fb613dc279862f0d2e1a4c0cb827d0c22239c3f0808500fe020c2f480bb1f86165c65480d70a613f6e7ee88a91fb622f47f386930b2a3f0a7f3c08500fe18943218651120a19ac3e1875708360e5447985af0d053f960ee82cc9fbb3f747f1c40109e53f763148f4c9fb718444738901091213cc7ed86430ca224147f086690f861d5c7ee840111513f862c788f309be0eb42554fdf8b1e199a7eec08500fe106422d84df0a593f6e24484f30c7e1a4c2ca86829fb318444738fd5010202147d784ef117a11fc32d84cf098614b47ebc3d309553f56040808509f6140c7e9c8d51f5e22f27e8c22b0b493f3e2e086929f9b054c0bb4fc78a7a156a308c6111f8e3f0e7e186830c8218ac42b8331066a22544148fcb84560ca27e1c6830c82215c1988fc28c23196c308889506a21a542eb89010102021428585010a1a22f446a88a91f5e3f143ad87768c233f1c040808500fe0ccc414850b0a02143445e88d511523ebc3bb875b1f8a1064480845b0bae0a743084fc98b5a24027e3c65b1f813f16042807f1f753f0e1a888949f8316cc4148333066a225442b82af06a21a542cb83289f7f0d4434b4fbd852a0dc27ddc45d08313ee67d987749f6f1dac24d8391072a15644794fb58a021a0a7d9c7c50cd53ec63568682863f0aac19c831e9f5f12042774ed984ea0c9476c4fad8cb61a6a7d5c05d0e963b2474f8ecb001e07aa7d4c4ff09f13e9e1bf8fa587863e8e790806e8f6b016c3da8e5d02553e8612e83429f3f00e47cec0c900dd3e6e2a185a29f33141c0be4f9780720f0c7cacf2100d93e4e24784f29f2316fc2194f8f828e04e27b8c18500d53dbe0c782d7024d34de24784fb09e534d62d78f70843f08dc0d5821e9a5734d469b84471a553d0e7b785ee9a570f646954e2d8a963d0a70cce2d087a111c70c4e2d9c5a10ec70e4f8d8a161a0a752cea503d53e2e1b686829f130ab41664f87887a1cea7c2c65b0d3e1a5a7c1c033082a01b4772cee501153e062d885a89eff17a434946098a7a156211ec23d0111181e30486070d053df605f803300d93dee1b586828e231424341418b863a098c37887110316004c110418b863a062c0ae4f79869e02ea7bbc5ef0a8616a2396c4d1090e1cb27bac37b07753dce2ec80ba9e8f06640318f469ee314f42d44f6f8a86160a718c03900d538be718844b1c5d3db620a808a9ed71b1c0374e6184b6159c2fa8e6103d53da613e85ee9ecf19e41bb4f658052078a7b1c10d039a00ba7b0c5f905153d7e2d4853d0a96078a7aec3690d053d6e72a81e29d3701bc7528e9a9eb300dc0374f578ad23d561bd83c29ea716cc1274f5183323d3e07481388e2711d430a421f84b21c4c10f4f4d8b621a0a794c02901e60b3c0f14f13875216ec73785588853035c2144f0f9da63bc2783c14100d53c060c081431dcf00d403546b1810608dc0d586b09d8f3a9c0364387870e0e1431c47158192096401b82370356087c74e87149d8b125427c4ec38f16148a01ec25b018600f412087d69d7f3a7438d4eb182823ac275bce9f0d9e01ba398cec50e610bde33182f085df0bbc31882f683df07bc754cec707853a76769806e80e7016403946b184b21ac23ebc07f1d7d1f4e02e8e9c8fa3017475b47cf810a3c4a3e3c25b1e1d1ae602f86b88f7f032c23047bd887a3aa23dcc25d05151ed62218ec28f5701fc77347a980ce3ca23d3c1831e0d0ef621d83bc80df0164037407180b201c2036c05900d90576040815c83d301740f4421f8106087a0afc08102bd05860408160877f017c1df408980fe02221f9c08507e50eee02f83ba8787017c1e143c180be0f020f6c05d03d907c602e81f083df01740f7412b80b604aa094c05b0251049e02d812687eb02141fa408b80fe022a3d0c45d082d0886041822087ef02141fb47938f8e1e4a3abc7d30ead1ad63df86b48f1b1efc3d0473b8f9e3c02357c7cf0d5d1ca639d87288f17) (ReplayFast.packedGroup 6 0x99c0f54e9d9fde047a3a8ce9d0ec51cfe39f8750a0df17942a1857c9e3309e478c506d884e41ae1c1840aa0d303940af465d8cba1a52833ce450135058627381608693064c1348348a0cb0624073812aa0c70e3431c506184c207c2309c053076e12a41f7460f8c1e19e4309505f8a0e1a7c36f505d89ae14b4807846aa0b705e47cc8fd781d605b2267c69f099e14b42438fd7098541663e187910aa117762ee86590d25415e32386669d0f198c31c461f8c3e0b123cac5070a611c9632e8357205115562c785550f2a154c30b861f0cd2186e74382c48aab1c943e482c50c3619a224cc61d0932155282ac68120a705e40bb804b013541462008432a09f14ec2ac504d8cc6130a218c67b0cf20fec218504b8a2213a2824c5bf01320942823c3a1076200ba799c01d1e6541161b8904384fe17f23d8c7930f61410639182c49d4b3a94037503f80fa0872729c4d91ca540f635386510ce140ee3538670a073170434c46238c461dbc24d50378a1a10c281ac2a10c2940ce2e0868aa063136c263502f867238f2816c481093940ae3408178a0531a8434b4fa788823e9a361c2db0d8619a23e6c64905b619ac361c6c30f9919ce28884ea89bb195426e8672837b06f40df8638a04f037423e502580ba06a4357502381ce1d1a810c08508861cea185c26503263b2a08bc30b022e0b4a80fc04b048f0354123809aa03b192c345424584d6091480dc1b104651f563ea87c0a03312042754e3f8b1e155c71f8668a01f018c8074d4f891e353a80bc411081e31f280ac5fd20271afc3e44f959f2a0eea808c5ab0b62102a807c06709894036028811ea01715e40fe50098b621692803c6cd00d93fde07180e718d93fc6215809b0b7211f27f5c6b30d913b1601a806c8e8f016c3a34ea380aa00ba746c5450cc218e269bc4490aca0f0a483c3251cd9241606a809a92030d2c15a832891e70ce474648e78a1a402246ac26f06c922f65068335134922a629b8552912b15cc3cd878e90af14dc75148298f161f7a3f0c76b0fb51a9614a83768ceb0c5433a46a383aa0b32337c11306160b3a276c5031f6112ce351867088f7123c27a430d861a239c28384ed120a1a943f0852e861b1f8418688d509da241423d8907010202147e187750eee1dac3ad84b3117a120442b882911e619bc35189010a7a15641c883a90f4222a2337c4ed120a19bc31685590722126a414c30d11aa0214040847b120e3f0c3bb875b10ae12cc45e807f1052143480188a890af16b42d889011f8a22a2414c4ed120a18ec7f844b3810a020423d8907061a23547e187770eb61f8427689050c76142c2598d371fd61a0a259c08500fe12cc1c883a7083622a23f0c4ed09b22412186c4ed120a18ec2808ff10b660c322efc48909550c362ef850109da24143f08829066a0ccc42b8895061a043408c816b055e396419781b10b323b1401745df8a0213b4482863b0bbe3fc635386829fd316b43414fd581ae11f27e9c5b50c2934de27686a712092e8606b809a8bbf16cc80388288a4b144429244ed88f6241c27687c31d0513b62ef85ad0ee6020404284ed11ce3f5435486830c5218fc7fb8fd289db177c2d68d370ee613b423d8907010202147e188d5200e20a47e080810106190442b8331112a08ac0b58ba09a6f1dcc23d89070102021469b45df8ee611ec4838081010a177c7ea88e71a6f14047f445df92021dcc3ab84ed010a34dc4738ff1117a177c25883910f420e9c4544ff18ee61d5c2768081010a3ebc7e288d5200e402c4544fdb8ed21e442a8861d093534de7ed88f30eae13b4042807f1a6e22a47f888bd20070e5420d4ff18ee63fc269bc77309da34dc45e8ff18bbe133c2564d378ee602040428faf11aa1004042877301023ebc69b88d49fcf12242584fdb8b5e3f6c3e187731fce239c7ea863d1f613f9e7ed87c30ee61d5c2769003117a3fc480688a9010a01fc7f38418a01b02147ed87c30ee602042769003117a3ebc46a84ff200e402e4149009813205f2803c333112a40160b581769fe302147ed87c30ee602042769003117a3ebc46a8769093611fc7f88fdb0f861d5c042807f0835400e23d8907010202142ef8fc311aa13f41d684b0a003198c2664fff8cc60bca7fec6ab054218327fdc1dd05a53fe635486829fbf01f40ac4fc9890e12b2748c66302660bca276cfc91d22235427688e701fa141c35686830c7e39fc45e4e919d223f267ef8fc89d233a4427688e71fef3fdc44a84fb1a9d3fde27d833110ae1ab47fac6410d053fce115832e9fbf3f7c3ae8feb810a01fc2d885af0b6622a4479882908360cd41ca8857023a22f27efc47b120e19143e585af1fbe23ca748c0fd08f6241c322847f09123a4445e4e6b8a7a168a276c0fd09da39ac45e8feb1cfe2354042807f1fb61f0c3ab84191fe322a47f1c4ff1fc53fb62808d4e9fd739fc24788d49cd713b423d89071cd612242ef88d50ee614447eec7870a4539ae276847b120e1914285811d10ae19ac3e5878b0662148c44a851111aa353e0b584f489db39ac45e847b120e19143f08081010a353c33387c30f821dcc71c85df1fd613b434688d5066e13f4087811d0236215c198889502d613e47ee832a9fd739ac45e87730bbe11ec483851111aa13f427a811d02d6215c19888949a9f39ac45e807f1fda))) (q (q (ReplayFast.packedGroup 6 0x1f6c7e19103a2063a2281ac6ab2069457619a8988a2b7399476e4e8b8a1a3a2a8acc1030939455e19a89caa2ab0cd44ed5153872a3f6a4e2c335138944f60fc913ca2a30cd44e6514f8c4a189c2be513b8f461d2a3cbd13b0f2d453610586148f371e6c3e04e418a6e191c720514b8552193c35d42a3854618528a4c2a106e1451e32f83cd09851b7e28086dea0c70e2c83149bb866a26ea8a2c50102d61a0c31484f4a287115405d5141856a44fe1a5832aa27b198420d50578b16415a89dc76f094544e68238558a26f0e5482c42998532185289ac65f0af944ce31b832aa1c70e0c87150d7a1ae1a5a898c8450662221a897c03f01853cc625584ad07063cc2896c30105dd44ae356846f0f293f763b98fdca25300ac010811ea24f00a40b6512585520b12891c3a9212544860e190eca23f1244017511d82063b7a88dc16302f144663508692a22f1dbc3cb438d871a0e0c2ac5115837e06c42ad4fb98c8a3ee487d50e98b1a43fc87487daa227124c01751118b1a415a887c6330c5a130a886c3a9209d442e29d857ca213170c2c68e3c8c43188424e51078b1e17f2882c7c30cd9440e19b815b06554406153832aa1ff192c2e18688a1fb1dcc82550fb8902412a87cc02f057a43de24986388c1f0a6430750f5892604d480050f39fb61f0a878c5110fa943be0688f0c9d1f3a3c25150ed852a0952875c3ab08690ece23980de83c30ecc0f0855ea1d31f1476e50e78b864072872c5e10d2d438e0ec855ea1c307642ad50df8f86199a14bc29704a942de19b8374a153191432489faa0b72ecc2908c369ec7141c82d48f38c9a23ca794c1db1ec51f5e0748f288187030c3eb48958b12225282cc58b20b115c632585709e13032c7844f1d81a23c72185c05d06151ed60c887b4a0a316cc85b4ff180ba42a20b0c18d02c113fe27f90509edb035c7f84713818a3db2354c6a90e253e0e0628f828f7b033c3de50dd819a1ee23acc5010eb11ede27e87b6a127143484944cf8cb6133a78cc1991e31402e2c488a89ff709ec8054d4f8a02353a735c3091ff51976350865c8bbb16bc73544dd8d3a177218bc31709b9390e1398e428a5b106429685ad0b661d7286dc04d03c520ae2b786b88ee31874277475982d613da36fc16b09ea18dc197465184ee02ea2ccc45d0a4514b620c852d0cf21b7c4158fc50eb21d543e2877121b616cc2cc90dd06a21a5c19a86508b331a040b584f509ee18dc2cc832ea1bb0cd4040808510663f0c41050db8b66436619883351021435e31883288dbf1a0433c86dea1ab16cc2d788268f271d643c9876b21a7128c73ac49b05861262415c5b3066a2092328c6430cb21944186882f0b1a19a23dbc16b21851d7619a882a8a5b0cd42d985b11029106e15a82f088331d7429685af10a6021403f84190eb21f142d68859083609fc33c8377062a21742c7866c8a5b16b442c85b1107e1174427845b0d0219e426b852c8ebb16c441f453389a212aa20dc41b0b5a216220dc5af10a6106c2c4858f061a194c42e441b80fe16c441f85af10a61a0433c808508360e5442287b7109e137c299845b0c021d7420c47b788ba3f14300875d8eba1eda20dc07f0b6220fc2d78853010a106c3ac87c50f26154430b8537061a194c333885c8ca7194c73a469586a21a5232ec3570cb91b7636e800300223e527d2cfa503d9434631a8582a19f14f42d7855aa02340442d250cd8c02404c3364f71828600d47b850cb855e0caa864c2371e7d1ae67d286b8a0c306b483050c78cb6123c26150c58b1e163455447ab80661eaa861c48909e943062a3802ea17f0cc455650bd865e0d9285dc0f105c542e62d8854907fe168a7c7c0e905be3e3a85bc22b049d225629b88a90b86225285ac6a106e54166323853720b219a2838c56f20e142ce286817ca16318a431284cc8e0f120424d46c58d8a1a220f4c70703d114ae2dd8e448a5314ac2948682a15f064409450ad8416156a855c143006a060c03550a9810606b435950a78a163f2283bc56904b603347d583c30022005c83b50a580ce019432f8582a1473b5403650a1835207a22b8c5c30ae1427e03380630c6618b4266509d8c6e18c42665073835a1f4a759c2611d651f563ea8edc834f060c0d34d678046006c320863f023d226e0b590728e1b0cc444d458584ca1c322c0c5850c5a160268ecd1d0282359a84dc011078542666df82391ba1425e3228688a12b10042d150938b7e026421a50238312408a848c82d10b6071c47c4fa5802e001c7d2508f87321cf4364508d8a6e1542621c06300c2310a182c657060a40ea7cbc5bd0d0533de08184a299ab019c03083ee999f0dec7cb4c4f9dee0a1a623c06700c6121c2644c43999e313c621806300c204f46234c4f80c6333c0308c4e999f33540a08143199d335666a813f19ed31260f886eb02553116624813d18893b0e0a08d6e8d1b1a3476187dea117194473a5089803600942dd85bf03c540162809004a10f0b5c6bb50858282050c668508386a20dd23f6c8851072040c3f6508180ce018c0308d1f18ba41fe0a08d689ad7019403182ad05e9317e03180611a42317c0a08d6aa0fb019c032907b8a76160a83cc06500c60d5c1774f098d9a1d2478483ba9f4306147d0507784b61f4a35cc6b903d541d607b80ed02ed41ce15a832aa0e3) (ReplayFast.packedGroup 6 0x4294472882311d21634470884d0fea198c32d886f11de17bc2e18e3d205e0cdc19a888c8feb493c4758e63090e22cc85288e50c8e2384426848f119644743fa925780c6018418984db02ad2386470863111c218dc731c06700c61332470d24f11d6208c47490a511ca163432386690f861e447498e6311c2070c8055255891e1332411c82310de0194030830124a9208e033806500c2495c92c83ed0542085c1c88309109a4294472924f11d60cd482c882303b2238292cd257249e23ac85288e50c8e019403084db09a21fd445982a1042e070c184884d02060aa430d525780ca018492a50a5a13e4292809d0130cd14956150821aa4a7019403186350c5a0bd2928c2ad1cc5409662a856f18b93dae01b90251ed53fae7f5806ea49f1364807524d8b721aac14e860ca497019c03280630cc2150431a82f89ad719846b5488d90462234924cfd1045645927e8c5b31fa1225632588949e3b097c78e4f09827a3c228bec6a122f947d604c91f4a43716d48c54f958d5a1e5227fc5b109fd1b7e28086de83a716f40e945df89fa177a267c503099d3ad602d8eb49d5315bc75490709e13060c90d47a782823c2472d87a7002a00147ca5247879a136c1f7524585360a3c05d52438ab2458c82352418b8217ea1fcc3f909e548fe1ad8359017539f62888e7c852f023c14b523da40a484291dc62f0c6203ea6f6d17f005e04240b384931bd948e6069809a876b16d41da918aa46f18d431682f2a46b1bcc36452338aee18e2918c48109411506330858283a715040e9855aa35b05f40bc80eb2019449e029811ea1ef0ae40b64fb3805e059c7084e8d89220e3a6f6c12d01f537a63318fb29bbf46b487d4dd3855a3a326e0c65f21ed36ee2da855a9b17449c1194cbd9b82374c11c8cbc9b0f377c6f486871bd932866508dbb196208ec6c54ca1994208dc1208caa9943328411c8d868dbf05a436f4e87891e3a1a917c26b04e21692916c26b046548ae02a85588e2700fc3895229855e0b3a913c19501e204e2912c3732447065c0b6466f855e19ba910c383005d487e19a833113354876199833113051cde1988a9a8b9f173c39c8736a437038c0944e198886386290cc38b0815485e0b284f4a0fb18c483e917ea42b19849028638a4270bd407a86389b23374c6c882371b81484633190f6a41f0434017520d85620acc0175205856e4812214c04f0851482e16f8638a41312f425b8638a40f123c8f95205857200ba71dc6451c751b1632286c4a40704e426252018cc6124c15c8638a3ff142c245802f021e12b27fcc5071ff147f654a8331145547ee04c9036a3f30afc31c46dd80be1b728fbc50102ca13e2076c0ed01de18e28fac50d1f2147ce28084f2a1c714f4870c5b321c13c4e04781788dbf125c27a456d8ada1aea0f0c22b0dbe438c31e822b0a7a16cc2d485a508aa47ac78986310a1a078482483ff2386397c8bf907d1c99438e115853d0b6616a42d2845521c6102a7bcc34d1ef147c60b1832ca3df16cc8f6c5071f613c4e197832902c605ac1a680bb004e102c789836b209147ae047829b04a1108e2118682a3d3141c356852e94eb19143248a74a3cf162c2c78a4aa3cb070c10951e394e2199a8f0c3351455477e1848fd8a3bb476416651db818e01ba7c2c3511f0947264f281c714a10d861b081630655466e28584aca183197c31c85452181151e2a3919aa20705ac1955035a0b228ea77ec4810f861f043b98e39220613aa744c6ab0f8238e474483371df916de180914888e316dc2389034a2931aac8a449cba392272a7e4c4d11f9147660e681db005d475e33081f923ab15141e48582a3a70c4c7ec51d1892215148b04edb8a2219cc76d8e7ca3871aac8e151cf866a291a8e6c6d708c1472e03e83eca3930cd451a51c7866a28a28e2c3351441470e2db8e44a31b463420e51c1866a28e24ebc9d7066a29028dfc0952165440619b9100938b271451749dd93ba0cd45244f6580a23d927a4c33513bd3c5632a84d91e91119e2338f149e47019c79151bda35a406288bc3950e0e445c2ab51bb82ee05e48dcc04b023d45362da91750ab60f7c8a64e3b9c7619aa8dbc2771f5946d605b847ca36712441e3838ea3630c447f24fb3892218e23edc5110c8a3ecc3ba87db0ce63a240ad8337219546be73d8706a35b1dd43b58706a357013c0bd51a98402160a888d16d202644428d3c7c90f3a15ca8d2c53b232d468e0ad8176a34319647df519f853e0dd28cec1032059464e32f9192a33707d42c1519986063a428cbc3cd226946563309193879a160a8c8c5111fba412a8c7c313216946363ad876c9ccb39943354673890219ca8c5c1df0ac1297e324864714bd4626326868aa30f0aa432482d8a30b45fc1944a718c8a19243238a70a3070cd44934e1380c2019c05380b31c2546061b9820b06e9384e23e83ea9c2345fc1954d759aea38442908e12a2ff0aec15e802ea2fb0d441b9517b871e00ba8bcc65b1f7d45de3178fbf8d423efa8bac5b50ab114ce243850b0a6513862708674a2e7121c2995171866a272230dc61b0cd545be80a8edca2db170c2c685faa21b16ec88644ef82b613ba8b5c139099945a62e0860ca2cf05bc19645878cc2151c31c41fb8c6618bc0fd8586a2cb18d419451638a82073c2ad51618cbe18e28afc5110eea)) (q (ReplayFast.packedGroup 6 0x1a841ab8fbca18f3f6c86f50c3879a178c89a50a58cb2178c34950978bc615f232ec5e30cb9423e91e802e8eb310043ac507d8cb61a5a822c6590bc615fa67dc1890302063467d41a58a420692729ce531ddd410628890969cc7142c731473f86fa0fcc39f8398a077011491c5031809a2e82809c053095515862dd85609ff310940258ba089eb03ac07784f49feb142c2584e698b12170c3258e689fcb17547cd4fe18cfe05da7eaccdd12d90ff61fe838e9f5715a42e34fa98cbe151c8ea802e905711244154f0780720df4209908f1dfb02fc0374ef7860207e410a4ee38d4248fc34b4861840e2182754c44903520dec7544e9da0261802630cc610282348a744c1bd04653a160c18f069ca73bdc1424cd986fe11041e14c9992fe26be19889a0911b1c7486e486185d20b941b748138106020464c47d798ee31c43588c74824f060c3e98ee3024d1f4e09e8c788caf08dc74b461b808e047a2e3cfab0786004400b87d28a77112c21f852289bb16d47fe44c98b5e223216ec05b00ba0b7224fc4011f5111d627d84f4876b171c28a8688826704cc0ab42fd8b5e413a168c0c9189e01ba101ce771366080c32f89af0b1626b42c689b10b6a196c4da86251d123fe44d542039cee26cc168897310260bf44d8858f0b1a26b44d7863d0a760f342c1854703f2261c1548649040603f407690470aba070c30d420388ea1a041018fc9134d080e73b89b305fa26c42c689af079a163c4d6853b0b0607e44c3864905a225cc15483b50aba070c10183ed09b619ac48d87c3020641021dace7713660bf44d8858d135e0f342c789ad0a760b444b985470c7a204c1d883a1076a411a23ac2d112e639dc4d982fd136216344d7858f135a14ec31e8813209e490c1d883a1076b124c31c907d08e90bf673b89b31026127c4d7858b135a16d48b182fd078e0ed426e9175243618cc264802e89bb411c24984c9825a40c21dac2fd078e39dc4d9849f135e191c2c589ad0c7a16d426e916305a225cc409891b076a269c0818fe1208e132429e80ec89930f4c2da8ce50992336410586ab0c2913260e190ce895f10e42314475866226521dac63d0b6a13748b18813076a47fa17ece771366127c4d786470b1626b431e85b509ba458c168881305fa246c23a89a7090e0eb41da84c9095e03a474e44759cee26cc323858b135a18f42da84dd0cae11d44d542fd80fa0fb4823849305f911d623a86a907de081c10888608caf0b444b98e77136644744d48e89218e26d226ece7713660b444b984db09a2246c4d3911d135214047e0449f9cee26cc1e686570c6613744da84c309ae127a32bc3cd0baa15f232ac48709a2130a259c05503c5127e74489aa8623195481d42d185a226cc35382d113660c4472942ff8b5a3ff2168c2d1135e162c4d681dd219d0b4616889ad0b1e477c4d8410ba41a00bc08582ce85eb01f492342d185ea261c320881303ba14ec2ae839107620e841d6920d134e0b4407e848d0f861da424f847f22c10bf609684c885eb0bf44d982ff0cae3e247428051096626c41568813236226b42c489af23ae07e48ec87d705e90bf615682fd1faa3bf44d74fd585fa0ab4409866103f20bd47f291d7059a076c3eb91d889670bfc2594efd8b163f944d64ee9823a3a12744cee91d123a0a774c6ab0a2226a47748995066225cc28085ad1fe93ba62888d4f13513b3631b8631098d374e3208dd29d87170c2c6902e9a4b170c69247b18bf61ec42a84e798a8615fa731c48b0955383e1aa836e9be710242794d25a01633743c883370f5e4112675c58d1db933768738ecd201523be2bc83ec91d70c0c1b748e985f63a12472c0d1087a3a5a470c29d11bf1aac1ba48d780aa4882469c4251fa9233e2dc8fc09197139c6a148c78ade159c6fa44a18f221da42ab82c3094122fe73c849a91670cac31588af8b6239120afc03501ca031c0af923500d9229622088a186fe0eea0dfc233037e168a44bc1910255224e2f18580911b14f42d248898bae1832442c4fd2185220607e90048b03019c032858090df150c7e848659fda05ac89948619be615a46d848479a4a3b0c631483987e2168a406c3351019208e0c1881f9dd23bc22b6c5970d3102be05784d1201d02be807865b0cbe198c32a8643015e240c42d887905521fd448888c100ce0194011801b09b6200c08f870d0ada353c46d456d820614448ce848119ba33ac2b68766815f196c32f86630c8618c43fa881f1086218442a866b015e353c42385111df902be33587c10e56218441a80b1015e019c1b2883905560ce471d82d90ace15bc707481f8cc6190c40f886b09b61fac88e886d0662353c432481f8c861fd4335865b0cbe208c40f886f1102136c3e187691112221445f919d0ffd2226463919d100d22162888e889103190c33587c30ed218b431288af11ae136c3f9810309460e448ba91c3119e0e54452486f8c4a353c2808331112e21363558fe8904722ec26d87fd223a234c1988d4f1125207e32187f50cd61f0471c865b0b1a207c46385c321fe40bc28888851a9e22ba40fc6430fea196c198833509b6207c45088071a9e447446f481f8cb6197c05980b10be217bc321866b0f8238e4316862f21fe4444288845d103e353c8f984011101207e05980271112207c11590108feb02cc058924f11d6) (ReplayFast.packedGroup 6 0x33c63741e7801e31fc0f386dd802631021f9c4610ec21d3c1f941e78efe0d1c639826503ce31ec7858ea70db91dfe642800f18fe0d1c639817f07aa322463e8bd50072322c77d873b8106021423b8c74801f0d1c639800f18d6066463d82651d9e320c63780cf1eae310421d86b90ade322c7678c83001e31ac63780cf08760654636808102fe0d1c639805d033231ec132873b0ebe321c2908f57188211842068e4f0be202943bf80b7016a158c2f786850a3213942738c811df641ac01c8c7c9eaf3b3c641843b001e31ac0ca8c6d010205fc1a38c7300ba31bc067819918f609947658ec9190a0f8c6448f5718f9003e7678c8318de033c21d834718e601740bf800f18f6065c6368081258a3c0c1a38c7304b631dc7678c8318de10ec06787a725594b161a392b718e5003e7678c8318de10ec067834718e6099495b800e9d9f4b1463b8ecf255b4ab462052c599123b3c6208c6f068e31cc0bf825b019a0f6c63f85692566171a767cc891d9e4aae0638c6e9d9f3b3c1a38c7302fe4b1463f85690b8e3fde1328c7b1e163fdc753cea71de13c2e0cc92d897ab099c5ea4ecf990e111c75fd2c518fd11de2cf8c80868f31bc7d08ecf028231ac63c82e5040231c401b819518da02041028c77033231ec12e8c87068e322c063817f1d7e432463a8e3708ee158c7858c7e9d9f3bbc76792a9819a31ba767d2ab02fe31e4104820118823224638805925521b3c643871d25b631ec12e9021190231bc8648ecf18ea167c64552dba5561b9c7fbc17f0332065c6358ff702514aae36392a91f413b3e12f8ecea55301cc77746dd8332065c63786dd18d5408e9558c7a868f4aa46448347204631ca96ccc6b25af0504637502384ce05fc63780c717a90d1e02c806902fe0d1c96b8c6b032a31b46378081018e1cec63c871725b11bb61ec8c82868f0d1c63786ed02823e860f88c40868f07c46208c6f02820d1a777cf3918ed0d1e1a38c888ddb07c4643844b032e31b40408c41018e4b5c81143479e720d1a36eceb118d90d1e7778c8b1882031c63d817f016e02d463b825d1ca60b541a386ed0d0a1cd438e8fa11e7e0a2c18c82350be2390c2f7857918fe1f5c36e8c869ca7310463d825d018e4a8463880371ca608dc63a84771c6e31fc2b1859f1f4e3202777cc41018e31ec79c8c770bea437438d92a11da63bbc6384f39840a31e21a3c0c71e720d1a36ec0c702fe111c36e825d03fe31da96cc2051d9e31da96bcc41013a09a412f8c7b18ee06640cb8c6f18d63fdc643814103fe31c401b806d0d8e1b9c85745d1807232141ea8c7c88cb099c21b844f08a617446438c831902032c952851708c93e962b48fa4a5ab10e41be83f2a27731f41bd913a9893081c1b741f1841231e2009c3dd1909003e0c7805b05ae003c7658ebd0e12004c0f8400f801a003c624506583e21bac83250ef8bee43ba969cc6b05d231ea968c3d519094b3e63c92cd86ce31ea965c13b028204e463552c9830e31ba727c43d1c9d4b1e64192c587b23212961d2a718e13c960308f24a57b4af464252c1830a097439d52bf8106098c76552bd829e31e278dc25b04c231dc78d8c74a5774acc63f4ea3887a321a1c3c3871d454ae663c82e518d54ade2b48c88a56b00dc95852b3888e321a958c0cb00dd4abe63b92ad842231e2796c0d11e590a1e11b8286a50b0b9463c513b8aca4a1469b913b0b214aae1708c78a0e7020c839482b84ce20aa954c44b190d2f562b38ea517a94a9e1078c789d4b000c0078ea4a54b021421c86d8a5473bc46204f1d9e3a159421d871b1d920f02950c20118f14a7e2f985f5190631dc13787a8a53b023c0be4ed1897212d431c4d01891a29b25abcb8904762d5a648c0c71da13236646823b046e3242646cc8d0472340294dcecd1ffd4a6625f84c10c714a5e2868434a42f140490b4d1d8a1a10ba3a8cd1d18b512be0658751095d4a561bd8d36a52730fc613856f17b9498602a83b6a10f013c31e863f07064982257c40f095d2f5613386d88daf1b5c2b3856918511b5e5ef856517a9118e36b84629cf3175473c4d5d802a0eea67eccfd210e3572948c6350b3a42f2947c4010b4d1f863f08706a51b121c8b0528b83f2086a944c45d0a4d42661ca84a29c8b16fc7224f778c6218d42be4d659eee169a68dcd650282346a2aec6350ab932de84c8cb6a50f08242c150d18c624342942cc710a9e31f284bc6590a86425a941c02d00560afa08ac11511cd3f7e26d8fdea50309f42d2527f88aa3da2937d26f1451475e31d863f0c8229448eb8afaa4fb0fec2d1527b8cee19f430a52798b16259a93bc63d0c8249d68f38a430b1a2912939c0e3215d49c631f864110d61fac0818834a4df0e5450d526d819603245fa41ed835207b2935c16b228149a619a926781a20a12932c22b1201498e12d81ea80e33c840385261884e0eda760c0cb1d81497e31e863b0c7e491a92ec67f0cee14ba92dc58d12c1496649c81c712c5491e579923d95f6162457c4a8f951e0cc451252398626086a0acc31302b148d631e863f246a16342c78aeea46b18f431f921b95e2162c57b42a388f20a8a8efc4790c29475e081896aa38725a40818a4ca36316cc89ac5430b491e066da8d2705ae378a2e9c7810ba53e3631f8f8ca26703b401750df8bc63ef632c911886af)))) (q (q (ReplayFast.packedGroup 6 0x2140088c7519020f0c2b181fd0b420bac31c40fb825231fc37b80fa824f0294639812918fe008c0068161031202f43bf92a9190631dc007826d01f7322c09380fa831331ec0c4812918fe038439c8c6b02c2225c377874d0dd202946398191002e31b407b805b014600a475e92bf002231d41e182730ac63ffc0fe418982c204a463f80e10e7231ac44b86ef0e9a029463981910146081463b83bb2552004475e4161814a31cc39c8c6b032204a463f80a305aa3ce463b8c79255208241008c4118e200dc03786d11c9e3bec3a68563213502960528c77025231fc0b08c8b0ade062439c8c6b01c209ac1378c7518f60b5c375889683131ce4635818907ea03ea0c4c12918fe0584645856f0e7231ac0c880a30b8d058639d8c6f014a31dc13886f70e7231ac0c880a301c21d1c0a087d304223102052c73918d606440948c7f18de41dc644401782c2005c64580a518e61ce46358189010204a463f80a301c2008c00682710dee079c05d8f2501ba31046378c83028210ec63c8eb505ae4b320f3c01719161ce46358189010204a463f805b014610dc22a86e319021d344504161802e322c39c8c6b031202040948c7f00b6028c63b92a90aea1b8c3a6816108aa2284640416198ee4aa439c8c6b0312028c040805b0aea1b8c3c180a518e60bb416b8c7b05aa079c0ad802b003a008c0068c8702c215ec39c8c6b002e322c0c4802b16aa1a14347851d0a3613942738c810816165463786830a42108464141618e7231ac00b8c8b18ee079c17682d5014a31cc16b8c7b190e4aa40c480a30102016c2ba86e30f061b6c37980e102c21a1428e84e708ed058600683650b3e0c640b0457b86ca45fc85e42ed825231fc9598c7725521ce463581890102028c0708ebc83cf4aa400b8c8b014a31cc39c8c6b025231fc13e827718f631d416b92b30d6d005e0528c730e7231ac0c4812918fe028c2b78449002e079c63b92a905da0b5c36e8c7a83cf005c0948c7f014a31cc39c8c6b04d609bc63a8c7b035a0b5c0f34017825231fc0528c730ade1ce46358017255203ec63b83f585ae4b3a00bc12918fe11240528c730ade1ce463581890102016c05186e10dc63a7c3a69071002e0f0a176c12918fe112439c8c6b0312028c04080a518e615bc3e840fb825231fc39c8c6b01c2008c00680bd0efe02ec641844d190e1ed464040a5825231fc39c8c6b01c2008c014800d01f6029405e877f2552320c63b826d1e2e003c0fe844d1916321c16a8c81191215943da40a58aea1ce46358189010204a463f80a3014a322c63c820905d90296040873918d60624051805b01f615d40528e5b01c200a413d81fd05aa0fd22bac129257503ee0ad8739025203ec5ea8c8302b615f413c87350e7231ac0708023001a114405d8c6f0aea036c3638c410dce05042bd4bd59e7231dc0ad857d04f21cd439c8c6b031202040948c7f00b6028c21d86e10e3a3d84644473582521ce437b80fa8d6f1ce463580810312028c02d86e10e6a3d2a2bec15b025231fc39c8c6b0046003407d827b0dee15f421b843b0176320c2ba80dd01b631bc3638c7718821b9c758814105aa394a2bec7390252056c07d827b0dee158c39c8c6b031202040948c7f014631e410486b7188103ee91d8f770afa18cc07d46dd84de09d463b8c75255241ca0f8c1f118e504a69638c870efe1ce46358191087a1b7439c8c6b0146038472e812917aa1d1a72ec73925b1393e0518e3718ea020c77d46eb8dd641825eace5b0006401a3a9cf3918e51ce607881748e1f4aac62046f78046003405e877f0176114464144af8ace3222176cc410d6e049e2b28c88814700a45aa8257024e0bb464584af03fa028c63580f301ea0982051c257004600341768c8b0052049c25781fd0bca02ec07080a300f6310496b857ba15e321a1fac897190d028e12b8029024e12bc0fe856307ea31fc05186ef0e9a0f022bacc8301b631bc62081411de112be0938f3918ee097481143f5824e2d541fa8c81095e0bb464544af80523fec2cd920085db0bb409343f5824e0fd481182b916aa09a41318c8b18ea167490843f587e2049c12b802b003a008c014800d16aa07f47fd85431f3615ec64585dd0b5616c42d98c8904d2097c1198c7b18ee45fc94f87a903fe081c31c8c8318e231042458037095e0edc63e42ed84be3bba0b0c161190104ae0958e5d114909862ba9232824f321c639826118ea099c645859f1902099463d8127064a31b418c80230e1e320c05180e109ce058437b875307ee0fd41bf901705374b4463f412798e6096c63b800d04ae049c1328c7b004602ec1308c7500520a6c7364127804631cc3878c8304c231d412d8c7704ca31ec1338c8b013a095c070800d16aa321c39c8bd506ca0b5415c8c6f06ce1674290921305da049c6354bd584ce322c22a8c8108ae31fc1bf8c8704c231d41328c7b0146038418c832518da139c0b086f70ea60fda39cc2670bd2322a387c267191600342288f1a8db31a4c31685a288cb061c72743478ace099c0f5870f0eca1ce423241fb856e07ec2c341e784ce15bc832400f84e23b5a006cecf19063a8c0068c41001e004c63f400d98de3b3c641877f068e31cc0f38081000600346368195032e31ac63d81411d8e3dba0f3cecf19061dfc0f3834718e605fc7fb86d88eff) (q (ReplayFast.packedGroup 6 0x47cc20392170175225e2f18f9b0b5616cc72147d78a7a0ea48ba47d38b52168c3e8c2770bdd14262e184ae8957142425547398e72323464747cf9ab6342c0a08c548f8f09e40fe47b58b861ba23d8c34b056a3a423d4c33113451e9e32d91188f07123c7f146178a6a185c81985a48d7b017c35e477f9ce6237a0ddc1f90aee09840dd82be8ea70a7c1bb474794a20cc455b473b823612a48bd469388761e9a0afc14302bd17b62f686928e73021c6468cff0482343a39ac2cb20191c7e0bc804b02ed1c3e7d188a481df03bc88f470389b63cba37bc45520d91bbe2d890948ddb152c13946eb8b1e38f235ed29508921af2129c5b30456094a374c45d0bf5187e3c887230c3e154a36ec4db23951b6e92191631f6e411c8c542998d5616e414c46b98bb63dca2aec55d1d251ade1ca85508d1f494402888e88caf186424e45d1879a41ea2e3c1d524a116162df82548afb27944ea845d136515ee032827b228507c60f88cb3194608dc65742f38cf20dc20f3c1e702de0dcc33c857b00a60bcc265929b07b24a5a179c2f3200115ee0f382ef01d6019417981f3005e0e2480041e783ce312417741e783ce157c7ff41e78a3a02dc1b986ab05de01940f6906d03ce3ffc1e384cb012a48122bac29f06dd157e15a90f685e718bc31b82f28a3b1ab41b9451b853a0dc2273c5491bd112be2c485370f6111de6308d6c87eb16f42af43e18baa0bfa1e8c5b30b450f0e2d78231208e18221a3c5b32362093c2e0904285db16e43558f8c85d718bc7f142e78666280a14dc3c9071d0a1e1988aa684eb16cc11585a884e710047c0426d8b7e47ea12bc6350c5a0bc210fc06107c647fa0f8c1f11b7a08ec6c641f1848208e46c441ed8cf605f20f5c0cf1f0d079e46983ea831b013c910414b8bde11542d4412b818e1e9a07dc0951f6503e61fd80138b623e6a006c4270e0900160098c41001a31ac96b800d18d6004c62080050d9a1bf463780a583063242002c005017a004c951400d800a0a7c00640118a42146a006c0a518ee00346398c8704b6111c9648005017a03e2006c011001a4af49428138814b03ec63f4005800a4b24643400583ce31d409580a518fe019c0a5800518e6096c0098c4125520164006818d1d9602146408453017609dc64581eb0ac63a920f5c00518e612bc18641e78256052c0028c7304b6004c62092a900b2020c765818d802631040c68c831da606dc63e80a5053506de01c92b0831b029475f412b990a029463f8c87087a1bb207dc4bb1909029607d80a1014903ee0028c73256e052c12d801318824aa435c40f9a56e171a052c14b000a31cc12d801318824aa4052856325661ae2052c14b000a31cc0098c41191215a418687c7190d0016002827318ea09ec645814b255232242fa92a1043e31c2002c065001a00146418ebb190203e40528c7e81f300146418065001a3c9a052cc87000a320c0328c890296004c620800d01761144645856504be4b243e7400580ca052c13f80131882003464480bb031a029463f8f1d191603ec22a81fd190e320416a80f9257204ac45280050e9a1b44958418d991206341e88c7e831b052c78e85e51915062612c8286829731dc0a58c8882c306a401b92b103921c0c367414b8ea6052c00685670ad2322c63f82711e45052e0b0806300ca31ac639814b03120fd443a418982c2004c620806518e64aac16a818918e2082c63c418983da00dc75b414b98f205841b38013188201946398063255631ac008800d18f6492c0c7814b0b0905863a981611916004c620800d04ce062475c8c750e1e3acc75686c7031a31fc22486b8831b004c62085d100dd062613380131882003405c843703121ae463f87a908a6320c6438c810be64a941a3818d032606b46368c7b18ea0c9412281a918e10626009870e82c3004c620800d001e09c464180bb0efe10dc22b845518fe3204788874b0e9a3a7c3688fa7006e31c40ff8c7300263104008800d1f4a3bc416a814ba59631ba009d2af254e058464580610026320c06d800d0296113c05d8c7103e232242fa8257255231bc2b381a903d6398438482370e3631d486e827518f5058603080131906036c006814b089e02ec954827f04ee4a9c3eb414b8026320c06d8c6f00c2003463f814b02c2322c22880bb04f609dc13e8c7318ea31ec75987090e364324961416198fe004c6418c890bea4a9c1f0913a8297036c6448061001a15a42b28c73191609ec76b401383e232242fc8c6f002631ac0a5871f0eca1ef4643414b98de004486e8c7b18f2052c171401384b64aa46448c6f0306004c63f843b1f5504a676c836e824f10ec7aa40fb991611546408c87010a017c3bf8437035e06dc6388c7504b24b2432b40a598ee17e495480a5035e06dc638821f18e902962298c81190e115c64592a9002207f407c80a51f4103e60c8819325a5029602c808504be10dc8778efb202e00c41c08e56814706e417381fc802f053c09c84b7097a482a007c0dd001d00460948c7f2566321c0528c7300224aa47774011802e31b4093801105aa00a40528c7304f207f45aa80f901ee098407d8c750106158c39c8c6b032204a463f805b01463c0a07dcfbd1db100460528c73024e09e439c8c6b032204a463f801718da03e407b80a301c200a45aa88970dde1d3407d8ebd0106) (ReplayFast.packedGroup 6 0x1fac091806305ae312405787e70a82190414a80a7003600941b58751210235c401c837b0ad20efc3a2874d1fe21b446af8c8f120e327483388af20a91c9e057806500c644b47978d6b066e1c9c2ac8d708fd702bc150827f10f221c443b858f21991c3603180611a06314c0a08d588a831f9c05782a124ae09fc033806110061ffc38685410c920fac22d8e9c8a83495c3f58f2f24a615023f9c1c30fdf019403082188fcf006c92b83ad0046047c62187e3815e0a5492b87898fc60cd43f343ad8a1645cc1d6830909a247a462343ad874e0eb4057829500ca018400d80250f12078c10c4789815e0a5400d80a70136142c08e817c8f0302bc03280630ab21e023b7d25710061c3476b87ea8a830194031912d066e02bc150925700ce15044034727815e0a8448588f912223374481470da4ae02bc15087ff06120194030858f043207743fd455983ba0a84386855911e21c362c5858f11fd156615081dd11e902be057806500c248e2057c06500c2086c180855910f201840328217038602bc80745038c7e140c2d98fb0815f200c7aa885b00ce018c26888c102064494393876f205a236c26b80af24a915660308065042e3d54386900f09ae0f7c26881c308b602cc053878908fa422400d8023023e009484f855911ce078a3c4c0af0fea1344180806700ca018c35584710f12149c84f84cd229a160c23f848f103220343f787fb0ffa1fcc2c591169033210c45b88bb10d6297c154858b10ad2036406848d0f861da48ac849d10a221542c58c4a901b21a4438913710e91e263c387890ed21f1433586190c9220d43f5915910d51e6604d8f988e1b3d5438647298d563f4a386c70d00ce01843948f57060220d4324866b0f861da466a84d110863e54057879907220faa3ccc06700c6126c23f84cc8e531c3439487988fdb1afc47285fa8f33019403087990602086a3ccc79900ca018466a84d110d6086c032806106261fac08182170532070c0ec88770aaa21c23cccf5706022032394c06700c20fbc38686490cd61f0c391806700ca0184013801b004a134439483eb042e086c1db81c303c60c4c04c8331224a39843f6472989a21c34324866b0f861c8c0328061042e086c0e181d90626449419a881902061f8a386cf550f3223e439481c321223d5442d90510e191e667aa885b00ca018410b81d9066a20b2394cf551eae0c0443c831300ce01940308027003600942a6879912161ca42c083ef07d6085c26884b3076e09b42cf90488f33019c030802507d63c2c14c84b28e53240c327885b0552200c78e900b10ae1e6423f8729224a03f408188c109a2466a7abc06500c2086a7aac06500c20c2410d4f4b8cf60dda79ec6ad06ed201e40187ff100e44243fe47cd824a064c3e64f398a2213aa09ec141027a2cd2797c2fb20f13c9e27e8fe69897018c030813d0286312a792c43b07753c8e272840a91e316344784f1d8b1e16244814f1b8722116c2844f0b80ca018410b458581321612781c18703450abe15791029dfb04747fa8637059d1d4603180610ea13bbe29b91a69daf019403187809d9f0eb43044ec78dde18cc7f14ebf8a6e16242a84ebd84620cba75cc05323550c9e31c83271d113ade18987529d6b168c2d482771d113806015802311d23ca4928412b9c0e37d42238df51ae23804693812b18c93ac633b83769d4f0cc44cb4ea59612144458c4ea3a2320d922afc55f1d330ca40b6444988920f02749c48b096137a66f4908e9ba718e424bc4971ba51c0e38184912225374e24a802e9a830e2c6e94cfb8242060c67d81911a8135ce6b987d28d3f1a7c29746578ed2195a748c27508aa3f421fac53d07e93a062d9854b04521692739ce370b4939861158f3c989f03246278f9e8e2318fc3884e5d80c2011c8994ce1821205d2463ce0b118e36d266fc00519be08e46704b31965e2cc42c48b289cb727844f2858913b5394e20384f69c9f05d40be8501244536f601a80c7028601b26c6c08304b23b2a038cf75007201c26c5c6a12105222634e88889b1308ac2644797872a1e5c35b43f583b20fd2009c401002507062a581c099fb14ec74b490f88ba1802099c4db02651c061d486088d5f0fc47e141c98d5e1c040e448fb88aa102a43ec06500c621f4487891111f6163c67e4d738bce3e6a694c1cb03ae00ba68dc635057244e2623c0af188d343e54d83311469225e2a188968e07197c381455d83ba15720afc18102bd01e6189807899ff18fc9464cb3881e4b52657c43b1ee90d5e18083569947150c8224c91a46a497a647c0331df9323632f91d491a71134469461189fa1842304c5af0c11322e2d68fe4902701fc4094c89832a3a62643c2b9242532161ac91b6990703247d34587856e161a328c5a30b52115c3284c8180a23a0263fc051005e40340f183a51cc5139e03181b101d201440178e6d03320c842738f4e98fb0c9405480ab2446362c075929c83df099c0f74c7b872a431a274c52309d2116c1f88d1c98f343cc3364c778d423f3c3744c7584fe31ba639c6ab054a16d48ef4c718a221a32271c4e30ce931be80a866889d7120481684eb01fa468a636c1f9225931ae31e8f968a371aac28d4c618f8e38dc1944c499a363162620cd731a52050463341ef889215bc0f74bd5830e06143ea4b559dc6268e2f491189143))) (q (q (ReplayFast.packedGroup 6 0x13ec34145b7869616da4efc01d01350196488806492f716b430a491186023f62485c50102ca414a481c48f242d06fe0df85a691ff16b42ea860a91f30d541a985c68fb718fc24486388b8f11b423c80ba86bf13cc33f863886bb0d741af80ba8a831504256d01309590abe32285111cc9019645b88c1055e163c2c5830100ca48d457b84d1090e198c2c7858b0a163ba48b991e7073e0ebc1988581156206f4480406591820abc2c5858f163604cc4b386630e4a2cb432288ff23ce49dc15685c724a21a3c70089df00ca2c343ed88f891ff44741988b0d24d62ac247cc333156123d61988aa2916f135c8f448af860215d2157c2af04df0c0428e8f3d04de0d5444dc46b1f290abe1578b170b1a2c5445b8a3911ae0cc454f42af913622bc474811d15e21c9459388f515560d2c3ed82af160d23d62e3833313b122de474925103f2323427748af913629144578b210c8e04cc4b08663116e2bc491a850b090e13448b983af073e160419881bd12022aaa45bc331223a2aac9358b06826701f41838132915f226c52288d7115d226e44d82ad0c8223a47009251023213bc33184910161226e44d858d116e23062a188c091e3043c01748db940a0ccc4bd489b8696226c2c6872511ae2c8c58286450a221b142f98e6491af0d2c180913c918307e48ca48bb86aa02ea45bca4306624312457c33115551fbe24887ee90eb120443a48a18f9a3a8244bc69d0e95224e1898f3c8bcf16cc115886f23d6179a444c86f0bcf17942f3869d23e202ea43ec4090b4521e604c850d02f121de3568374857f1b7c15f48758a2213a20bdc50d02f521c62f285e7017521b62f2906f08a63e6a435c63f0a163fa2434ceb70f01216e22d924090af390c10b485582c61c9a209c41310aa10442078cb490ab379420a8cb8882732ec6fc84131bcd214612c8da28bdb196c2f6484384be067441ac19f1d2d20b60cc84cc8f130a7c3c44819861245f200dc01b1d25203600d8dd2892f006c24b4807803637a2381c01b0e05200e00d8c808fff006c6944651803619423fec01b1a351fee00d88a08feb006c5aa47f3803631fa39dc01b0e750f0e00d83c281df006c07747ef803643023bfc01b0efd1ae600d86b881f7006c07d47eb80363aea0c6c01b03190e1e00d83868fcf006c46b400f8036003a3f1c01b24291e6600d90f88f13006c78f478180363b8a3b7c01b1cc51d4600d8fa88e97006c8c2472780364912386c01b247d042e00d810a8db7006c36d46f380363eca36cc01b1bd91a7600d8f788b03006c8ff456180364832233c01b08cd157600d917e8ab3006c708454180363cc2277c01b1e5102ee00d80ba88d7006c235402f803600ba245c01b091512be2c783ac88ef187435b417b813247d40bd83f109dd11be2d685d70d3a1b62216c01b20520d6c9228376877f03cc17143ada2a644121b5d0971946132c44b41ef8c5e3dfc90c415d88b63e5209ec22b22ca09d2091c395095d02ce00d84971be600ba058c639015f006c71640a789f614ba033c01b23b9019600d81cd23b215246e940638b5a2222030c31306dd015e2d98682804f059c670402580360464907401ba49e006a011c5891a49006e033813d0246006c1d68027014e0edc92b802300ae047c05782950162009405991810cf201841578233251d018600d9257075a008c02b811f061202bc09e806500c644b43b7812300c211dc1ef8c5f0a3a1fd48c086a100ce160405382a1108e148443e851111b61e0443640b3815e048c00d83ad004e029c1db925700ae359c1b588ae80cf048c00d83ad004e029c1db850d24ae015c6b380af00ce16c47bd4067815e04f415080b30162019c03291810d4207bc726413d80360eb492b802300ae047c18487ee814f006c92b83ad0046015c08f830900ca01840ee821880af048c1d680af004e006c053820b00ae433c1db4057814e015c09180af0a1a42cc2168f8a814f310c3f1805702460eb4057802700360c244748e6b18860edc28690b30ede10b47bd4057815e0a5401281230cfe189c33e80a71fc205f40068057120e16a202bc0a7015e0a54091867f02fa0034320925700ca018c030912d00ae05741df813d0f110efe5b78bab05ae49c20aec01b0c8202bc14a80250c7a078c032806108dd048e1d680af0542495c059806700ca0184011801b02460c241b383010416047c1f5845b02ba384c286856121661fac7b684251f16015c1df82d708df2e9459e8bbb006e3a121dfc0af02460d9c00d9257075a008c184811f00c2019c1f582a102ba384c85984250a1a02cc7b68f8b00ae2eac5bc90ab1685015e033806500c6018402b8b97170e2db45ca8b371722021422080c7006a050c0c28e9504ca2e2a0aec06100ce02bc09183eb0036495c1d680230612047c14a80a708de1e62091c06700ca018c3f387f30a821c340918d1f1a16349c2b4815d112616040338065015e0a8405980b103df197c7a1415d815e1564481412380ce018405787e70a820fac22d855d054202cc05880650e4e319462d8c5d18aa15a41bd81230fd607bc7978d6b0bde319a091c06100ca31540338c5d015e0a54058802505ae048c09283bf18b21d143a586f31d3e3acc62b8233120e0c640ae8c4c8e4f01842a0806500c61f3c2a087e70aba018403387f30e1a0fac22d81410e4e) (ReplayFast.packedGroup 6 0x3c64266410d8b0607fc1b74025821607340ed8025021a0b240578641100d00961848fd9004904662a485aa804b0ff4085811905920734012810d056204e41798c61078e0c241b784c50a920f1c1f38e8d080a0b4c34e43fd821607540e6802505e60464184836f1cda31ac7b485491ece16921f3c3e304350bce08582c9039a076c3208dd285a701ec10d41dd9c92132c1f3412b880e3e4a08ec39515f5046608582c9039a07740ed8309041a0a4414f81ff023a13bc16982b1017610140868139015e19041e380ef191a0e6c31c838f098a0e443218311021a0ac409c80fd07be04ac08c83fd16620bcc2c489631632211c58443fd8b1e16345778edf1609046608c8b3112d62c444238b1e87df17f457842b182c60ac2169c10b09de043414f8291041a0f1c1cd82d307da0fbc1ce847d016e480a1cdc9030806481a179cb0f12d2211c58e42d3821607fc2778c8d03b6073407783c7048a043414f8291041a0b240ea82d3016e05b417990551a350bce1ce846707d50b4e085830903fe32341e38245053e0a440ea81db0c82393416984cd0c5a38042d542d38a924822166cc651ae2050469342b1869e432a08cd21b07362982085c3091fb2312c18482d3059a494408582150b66093c71b836f1ea237ca085cc4b0c820c2416982cd0c6218d415892510232397403d821505e6042c3e3836e821718dc1e48f7707fa042c2bd91f285e70c2472c8c4b042a390c1669251023201d415882b3189a07f43e3827b05e6340a626c3091cb2190416982cd0c6218d41588e5d00f60acc1e4906f06ee0dbc33d92231ab205e41ff903a98970c241668631023201ec6f68309059a046432082d30c6218d41588e5d18963964148829500ea01ec1588233056618d431b83c7189a38041f1838e98970f246af411986120874184925105220b4c1668e5905620a541198c4b023237e46f34e018ff6052c1ff86790d02026c91281789bf30a5414f86310c6a18dc1e484cd244e3d441b986790cf616a40bc83ff013537ce31886371dc137b63c08631134537a62d8814a908f14444234de59bca13326f3c2cd04320ac40fe4de58292130a6e9c5430fdf37043f7802e9ad741ac3e94d6783da393c1ba4403880602ea6afc20721a1356634e8e6d1ece16a2694c5b321d915962b285670ad237da2b2cdab0aca36da0a5c14b0b49349613b82329a37340c726814b0a92395a681c0af0b4933866c28ca50476368a002c035006600121b8c21b0f8e0dc2388c6ad0ea516ee2dd871098d702e475747978b1214dc3cb4a598a0231aa3cdc79b0cd127be52c8a5b075a295a250c9ef075a27b223bc47709411c2e22e86e925121664300853b04be061c385417ba05a1c1c07e817a8957121c2554cd58902452a65dc5bd0db532d6367871d0519328e5108c7b142532764c4902d1315321e08787fe99030e447ed4c7f84be20d2626c631189a0f1c2b0473b8b8e1852008c43d0021069606781a48d27031c34944a5894a1cea62fc05f1df1317602c8fea98b709f4948421f8092087a3fdc48f0ff51c3e01c870e98b3033496041eb830e07aa008c1870021315e26b925c834b061c0d24b2d80a60eda187d28707d5019e187856100cd2c9e5138331152129be19983351411242e4858975066627fa485c3351d4d1e56558858b155511ae2358794920b137c8f4417b872205ea113c50b09a23f248b984ad021e0e7c2ae87ff005e089c197816f049915166a78ae28a4b40b42928f450ce50ff62a283c9073a12541fe410b8152242a033c10b0052019a434c6a10cb621a23a0cb270b162cb2125c24b12091b0693c8960822f076c08b439b89461b04246401980321d041cd4a6180ca29a42c58a6e91270a5444947038d421c3483e412d8cbe04b22a3c4511d4504b61e686dd0a8e0e741d5802f025a1c0a52ec06514c2163c52e4751879a1d42533c6490c8e299a4e7d1c1139d0476184811d1dfa0b3c1d7839f0ac122f690e88bc930b2614199833112dd195632f83cd0ca9312662581db039a3122629c903091e1b7c8b54c4d8c6e130a625c2cd05a604642b04c49804a158416741998332131246dc99d11b50d9605580a9015a0d943bf4c47862640fa2e8c65f0ba1281e4be8333140d310e2e09040870f0e1c4bf4b9793f60cd44c94b918e0e28ca4c2c9eb066a2612586c2c50a9e33da4cec331066a26723fec4c91a6a17a420543c3809a01440be4381843a0b8410b406580ca182486781df03ba16bc8b1853d21c20f0c586858d07021ff2586cb0d00c91ff64be83a106661ff45034b0d8c12433c0ef81dd0b5e458c29e90e1161a0f0c4bf83a1066628243fec34b0de50e061c0806487870f0c2c68065066a0cc429e85af21c2458c1c0899f0db61ff40b3913e870316bc29e86090c7a19840fc907b070218841808c8696f3040c16243c380ca14f48708b0d00ca0cd419889a1120245040b383c296370a5479e4387866628221c2c6630c7a14f42d790cf0c122c6c870916316da1f9c1c38385056a3ad25b6c1df039e00ba310cfc722c6077c01742c58cd61f0c3b487230c420b125aac0ab017211f2586cb0d00c92c6e31e853d24012c3618082a10e5223e48a44af79ac2327c11c8d6285df1764835412f86060d5409782ee94bf1aac19b836722d238ea521c2a10e5116061cf858089f7)) (q (ReplayFast.packedGroup 6 0x3a5a0abcedd130a2c7c0ab897112fe3b0c32a897c82af1f2435f87c30eae29bc48782431be61842046ca95116e02340ab831309b6380a0abc1d502ae11aa0eac16b0a023a8a0abc64502563b743e1876902ae0cd440c82af03aa3f6c1ca919d123507564de845d134d055e76e87c11c7237e409882af0a22410422e90e90b820f4450b4131943e0eb4508412b99460cd473589b9095e274a046c54d011a0c4c1b9836f0cf60a7c148807d09b63f7c0ab81110262026c0bc80bb19120f2c7c9839b089a2cb41f4408d88d6023454a88b71dba1f2435f854d130a0b9c095845b22b62d5470a412b930a0b9c76e87c90d7e15346ba833918a62d54719408d952a22dc2358857025607543fd807b053e0dd406f8679011a11ac42b87fb00f61b7c3a080af0296390c80d821683ab22dc54a81d510af215c1738c5306660cc472c41d585220dd433d80b5015604ac54a88b70dbe481c09c898505ce3abc75a8bd518a60ce40ea88f297ab360469d8c691c2e2f540a08e309d6b449c00681ec9d5f40ec30d817c98a7153443e845d132a0cd44fe4b5586721a1c2fd887c82572a5445b845b16aa0f941ec812b10ae22f2095c5010ff60a7c1ba86790255215e32282e7055e206419a8c4882571fec3a0812b18a6035c2f7862d235a215c2d24ea7a44e04e415e832a9d470cac15e91ba93bf3bac85d81768a0f141c4ef816c88d711ac3fa4a9580c621ac54a43658b720d9411591ea952b3a8c14e86ab12f6493423c85c10d721d2c19b834f1c7a1fd41988a87075a2a52751c5ad1ffa17043a583371c7a349e69387f48e970a8446f46f58a6a3a4235dc5b10bd649f235ac481099114e6118874a8a4b162c2c78f4923cd041632284810ce640b487d85250e0e1aec072810506fa1bd429c86b4812f025c1d584fe89934104264904a9d4317549264e4b9c960fb274fc3511cb921a635081db10d13a562e085a28fc7150c3f14c47852a311a749c58b0b1e3d2493a4e8f84be3a82736c02514a60f845274e6b866a26aa731c45b053131e61ca8e8e8feb28ac1d68a1c88d70cd423545d7944a357c63c42e7a43e0b9a113c487044d129608784a4837700940dd446f804a3d6a232c0cf08c9087e1cf821e854b14042d982971cbe18943fa42938c5e47ca031c6a108de018c2eb85ad05260a9430587eb06b63cea6fccdf91431397611590d69cb325cc1d689749caf16cc8288253052e024c42a869d1d2218d405781671fe529f61988a7c9c5b3b743e1847706622a2a23bc79108ed384e2e083d090ab08ac09e832d2492115442a4e119dba1f2435f86e91c7a280c19c89f29c0317049244347a0a209fc1158edd0f921afc3228a3d18de0d1c2e18a3a9bf30eb45134df387e23eea6f6c5b31205349e19a8d269bcf1fa43f289371aef1c2c4984d5f942e0e545124d5988ba0aba435c6ab10d5349e4da83ad138111de1ca847688d7264c4da846b138133569419062907314dc66a41358cc604d424984c68993170441c42ef8a7a16bc2d482ef09911aa615086a88a370c0428d4d258a16046c0be49df93be3d8a283c50720a5346e3508f8c991b0ec41d086f2990b0cd44c74c4d821205da625c16702ed31261998a008bdb17b43c0490392060a5c280812b0ff61c9c112824e988b0cc44cc4b91937a1c1c4e44b319722289a58fc973066627f2173c2e712f12bee12f80cd030e3a5a56eca27205a28ca566ca1d13da27f47618a1695230d4435085af0a7a45f485683748f33197c3cc496987e225a22b0c08f012621c42b049698b82177227dc6ad09f5255e05491b492ab119c21a46a98b6a1aa24a6c3fb01751cfe020873e8bd717ac2f480ba91ab1ebc63b424b809a092a44dcae718f62b323f8c7f10e162532361c64905561b0a43eca8315560eb454848479e76175c1ac835b105b171c3074819935231ec4db4795990a406a3a0c65f079a314a362c1f303ee0432351c07b01bd047608e8adc85e70bcc017469b8b52168c2f5901a8cdf1ff41c18d348b574214622457b846639b42f5869a8adb0f6426644978d721692179c49705e51586057887d005d14c61c8908c89df43143ca446b8c9231ea215c56d0651100e105806287fb14ec28a86c487a3150c8cb43c792aa0eb44ab43c582ee05f404d80a902d90c260b58501092a102427c42f388120e3a169c389078a1f4a167c38f078a0f243e942b3a4362bea158c5b11f0234942d141d58a4235da0e6c96b12d23f544b1411382262cc208bc58912d5042e28e835906b6226a033c5e90d31009601286a10612042c08b866f1d6e019c0e686310d4642d401682b0839b15240168781056617a420283d0821700943508309021607340ea8c490ea60b3c159cfbf20521e0473682b2859f2064350875306e60ac63488e6d05621c32159c5e90563101408c41db8cb63dfa089c7410b1a163c5914025804a0c240898fde821b08cc0a5402586120094356810d0a3a0d541a9846a821b00941848f3d05221ab4320810d056211aa086c7111e7a0a54356851d1e7a141c8f688d5032e05e482a842b0a6100961848fd90612009416782b3021623a40ed8561078e043417986310c6e20b2086c309021607340ea81db004a23a416792290ac20acc31883c70c6a043431a82d3016a0bce09c909c85a708cc0a58679230104361e3810c8593) (ReplayFast.packedGroup 6 0x3e144fe400b800219b43e1915312ea0ccc7c289fe80030004046866d0f861e4400580c3143a0cc40958a868187002c04680c30cda1f0c3c8812a81872a5445b808d0002002c06181310cda1f2c3c587c90d7e1f0c3ab8235027a1664944890f1f8a1ba4198844b030e097c066889f1d2d04f654a88b7011a00040058287018504c633687c30f220cc455c812b8b66395c115813d038647ac34e86f50aa5030e33687cb0f161f2435f823510c6217c5208a5309aa1664944890f0dd224ec225884280172a5445b866d0f86000404682350fea002c1988a87158a1e4414a85b31cae08ac0e191eb0aa6187c29a81031d220f1c34e8060801719b43e5878b0f921afc1d68afd118a23245768a630b324a2448786e90e160aa422587cd1d1d00060468edd0f8604ac3e08e390f22055c005808d046a3b743e187570f921afc3e5878b0262087c3e08e390c8a0ed4000812b0e56030c154833105ba220c141865515010a0e76e87c11c7219141da90e90b864444884819318de117c19f8e9681870cc452b400b952a023411a8edd0f861d5c3e486bf0f961e2c098821f0f8238e432283b5000204ac3c889ed02ae27f4566902f067223cc2a185c1050633fc74082be80031664944890f1f8a1ba42888517019a097c1428e970e320004005874f01860fdc7dd421f952a023476e87c302561f0471c8791043e055c1988edd0f861e4432a85330a622ac210fca951dba1f0c3c88131011a04ac3e08e3902ae27dc76e850b0f8238e4504902f067223cc2e0828308f6481c24484d11d021502098ca95116e02340958131068e3b743e187910c8a087c0e18e3f07a30e44299421f8b66142c31f82951a52093c0498229091614cc1c8839f043e15440178535042e38dc83a9160868f3b743e08e390f861e4447a81578b66395c11584af027b142c14a8e57045639847e5813d03ae072c19682bd0fce05bc00d4131916e2a54095850b1dba1f0471c87c30f2219140468295147a284c2d98131068e08ac73081c303ae072c71f85530722185c00d833722cd04c651e89f31dba1f0439586451406384419c82ab1d86170416c8a3b03ca150c32f857e8257055c0988edd0f861e440468295116e04ac189836f066e38f42e08c470386154c29a8fd082573b743e08e39046a2a541e88539025614ec19b87d51c7a439c28885c110de12b4564453b9dba1f0471c88650a762af470090408a773b743e18e57045604f40e1832d07e2187c0b58fb90206253a095cedd0f8238e432283b50f961e2c3e486bf0f861d5c8a9845d02560abc6a788ac8a73191454a8539066e1f54288854518f614ea29cca951dba1f0c3b485391586254c8ce853b9a9e2b2a29ccedd0f8238e43e1915308d708ac924832d0b8205ac8208ae287a33b743e08e390f861e441e885b31cae08ac23584af83860cdc30b855288d73b743e187910c8a16cc72b822b2492070c8f5832d2016058c438889a87a32b3c8a98ae882af04c40468295152a22dc1e883131d620dbc19b8a9507a204ec0ab87d50a223b743e08e391c7a17043958645152a1534198887d13de439c15482dd1d020ff453d8a810dbe123c2a1865f23f10ff63e5878b0f921afc3e187571f8a1c2a1e8c23502ae3b743e5878b0f821cac3e486bf0f861dcc3b487570c8a15341fe833110fa27bc15482dd025629e449e8883020a040c53d861f03ab070c6f6412b895e243c7e286e90b324a2409587f082af38b453e41319dba1f0471c87c30ee61e44322808d046a2a5445b8df903aa328c0ab8e57045616cc0e191eb1c7e402c2a98d5f0a6a187430b886f09920cdc438813102ca0cb20eaca95011a0a54189836f066e0f420abcdf90c8a328c250815713fa2b34709902e833b17048cb41579dba1f0471c8645076a1f2c3c587c90d7e1f0c3ab84af121e379c7e28e110b324a24420812b84be145c41a408d952a22dc046833702562e5c4eb86490cd21f0c3e487c10f961afc395878b1a4e13540ce83350552461c41889e7106626d449382db0dd2117448781250a76099c41a85268257023419b8a95116e3b743ea8e3d0f921f043e5844b0d7e38e43c5812b09aa055c3db81d50a22145c1418335123a27244d48821103a1724487883525110a0e2888a3321ce1954518412b811a0cdc3ea8a95116e04ac1418d4f07a20cd4322846b0a2220621e8cedd0f8238e471e85c11bf2439c1e885d6850704ec14183351dba1f2c3c587c90d7e19142a6846b0662436443e8995101e1c2a235c9b918f626aa095c3370faa191454a812b0a2211ac2568819066a04c2256c16b0a021b7c8dd446b85060cd41988995075a265a141ce591bf22c7c19984af13fd023604684d5152a22dc2358b970c9219a43e187c90f961afc3c589d7033a0cd4154883113ce20cc4da892705031ba422e890f04be14ec29188a10a4d06763c88a1d10c6217c4c1893b14a6243c374928905020a0c11f853b033a1b8480585d288d7023454a88b702ae142c243853309a212b41cf839b8a721bca0eac1d5066a14cc32a839120b227420eac5330caa0e4481a415782ae0b9c0ea8335066226644ca8d59134107561738b1f130a07544b889770a2223ca0eac33314de356450041579dba1f2c3c587c90d7e0b9c0ab8335066243641fe89951342203c48785990dd24a2406685170b92))))) (q (q (q (ReplayFast.packedGroup 6 0x9c3508001027a16c4000802702561a84737813186a20d6c09880910d761c32098c50d043e42ca095c02700021a840ed40278002009c04c850d02f204ac76c8295209104ae0008027013214342df8104824b21547304105852a43b41b783132359040676c904880c321c40b24027820a00042d8850d0a9a009c31a86271cde152c2a18c6100c20da47bd8101024a0f0c0f1412580fa084a080c5b10a1a189c0308f7b1cde0da42a5821521b646b2030c54b0a9203ec379806100a642ca030c54b0a9218d42d8850d065203ec2d08432804f041409880010a1a040401380b7069e058c030871f0656156431b90b907fe39341ce829a80ef024414f83b2804f0404000802701220a7c03b83b2804f04c40828101004e049433687c90d7e1f0c3b487c1062600043ac81650b8221c4095816906de0cdc71e8b97139a278c41c89c082d317042d8827f1c9a003c88383fb1a3a0e445c840278cda1f2435f87c30ed20c4c00087590b62143419a90a902d20244738829f00ee05f4013836f01be03f40888ed908b62b749208d0282d30cd433687c30ed21d642d881650b8221c40b4836f066e1a7493f8e3d08a247846408d1c82d317042d8827f1c9a003c63783fb1a3a0e445984101820a00042868101069e058c75141018002143408285b1020202ac0488e712166059c8938954820319b43e18769000204143ac816510e204040b489cd130627048ce892682d30004082816510e2170409885b11c7a0cdc0ed8ea7038a05a47c041c58a1a3a8c0b385b107fe0fec2cf8eb50652225c31b86311d9a02542b6929682cb16c480485a3045e2532080c12502620cd48548001020a1d642868165066a19b43e486bf0f861dcc3b4879113ae28dc527893b23c2294c431885f1d7e22a481684eb02020e4c11f81c501fe144c287860118de117c2e28eaa82cb16c40b283370d3a38f41fd8e9482cb16c40ed81651f02168c0b4c7d3046211442188d1d073a03ea0b2c3ff07f61e2405d822f112e02548df805103e104ae4c1897d12f225fc4058809050625ba082c125026200042d8850d020a05a418987dd025614d4313854b0a863dec53887c70cd21f0c3c8855300fa4792095cc6b02ca04aa0b4c0010b6204940f681691cdd07b6286812b080209cc76c84f682cb16c420086ef02ca21c43e941058002076c08280a901220a7c03081ec82d30494098854314e219a43e180010a1a08b43198401093e47dc0b481ed012a02ba082c10506260dbc148812500021fec0954105824a04c40008287020a0594095c50d0cda1f0c3b48773025619b43e187730ed21434152833305b10a9650182ab14190596286840102ca13da143c50d0c66150c7f18a710cd61f0c116c22d057e260c4bf896f12e23b0c4be422d8ee61da4095c3350255041600081db03da19dc09281310a1a08b41438177237603f401484f501da0ac409286430cd21f2c3c587c30ee61da43e080010a1a0b7419a82a506623274040899b101e265c4d289990552041216ec7730ed20afc16cc979130625d479c8976857f1dcc3b48333117a0b9c155c9ff1e722802143c5b1050e0fec68e85a3072221c41558335066241644cf42aba0b2281a143c66d0f86056c2d880bb1ae60fc42008287054b10041f88773066a0cc44cd89a51f862662143c773117a0b9c7e18281989225da116c5b111a63e0415885a3045a114443885ee83db14340f6821f82f203ac89384ff02d9076e2868f4d06ea46041b9821106262edc5e58c1516a2061401b806b1d0a050c5cf8b8302af489c07491ba826311c4000412b866226644cd89a51e72265a092d12b0001030e4a98103158502362d98b2715fa3a44115846b001747ac34e40018002023409580010d42023414a813d0016030c6c5866d0f8604943248769066229e4098893c827b0c4c1bb4131a33a040c53d82c503860a92061c08d0002030c095c5b31a35030e54a80010016023414a8d8b0cda1f0c3e486bf0f821cac8a9905f066a1f2c3c581250c920aa416e812b06622a2c44380c282571534198887c824b153419889ee811b000454a800b066a02344c389b10c920cd4198899506a2362c13f8c6f0b823eb2046ca950002002c04691790cda0cd43e486bf135e0cc4095899a811b2a54000800b099e19b43e19153066a1f2c3c587c90d7e26f44c4881710360aa404689b90187166448786e92512055c385408da2a60cd41988f85132d002e000800b1a3616cc000808d22f22c7a046c0010016346c350808d06a23efc318842a811b2a54000866d0f821f2c3c5800b09aa346c04680c308321cac3e486bf024a192409882ab05ba04f44bc82811229055e22587cd18fd04f60008a950cda02343e486bf01860ccc098ca030257196c63b412592de0ccc4f540c392fe0ccc8bc8a08811b0004267800b8002002c14a8d8b00022a5433687c30f921afc3e0872b0016417c2508649194637e43e5878b046a02344fe82ab107e20f43248295046a1a8443481db12560dd406183370e1a116c36182d9017a17ec74e812504b633f2061c2950d420dd4386808f0d4502363ab91530b323f1448786e9251221042258afa80172a54000866d0f921afc3e186a1001639642508df906661924651808d13fa0d446c5827f207231ba046d153121e27fc13f8d8a8017000400589730666) (q (ReplayFast.packedGroup 6 0x4d40b68137052a011400f80750542443c08686811d720fb209bc053053e1fec022813502da0a541808025023e02bc82686290c6e201c0f982f71e820e8a07dc6810789014e14a82a106020d540e081370cf2014a061c6630c7e121c2688347037a08b2029c301008a44b491b8c6d0d8901161a583010a3a0594480822f046245041a58163008a16c423380c301f640da022c5b724ca0ad44808231045e235c392830102ca49ac8a0816702c60d2c457836f06e619e433b8319060a19ec05d804500a63ffc3368e030f92482425d86bf0b3a077422d845880a70d2c8a0830102ce0dcc33c86db06320c1415a834b120245049328231045e16dc46b8725060205949358167115e0dbc1b986790cee19ec0b180bb008a0d2c18083730cee0dbc0b28025056a499418291991ffe0a0c43081ff18ca37f46b88d95018e10cc0a18e0319ce482425d80af1bea014c3878dea808b0194022846b089e17742d1811315a618cc12b80af068e07fc0c2910f07be361c7528395247901160f3860915a6104c123804507960faa0f3c70502fa014c057880683bb0b5413f86011c0e378c1a48e0a830b0b546f08e091b2635bc0c2826906861ccc7698709214236cc1038c63006e476a0b2c30106960dbc8a08167120208c415a81630f1210140178453045e0a7c3f5859f0a1e16840b2926b0a2619ec33b834b219e077402780490c2605f20eec30103ba48240f345138a1e19ec480823124ca45040b387e7078618240f1450f86020d2c1b9434984d2112c1a486870b9d13de0cc8dba8507198c14144a18d56128227ac5dd0996442a275c63d0d4214aa274c5c108550cf62c590e90b8617ec375833d22dd133e002806c82eb40340ba44c980be02142208eca895f096c85044ad9f12449a0ccc19903c6014402684ad036208bc2d686ab02ea241c0b1877f0b8e1764305439388da0e4a0ccc1b10c12290c1e983df095a08bc64681990b8d12b635581b1046609142ed84a18b5a18320f1c1b1004a078a24fc6a11d3d126e0e3802513f1049e20a8e51024d12663e187c10ee638e426444978872103c3df448b81a20a247868235081a40ea211c6e70e86111c6ae90ae88431084211447399ae314409f8cf888d711442f7445f8cf646ea219d259124910c66d584471b6510ae0328e3c8837186445f43ff8a2239ec81643f988a21f4a1e7c5af23d90f261c88608878f0e4427443b38a7a1bba1d7c523105243fa1d3c4530ca10e8e00f80290136047c72743938b5a1ae4305438fa12609b41c883f11bbd0da62c487b320390d962a48167015e1ffc049825284cb162445485c319ba22543c7879104ca38e43d790ff0bf617f428b88e486b713441a3822c8237142c08d8eb91fe90d1e08d83af1fe90cf619d833d11c907061aa8372837b0adc0f98e55037a07020edc5b103b50cfe2a183cf07fe0e8c1c742f39e4e046c08780af05e50b76528858914990ac615889810666282a158c3350f5104be03e81f9251604bc14f82b085b30ad47e542d38cc207e473c42cf95be0e5457f42bf8cf60dca158c5430cc207e4438857e855721c480442a58b5a125a14dc22901650a460498d24850f1ae441642838696106a116c5810edd089e2d883ff073a3472095c0990a1a239c0958178843f143404a90ea83ab078c0d88f5e822b0ffc01741059caa00ba080c025000102ce28086df0165030e1ff839d0a9246ca046c4731d15000645b80010b16163c082808d00c649341b285c10baa1ae408a88e0811b087c00081050202163c1418a75011a030c32a91e68187195414a854d0662089c277408d8cd61f0c3b487910b1e023450c8a27072a128c598849b03aa1262046c66b0f8238e43e187690f2208b42a1808d01860e5486940c38cd61f0c3b4858f12a6030c586408d8b1e023457442838b66346c86f91e7045b163c332854d15ae298490d86c10c92040c63c421f8002153408281010b1e0a5409e8c47062601f426a86a103860dbc10d8fdf14ea0cdc0f280fd0cd61f0c3b4821f14324264513421f8cd61f043959187058a2972082c0010b16163c08280630d5616b41508ffd12f617042ed83e10b8e1d2c08ac337069e38ec55a83311cd9041600085250caa00042c781010a4a437c53a866b0f861da40828a19144e25fc1ca8a6f1662220425141058b1e29d433587c30ed21c8c3c883350406263c4de83951cea0412080d12b02020454098c0990b6243b409683a723ea239c1ff8c86825b02642d890ed0a1a46b208ac4710002153408081151d2619542c78a750cd61f0471c87c30ee6153474985430b6204b45138a3d12fe294c1998a090eb21ad4519412d8b1e29d433587c30ed21c8c642858f066a04144de81031245045628685b10d4217847378d1b02621a5a080c12d022a05a4080412da3a600042a6812d1d2504162c79125066a153c25189bc8203143404c81790b7e0a5408081048427143404c86a1216a45f41ad8e4706ee04241fc872683e3150c03041bf8b6202e41fd8027037d07b60b38c4c8213143485981790212488a013c5b107f6114468e400180021cb401341db87fe0b3a0e2c3c905a501de03d807682d314342df86a10bc23efc723809911ce05e407590e51fc6488a09ec295027904ae0759126804f009c095800102d216c41ad8789053e1a8473786ba82d3) (ReplayFast.packedGroup 6 0x6040a48da9018236bc06781a30df63b4c7608c551b620f740388dab1a16017c1bd843b01ce0062060c1491b5201ec6528d5b02de350c0c0803f0a3e02f40e48c550072031c851407b807e147c03d8c551ab602fe05f80bd1efa1b346d986fd1e0501ee0af807b0182356a03dc03f0a3e36c40a88d0b01b60f941ee8daf1b5610ec03d40db8a3e02f462a8d5b01b6069a0a8cdb1007e147c05e8db300e231546ad818705b9036e37d8ed31ef901c626f8046807f036c05e8151081a01c42128ca5029236a401f821502eb3df405f8ee482a336d406d8071089a000c23e8151194a05246d480bd02e636ac1bd8db107ca31547be87ab0d8e08d43a18d371b6e18146d28241047236140cc8da282e70f646d841518be2036c038844d029236a45e8804b02e63fe40b78f6d046a356c34186071a8606046da86031b4a02046db80cd04be313c35e824680e336b46d881491b52036c05e83e507b231546d5844100e1052606d814587be36c206dc1491b61011e0748047028a036a0a4cdaf02ea05440a48d5b18aa342c1418dab07aa36a46d980bd1d821b3437e80cf0a42069a141c1751ab60524685815118aa1a4c6d7423d98aa02f478741759b5e08f405e8d5b02ea31541ee8dab004a186c0748d0b050636ca00cc0cf017a069c03d86ff194a1d9400c84608507033c29084230df2069a0bac0bd02ea36a40348d5b1f0632940b78d4303020a0a0bacd5b0536342c012817485370f8c62a80cf017a208a141c0bd1c62315208bc11724b6258a08bc58b022d091e6d583db18a908f62688db0817b02f46ad421598aa07261f28db0835736ac45283c11b5a1bdc2b2417581d205d20afc15f1b51069606284630115049e1ee8db0803336d4001840d013608d4093820d048e00646c28da3072a0e5c0d581c8824f36d46d282150bf2122c1248850803308341238d851b46010c2a781ab003102f60938c551b620f8c6d483e507ba36bc6d58db3195e02f43a4415f87c636c2093c0690f9e36c425d80691b6210c46d5814319b61f3c07480c7027600940ba8da900723e8c7ba40db804a047a06cc059030e10f46c68ed31de502f637e81a480f710548e6871280e70f746d5401182be350a001c00301b636bc6d985211ab5000e6d980031b5601cc6528d5b00fe017c06d8daf087a02f40c3801108ca3b2c0938c5501b201ec6d240118022036c6d7843d047a315406c8da504b2368c14187631d92167c4528dac8507036c6d780bd08c2104414d423d8022036c6d7843d017a00cc09386d50ec611842088dad0b3e08f46d1412780d2036c6d780a917a23b247698f7d02761f3c0a182831b62336c0748663096e32bc7928da906f212a440184ac8023036c6d7843d017a00446d6837f08220fca008cdb71ab6017c06d8daf056e049c3de87630ebe0ba43bd85cd0021049e6ad818701b636bc21e80bd015a17142e481271b520ba43b1877d08c2146420684e520d50ba67648448856f356c6db807f01b636bc23285f31b6901ee2fc8db480e70354069821a800736cc00180731b5a01ec65280d5056d01ee6d9800300e636b403d8c5501b20ade6d2825f04b20adc6db42dd9daa3df203dc0db1b5e10f405e807b0da21d9416e407b80d20ba2039c0db1b5e10f403d87630ec23b4c36980731b4a035406c8ca518aa0ba61778f7c80e7036c6d7825d04b2369c0398ca50e2636a464783d718a901ce6d180db1b5e2f440698c551ab601cc95a8dbd02761f3c6c28cdb0492139a03dc0db1b5e02f42308411194a03541748da48007036c6d78db3087a01ec65280d301aa36941748c551ab6036c6d780bd00060bbe3e784bb1b61000e02c87630ebe3b4c0f5800300d901ee03d8d5a85d33cb46da407b80fe036c6d78db3087a0ba403d81ea85d3036c6d780bd0ebe0b7623084151b520f546d8407b80b201ec62a42b78b3e368a06dc0db01ba086a14dc59f1b590a3e0c38db28507356c62a87cf02863d3c66d426997061a0a12bc301180d09460128a22849716cc12a8f5301260a6a122d123048a107c1fa4245875247d210cc7d705de1822103c29d05324934228869d01ae39820dfc207037e2acc10c86ab048a0d3c1a685b9053a1cea122c20711c208665958219040e09141478877163a06fc559822320922b6422e832d02d62c3c05c80ab08fa0ca431a8637004a362c1b78375165e19e433d851104a205bc6b584b119e60c4c8e18af8848b08640df8ab3040e091410c81bf1566081c3508e5c848b16cc7e5822b0c6a052a119c46704d908660df8ab306a20d3410385b30456052c31a8365065d06fe19881be840f278419a81be83e718f41e741e78fc239f20eec3010d4906fe0128a4c837b09ec71b814a830b193c3258a7682eb12a48934165926624ec2848936826f0b7452341358c8e3bbc82b410d818e207a07dca73000229a203ad155148d014e392830102660a5414f82a10cc6009402287fb0186014c3c483cb021a01d409a90f5023e02bc07d4135804a09141198e43026a0adc0df83a305e104d61f1821881f7052c6f480fa80eb014c3c483cb0186011414f87fb0cc60a840998295003e0074916816d026a1a040a58633099a143433d801d060200941b982e900ea092c0ba407580ea086209ac045003a05b401291ba821b014c3c483cb01860a7c3fd8133008a))) (q (q (ReplayFast.packedGroup 6 0x14f427b8fb50431059614b824d0d0231f4815415fa3d61a04789414982be052454f415f82ba39dc552415d82022444099c133060a2a92099c0c3026505462858fc882672a8c0128a03004604cc1808151020625043928aa702ba170c0978aa082bb01943228e3d066e31d44754151860201946734133804600945018151066a266c2d9872512062a9c0998a970c8a44744a0415181fa2a8c0128a03038615541c28a9e8293009487182e6828b170c2c6916e825324944c08103137d049e032924681b7036c4c840f7866a249204ec09d024e24ca04ec09d01ed049e07b84eb01ee049c499809d813a422c49c4127824e24dc03180f6824f049c49c908b01ed049e093905f01ed049e49589310fca049c1fe866c824f03dc2c6853d218624d207bc0f702a2138407bc1491276049c49580f71266027449c84e3028903de73b8149126e24e486781290b1a18242d7893522c616bc36d83b1074214f431e83cd0ba2197c6e98799092608040ff80ed01ee0b2479b8176825324ec49c8645024e24ac0a489370fca199c3e486bf02520ff42fd815d1261049e73b840d1272027409389328293052449d415192720274767893282933c5449c809d12660524767892c82931aac78a8939013a24cc74186a9126216d431e853d01823ed44974145926e24c422e854d0d0a24b41ca81650ca624d204ec09d020201940a289370e4a24ec14e86ab0292170485b8e3c829304040a289370c1e23e428d414582020514392893a828b04040a4858f0cca1f940a28edd0b6604dc4948151125e1e0c1fe892a82a33b743e08e390f861dcc288904121fe1f542e0893506361abc7cd414984de24c20a2c939013b040448a8045013904de0228100826b0ff4333412992561fa43f287cb0f1635dc094905f127504a62e085c3234a24d2093c7011255043e08784430896387a087ce1d088a38a2083d22b0ab5039e1a7837481cb159446340e38d3a0ca206dc49b14d502f625381788003000405f80db017a1f0c3b483c91661036e00090cf03b225fc2478fed14dd033e111834d065903163928100800329140008a4b20ae29140628a3d019e02fc5138001149614dc3e187910d6e44ac50c4001948a230400040cf948a019400040c5818a291405f8a2723ce0eb450c81011496415c3e187730ed20114504833312fe02fc06783910f062cc2067c0bf144e01cc04c84ff1465031605f8a27148a000403283ad0cda286405f8a270b6219742a18a5301821e0c51940c18902126205fc50b017e29148678609074a07645b6810f18960e1a05fc0c3000102f6336848d00ca27da04ec333125101ee18982130a1a02640bc8313052a04a48244073890205ea038c6470f3615ca036d275026d00fe8128c66804701b432983150d4e00fc4dc8f15207a19c4011862d21c22b92036caeb00a601b40808ae480db00fc87189b880a700fc4dc926515160cc40128a2080472b9c57688b1116a2ba42e18589007e26e40118aeb020210ac8748ceb22de04d40c987c904b61fb201fc0252389008e57386a7004a0c5414a8a210046070c1989051151500663508694802b191c0c24011828e1cd2001cd5b1b66000c6d78521002a36b405e80191b5600446d4803f024e315200cc0191b5200460088db0803300546d6837f1b66000c6d78521019e110c20784610ec63b247924011800636cc6d78521019e061c05e83e3047a1bec0d140039b66061c00a8dad0032336c05e81451b5201040018db107ca0f6462a8dab018e01b476984c88007085404e801919b605146d48041002a36b46d98443017a01b436381731b56333c2118d0b000600446da8da5001e1592008c0151b5a065446580108007000c12e825f1b4e3d1c6db404fa1ba316438b40159b62014c652801507b2014c6528d5b0032336c00a804f1b5201046d880bd00e210341f2817518a9014e03984251b5e014c6ad40739ab601cc6d78053819e02f46d981870a42068c02986f880e7356c6d883d900e1014e0278da91b621d0c3738caf1b5603046d9404f809e32940a280148093157419740118032336c0ca80111ab5005605f80150032336c03d80e31a1603946a180e101b636bc6da80bd041a36942fc819500fa04e4188806512d5005600c8cdb00f6038c68580e51a8606540708073010e361405f8049002a33841208da504d601f409c875100a5005605f801919b601ec00a80731b5e031401d80890daa3b241eb8f251b5501ee6d880e718aa36bc062801919b600ec04380bd099e01ec3d540e787c601ce6d78da9017a3e0c62a8db100e61c4c36a8ec9195d036e6d880db00e617c46d7801919b600ec21d80e71b5210540d240e787c6036e2f88daf017a31547be86d10eca36cc3de8d5a8183006466d80bd097649cc685404f809e0f54060404f8032429c001804f084e0e0c1db90e30e0903066d5804f084e000c38283830032336c05e83e307be134462a8daf1b6a0edc01a80cb0876074c036818d0d8e1d0c36f81aa817f31546d78db31ab6148405f407b8d921b9419a810680e301c41f28c5480e336ac063807b0d8e1b343a186fd089a02f400183df1b52030423e8db5252a36dc302828f00e1030605e851f051e068a03dc0191b7a336a038cda5019a068201fcec11e0a125a00cc03f0a3e02f403d8ca5009605bc6ad8d430102) (ReplayFast.packedGroup 6 0x204042815d020209cc11a90d5010600943508125093e0bcc68d8a59066209ba092c02510a60cc424f889081071f0c139818102021f0471c87570e5e021403f81c910e623f43248083112208ac1788337024a0ae404c88e31f76229a178c68b21ce0bc2041c08101060c7a178c5c123620c320e4c2730f8238e401282f10b820bec41b88630392078441d42fb8302040413982350f8643543ab833103c20bca178c53d0302040413982350f86435439782f1004a0204041883710c6362418f883a85e31f0c3ab83311fa20bca139c18102020bc441390d5219e18f43e187730102021413988211f5e206c17d88150b761a8435688331f86209217dc08501021f0c3b98faf10361d5c7e284ed104909ce31e87c30eae09cc40a8fc509f62092139c53d076609cc13b875920350bc619a8025030204043e187730eae0204042807f10a6106431e8333107647b40d08fbb107e13ac3ac88631f862122137c8451f5e21220aec18105e205740f1c26f0309057617881e3008a1f0c178818100ca0bec0ba833103021dcc3ab8081010a01fc4438faf11161404182815d1f760c0c44143058662021404087731f5e222c8f786291fc611dc44142fb8f860bc43c882fb030201943b98081010a05d44228faf10920c148f786291fc60eb441f4305810a02043b988451f5e2124280875700fe004c7dd883f06073f6c04c840107223e4217dc18100ca0204042807f0d1e0bec92888e903a2070c4548553061a14d41818d4b02de32e2181c6610c8203b46a0802e83c715340c0808100fe020c09b88110662202c34782fb24a223a40f18ca702de3512178c38505e10bce31e824523da220c7e2814885e300944298331008a2242177c42517410ba6448833110a50b9e7d788b885bb02bc13a41818302138c0c082e705de009442e91ef0c4e0b74005ce910b6608ac00542e785ce060443b829505d10ae68f7862b1f95060673b82f3100a0c1444e818106a2463a0c0ce7705ce021404082b9030239dc46e830311863ebc3bc87df12260bc41798805060a22740e2887b0c9a1a242e08e7d066e492417443059cee0cc417342f18572060473b88dd0a22244c8bc82f0860739dc17984d510090bce0c082b91cee2374040808500fe020c012885d0a5a0bcc4618d1b12263f0c28887770eb60cc444e886b121a3f1419a88ab105e02641158cac83030ae447688cd0cea00940c084d3062e008c3fb82f3820639fa15cc2b905e50bde198833310150ae6353863b05710bce012885d05e20c240b58335105e08ac72b8ff3102601342ae42f1804a0b7442e42ef804a2174174c335105d0b9e012885c85bb0cc444e42d3a2ee3fb215cc0250a5a3ed215bc025141d0ace280824b078602ca0c2c1850347030c0804185804a06140808235008a019419a890b075a2c7a0c2c101046a011403282b3066a068c0c287c30f960ccc48587731fb61e2c1c885b10f0621d450042b38202011406282351179025628685b11a3a10d404a811485372dfc5ba85f717090a46913820c851f0d4c45d418d831a004a135c5ab08e505d6299839f0e5a05d413581cb1bd90a0e776825484d716cc2a582290b4a23ec2d4424d8a7e3a32123c6a1233d08f60e9870284472ddc34142158d3a0caa109c33102f5083619783bf0659076e1ce81da82a300940d54127822e00940368103024e03f40a84127824e0acc92381010b1a2bba08bc11712ce257c0ffc58f037d04be181812e83f7009451241d38bd21e9a0b9c6ab02e505ee0bd84d9026105ee33a81318262074c4a14131804a25240fd81ff1296027419a89191dba1f0c098893d08ee24fc285863f129204040ff894b03f63b743e486bf0a0621340a4894708ba1ba48b685c102f62512098c09d066a04c448c41ff9292074c062894283f7162c2c7894507c2251a0e9c025013a0cd4871891883930ce48c440b9816e02e20e2c3030f6106ae0008a5081f3179407c41a78d4210b20d2c549038902e605c85468347019476e418d86620522009c181147e004c51e81a121c628e448881008303004c78a8a3c802739dc51f80130202068c51c4013947e17c40d09265031a28ec32e8a4121c628e40098180831b01940d085630c8e0632039c7690ee601ca0d1d0e30343068473b8a3e8343068c0d0863d0b5e182417386a109d60d447da866f222a32320d0c185034228e20d1c1851471068631e8a4105ce16bc29e86090db6458c0838c8d057a068419b8a3d22121fbc51d41a1a19e073c8ba82a105ce1ca426e8c7308a21a7464641998742413a0c6c1490cd21f0471c87c90d7e28f411a884b109e28ec3928a4121fe439c2e18193067631bc472916c830b19940c24013802625e402283330291004e0328edd0f861dcc3b4866505a6004c516818d052218fc243833f0fc506360398022830328fc0328a130e4a290476e87c3018628fc03291530045004e51f80651dba1f2435f87c3147a0604011801322a6284a009c4010026216c13641818b6608d409b81491096213c31f84fd1cbe29040c68181147506360328edd0f921afc19e41818b6618fc27e8e5f1482019476e87c30f22150c33087db0572122431f85870b660c0414a81811c1e155c2b09120830b28fc09b82e6830318fc244858707220f34179417b879a18fc0fd8175890e0d6a0b9c5ad0c7a)) (q (ReplayFast.packedGroup 6 0x14405480b5065a0dd4301823d08d606ec7a140518cee0dd200ec235003a03cc07a82ef0c7201365b28be304722fc201dc59f1ba208d46df8cb7046e084c6c74011802200861ec8dee80230f6400880f101d235446748f011af100461ec8dd5002213441ec8dd5183e08d425b84bd0042371411c82371986365c0268104804312f425b814f05c60f6460f859d04ee3a2419390cb08be0dd2008c3d9096e12f40088dc50b3a0f7c74640118042307c11a8239046e330c6cb8429049a11ba002c443088e07340028dfb1bb608d40088051199209046ce81b11afa009401d8cef01d2051c3f940518b2e167406b84290ca206546be8d571e0233bc0a3804b1742009407484ab023d004611a8d351b9608e411b8cc91b3a013481885b1004a0752002c09f046a00145fb859f17ce1ac411c8bc704262da2002c4470886073405082350b3e166c008813b00a2028c65e8147000a01ac57b40a380d2084c10b405184f615e405192988023166c2cf8447088607340838389002232c46508cbd1ac600ec66f80e91dd6014439a802f0a1606cc0bc819503023a62083c59b0b3e08d42128213099636440c0850108f500460508cbd0022041c20f840119823e7c3638c9f021e326c07881952176157c913410f99563c0466f8eeb031632fa083cca1046a132c2728181193622141e98cc10c123e7c0a886c719be1bc48344011813e028410384cb07a6004205ec00f01da110c223844b021e041c05e8ddd033606b466681b51b0506b68f481ac836b112c70284471c4e10dc11a8239007609046e78cf51b4203a40da81b10fcd06b625088d28337112c70280a10276051c6c18ee719e902f6223844b07b2376422583d9088e37dc0a78d7b060204946aa823504de3c046768ff9198e09046cd80bd0e69041e150844b088e066c6fb8e2701da110c0878107086e0db421084d7204d066e225844701da110c0878107086e0f6470282ff07b2029e1b687890842255c05384ca821f38bc1ec810e820f30ec1ec8c28801f03b4223844b001e34fc1ec8d30801f03b42218d2b01da111c0838d2f172a347c1108d17001e18141b6842112ae1654294410781da10dc11a810707b2066c1318d188337181406e823d1c99041e076809f086e158c2bc8107006a06b4686806f0d8e3ab4759819a835b0f640764107820e0f646914107871208d41ec8b9b19a63fe464b81071a3208e40cdc59f1a29041e007836d06ce082c210819b0b3e102c2788595020d054639a82cb1ec9041e39c8f8b16ae2e32076c443088e10f422581071a4234e46998d3d1a5a0544668815307122e6425c84b509a2166c0768ed110060b1c68391b9192a08ec0e44151806a03f421e8069014233e4135806a820f110c223843d0896041c6ff8e351c5638841c484bf0982054410681ad19e10836618823501d2200c6cf859b0c723e3c16380a90b3e373411d8ccb237200347f741ad887a35fc01a80a1028601aa0a8c43d1bfe04ec0a38d7f19e200d4050806a820f111c21e82b9097637c470c81511c32053c21e84471842028426b820d024a354c2cd920901e604e417180b51c1a028c6dc859f1b8e0cb40d6831d02921454083420d98420b7c2cd920882a330840a8859b21a248220a8c4b7029e054413080f30376167c10642b9888e10f422584bb1c4906d61c482cb201a1fcc2ef81b1036a4042137c447021e112c00e80e905de33b401d8cc684c7167c68a8239046e325c1098d08844308842cf8d10844308d411c823719263414109c04d05dd00ee0a1803a8023021c65082391b86177c7cf86c70de2084c66f80e90021084e2728be720d2351c0c0813b00763582103c2390066103420f8dc31dca3e7a0e6ce1b1bae073466282390b3e37220e6c23505de01342cf8d99046e37220e4c59f1a2500ee01d818700d5060691382df1d0d05760788195002e12ec5f8415185ca04960a79226820f098c1108731068903de1a7816301ce05dc0bc88b3203e0cb2041c025013a084c0418963004a02740f080f68107020c4b68025013a0cd41988925093e04c2041c025013a020c2d980f6810701fc342854d010625ac012809d10020cd41988925026208ac72b91eb038602140df81cd066e0ae4132895c810b08ac4444083804a027407b829d0d56009404e8331026202061038374809316d40b583090a7a041c27b804880e701cc1c787871951009e2d883fb004e168a03fc18100fe19ac0c086490c8a020404180250e4a218a041c025106d02060c08647061a19143248331010221fc8d0886681030cc40c08647061a235c0c086450e4a228a03fc7c3010607240a88081004a01fc31f84fd0a5a3f0203fc12502ba44c42d686ab0eae3ed4314807f010a0cc47f18882810b3f8c41f407f810a01fc801415d826e0602092c6ab05d214b48a240818f861dcc0c08081010a009443581250b6e040417388d0824b1dcc0408085024a09bc198815c84df1dcc4438331024905460c0866511ee04dc44c833102a1072601281c904de09ce871817284df21640f0875c83931f0c87181c90c7a1dcc040808504de226445186ab0b6a1aa40a48fc31f6a222a137c02505ed072601281c905ee00944088335107507262de86a1004a1dcc04080851a3629640928331110e05767d7888a824b0204042826e81071f0c3b987570302) (ReplayFast.packedGroup 6 0x309c09f80ed17f6032476286c7084630f20d8c6270c4a46a20cdc63d0c7e0e0c20f83b6830303b4758417f807200dc5e0416182161b1a0abc0b7015a0e4a076c0ed079a058414f820501da055c0bf8f170cfe189433b862901ee0b241b9417f8c4a19f4436416181da189c8c941578c4a19dc2f640ed854218f431d864101da055c0368295066a396a0abc0ed0cfe18f433b863b0c7e19f43208c0706ce30545db8295060206c410282110626036c5ee8b5101060b5c0a18b9f02ae09a2089d227237503b6076811303660a8407681130c7e019c13f863d0c4e19f43148b2315de2c840c087c90d7e315c58a80c1121e2c147f18ad08227315c33e862702c2168c1f8863d00ce0a849178065020218ec0898c91162a3ee4582829f0ff5058631e80670542189c33e922f00ca040431d8113192219fc33b85ef08aa02dc7c9905d160a066c58a40ed8c4e019c150867d245e052c31e863b036a03b42c68065022638dc0dd85a30dae114c0b08bdf000617342e5820b04222eec59e803702fe03c40638ba482ff05fc3c441618542159c0dc8160837718f4150863f00ce18ec08980652436189c33e922f0cfe19dc2f78455016e3e4c82e8b07162e066e060819a82c3190431e9275181230d41058211179a2d4c19a81608373189c03382a10cfa48bc0a580651c6e11ac36b83d9187503b60da862700ce0a8433e922f029606e42cf8c3f03762f742b78c2701da03ce1ec8c3881db30cc033859f187e099c31e8647180e19a43e081c9039a06c42b5863d0c7e19040d480f30b862914578914b0422120c2428b51019603b2079c63d0c7e19045248af50422452c5a88483090a032c01b80f2839b29b42e18a68839330cc16a8c07036208448508b511d5a00dc36392b08377081460341b98c7a18fc03382a1036a191c313867d245e09fc3e98c2f0b4610dc2e0846b08ae30cc613837f0372199c3a287c30f921d3c3b486bf07ee32cc38383ee8373229461341b58b1606ce12b810083632f2c1058c0681270cdc0ad8eda80e71444039408f811e024c16c82b506ba3fcc7488167015d043e2408511078e1c1a042c2350456395c2d991eb0386021408781be835b077c86741a785763af2015c02b0db5066e0808a670cd5037e350813c80cf019c871806709d6037c033863d035a1a8401290cf03361c942d7853d0d3607bc66a8e550af61ff20cdcfbf01bf037c03384eb219e16bc31681ad0d361e541c687fc81bf2a44033c067016e02a438140b982f23f5c0be40678e4a04048bc819b035a1a8401280df0b66019c7c6835906a202e4312862d0d2239142d18e490fd61134393802b011e359c09e912881731a840b4813d0e4a1a842d98f8d004a037c033835101720d6422d8101035a069c05d829706d6100c533866b02ca1f2435f91190662170493a85fb0001037e06f80678d420dd4033872682cb296c5028a99151a250c324911c81bf074c0d686a10e4e1c341bb808f01be083c0b241ad804a0b4c3928101016606b40d888db015216cc393808f05060aca0d8c1ad0d421c343c086990c5e485c2f541ad880e0a4c4d1419b804a236a0cac2470bd502ce86781df039e02ca0c5c4f70431060609c91e2828b2db486740718b86162429b82d5027201c487481451c8210ac3e484af0f3a1afc384857122da10ec06880dc828f1444734413980ca19b205ec025238d01fe05e81e8809f01fc027412580fe122a087c07f04c9042e03f81ea820f01fc62f410580fe119207ac07f1d5503ce03f8c5c81e301fc77d40ed80fe3daa06ec07f0615031603f8f0c817b01fc35940a780fe1b8a051c07f1d95028603f8288813f01fc74b406b83fa38dc0dc90bc804344d40df401d802e0074010806b21162c42035c063002d01a601289ca8043018c010404d945e0cc454c40218e4a0404583802514660cd487189c8803b005c010804d003a127c871833115320d5c080404d8042005c00e908b093e1cda00dc50b0035008600b801d2116005c0108a9100770cd46224021802e00944e287250202455a00ed08b004a28d400e80c5145d00763928025146a13ac010802513e2192433487c90d7e433c508801d04fe082c487810b00250076012801d12ee00946c58c48803b00941ab90e300390086012858f0b1a00845178a31221a196427a4021804a16342f18a30803b04045174017802e2c4c33a801709b22c4a00bc01722a200748718b0a803b040419880451539005e0128a3680230044225843d1c490046711843f1c51003e007823b04822f82007cbbd04722efa002c443088e10dc11a80ed001e02f40028011003a008406e823504e20f643f58f47032a35a415f8d491e02005c671401d81ba09c46fd87eb1e8e065415f8d6d1a9a3c0467280179ff205e2008c60506da082c1028017002219fc6168bc70a5e167c4698be704762da2008c0dd0c0a09c410283010626005c00e87810022393425f9146803b489c1b680690c5e00740538421204e11d4725401d8982386a00bc0dd0c0a09c41ec84bd00231e047a140058886111c11a800500220f642cf801717c62fc4026823704262f0a00bc447086e110c002801107b200ec03582e5029e167c2cd84bd003a0b8c00b80b501521e041ba86031e8501ae2238437088600441ec803b029e167c2cd84bd003a0b8c0928139096e)))) (q (q (ReplayFast.packedGroup 6 0x2fd433e80d7049e38dc1c08c0f1e7e2ec202ac01f1806003e04480090142032c05c800f00970c0471b400f801e047402a83130c7a18ec31f8641022e049c5b8804b023e2e8c07481411711015602a86410c7a18ec03681c7164a17e409f830705ca044c08b413f81da015431d863d0c8201b40e38b250bf217cc5fe827b03fa00a418980ed0c7a18ec31f8641024e46e45ba411d81da2fec5e5823717d102e606580a101da007c044926d001219f41808e37049e035c5fd8bcb01722fa2089c0ed01c32e3c0a08ba881af18f431d80551cb5032e05080ed043902e67ac82590d9e1c7493340a18112002400f80ed040202845f58201180e01540fb81af01da49b42fc80b906ae08d4313867d029609245b18cb5191d02e631d863d164a19fc31f867d0c8212cc86d8bff086a0472050c201035e0024076867706e102260448201168102260048b5100aa18ec31e80ed167e007c5a585f9164a2424320806d01a219f410e8b3b027e47240e38255049e421c71b8b4907020b9421c8b43166e09740c780a0801300245a880ed003e032c04480090ac619f461980e1187e15e461383eb180e080405c40cb8112002400f80cb01ae15e46198c3f01c303845e58201180d038601b85f704be08fc16840d7803e032c0fa80890012158c31e8641184e453c1f584b3179600dc7ce86c70e863364617859f01c1032e0048b50817309545e59087006e3e746178f211e21022600480ed17f5002604480ed001208045f54089811203b40048b3f003e2fd42b18bbf256a1b3c0fc87a3022502260768009167e007c5fa80cb0ac617cc5fe857917e20fac05c8201177e4ad401b86c91f4e1b4c5f9908716c2167c0078088817303b45f580098ac6007c05c80090bea17e461a8579003e30841f580ed24da02ec01b8f591f4e1b2461586d3210e3cd45b340098172158c00f81f901ae097c0a78201022603b493685630f3e1e943a186d100de3d6400480bb179a0ef42bc8bc2829f035c12f85630172007c0fc8c03029e30243cf87a50af21d0c3688c01256200241de40d78ac602e400f81f901ad053e2b1811281af03b493680d70227164c080859081af1e3477f40bb978a080460140b983f218ec320801f169617e40d580d10ac6079431e80b900ce29d4080859114d21e34335871b0f821cac3dc918681732d3400f8b4b0bf203b431e863b0cfa19042c98b250f3e1d0c5a08201167604fc8e483d504aa2d1c8438cd91691007e05d8b4d017603b400f8bf680ab189c33e806700ca06f473940438b1207fa00fc055003e010c064811300de1b3c3d1871d01762f1c60c854f01ae30b405c817f031217d461d859f029d062631e863b164a06240328e3717cd05fe2b188ef0b2217d461d40d780aa02ec5e38113003e30642a78043019201bc364873d07da113c783837d16d20e6406b840d24ba11f20a7c71517cd007e05d814f003e30b20a7d087083e053a00fc0bb169a03b45fb8055178e00dc7ce86c70e860f4c61180b902260dfc6418d370ac6007c61d414f8cfe18f431f8383165a05f209fcb3b0a9e2d1205dc3d900aa03b433f821d09b642c44ef8050801f03b40078b6116b608dc5af401f84f6044c02a80ed0c7a189c31286770c7619f4235821d00ce1a5c1708e3703fa093c2d4801f1cb60bbc0078b6101762d6a05cc0550171044e02a80ed18720f641ef8043183a2d445fd8c271f3a1b1c3a18f75088e30f2070c71517d102ee599871516bd02e60768216808705fc5a28043167501560c080bb04021894313805507a6160c070863b037e03cc320863d033619f40ea85a908a21f4c115824900aa066c33f86270c4a18ac31483df02261a7c1af80b9032e21e44ab40b98cfe02e2089c6250cee1a5a079c6d7252503860c080bb04021894313805507a6160c0cd80670c4e19f41fc85a2817703cc0c086270c4a044c8d4818101c2044c0d8863b0c7e080409f8065037e06d439a80e9017504fe0c0863b01c218f4100864100da053c08981b1038603b433f862b0c7e06cc0df86d7036a114439a815101d203ac11a8f13166e2e3c5c98215027d053e0c080e1022606c40e186270c4a18ec090814f168e2cd4100858303762cf20d8c63d0c7606c4093414f824218f431386250c76053c0e48b7b2352049a0e4cc170386189c312863b0402160c5e981bb817606cc0dcc569037d053e0e1867f0c7a18ec31f8641060206c4100812700da06cc0df81b50e6a054407582351e26053a0dacb7d0ad22dca0d9cc910c8218f431d806d024e019c53882c4829f03b4315863b037e1b5c2288215027e2fc42b48bce827f18f431d80c91f3e1b3c38e828d0b1242fa05dc0650cfe18f431386250c5618ec31f82010e6a05442c182f901d63c4c0df86d708a23da413e83630175044e070818101da18f431f83d9169a2fdc60c80c91f3e1b3c38e8113170208040a88bd9046a096c14241138c7a18ec1e6812681e70c4c0c040e181e60604076867f0cee19f45a883ed17f63074613803906f606cc134813f173e053c10080e10d923e72070c0ed17f60324613867f0c4e189431f86410b062f744158c3f036a2fa474d8ff105aa038408941b588a218ec3e88067176e050c04141b381da2fec064863d0c7e08040a9815117ba1cd411a8f9d01c21b247f886d317d202241248b6a827f) (q (ReplayFast.packedGroup 6 0x6b48718021066a00c42c69163138e06643cc4031870a00748718335131620740f989c30042019c00b8edd0f861c8c8678ecf0e02070c4db89a9224a040c1fe4021a1c605cc8b8401d800a01a400e91ef160500760128a3506622a6c002801d00d2008458488d9010a2c4414e86ab119e39840b88299019e039c2e34021804a01a40f08d0e803f14f40c540118b82170c010400f92ee06145174009804a2922003c0d1033e149a002c00701da19dc33e860d0012001c002863d0c4e189431d863f001e30e403e8047180a2e04104857f024d003e0028011041e003a008c007000a0f748a7814d0cfe18f433b863b0c7e19f46038127008e088a007c00507ba0f8c0038011001e30fa008c007000a0f748a783e307ca0534076863d0c7618fc0938209008e03cc14d8b711e562dea007c005184e30745e582091d522f72004c00500120f940184009801200c400380ed000a0f8c1ee8c17184e2fc46148b95184a308400885f504be016c0c880d1018a10540928b6480130ee48584007800a06041078005001e03b433b867d07ca18541f183dd0302055400480070cfe18f431386250c7618fc320830f024e2fec5e5801f025204742cf8241085e40ec5b5401f800a003c07686770cfa0f9430a80090c7a18ec0c081550c4e0f8c31283dd061e049c5fd820917ba096c6138c1d06f6010400391d7186610ec0688bcb049e424c2cf8055081e30ba007cc39000e0604002801f0412003a00fc007000a0f6c1eb80ed0cee19f430a863d0c762fdc00f8bc68013001c0c0800501da18f433b863b0cfa08240048bf7178e30e400783db07ae185400fcc31183217e42a78b24801f2f6461c86270c4a18ec61185830371002600283dd001218fc02390b0801300140c08209000e19fc31386250cee18ec33e826917020f941ee83e3061e06d40df40078cfe060400280ed0cee001c1ee81552162277c1ba400798ae001c00286250c520f6c261400781da18f433b867d17ee30c482d8615187217e40328101162d00160078009000e17c407686770cfa11e400f83d907be18340028bf9183603247cf86cf0e3a42c40768bf91e8e1ee4609400581da19f433b860d07be0f6423c85f1216204847a3800517de2fc401c837b088e0eec3a686d100de031c5d44005800a111c0198c0b1eea3c847cf4033888e03240c9825d020d00160648059182e30347cf819304ba3b4c62780050145007e019801f000e003c02c85f101da30dc5fb8c111846111c0278bb28067007c004800708f2003c07686770cfa18347a38b9b186e2ecc61181411dea108c363401f803e00c63128629098d007e00380ed0cfa19dc004860d07a611e400785f11e8e007c5fc8c1b1826032412e86cb1f3d007e00385f10012003c23c80ed0cfa19dc306801f1756001c2f88009001e03b40908193006200e45fb80c904ba0b4400280f080630f4c60c401f87a630640768bf71f3e3d1c367888d1821003e5a6800f00120f64858400f969e03b459f8009000e19dc33e8b4d09762d1c02f844708f20f7c3068b451eea3d1c3a68b4304ba064c05380cd1671002600380ed24f5001e00383130065001e00380ed003e012c936800f001200c401a806f0d9e1c7432080370bf22edc5ee814304b649a404e40378c7a18ec5d88c33028617d4041806700ca04047b88e3b12c900c6019800701da007c025926d001e18fc3208031006e2ec45bf900d01d22e640c18141021900de33f863d0cee18fc33e86410bf22edc134900d02a246b40748249173e2fa40a080d9187900c6019800701da007c025926d001e002431f8641006e2e940188bbb16e601bc36486d31e6a2d748dc80e91d0a2e2a01bc25b006e17dc076926d0cee00f41ba8ba300b219fc4ef8b891792058477a403d84b60164076867f1eb200f436386cd0d9e1bf438e805113be0a1411b805d014a2ee45ac8ba70b3e2ebc5da902116de05bc67d405d970e042c5ce403781da19fc5d88bc5006e01444ef8e85173100ce07680090435001e0c0863b0c8206ac076801f009649b400780090c7a19dc31f803304b60c041898375051603ec19b871b05523b4c3848f5900de001c01a803924c6449432787210e560b6c77a8ba316de2eb4894815102564982019c0ed24da2f5c5d28313006201bc36887650f7a2f6a018c63d0c7e19040188035007200cc01b8b7317a62d745dd811f02de054443c8f328097012c0078009167a096c02e801f16962ce40828b4e80ab06a402e863d0c7618fc32082c3141e285404e926f142e03fc033807f01ea28741a091088097003c00f8b4b0bf22d42007c01f01da2fd459f926d0012012c0078beb00aa18ec076863d0c4e2fec8c9811680ab03b40a98bf6801f03b400f8bf5167e00245e7926d001e03b41898bea801f03b45ba800f0d8e1b9c7698055171e3c245d4405581da2fac7f0805517ed012e00786c90da603b40258b7502862ea202ac0ed0c4e42ec0ae8bed087603745fc404b827603b431e863f0c8244a40258b6100661c4c0458bef081a2cb2025c13b0c7e190407691b901d20382007c0ed0c7a18fc32081b717de3d64647806f1de22efc5b0803502762dd45f581512252026459640098012007c076800f17ea015405d806d046e012c5f2406d81da007c044926d0012003c619805501763d64367871d0402) (ReplayFast.packedGroup 6 0x16e4355805d1fb20a6418082a308da00d401bc33102c900d6355869d06e900ce036802a806300ac8718001066204ec0158067002e0a54449831323a60dbc19b803100ca499455781491556223c322807f026a29fa018c02b052a0c4c1b783371e96019c8e98893002e01ec62381d700622abc55587dd18d6442423e82f5155100c60f680af001500ae0338033006a27040388023005600c486781df038600040128e830f86242c3918609224a0e8407e855d200a01340074035866a0002019c0310c920004335802b219e070c16280fd16f20cc419a80710cca16bc29e803300a604c448f9005006d00ce000806700a6460a018c071005600040338025006a019430490cf0722070c19a89851312264c4c6808100660c4c7ec898f006202240078759040500d601583850002457401590cf0386019c00083351326020476e87c3006a0b1448b80fd00a501c60f9802b8002005c01589ba80ab009400b88da80570004015805500ce005c000899d00421f0c3b4902d00e90156000801701fa040c19a892100a701f426d81588057005c022899c8003009403380011456014c012838513f6192433587c30ed202cc00783c90e0d000602990e3004a022c4858053004a01c404580010b5e14f40d6802b0736157419b910903f60154310402b8b5e00aa045c05303e6014c01280710002004c04580b3001d022e3228e830f8238e41da87cb0f161f0c3b98769002e144481690fb0e0e166439f405380ce00940388001002e094400488b70026014c0458a1508ba236c1578295001e0acc0e5824a811714340458783001d022e74187c30ee61da479c4053802e00940098e830f961e2c3e187730ed2022450a87590b62014a044c45d055e01d2038c06704e60a847ec8017001216b452f88de80a7043c007404d8f8238e43e2915f12d24102024c5b1043e089c1cd402d8a86022c04b401b8a8602ac05a82250555005e0d18101002e2444016801b026e019409c87c30f22019c8a98a83150e01c454080490386154c30e86450ed2127407e88e913fa2de4097817a8093022414a8ef68037005c03283ad1222006c012802d0cca0cc40d580711182285a00dc067002e00b404481390f861da43c8806506622874156925111d21a3c0e181d101fa22a4024902d009a2b6a00bc01b005a2444561801714f20cc415b401780ce2b140388ac101120b6400b886e8037014c15a808902721f0c3b9879100ca3fcc00d808f02b6027c0e1800f07e21dc42a9405382721f2435f806512220094593808900da014c374890f04be170422e80a10f861d5c11a85b31f360fc47dd912f082d02860128a8f122200940338b2700e247f2026c00f0cc2013204bc0970099022e11486ec805b040409c87c30f2201940448295013216140e18557026e0e4427f802c80ff019421590f10b8201fa044c101122202240458025026e326204ec4f3001d022e0458101011204dc04e83311182267a04ec0670112040403883311349022e080802500ce02244c18071118225f2044c1e30201020632286491325012629a8552803f012400f407f9d8e003a03acd4f001d004604080a5004a291c050808900fe2c640128a470022020c0078b2902ea022c579809d1cc6015a008c0250146003c26a8af3090201fc59481c514d6193458c8ea5014e01bc0f68b2500ea08ac2d98e5700220f0c34482dd0fb20fc487e40a7948e19ec09e915480ff02243508e9f004a01fc52340a581120094523808f217d021635580848147009452380a180da4552040c0811559027e1b2827481030cc4040409d964a2b5422e851f16522bcc047800f1d4a12048c883af07e206fc2a18274811f05ac280822b065a057c729869c811701cc579408993b600948e740858b720172040c025148d01fe1988067155901062df85050081001e2cc86e9121e112c12f800680af040c1ff4005800a015a037c005109901b600291ee80d30014058405f800a374a02ec0051f69016e002920880b300148e84055800a3702028c0051eb9013e00291ec809b0014406404b800a3dea023c0051c8901060028fb0807b001472f403b800a18e201ccabb0662295201bc0c1001d00d60818657058900ce4c4896f16f2245a018cddf0e0e0fc43b385dd1c72310a010ce831a01001e2cc9289000e061c04f401d8ff225441fe895a801f39dc007401b811e094a00bc33709d1003e0128021002e013400b801d02020c0400786ad16363cf438881c10f12141c2348f94801f007400b8021004a006c01d800e8037006c00b8025003a0404032802d14220eb40618a1e805b0a5401280c3025a026408488ea8037007408081390f861e440328017005a070c0e581d70662187c07e801b11ce29ea00dc3ad0aae2a241c8801a805b0a5400e810100ca005c2c2833114f60eb40ba8a88802f00140168033052a0084012801d00ce005c09b804523de08ac72b8a65145e2c14580904903862b1c01a8edd0f861f2439186bf224a00c43da8b06806300940188a2e806b04dc582858d160e1aac04040338042009400e8137138900c68e982ed12b2040c570402d8bce007446b8101004200944e24021804200a4016814480430094010801d00ce438c01881731466005c3048c8d066e442471d8e13146100c6012802121c60a02010d0e30076001400e85af0a7a))) (q (q (ReplayFast.packedGroup 6 0x1c435808100aa195401f8096800f029c003811b005900fe005804d028e00ce8bc8036805b142c053800f034e23c40bb40278a1a009c2388002804f006c00580b50036002c00c80b908e2002c00d80b30016006c06080750a22002c022816302b619cc3ba87790ed61f7c19a919d21fe007404180971db60c4c0f883370ae9006e01280750032008403280130036009c28881ab0a1a000c0ad81630ce61de43ef90ff012e01dc0f84027804a0194240801300320084288801b035601f422e804500ce19341d785992322025c3c283f10a8638e42d185c100dd006e012801300ca0064010800b003e000400d815b014e144423880892379006e0058019003e0004012802100ca01cc2408471011245041f08067012e193429b801b2202188a00dc02100ca004c0f38066801b02ec2b18043001a00b4047400d817617f43d787ad0ed238e4918868b0065000e00c91410016027c0d38003015a05dc38f905301f207f4006832b00960144077802700361b62013cf51007e18b4061802707ce131201fc0ef01f2025c05b803b18b60f2c072400d8032028a001c0192282002c0d3807302f21c7c03488d3001a02a404880d31e4615241c4838307d201e4195832f00a2167c02f805b012e01ac00184db0105000e6208003007e15bc83f8d1e80f3002c0bc871f00d2234c006807301223c8c1c4838b015205dc8a08631213a37947a7400d834e003404d8215057a0252034c1770e3e05e48a081a7015602a406a80d300f201440778019013e3594190871f02ee069c03480e903da020c02f80971ed201ac62080030ace0b32034c069015e1f4c2d18577043501e600c817902ee1c7c05581a721960cac1cd8635057a01e48dd822d034a129203cc32b02ee02a40bc80d506de3e3c7e680788157002c00c809b042a028e31b801b0ab9027e117832f065a18d49404019803201d2039c0a1034e003c38f80a2801f0294055800e8033196c1a8801900e60d840ca40738016362c13f8d1b0cb600642e080bd00e6468402282a71522025c0008537008617f43d787910f76402c327809e817b018c05e4073890201ca051c009005d01ce051805c801701cc1158ff3065a18d4005407382ce0a542d9822b1cae0d948f587ff1d2216a4005838901c60dbc84e831300e5031e8278096802b00040218014818b1d4c04d40c3816e02b41d340c1866a0172046c08d013902fe012808a817b009405dc0b3035502e619a8036816b0cd402640b3866a0152042c6ab010a055c10a40b189ca05b2007c4f9001d02ae204800e814f05ac00740a5892a003a050c501001d0236247800e80d709e403540858d560a8a039c9010521010601c80a0805b170c1b4401b8a92076a008c011005a01f403680130042006c007851121c600042cc878702ea1da403280890e0d00b600d800f00420104009872d00e6019200dc08500fa0234200801b05d600b431b91f704650236042807d0042438c0008097080247d478d826c810b1034042848f011a23043a0408d89b6451a042c07d21c60004010809700da004c22e8509072214cc044406188ba01f2008c0110355005e043808b2342018400b807c80c3022c8d080210a86011403381a10e5a1d64286808d00ca003c88d839d075601841cd80931ce1005e00b85430486021c045804500ce0684010864d014a0fc42088c8b0109029632a80a5008a019c010864d014e116c22e81ab0d5623fa052c391011a0224052408d8a8616c4046850d22360182053c5430042105c3aa8e39033a01ba042c1ab033a0212052c2fd000102162ff8e6700df1a242888074807300440454015866200aa008c025002200e41128287108e02dc1158ea1012e0a74355806d010a0dd40078337051e005201ccea1012e0a74355806f004a01b40428375001e211c0ee80e7066e005614c801508b60634638803880df004403785b90d720a9430785a70a920214286846d0815004614e86ab0b72477a000c001002100e600080388147000405e40838002020a050c0010e8d027e00080da812f00040df408f80020b3a045c00105610226000926e810300042be407f800226ca03ec001143501c60008a0a80cf00044fc4065800228a202ec001137d015600089e4809b00044ea4037800227a201ac001157500ce0008afe80630004542402b80022ada011c001152500860008a54803b00044c8401780022602004c6df001d001e244800e80030074000886b000205d400089050002001c02280670f6e00043968017004a003c010802313ea02fc0048a150c92144422e8e64804700043968021001e009400b89dd066a27646ac89ac8043005c01289ce800f001c00ececf0001001e02a8175000300ac8718031005600940968017006200cc01a800100ca04e4003801d12c1001e0008033006a0134015823524ca04e43e5878b0f921afc0328017026629fc44780071555000601a80170062019c01087c3006e008c4b0800115e1008e01b801700ce00c401980210f86008c000896512b602244a84023806e005c033803315ea008c0448abe80031da4000810322b240b423f8fed001d00de0198035002e019c0188021009a1f2c3c587c90d7e00ac11a8025031a00dc4a18a7f111e2aac003874109dd01361988000806f00c40008025002e00da01ac017006200ac14a8001004a) (ReplayFast.packedGroup 5 0xd40368149052a003400080150062003c00d808306260dbc7a58337072a007400f85110031007e1ca87930f410076291841b0d19006e000801300160cc4011801500620e54006806d001e00d40a4805719ee02843b6875b082e00661f8808c802b004c00582c1025a0a542c281d70b7e0264141850d062601ec47388791c1e03ac3ff80b1022a029404e401385820064045400f82921174018400d801a00940018038801b00940d580190081001600a80250036003c00a83310026009400286a10a3e018c03e800d00ca1e9c2e085b3047a429414b80970246076400040058a161a8400a8319004a0014045401b86320102009c025001e006c036801280370cc400a400f801e005600180bf093e01b42d9801b0062346c011865b0d42009403880630056052406f8083233a1da446a90a521c6005200dc5b3014200f2008c0250021005e767802509c205d4003c0070115003e18c80be8007001c2d78002801b003c0094003809e005c0068002802f3b3c003400f80c206aa003c8b7000e1cb400e4007800e0f440018335116e001c43580250002004c03e81ab08ba45e401085090caa025a003c025116e002c000801f001e006400d807d03560194340801701fa05dc0b38006802f004c22e84a30f2e1db404b875b002e107200fc8b7000616b40064007800e006445b80250036004c03e81ab00ca1a0422e91bb02fa029c043918d0e0d003e0018001066a0222003c0070222014a003c8b709aa000c003800d866a006a003c0070922002c45b854909aa0074007886923a60c4c01280010cf21a047b380f71d6e0dcc062827f0f12415419b8325064605f4202811900b200ec07e85c1012e190c0064007916e135400e800f06261b641cd80290a960d3c1db80071ece1e241e586dc803b16c4013400f814e028400781a70e3e1b6200cc3350005001e01782311a0616a422a8f22800722dc019845b00061aac00388ff012d001e005800308e201fc003805d005a006400f8001072a011400e80370c9a01d424085370086056c31182a70109010e005800308e201fc003805d005a006400f8001072a013403a80370a2246f2001c03308b6002c0168019006e01d4003805d008a007402680810a1a012404980028067002c0268075005a006401b8511000e0174019807f0a1a11c4001815b1fba4062019c00b005a006401b8075000e01740268033000205cc02a803f8a2246bc1d78391018d00ce005804d00ea00b400c80370a22001c02e8395235d00b603a800b009a00b42888032805b002c00380750b6201fc2d680810b5e000402e8395235e0132003c0071d9e0002003c00b0e5a)) (q (ReplayFast.packedGroup 1 0x440b480048003000400284eb05821a84023800680030034009806d00160cc40a480350046000412285bd001e00fc0048cba8003004c00583310046) (ReplayFast.packedGroup 0 0x39dc00b80250002000c04540018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26125 : (runProg 6 (evenMask 217) (s26125,get4 s26125 0) p26125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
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
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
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
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s26125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4041,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z998 84),Z5332,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1905 117),(R Z6542 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7761 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4378,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1186,Z5537,Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126)⟩,⟨⟨Z455,Z4699,Z455,Z455⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5817,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7204,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3488⟩,⟨⟨(R u7 Z707 7),Z5206,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z6154 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),(R (R Z7481 u80 80) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4223,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),Z5375,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1952,Z6634,Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R Z7823 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4418,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5567,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6955 u44 44),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨Z493,Z4778,Z493,Z493⟩,⟨Z1484,Z5854,Z1484,Z1484⟩,⟨Z2463,(R Z7252 u28 28),Z2463,Z2463⟩,Z3563⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5232,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1741 100),Z6246,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u117 Z2764 117),(R Z7563 u44 44),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4273,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5402,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z5712,Z1288,Z1288⟩,⟨(R u107 Z2235 107),(R Z7012 u44 44),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3337⟩,⟨⟨Z551,Z4819,Z551,Z551⟩,⟨Z1572,(R Z5990 u28 28),Z1572,Z1572⟩,⟨(R u121 Z2542 121),(R (R Z7304 u80 80) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩,⟨⟨Z859,Z5276,Z859,Z859⟩,⟨(R (R Z1790 u36 36) u43 43),Z6370,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2825,(R (R Z7648 u28 28) u44 44),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4310,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5470,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),(R (R Z6844 u28 28) u44 44),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,Z4650,Z387,Z387⟩,⟨Z1372,Z5762,Z1372,Z1372⟩,⟨(R u100 Z2282 100),(R Z7124 u44 44),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3388⟩,⟨⟨Z625,Z4891,Z625,Z625⟩,⟨Z1595,Z6058,Z1595,Z1595⟩,⟨(R Z2612 u116 116),(R (R Z7430 u44 44) u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3690⟩,⟨⟨Z909,Z5305,Z909,Z909⟩,⟨(R u100 Z1857 100),Z6450,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2860,(R (R Z7738 u28 28) u111 111),Z2860,Z2860⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4189,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z5337,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1914 117),(R Z6566 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2924,(R (R Z7767 u28 28) u111 111),Z2924,Z2924⟩⟩,⟨⟨(R Z268 u14 14),Z4390,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1206 u32 32),Z5543,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2115 121),(R Z6899 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z467 78),Z4721,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5826,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2391 126),(R Z7211 u44 44),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩,⟨⟨(R u7 Z716 7),Z5212,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6178,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z7510 u116 116),Z2667,Z2667⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4235,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z5380,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6650,Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R Z7831 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4535,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z5572,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z6976,Z2177,Z2177⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z515 u43 43),Z4785,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5862,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2491,(R Z7256 u28 28),Z2491,Z2491⟩,Z3570⟩,⟨⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),(R Z6306 u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7589 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5407,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6759,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z340 7),Z4587,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,Z5727,Z1322,Z1322⟩,⟨(R u107 Z2239 107),(R Z7023 u44 44),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3352⟩,⟨⟨Z576,Z4824,Z576,Z576⟩,⟨Z1579,Z6006,Z1579,Z1579⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7355 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩,⟨⟨(R Z887 u20 20),Z5289,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1794 100),(R Z6390 u111 111),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2834,(R Z7669 u44 44),Z2834,Z2834⟩,Z3862⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨(R u7 Z1149 7),Z5496,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z6876 u116 116),Z2058,Z2058⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4662,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5771,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z7152,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u78 Z632 78),Z4896,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1639 96),(R Z6086 u44 44),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2623,(R (R Z7446 u28 28) u80 80),Z2623,Z2623⟩,Z3708⟩,⟨⟨(R Z938 u20 20),Z5312,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1866 100),(R Z6486 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u117 Z2865 117),(R (R Z7745 u28 28) u111 111),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4199,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),Z5365,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,(R Z6586 u44 44),Z1928,Z1928⟩,⟨Z2928,(R Z7787 u44 44),Z2928,Z2928⟩⟩,⟨⟨(R u78 Z288 78),Z4399,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5548,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6906,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3255⟩,⟨⟨(R u78 Z477 78),Z4730,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1435 84),Z5835,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z7231,Z2404,Z2404⟩,Z3517⟩,⟨⟨(R u7 Z723 7),Z5220,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6198,Z1712,Z1712⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z7527 u28 28) u44 44),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3776⟩⟩,⟨⟨⟨Z35,Z4249,Z35,Z35⟩,⟨(R u117 Z1067 117),Z5392,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z6674 u44 44),Z1974,Z1974⟩,⟨(R u121 Z2957 121),(R Z7839 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4561,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),Z5578,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R Z6988 u44 44),Z2187,Z2187⟩,Z3318⟩,⟨⟨(R u107 Z526 107),Z4792,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5872,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2504 u80 80) u111 111),Z7277,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3608⟩,⟨⟨(R u65 Z843 65),Z5265,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),(R Z6330 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7593 u28 28) u44 44),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4290,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),Z5415,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6788 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z344 7),Z4627,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u94 94),Z5738,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7048,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3359⟩,⟨⟨Z587,Z4853,Z587,Z587⟩,⟨(R u96 Z1583 96),(R Z6022 u116 116),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7377,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3665⟩,⟨⟨Z895,Z5293,Z895,Z895⟩,⟨(R u107 Z1808 107),(R Z6410 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2850,(R Z7690 u28 28),Z2850,Z2850⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4346,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u71 Z1165 71),Z5502,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2068 100),Z6887,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5776,Z1389,Z1389⟩,⟨Z2330,(R Z7163 u44 44),Z2330,Z2330⟩,Z3441⟩,⟨⟨(R u78 Z687 78),Z5194,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6114,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2634,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2634,Z2634⟩,Z3733⟩,⟨⟨Z943,Z5319,Z943,Z943⟩,⟨Z1871,Z6506,Z1871,Z1871⟩,⟨Z2878,(R Z7749 u28 28),Z2878,Z2878⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4214,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5370,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6614 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7818,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4411,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1221 84),Z5560,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2145,Z6920,Z2145,Z2145⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u78 Z483 78),Z4770,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1447,Z5841,Z1447,Z1447⟩,⟨Z2425,(R Z7244 u44 44),Z2425,Z2425⟩,Z3546⟩,⟨⟨(R u71 Z748 71),Z5227,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u36 36),Z6214,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u117 Z2755 117),(R Z7548 u44 44),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4258,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,Z5397,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z6694 u44 44) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z332 71),Z4567,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5585,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2223 107),(R Z6995 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3326⟩,⟨⟨Z540,Z4797,Z540,Z540⟩,⟨Z1566,(R Z5970 u80 80),Z1566,Z1566⟩,⟨(R u57 Z2516 57),(R Z7283 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z6346 u80 80),Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z7613,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4303,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5421,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u111 111),(R Z6839 u28 28),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z366 71),Z4641,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),Z5745,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z7091 u44 44),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3382⟩,⟨⟨(R Z598 u80 80),Z4877,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u96 Z1588 96),(R Z6042 u80 80),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2607 u116 116),(R (R Z7401 u28 28) u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3674⟩,⟨⟨(R u84 Z903 84),Z5300,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1849 100),(R Z6434 u44 44),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2854 117),Z7717,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4362,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u71 Z1172 71),Z5532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2075 100),(R Z6891 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5781,Z1393,Z1393⟩,⟨(R Z2346 u125 125),(R Z7197 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3469⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5201,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨Z2658,(R Z7468 u80 80),Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u84 Z952 84),Z5325,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z6522 u111 111),Z1899,Z1899⟩,⟨Z2897,(R Z7754 u28 28),Z2897,Z2897⟩,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4042,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z999 84),Z5333,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,(R Z6550 u28 28),Z1908,Z1908⟩,⟨Z2912,(R (R (R Z7764 u28 28) u44 44) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4379,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,Z5539,Z1198,Z1198⟩,⟨(R u57 Z2091 57),Z6896,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z456,Z4702,Z456,Z456⟩,⟨(R u96 Z1426 96),Z5821,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2386 126),(R Z7205 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3495⟩,⟨⟨(R u7 Z710 7),Z5207,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z6162 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R (R Z7485 u44 44) u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4226,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,Z5376,Z1051,Z1051⟩,⟨Z1953,(R Z6638 u44 44),Z1953,Z1953⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7824 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4419,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1227 84),Z5569,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6957 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3301 126)⟩,⟨⟨Z496,Z4781,Z496,Z496⟩,⟨Z1485,Z5856,Z1485,Z1485⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7253 u28 28) u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R Z780 u14 14),Z5233,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1743,(R Z6294 u80 80),Z1743,Z1743⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7568 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4274,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1090 30),Z5403,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),(R Z6738 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),Z4583,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1305 30),Z5714,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R u107 Z2236 107) u111 111),Z7016,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,Z3339⟩,⟨⟨Z557,Z4820,Z557,Z557⟩,⟨(R Z1574 u32 32),Z5994,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3642⟩,⟨⟨Z864,Z5285,Z864,Z864⟩,⟨(R Z1791 u43 43),Z6374,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2830,(R Z7663 u44 44),Z2830,Z2830⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4311,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5472,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u36 36),(R (R Z6845 u28 28) u111 111),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u1 Z389 1),Z4651,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5765,Z1373,Z1373⟩,⟨(R u100 Z2285 100),(R Z7130 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3390⟩,⟨⟨(R u78 Z628 78),Z4892,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1598,(R Z6062 u28 28),Z1598,Z1598⟩,⟨Z2613,(R (R Z7440 u44 44) u80 80),Z2613,Z2613⟩,Z3691⟩,⟨⟨Z915,Z5306,Z915,Z915⟩,⟨(R u100 Z1859 100),Z6466,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2862 117),(R (R Z7739 u28 28) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4191,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1007 84),Z5338,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1919 u69 69),Z6570,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2925 u116 116),(R (R Z7768 u28 28) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z269 u14 14),Z4391,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5544,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z469,Z4722,Z469,Z469⟩,⟨(R u96 Z1432 96),Z5827,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7217 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3503⟩,⟨⟨(R u7 Z719 7),Z5214,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z7518 u44 44),Z2668,Z2668⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z5381,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,⟨(R u121 Z2953 121),(R Z7833 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4547,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5574,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,(R Z6978 u44 44),Z2183,Z2183⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R Z519 u43 43),Z4788,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5866,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2497,Z7272,Z2497,Z2497⟩,Z3572⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1751 100),(R Z6314 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7590 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4285,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5409,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z6762 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z341 7),Z4622,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1328,Z5729,Z1328,Z1328⟩,⟨(R (R u107 Z2240 107) u111 111),(R Z7027 u44 44),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,Z3353⟩,⟨⟨Z580,Z4825,Z580,Z580⟩,⟨(R u96 Z1580 96),Z6010,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7356 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3649⟩,⟨⟨(R u84 Z891 84),Z5290,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6394 u116 116),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2842,(R Z7674 u44 44),Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4330,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),Z5497,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2061 100),Z6884,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5772,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7155 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u78 Z635 78),Z4901,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1641 96),(R Z6094 u116 116),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2626,(R (R Z7448 u28 28) u80 80),Z2626,Z2626⟩,Z3710⟩,⟨⟨(R Z940 u20 20),Z5313,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6494 u28 28),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u117 Z2866 117),(R (R Z7746 u28 28) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),Z5366,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R Z6590 u111 111),Z1931,Z1931⟩,⟨(R Z2929 u116 116),(R (R Z7791 u44 44) u111 111),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4402,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u96 Z1217 96),Z5549,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6910,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u78 Z478 78),Z4731,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5837,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2405,Z7233,Z2405,Z2405⟩,Z3519⟩,⟨⟨(R u7 Z725 7),Z5221,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z6202,Z1720,Z1720⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z7528 u28 28) u111 111),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4251,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u69 69),Z5394,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1975,(R Z6682 u116 116),Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R (R Z7843 u44 44) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4562,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z5579,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,(R Z6990 u116 116),Z2188,Z2188⟩,Z3319⟩,⟨⟨(R u107 Z529 107),Z4793,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5954,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2506 u80 80),Z7278,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3609⟩,⟨⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z6334 u44 44) u80 80),Z1757,Z1757⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7594 u28 28) u111 111),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4291,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z5416,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6796 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z361 71),Z4630,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1340 u94 94),Z5740,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2271 107),(R Z7049 u44 44),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3373⟩,⟨⟨Z588,Z4856,Z588,Z588⟩,⟨(R u96 Z1584 96),Z6026,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7378,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z897,Z5295,Z897,Z897⟩,⟨(R u100 Z1845 100),Z6418,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2851 u53 53),(R (R Z7693 u28 28) u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4347,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1167 71),Z5506,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2069 100),Z6888,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u65 Z427 65),Z4675,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5777,Z1390,Z1390⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7164 u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3443⟩,⟨⟨(R u78 Z696 78),Z5197,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z6118,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2635,(R (R Z7452 u28 28) u80 80),Z2635,Z2635⟩,Z3735⟩,⟨⟨(R u84 Z945 84),Z5320,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1894 u53 53),Z6510,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2884,(R (R Z7750 u28 28) u44 44),Z2884,Z2884⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4215,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5371,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6618 u111 111),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7819 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4414,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1222 96),Z5564,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6928 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u78 Z484 78),Z4773,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u30 Z1450 30),Z5844,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2426 u43 43),(R Z7248 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3547⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5228,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1736 u36 36),(R Z6218 u44 44),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u117 Z2757 117),Z7551,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4259,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z5398,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z6698 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4570,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1279 121),Z5586,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2224 107),(R Z6996 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3327⟩,⟨⟨Z546,Z4798,Z546,Z546⟩,⟨Z1568,Z5974,Z1568,Z1568⟩,⟨(R u121 Z2535 121),(R Z7285 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6350,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u126 Z2815 126),(R Z7639 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5425,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z6840 u28 28),Z2030,Z2030⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z367 71),Z4642,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),Z5746,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z7097 u28 28),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3384⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨(R u96 Z1589 96),Z6046,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2608 u116 116),(R (R Z7413 u28 28) u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3675⟩,⟨⟨(R u84 Z904 84),Z5301,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1851 100),(R Z6438 u111 111),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u117 Z2855 117),(R Z7719 u44 44),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4363,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u71 Z1174 71),Z5534,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z6892,Z2076,Z2076⟩,(R u126 Z3202 126)⟩,⟨⟨Z436,Z4690,Z436,Z436⟩,⟨(R u96 Z1421 96),Z5786,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2377 126),(R (R Z7199 u80 80) u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3471⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5202,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1663 1),Z6138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7473 u80 80),Z2659,Z2659⟩,Z3750⟩,⟨⟨Z958,Z5326,Z958,Z958⟩,⟨(R u117 Z1900 117),(R Z6526 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7755 u28 28) u44 44),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),Z5334,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1909 117),(R (R Z6554 u28 28) u44 44),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2914,(R (R Z7765 u28 28) u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4382,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5540,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2093 57),(R Z6897 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3211⟩,⟨⟨Z460,Z4703,Z460,Z460⟩,⟨(R u96 Z1427 96),Z5823,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2388 126),Z7208,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩,⟨⟨(R u7 Z713 7),Z5208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6166,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),(R Z7491 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4227,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z5377,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z6642 u111 111),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z7826,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4522,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1228 96),Z5570,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2166,(R Z6961 u28 28),Z2166,Z2166⟩,(R u126 Z3302 126)⟩,⟨⟨Z499,Z4782,Z499,Z499⟩,⟨Z1487,Z5860,Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7254 u28 28) u111 111),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3568⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5234,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1746,(R Z6298 u80 80),Z1746,Z1746⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7578 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4275,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5405,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),Z4585,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5716,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u107 Z2237 107) u111 111),(R Z7018 u44 44),(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,Z3341⟩,⟨⟨Z574,Z4821,Z574,Z574⟩,⟨(R Z1577 u32 32),Z5998,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2547 121),(R Z7333 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨Z871,Z5286,Z871,Z871⟩,⟨(R u100 Z1792 100),Z6382,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2832,Z7667,Z2832,Z2832⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4314,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5482,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),(R (R Z6846 u28 28) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3071⟩,⟨⟨(R u1 Z392 1),Z4654,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5768,Z1375,Z1375⟩,⟨Z2295,(R (R Z7133 u28 28) u44 44),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u78 Z629 78),Z4893,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1605,Z6074,Z1605,Z1605⟩,⟨Z2619,(R (R Z7444 u28 28) u80 80),Z2619,Z2619⟩,Z3696⟩,⟨⟨Z917,Z5310,Z917,Z917⟩,⟨(R u100 Z1862 100),Z6474,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u117 Z2863 117),(R Z7742 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4194,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),Z5339,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6574,Z1924,Z1924⟩,⟨(R Z2926 u116 116),Z7777,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u78 Z284 78),Z4394,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5545,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2119 121),Z6903,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z472 78),Z4723,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1433 96),Z5829,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7223 u44 44),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3505⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6186,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7520 u116 116),Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z5390,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z6658 u44 44),Z1969,Z1969⟩,⟨(R u121 Z2955 121),(R Z7834 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4557,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5575,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2185,(R Z6979 u111 111),Z2185,Z2185⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u107 Z523 107),Z4789,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5867,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2501 u111 111),Z7273,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3579⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),(R Z6318 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7591 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z5410,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6769 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z342 7),Z4623,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1336 u94 94),Z5733,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7033 u44 44),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3355⟩,⟨⟨Z581,Z4849,Z581,Z581⟩,⟨(R u96 Z1581 96),(R Z6014 u44 44),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,(R (R Z7358 u28 28) u44 44),Z2560,Z2560⟩,Z3651⟩,⟨⟨(R u84 Z892 84),Z5291,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6398,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2843,(R Z7678 u44 44),Z2843,Z2843⟩,Z3864⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4338,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1161 71),Z5498,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2062 100),Z6885,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5773,Z1386,Z1386⟩,⟨(R (R Z2319 u46 46) u61 61),Z7157,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R Z651 u69 69),Z4903,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1650 96),Z6102,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2629,(R (R (R Z7449 u28 28) u44 44) u80 80),Z2629,Z2629⟩,Z3712⟩,⟨⟨(R Z941 u20 20),Z5316,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6498,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2868,(R Z7747 u28 28),Z2868,Z2868⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5367,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,(R Z6594 u116 116),Z1937,Z1937⟩,⟨(R Z2930 u116 116),(R (R Z7792 u44 44) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4403,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5550,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z479 78),Z4768,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5838,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2409,(R Z7234 u44 44),Z2409,Z2409⟩,Z3521⟩,⟨⟨(R u71 Z742 71),Z5224,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨(R u117 Z2748 117),(R (R Z7529 u28 28) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4254,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨Z1976,Z6686,Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R Z7845 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4563,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5580,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2217 107),(R Z6993 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3321⟩,⟨⟨(R u107 Z535 107),Z4794,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5958,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,(R Z7279 u44 44),Z2507,Z2507⟩,Z3611⟩,⟨⟨(R u65 Z847 65),Z5267,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z6338 u80 80) u111 111),Z1758,Z1758⟩,⟨(R u126 Z2809 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4294,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),Z5417,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R Z6808 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z363 71),Z4631,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5741,Z1341,Z1341⟩,⟨(R u107 Z2272 107),(R (R Z7072 u28 28) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩,⟨⟨Z592,Z4858,Z592,Z592⟩,⟨(R u96 Z1585 96),Z6030,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7382,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3671⟩,⟨⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1846 100),Z6422,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2852 117),Z7712,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4350,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u71 Z1169 71),Z5507,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2073 100),Z6889,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u65 Z428 65),Z4682,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5778,Z1391,Z1391⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7169 u44 44),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3445⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5198,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z6126,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2652,(R (R Z7457 u44 44) u80 80),Z2652,Z2652⟩,Z3737⟩,⟨⟨(R u84 Z947 84),Z5321,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1895 u53 53),Z6514,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2885,(R (R Z7752 u28 28) u116 116),Z2885,Z2885⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5372,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6622 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7820 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4415,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1223 96),Z5565,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6936 u28 28) u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u78 Z485 78),Z4776,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1461,Z5845,Z1461,Z1461⟩,⟨(R Z2427 u43 43),(R Z7249 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3550⟩,⟨⟨Z765,Z5229,Z765,Z765⟩,⟨(R u100 Z1739 100),(R Z6222 u111 111),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u117 Z2758 117),(R Z7553 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4269,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1084 30),Z5400,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1986 7),(R (R Z6702 u111 111) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z334,Z4571,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5709,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2225 107),(R (R Z6997 u28 28) u44 44),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3328⟩,⟨⟨Z547,Z4815,Z547,Z547⟩,⟨Z1569,Z5978,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7286,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩,⟨⟨(R u65 Z854 65),Z5274,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u36 36),Z6354,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2816 126),(R Z7641 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4307,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5467,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z6841 u28 28),Z2044,Z2044⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z370 71),Z4643,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),Z5750,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2278 107),(R Z7104 u111 111),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3385⟩,⟨⟨(R Z620 u14 14),Z4887,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1590,Z6050,Z1590,Z1590⟩,⟨(R Z2610 u116 116),(R (R Z7421 u80 80) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3677⟩,⟨⟨(R u84 Z905 84),Z5302,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1853 100),(R Z6442 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2856,(R Z7729 u44 44),Z2856,Z2856⟩,Z3884⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4366,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u71 Z1175 71),Z5535,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2080,Z6893,Z2080,Z2080⟩,(R u126 Z3204 126)⟩,⟨⟨Z440,Z4691,Z440,Z440⟩,⟨(R u84 Z1422 84),Z5787,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2380 126),(R (R Z7200 u80 80) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3472⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5203,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u1 Z1666 1),Z6142,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),(R (R Z7475 u44 44) u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3753⟩,⟨⟨Z969,Z5329,Z969,Z969⟩,⟨Z1902,Z6530,Z1902,Z1902⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7757 u28 28) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4046,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),Z5335,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1911 117),(R (R Z6562 u28 28) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2920,(R (R (R Z7766 u28 28) u111 111) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z247,Z4383,Z247,Z247⟩,⟨(R Z1205 u20 20),Z5541,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6898 u111 111),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3231⟩,⟨⟨(R Z461 u14 14),Z4707,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1428 84),Z5825,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7210,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3500⟩,⟨⟨(R u7 Z714 7),Z5211,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z6174 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7508 u44 44),Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,Z5379,Z1054,Z1054⟩,⟨Z1957,(R Z6646 u116 116),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7829 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5571,Z1235,Z1235⟩,⟨Z2175,(R Z6972 u28 28),Z2175,Z2175⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z514,Z4783,Z514,Z514⟩,⟨Z1490,Z5861,Z1490,Z1490⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7255 u28 28) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3569⟩,⟨⟨(R Z783 u32 32),Z5258,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1749 100),(R Z6302 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7588 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4282,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5406,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z6754 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),Z4586,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1317,Z5726,Z1317,Z1317⟩,⟨(R (R u107 Z2238 107) u111 111),Z7021,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,Z3351⟩,⟨⟨Z575,Z4823,Z575,Z575⟩,⟨(R Z1578 u32 32),Z6002,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2548 121),(R Z7339 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨Z882,Z5287,Z882,Z882⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6386 u44 44),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2833,Z7668,Z2833,Z2833⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4315,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),(R Z6847 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4655,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5769,Z1381,Z1381⟩,⟨Z2310,(R (R Z7135 u28 28) u116 116),Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u78 Z631 78),Z4895,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1637 96),Z6082,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2620,(R (R Z7445 u28 28) u80 80),Z2620,Z2620⟩,Z3707⟩,⟨⟨Z935,Z5311,Z935,Z935⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6478 u44 44),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u117 Z2864 117),(R Z7743 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4197,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),Z5363,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6582,Z1925,Z1925⟩,⟨(R Z2927 u116 116),(R Z7780 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z4397,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u96 Z1210 96),Z5546,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6905,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3246⟩,⟨⟨(R u78 Z473 78),Z4726,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1434 84),Z5830,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,Z7227,Z2403,Z2403⟩,Z3506⟩,⟨⟨(R u7 Z722 7),Z5219,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6190,Z1706,Z1706⟩,⟨Z2677,(R Z7524 u28 28),Z2677,Z2677⟩,Z3775⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4247,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u117 Z1064 117),Z5391,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z6666 u116 116),Z1971,Z1971⟩,⟨(R u121 Z2956 121),(R (R Z7837 u44 44) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4558,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),Z5576,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,(R Z6980 u116 116),Z2186,Z2186⟩,Z3317⟩,⟨⟨Z525,Z4791,Z525,Z525⟩,⟨(R (R Z1498 u94 94) u125 125),Z5868,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z7274 u44 44),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,Z3591⟩,⟨⟨(R u65 Z840 65),Z5263,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),(R Z6326 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7592 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4287,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),Z5411,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2010 71),(R (R Z6783 u28 28) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z343 7),Z4626,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1337 u94 94),Z5735,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2269 107),(R Z7043 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3357⟩,⟨⟨Z582,Z4851,Z582,Z582⟩,⟨(R u96 Z1582 96),(R Z6018 u111 111),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2576,(R Z7373 u44 44),Z2576,Z2576⟩,Z3663⟩,⟨⟨(R u84 Z894 84),Z5292,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1805 107),Z6406,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2849 u53 53),(R Z7684 u44 44),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4342,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1163 71),Z5500,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2067 100),(R Z6886 u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z422 65),Z4670,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5774,Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7159 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u78 Z683 78),Z5193,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z6110 u80 80),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2632,(R (R (R Z7450 u28 28) u80 80) u111 111),Z2632,Z2632⟩,Z3713⟩,⟨⟨(R Z942 u20 20),Z5317,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6502,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2876,(R Z7748 u28 28),Z2876,Z2876⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4213,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5368,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6602,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z7810 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,Z4410,Z292,Z292⟩,⟨(R u84 Z1220 84),Z5559,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R Z6913 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z480,Z4769,Z480,Z480⟩,⟨(R u96 Z1439 96),Z5840,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2411,Z7241,Z2411,Z2411⟩,Z3545⟩,⟨⟨(R u71 Z745 71),Z5225,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1730,Z6210,Z1730,Z1730⟩,⟨(R u117 Z2749 117),Z7546,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4255,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5396,Z1077,Z1077⟩,⟨Z1977,(R (R Z6690 u44 44) u111 111),Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z331 71),Z4566,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5584,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2219 107),(R Z6994 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3322⟩,⟨⟨(R u107 Z538 107),Z4796,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7280 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3612⟩,⟨⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R (R Z6342 u80 80) u116 116),Z1763,Z1763⟩,⟨(R u126 Z2812 126),(R Z7596 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3831⟩⟩,⟨⟨⟨Z88,Z4295,Z88,Z88⟩,⟨Z1129,Z5420,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6819 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z364 71),Z4638,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5744,Z1358,Z1358⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z7077 u80 80),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3380⟩,⟨⟨(R Z597 u80 80),Z4867,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u96 Z1586 96),Z6034,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7384 u44 44),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3672⟩,⟨⟨(R u84 Z902 84),Z5297,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1848 100),Z6430,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2853 117),(R Z7714 u44 44),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4358,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1171 71),Z5508,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2074 100),Z6890,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z430 65),Z4683,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5780,Z1392,Z1392⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z7192 u28 28) u80 80),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3449⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5200,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z6130 u28 28),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨Z2657,(R (R Z7459 u80 80) u116 116),Z2657,Z2657⟩,Z3738⟩,⟨⟨(R u84 Z948 84),Z5324,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1897 u53 53),(R Z6518 u44 44),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2888,(R Z7753 u28 28),Z2888,Z2888⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4222,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),Z5374,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1951,Z6630,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7822,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4417,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5566,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6942 u44 44) u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u126 Z3293 126)⟩,⟨⟨Z490,Z4777,Z490,Z490⟩,⟨(R Z1473 u61 61),Z5850,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2454,(R Z7250 u28 28),Z2454,Z2454⟩,Z3551⟩,⟨⟨Z776,Z5230,Z776,Z776⟩,⟨(R u100 Z1740 100),(R Z6226 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u117 Z2761 117),(R Z7557 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4271,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1087 30),Z5401,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),(R Z6710 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z335 7),Z4578,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,Z5711,Z1282,Z1282⟩,⟨(R u107 Z2230 107),(R Z7005 u44 44),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3335⟩,⟨⟨Z548,Z4816,Z548,Z548⟩,⟨Z1571,Z5986,Z1571,Z1571⟩,⟨(R u121 Z2541 121),(R Z7289 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R u65 Z856 65),Z5275,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6358,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u126 Z2818 126),(R Z7645 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4309,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5468,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2050,(R Z6843 u28 28),Z2050,Z2050⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z386 u80 80),Z4646,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1370,Z5752,Z1370,Z1370⟩,⟨(R u100 Z2279 100),(R Z7114 u44 44),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3386⟩,⟨⟨(R Z621 u14 14),Z4889,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1591,Z6054,Z1591,Z1591⟩,⟨Z2611,(R (R Z7424 u28 28) u80 80),Z2611,Z2611⟩,Z3689⟩,⟨⟨(R u84 Z906 84),Z5304,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1855 100),Z6446,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2859,(R Z7733 u28 28),Z2859,Z2859⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4367,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5536,Z1182,Z1182⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,(R u126 Z3205 126)⟩,⟨⟨Z444,Z4698,Z444,Z444⟩,⟨Z1424,Z5788,Z1424,Z1424⟩,⟨(R u126 Z2382 126),Z7203,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3475⟩,⟨⟨Z705,Z5205,Z705,Z705⟩,⟨(R u1 Z1672 1),Z6150,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),(R (R Z7479 u44 44) u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3754⟩,⟨⟨(R u84 Z997 84),Z5330,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1903 117),(R Z6538 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7759 u28 28) u44 44),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26125 ok26125)
