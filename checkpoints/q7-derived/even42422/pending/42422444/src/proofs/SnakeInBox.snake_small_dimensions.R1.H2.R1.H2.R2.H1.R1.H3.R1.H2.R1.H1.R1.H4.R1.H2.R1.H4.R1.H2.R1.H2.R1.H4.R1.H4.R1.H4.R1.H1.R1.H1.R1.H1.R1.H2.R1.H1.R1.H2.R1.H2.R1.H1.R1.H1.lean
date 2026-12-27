import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 8560172030501967134728) (lf 57349)) (node (lf 103915728511147) (lf 125351037190168) (lf 8560226107782356140102) (lf 103915728511147)) (node (lf 112713566560397) (lf 1035933474257109044) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 134701986676744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155211) (lf 105562444922920) (lf 828750302298767380) (lf 1155211)) (node (lf 1531963) (lf 1008908577555300380) (lf 1531963) (lf 1531963)) (node (lf 48933972369429) (lf 9150503897146556252218) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105595) (lf 1130534358689366042) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 13690830859) (lf 855780696961564704) (lf 18143619751945)) (node (lf 6644392003) (lf 17046683676) (lf 6644392003) (lf 6644392003)) (node (lf 12913153249393756454942) (lf 116561655005256) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277077) (lf 1130534359763107882) (lf 3277077) (lf 3277077))) (node (node (lf 15235063971) (lf 3489988632) (lf 1044936280029069354) (lf 15235063971)) (node (lf 57730333745223) (lf 954857684640104492) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 1117009263874359380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 1130534362313244752) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3473789) (lf 6272559594774731063308) (lf 1597579)) (node (lf 3154468903) (lf 1144040757645852696) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 112157300195380) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1130484879725854732) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 105557411659787) (lf 792727002838024212) (lf 647185)) (node (lf 12685107373) (lf 109957203165212) (lf 12685107373) (lf 12685107373)) (node (lf 9003002017000365523092) (lf 9371954898024021098554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227999) (lf 134700912541728) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85231410240267290920763402) (lf 737291) (lf 1044923081460219936) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 102260621656104) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 9371981927318366765128) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 138004279984232) (lf 3211553) (lf 3211553))) (node (node (lf 125905692565637) (lf 11543085080) (lf 127555160834136) (lf 125905692565637)) (node (lf 110514274869385) (lf 7822320301741961707564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 139646433312858) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3211601) (lf 7010429355525432049672) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 116553869885451) (lf 7453178237092054122508) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 136347495235612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 737332) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 1130525561656688652) (lf 958565) (lf 958565))) (node (node (lf 2214731785) (lf 900822189384204346) (lf 891794095985967124) (lf 2214731785)) (node (lf 12819325103) (lf 116554273030172) (lf 12819325103) (lf 12819325103)) (node (lf 66526426767385) (lf 9150503900445091135552) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067201) (lf 1130517866685792292) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214846491) (lf 1144039659006836836) (lf 1044925280483475492) (lf 2214846491)) (node (lf 117111478853765) (lf 1008918473160097832) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 8412724216084984234060) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 1130512370872401982) (lf 3244331) (lf 3244331))) (node (node (lf 15503581351) (lf 918836583665713176) (lf 1071965575314260038) (lf 15503581351)) (node (lf 50032947060803) (lf 1026915279752085548) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835915977) (lf 15301689444) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440987) (lf 738665111585325064) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990428) (lf 909828289194442764) (lf 79790579942186610048679940)) (node (lf 29140480991253) (lf 105557411659804) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 17046683700) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200461544) (lf 134700107235348) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1220629) (lf 105559156588555) (lf 7305676349792728727578) (lf 1220629)) (node (lf 106115557105825) (lf 1035951066443415580) (lf 106115557105825) (lf 106115557105825)) (node (lf 6241869853) (lf 126456722931776) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 137999850078246) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919787536) (lf 94560953008152) (lf 1071957877524906022) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 1026943867054456872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474425509) (lf 1026937269984641108) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522875) (lf 138001997561926) (lf 3522875) (lf 3522875))) (node (node (lf 102816082665643) (lf 1008916274136809496) (lf 8191291221909447508030) (lf 102816082665643)) (node (lf 44535388921925) (lf 1144008871808679980) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288167125515646877738) (lf 138001997799494) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 909823890879496200) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548869) (lf 3408249) (lf 8560181037701221892104) (lf 548869)) (node (lf 103915728511141) (lf 139646433181720) (lf 8781650089261079969866) (lf 103915728511141)) (node (lf 114912724033677) (lf 1144019866924613684) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017630382) (lf 1130507969201946632) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1155085) (lf 327691) (lf 7674566191972782178324) (lf 1155085)) (node (lf 11585104751532957909018) (lf 1144016568389681180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972254741) (lf 116560715481146) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 1130496975696117792) (lf 2105589) (lf 2105589))) (node (node (lf 1261025489527668744) (lf 116555346771979) (lf 909828290536620064) (lf 1261025489527668744)) (node (lf 15235326147) (lf 954857684640038952) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 109958277054536) (lf 15101321423) (lf 15101321423)) (node (lf 3522841) (lf 134703329181764) (lf 3522841) (lf 3522841))) (node (node (lf 12013887651) (lf 125351036780568) (lf 8560226092389193351210) (lf 12013887651)) (node (lf 57729796874309) (lf 1116987273641361452) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 1026943867054456922) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 138004682096728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3383707) (lf 7231790286609372577804) (lf 872488965)) (node (lf 7449468967) (lf 17046683672) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 116554273030196) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 1130493675819008012) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 6040223755) (lf 855780696156258324) (lf 81605370723245044590002182)) (node (lf 69823350956091) (lf 13422362652) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728711) (lf 9371981919621785370682) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902529118) (lf 1130534359092019232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269898) (lf 139647305891930) (lf 7674611236765148987428) (lf 1269898)) (node (lf 97926681079912863791333380) (lf 12482723880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 954875277229064268) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309861) (lf 134703329247300) (lf 3309861) (lf 3309861))) (node (node (lf 125355399856260) (lf 112155286732824) (lf 891817192172601406) (lf 125355399856260)) (node (lf 128107132035269) (lf 9371846803936382615596) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498697) (lf 125359358771296) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 6051225685288554807304) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 125351036649483) (lf 7010483400919983849484) (lf 13221601413)) (node (lf 105564995961004) (lf 864785690750451740) (lf 105564995961004) (lf 105564995961004)) (node (lf 8781650092566125297862) (lf 1035951066443415604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007269) (lf 720657312494387220) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 102263910252602) (lf 8560226080294565445652) (lf 10805715085)) (node (lf 1144019871287689390) (lf 116555346771996) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 51133398212635) (lf 9150539929242110165056) (lf 51133398212635) (lf 51133398212635)) (node (lf 1157564758855778496) (lf 1130534359360454692) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 891809494383247398) (lf 6375596059)) (node (lf 125907840311429) (lf 1008922871206674472) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 9371954907919625748556) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440941) (lf 138001460691006) (lf 3440941) (lf 3440941))) (node (node (lf 57727112241161) (lf 102261695397912) (lf 114361558040656) (lf 57727112241161)) (node (lf 58829979607107) (lf 1116987273641672748) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108541542600) (lf 15435907174) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211615) (lf 828753600028393480) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79791760605869320014209030) (lf 116557561364508) (lf 855760900920426508) (lf 79791760605869320014209030)) (node (lf 1387172460461588500) (lf 123151745187868) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 941365585509941392) (lf 864793390150582330) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410180968632) (lf 1130491477735243802) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46731190542357) (lf 12885426187) (lf 96767358730266) (lf 46731190542357)) (node (lf 7121298999747529801888) (lf 1144037459110920220) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6241820749) (lf 136352327729216) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 134701986955306) (lf 3178765) (lf 3178765))) (node (node (lf 15033958561) (lf 109955994845208) (lf 7453376409769309945894) (lf 15033958561)) (node (lf 15503794375) (lf 1035953265466703912) (lf 15503794375) (lf 15503794375)) (node (lf 130307497435301) (lf 1144030862041104468) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 1130534361642156102) (lf 3277119) (lf 3277119))) (node (node (lf 837765199746654346) (lf 1117002666804314136) (lf 891820484265033796) (lf 837765199746654346)) (node (lf 51132458688581) (lf 954865381221548084) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742797) (lf 134705744666728) (lf 7315742797) (lf 7315742797)) (node (lf 3342697) (lf 1071953477465128968) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 999873890375893000) (lf 286739)) (node (lf 130304007577741) (lf 15033171992) (lf 1044957166320730200) (lf 130304007577741)) (node (lf 130305886822541) (lf 1035937872303685684) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 1130517864806744072) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000834017446539126980612) (lf 900814492802809900) (lf 8781370836397368541204) (lf 81000834017446539126980612)) (node (lf 105015911276699) (lf 1008911876090232860) (lf 105015911276699) (lf 105015911276699)) (node (lf 102762974726246480931749908) (lf 1026922976333479994) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007277) (lf 138001058627616) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 1144030862041055243) (lf 7674701306558673305632) (lf 1269787)) (node (lf 14161633475) (lf 1116987273641295912) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1008916274808094792) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 134703731834954) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 864785690750451736) (lf 12349472856) (lf 29140078370853)) (node (lf 57729259970569) (lf 837764095804915756) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 1117015860944044122) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 5460866824533992112136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 9328361479) (lf 666609716570521612) (lf 1409392645)) (node (lf 12819243183) (lf 105557411561500) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 116555346772020) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 138000521592844) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 126453166161972) (lf 101165002588180) (lf 1433739)) (node (lf 11732417495893935505438) (lf 112156226453532) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769429) (lf 139650460008506) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 134702523777060) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15944730714125) (lf 15033171979) (lf 909823892758544420) (lf 15944730714125)) (node (lf 125907571876035) (lf 1008911876090232872) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005126304) (lf 116561923440716) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260711) (lf 134704134553680) (lf 3260711) (lf 3260711))) (node (node (lf 56628003282983) (lf 125351036878872) (lf 891820490707484740) (lf 56628003282983)) (node (lf 1044949476249747652) (lf 9150503889449974857772) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273269289) (lf 9371981940512506298464) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539285) (lf 828750301493461000) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7231862348606289805445) (lf 136348770959384) (lf 828755799320117260) (lf 7231862348606289805445)) (node (lf 105564995944592) (lf 1008900880973791260) (lf 105564995944592) (lf 105564995944592)) (node (lf 101553310987325458780586000) (lf 15301640244) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 1103473178103300116) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 102261695397895) (lf 828750302701420570) (lf 11879456905)) (node (lf 21475368992) (lf 123151745499164) (lf 21475368992) (lf 21475368992)) (node (lf 104576584825608357357961242) (lf 1116998268757950528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 134702523793446) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749209) (lf 1138794) (lf 855785095410728998) (lf 35736342749209)) (node (lf 8412634141899923931268) (lf 1144030862041055272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162274341) (lf 126457528238156) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 1130512371275055172) (lf 3424565) (lf 3424565))) (node (node (lf 58827831877675) (lf 954868679756480536) (lf 1044957171689521246) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 9150593961442522431532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 16643981418) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 8781397851398063046664) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960827576452) (lf 126453166161948) (lf 6272586620770541846548) (lf 109960827576452)) (node (lf 1564857) (lf 426012) (lf 1564857) (lf 1564857)) (node (lf 1728595) (lf 900822186095870010) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 138000521707546) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 1008916277022687304) (lf 1044919782925336602) (lf 46732801122309)) (node (lf 9445602264933327044768) (lf 1117018059967332380) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101305037) (lf 8412634141893413404744) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 1130511270018580522) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 123151744991256) (lf 1044926379995103270) (lf 2617548835)) (node (lf 1646665) (lf 15435874344) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 9150593983432754987092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 1103509465611436106) (lf 3408193) (lf 3408193))) (node (node (lf 24741897609229) (lf 116554273030168) (lf 936856480538820676) (lf 24741897609229)) (node (lf 59928820162629) (lf 12482723892) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 1130484879457419272) (lf 7315497005) (lf 7315497005)) (node (lf 3457387) (lf 101164197281800) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 5682263784414951669772) (lf 1138821)) (node (lf 8707709976289488486540) (lf 15301640216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 954875276826345524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 1103509461182251016) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 11543085067) (lf 738671708655091732) (lf 918813498284261508)) (node (lf 9224227824150619963546) (lf 12885426204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510330671253) (lf 1116994970223067194) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 1130514567882424352) (lf 1941693) (lf 1941693))) (node (node (lf 50029725442067) (lf 126453166162010) (lf 7674728328156437577760) (lf 50029725442067)) (node (lf 55531042021443) (lf 125351036878888) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 8486529204579442917448) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 16443113560) (lf 3440925) (lf 3440925))) (node (node (lf 55528894275589) (lf 94564040146968) (lf 1044939578966605886) (lf 55528894275589)) (node (lf 57730333745161) (lf 8412580083304722071596) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143297191) (lf 126450951569498) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 5682263782215928414216) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 94567328481304) (lf 6051225687487578062860) (lf 4630683653)) (node (lf 16040452267) (lf 123151745089564) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 123151745499188) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 1130512367516958732) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 139646432870411) (lf 8560145015501272629268) (lf 1187857)) (node (lf 106115691405487) (lf 112157300195356) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426865689) (lf 109964048269376) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445881521099197104318) (lf 1103490771363348516) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164982626875818004) (lf 125353654567012) (lf 1071953479344177188) (lf 10478164982626875818004)) (node (lf 117111747322053) (lf 109958276907048) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 112157300310092) (lf 6913040483) (lf 6913040483)) (node (lf 3424553) (lf 138003608961118) (lf 3424553) (lf 3424553))) (node (node (lf 10847144907794660253702) (lf 136347495333912) (lf 1044942878038360132) (lf 10847144907794660253702)) (node (lf 1044949476249747592) (lf 954857686116761644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500509225) (lf 136354475212896) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277145) (lf 6272631650169745866760) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 3489890315) (lf 1044931879969292300) (lf 1122313)) (node (lf 3557187603) (lf 11543085084) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 1144040757645852724) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583272) (lf 134702523645972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14027202705) (lf 12483387450) (lf 6272640667264605274138) (lf 14027202705)) (node (lf 106115691323553) (lf 737308) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810525) (lf 1008911876761583680) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1130512369261789222) (lf 3514795) (lf 3514795))) (node (node (lf 35736342700049) (lf 16644137080) (lf 936849888703545382) (lf 35736342700049)) (node (lf 1630279) (lf 7114276904) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1144026463994724428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 1103509465208782916) (lf 3359035) (lf 3359035))) (node (node (lf 90067113590792198824411146) (lf 12885426200) (lf 882809986475393086) (lf 90067113590792198824411146)) (node (lf 113263389532298) (lf 9371972904725949218860) (lf 113263389532298) (lf 113263389532298)) (node (lf 61030076604459) (lf 137998105485324) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 101166882029576) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 139646432673803) (lf 8781343814799604269076) (lf 106507)) (node (lf 1564839) (lf 900822184887795740) (lf 1564839) (lf 1564839)) (node (lf 14295916739) (lf 8265060181606887161914) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 1130514567479771162) (lf 1007725) (lf 1007725))) (node (node (lf 14228299908) (lf 112159514902604) (lf 828753601639006240) (lf 14228299908)) (node (lf 5033730115) (lf 1144040757645852700) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 9371864833728054919240) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 138000118513706) (lf 3293455) (lf 3293455))) (node (node (lf 6644129827) (lf 229400) (lf 96768432472106) (lf 6644129827)) (node (lf 40136939708425) (lf 17046683688) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 9150611997831264501844) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 134704133767248) (lf 3522881) (lf 3522881))) (node (node (lf 1351139264859291684) (lf 116555346771992) (lf 1071964470836396100) (lf 1351139264859291684)) (node (lf 114912724082885) (lf 954868679756480564) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1130491476527284232) (lf 15906480301) (lf 15906480301)) (node (lf 3285391) (lf 7305793433487435923464) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3506547) (lf 8781532959386884407304) (lf 90117)) (node (lf 97318390292621) (lf 7114276888) (lf 1044943972181147718) (lf 97318390292621)) (node (lf 121509793849485) (lf 105560230330420) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773452495) (lf 138000521560072) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 125353654517800) (lf 7010483405318030360596) (lf 1269899)) (node (lf 34638576050203) (lf 102261695397916) (lf 34638576050203) (lf 34638576050203)) (node (lf 51132995624981) (lf 9371864826031473524794) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056429) (lf 1103472079396962336) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233365) (lf 13691347020) (lf 882802294725836832) (lf 48930482233365)) (node (lf 13356277955) (lf 1144050653250650140) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 9150539933640156676168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326229) (lf 12349472885) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 102258474024984) (lf 1071957877793341482) (lf 11476983971)) (node (lf 48933166964745) (lf 1008900880973856812) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 1144030862041235540) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 134705073340504) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3506557) (lf 792714907673067532) (lf 1597603)) (node (lf 4228243499) (lf 868376) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 13690830900) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1130488178260787212) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 105562444922932) (lf 828755799856988180) (lf 385035)) (node (lf 12953559213) (lf 1008916274136809500) (lf 12953559213) (lf 12953559213)) (node (lf 1098999269653250196) (lf 125356808634426) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975227967) (lf 1103503965234642976) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85232590831888008332066826) (lf 1138778) (lf 792724804888477732) (lf 85232590831888008332066826)) (node (lf 46734412128261) (lf 1008908577555300392) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212065) (lf 13422641224) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 134706147754094) (lf 3244321) (lf 3244321))) (node (node (lf 94569074278532) (lf 1144008871808172056) (lf 130853695766616) (lf 94569074278532)) (node (lf 128107132035271) (lf 900814489514475564) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071983720075411622) (lf 16643981402) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244369) (lf 666607517547266056) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 116557561364504) (lf 693631314334793740) (lf 13221568645)) (node (lf 106114751783085) (lf 139646432772124) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 136347495645236) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 1044912087619141644) (lf 958549) (lf 958549))) (node (node (lf 5435957257) (lf 918836587893719098) (lf 8560181044298291658772) (lf 5435957257)) (node (lf 17114325179) (lf 1008922871206674460) (lf 17114325179) (lf 17114325179)) (node (lf 12691792317210304249880) (lf 954868680159297600) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018081) (lf 134701180977188) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228128799) (lf 126453166194790) (lf 8781695104366632828964) (lf 4228128799)) (node (lf 125907571875973) (lf 13690830888) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1008918473831350348) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 1130514569895690302) (lf 3260715) (lf 3260715))) (node (node (lf 126455515504802) (lf 954865381221548056) (lf 936859785516154954) (lf 126455515504802)) (node (lf 58829040083011) (lf 1035922479141044268) (lf 58829040083011) (lf 58829040083011)) (node (lf 136904835899593) (lf 1144039658134257764) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490139) (lf 8781388844198808289288) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760533807327459983364) (lf 105557411463179) (lf 936849886958714892) (lf 79791760533807327459983364)) (node (lf 1387172460461703204) (lf 112155286732828) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085524113) (lf 1144050653250650164) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410180968632) (lf 1103509461987557396) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46730922074131) (lf 1008911878976176192) (lf 7453250302382673575962) (lf 46730922074131)) (node (lf 106115288670369) (lf 123152416636956) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321749) (lf 9371981922920320254016) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 1130525563401519142) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454609) (lf 3489890328) (lf 855775194571587622) (lf 123708011454609)) (node (lf 13490512067) (lf 15033172008) (lf 13490512067) (lf 13490512067)) (node (lf 125909316706469) (lf 116555346821204) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 1130525565549002822) (lf 3162431) (lf 3162431))) (node (node (lf 102815948431523) (lf 1026930672914726936) (lf 999903577189843006) (lf 102815948431523)) (node (lf 51132727140427) (lf 136350985551916) (lf 51132727140427) (lf 51132727140427)) (node (lf 109412288176132714901618730) (lf 138002266234954) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539301) (lf 96766150770696) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 8781541966586139164680) (lf 155655)) (node (lf 97318390243469) (lf 1026943867054456856) (lf 8781695125257353756746) (lf 97318390243469)) (node (lf 121510062301325) (lf 954873077803057204) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407076245678) (lf 1130511267736879112) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 1138728) (lf 720657310145576980) (lf 42334217805837)) (node (lf 11585104751532957843482) (lf 900825483422728220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 102762974726248130400632900) (lf 9150539925943575281722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105581) (lf 96767761621024) (lf 2105581) (lf 2105581))) (node (node (lf 1261056276323049492) (lf 116557561544788) (lf 936849888300892192) (lf 1261056276323049492)) (node (lf 13624729795) (lf 1008900880973791272) (lf 13624729795) (lf 13624729795)) (node (lf 17114603743) (lf 13422510152) (lf 17114603743) (lf 17114603743)) (node (lf 3162395) (lf 138001864065092) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 327704) (lf 1044928579018358826) (lf 15235113123)) (node (lf 44535120437257) (lf 1144008871808237612) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643239) (lf 1035951066443415642) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 1130534363252768862) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 7305577262904345001996) (lf 1409359877)) (node (lf 7449600047) (lf 1144050653250650136) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1008922871206674484) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 1130494775330652172) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 9328869428) (lf 96766956077076) (lf 1187979)) (node (lf 69823350956079) (lf 1117002666804314140) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827015) (lf 12483117114) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529086) (lf 134701986906148) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12483518602) (lf 1026943867054456843) (lf 101166882258980) (lf 12483518602)) (node (lf 97926681115941660810297348) (lf 1116994970222805032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 8265096220299510841420) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 134703463465030) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 116553870114840) (lf 936853188446388286) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 7822338316140471222316) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498665) (lf 9371972933313251541088) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 6125012661583527231496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 9329000472) (lf 720652912099065868) (lf 11074183301)) (node (lf 97318457409680) (lf 918828887084204060) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 15033172020) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 1130491477332590612) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 1008908580441292858) (lf 1044916484390453268) (lf 11879456909)) (node (lf 1581121) (lf 14227767324) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 9371900858127027437632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 1130496976098770982) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1144040757645852683) (lf 96768164036646) (lf 6375858207)) (node (lf 125908377182341) (lf 116555346772008) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 125358016593996) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1130525565012131902) (lf 3457325) (lf 3457325))) (node (node (lf 57727112224777) (lf 12482723864) (lf 1044949475108126800) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 8412724198492798189612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1144040757645885542) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277151) (lf 7010510420318724866056) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110510650499205) (lf 6040027147) (lf 7674737324360576057356) (lf 110510650499205)) (node (lf 12416606375) (lf 125351036878876) (lf 12416606375) (lf 12416606375)) (node (lf 1008921229322190992) (lf 105565599039546) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 1130493676758532122) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 1116998270033264704) (lf 101165405241370) (lf 46732801155093)) (node (lf 9445602264933595545776) (lf 1035953265466703900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6241820701) (lf 139650862661696) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 138000521838634) (lf 3195149) (lf 3195149))) (node (node (lf 123158188531856) (lf 112155286536216) (lf 8560199068592405823526) (lf 123158188531856)) (node (lf 15503777987) (lf 15301640232) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 8412724220483030745172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309887) (lf 1130517869235929162) (lf 3309887) (lf 3309887))) (node (node (lf 837764100167843978) (lf 1144024264971190296) (lf 8560181070686570725444) (lf 837764100167843978)) (node (lf 59928551710789) (lf 102260621656116) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742765) (lf 138004682154094) (lf 7315742765) (lf 7315742765)) (node (lf 3359083) (lf 882806691161735176) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 1044909887320686600) (lf 548883)) (node (lf 6936768500368374268044) (lf 1117015860944044056) (lf 1071984262045827160) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 13422362676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007735) (lf 134699301928968) (lf 1007735) (lf 1007735))) (node (node (lf 112711552868493) (lf 1008900883859898412) (lf 792723704303091732) (lf 112711552868493)) (node (lf 105015911211163) (lf 1026926274868150300) (lf 105015911211163) (lf 105015911211163)) (node (lf 102762974726248130400518164) (lf 1035930175722438714) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007261) (lf 1130507970812559392) (lf 2007261) (lf 2007261))) (node (node (lf 32437673631771) (lf 123151745499147) (lf 855771896036704288) (lf 32437673631771)) (node (lf 15235375299) (lf 105557411659816) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 123158724870216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 138002266718282) (lf 3293467) (lf 3293467))) (node (node (lf 55528357437477) (lf 900814488306286616) (lf 127555698294888) (lf 55528357437477)) (node (lf 57730333810761) (lf 102266124582956) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526599) (lf 1144037459110920282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 6124949611188743929864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 9328361496) (lf 8191020978444014092300) (lf 2483134469)) (node (lf 16040468655) (lf 109955994943516) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 14227767348) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 134702523580428) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 425995) (lf 1044936278552674324) (lf 1695883)) (node (lf 11732696719620923834398) (lf 1008918473160097820) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332287332377) (lf 9372062984415078187066) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118554334) (lf 138001058660388) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 51129237069837) (lf 15033524320) (lf 936845490522816548) (lf 51129237069837)) (node (lf 117111747289283) (lf 1026926274868150312) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564843680) (lf 9150539935839179931724) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309863) (lf 138002669437008) (lf 3309863) (lf 3309863))) (node (node (lf 10846892702916925472774) (lf 126450682724376) (lf 909834889216999492) (lf 10846892702916925472774)) (node (lf 936859236700815496) (lf 9371864818334892130348) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738633) (lf 15033253984) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178841) (lf 7010483398720960593928) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 139646432641035) (lf 101166882062348) (lf 73735)) (node (lf 1466419) (lf 1026915279751708700) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1117018059967332404) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 134701986775060) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 102261695397899) (lf 7010483408616565243930) (lf 14026940553)) (node (lf 106115691421873) (lf 125351037190172) (lf 106115691421873) (lf 106115691421873)) (node (lf 104576584825608357357895706) (lf 1144019866924826688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 138001058676774) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732825) (lf 136348770959466) (lf 882806693175001126) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 123151745499176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 9371981929517390020684) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 134703328460868) (lf 3473717) (lf 3473717))) (node (node (lf 32438747488291) (lf 1008911876090232856) (lf 1071984267011932264) (lf 32438747488291)) (node (lf 113263389532354) (lf 9371954890327439704108) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030211084331) (lf 17046683754) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 792727002032717832) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13422895236) (lf 229387) (lf 828747003763834900) (lf 13422895236)) (node (lf 1515687) (lf 136347495333916) (lf 1515687) (lf 1515687)) (node (lf 6107603027) (lf 8486403096093294919738) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 138001058578458) (lf 1007675) (lf 1007675))) (node (node (lf 83418980732527781374738436) (lf 13422911560) (lf 792723705108398112) (lf 83418980732527781374738436)) (node (lf 9445602263833815416992) (lf 1144039658134208540) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14832804045) (lf 918844282260521032) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 1130512369530224682) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 125351036682264) (lf 8781695105466144456742) (lf 2885984291)) (node (lf 44535120453701) (lf 868392) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 9371954912317672259668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 1130531063375659082) (lf 3440961) (lf 3440961))) (node (node (lf 59926403964965) (lf 1008922871206674456) (lf 8560226106682844512324) (lf 59926403964965)) (node (lf 44535388872717) (lf 1116994970222805044) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 1103466580228128776) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3506539) (lf 1044936277747367944) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 5903624713299868942348) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1144039658134208536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 112156226453556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007715) (lf 1130531058946473992) (lf 1007715) (lf 1007715))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 792724803814735892) (lf 7527046280383705464964)) (node (lf 9224218816401005428890) (lf 1144019866924613660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1098999269653364932) (lf 1144016568389943354) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 1103496268653133856) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 7114276875) (lf 8781532972581023940640) (lf 50031738724379)) (node (lf 46734412161093) (lf 426024) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 125357748158536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 16845766744) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 1008900880973791256) (lf 936856486444400708) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 105564659515436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1071984270166999238) (lf 15435874394) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3244363) (lf 5903624711100845686792) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 9328558104) (lf 6272586616372495335436) (lf 4630814725)) (node (lf 12819226791) (lf 125351036780572) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 125351037190196) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 1130514566540247052) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 139647305891892) (lf 7453367392674450538516) (lf 1140957193)) (node (lf 140200686117051) (lf 13690830876) (lf 140200686117051) (lf 140200686117051)) (node (lf 66526963769417) (lf 9150485886046581620800) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555359906676926) (lf 1130512369127571492) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164982626875817996) (lf 15301640203) (lf 1044936279626416164) (lf 10478164982626875817996)) (node (lf 125907840344261) (lf 13422362664) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 13690945612) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 134705745166440) (lf 3457321) (lf 3457321))) (node (node (lf 10847144907794593103878) (lf 139646432870424) (lf 936857586492899398) (lf 10847144907794593103878)) (node (lf 1044949476249731208) (lf 116559775957036) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282128667113555558440) (lf 139653010145376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342681) (lf 792723703497785352) (lf 3342681) (lf 3342681)))) (node (node (node (lf 22541666230281) (lf 9328558108) (lf 855785093665898508) (lf 22541666230281)) (node (lf 1532083) (lf 1116987273641295900) (lf 1532083) (lf 1532083)) (node (lf 123709085573321) (lf 868404) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 138001058529300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 828753601236353050) (lf 1812111379)) (node (lf 141300197744817) (lf 136347495645212) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321755) (lf 123158187999296) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 1130514568285077542) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 17046683659) (lf 101166210547750) (lf 53330676293657)) (node (lf 12027628456416746422278) (lf 737320) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304034852) (lf 136353133035596) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391803) (lf 1130534361507938372) (lf 3391803) (lf 3391803))) (node (node (lf 90068884478223274941366282) (lf 1144019866924613656) (lf 7674737351848366751806) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 126455380754476) (lf 112163810721930) (lf 112163810721930)) (node (lf 58830516477995) (lf 137999716098084) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 855780695350951944) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 94567328481320) (lf 6125039689778361270292) (lf 221195)) (node (lf 104465954128038) (lf 918836583665713180) (lf 104465954128038) (lf 104465954128038)) (node (lf 1728707) (lf 8486421110491804434490) (lf 1728707) (lf 1728707)) (node (lf 1007709) (lf 1130517866014703642) (lf 1007709) (lf 1007709))) (node (node (lf 1736853) (lf 1008918476045942860) (lf 7010510433512864399392) (lf 1736853)) (node (lf 5033746499) (lf 868380) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 954873078205808712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 1130525563669954602) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 136347495137304) (lf 1044931881982558250) (lf 11208532131)) (node (lf 48933703852103) (lf 864785690750517292) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 126458065109076) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 1103503968455868496) (lf 3547567) (lf 3547567))) (node (node (lf 11068532857727317475340) (lf 14227767320) (lf 8560199086184591867974) (lf 11068532857727317475340)) (node (lf 121510062301387) (lf 105559156588596) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 1130493675550572552) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 7453367386077380771848) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7674737322161552801800) (lf 155653)) (node (lf 95119232770189) (lf 737304) (lf 8560226109981379395658) (lf 95119232770189)) (node (lf 130305886871693) (lf 12885426228) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 134702523547656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1400971) (lf 126453166161960) (lf 7305631310497920057364) (lf 1400971)) (node (lf 32439015923739) (lf 12482723868) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133264076869) (lf 954865381624414266) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056413) (lf 1130493677161185312) (lf 2056413) (lf 2056413))) (node (node (lf 48929945329673) (lf 116554273030155) (lf 882806692772347936) (lf 48929945329673)) (node (lf 13624713411) (lf 94561490010152) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932668928030) (lf 9371900862525073948744) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408153) (lf 16443179184) (lf 3408153) (lf 3408153))) (node (node (lf 12013854883) (lf 105557411561496) (lf 7674728333653995716650) (lf 12013854883)) (node (lf 57729259986953) (lf 94565113954348) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214755541699262988326) (lf 136353669906516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293509) (lf 138003608223832) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106663500660868) (lf 3539325) (lf 828743704692031500) (lf 106663500660868)) (node (lf 7449468971) (lf 139646433312792) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 1117004865827602484) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130491476795719692) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 116553870114827) (lf 765693306419363860) (lf 385055)) (node (lf 105565801365676) (lf 1026930672914726940) (lf 105565801365676) (lf 105565801365676)) (node (lf 14967005383) (lf 1035930175990972474) (lf 14967005383) (lf 14967005383)) (node (lf 69826975096895) (lf 1130525562998865952) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85232590957989897477251082) (lf 136348770959450) (lf 828753601907441700) (lf 85232590957989897477251082)) (node (lf 55531042021381) (lf 1026922976333217832) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 136352864600136) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 138004682637422) (lf 3277089) (lf 3277089))) (node (node (lf 125355869642914) (lf 102258474123288) (lf 1071984266475061352) (lf 125355869642914)) (node (lf 114912455614601) (lf 900814490588217388) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 17046683738) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 8559955857719852957704) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 6039994379) (lf 6272613637970259607564) (lf 10000375941)) (node (lf 106114751766673) (lf 94561490010140) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 139646433181748) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 1130534357749841932) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 954865381221548043) (lf 7674755343157132083220) (lf 5436088337)) (node (lf 140200551866543) (lf 1026937269984591900) (lf 140200551866543) (lf 140200551866543)) (node (lf 12691900403601361141784) (lf 8412670166292385923136) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249018049) (lf 1130525563267301412) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375612447) (lf 15435874315) (lf 828755801064947750) (lf 6375612447)) (node (lf 125908377247941) (lf 1117004865827602472) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 123158993305676) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 1130517868430622782) (lf 3309867) (lf 3309867))) (node (node (lf 22542605918217) (lf 102260621656088) (lf 111063023157322) (lf 22542605918217)) (node (lf 58829979623499) (lf 94565114265644) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 136354743648356) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539291) (lf 6272640657369000624136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 105562444922908) (lf 101164465717260) (lf 79791760605864921497911300)) (node (lf 1387172460461703188) (lf 116553870114844) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322191048) (lf 7822284280641524072506) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200461496) (lf 1130531059751780372) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 29139004465171) (lf 1026926277485690944) (lf 7674611231267590848538) (lf 29139004465171)) (node (lf 141300197695665) (lf 15033171996) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 12885770304) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 1130531060959739942) (lf 3293449) (lf 3293449))) (node (node (lf 12886220944) (lf 102258473926680) (lf 7674728331454972461094) (lf 12886220944)) (node (lf 13893181639) (lf 1117015860944044072) (lf 13893181639) (lf 13893181639)) (node (lf 130307766132933) (lf 14227816532) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211583) (lf 1103509465343000646) (lf 3211583) (lf 3211583))) (node (node (lf 6862972516324592599178) (lf 109958276907032) (lf 1044939574134636606) (lf 6862972516324592599178)) (node (lf 59928820162635) (lf 139649520484396) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 138002668888144) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 999895883427069960) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 936823495189987336) (lf 286731)) (node (lf 130304007577765) (lf 1035951066443415576) (lf 1044949469739286608) (lf 130304007577765)) (node (lf 130306155323533) (lf 1008916274136809524) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017433774) (lf 1130512367248523272) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 8191075026037589147668) (lf 80999653353768227677749252)) (node (lf 11585104749883086422042) (lf 954868679756480540) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 102762974726248130400632852) (lf 9371900854828492554298) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105565) (lf 138000521756704) (lf 2105565) (lf 2105565))) (node (node (lf 1261056276323049480) (lf 14227767307) (lf 101165807894560) (lf 1261056276323049480)) (node (lf 14161600707) (lf 94565113888808) (lf 14161600707) (lf 14161600707)) (node (lf 17114587343) (lf 1144024264971337800) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 134703463399494) (lf 3195163) (lf 3195163))) (node (node (lf 8338730055520019054755) (lf 139646432772120) (lf 107764488994884) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 7527109346167288709164) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777095) (lf 123152416637018) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 1103512766159634536) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 7453151215494289850380) (lf 2483101701)) (node (lf 11879702699) (lf 94560953106460) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1026937269984591924) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 1130496974353940492) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 123154631229492) (lf 1044931880506163220) (lf 1433745)) (node (lf 69823350956063) (lf 1144024264971190300) (lf 69823350956063) (lf 69823350956063)) (node (lf 14899888326) (lf 1144016568390074426) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544902398014) (lf 96768030105636) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 1026943869671735392) (lf 882802294994272292) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 1144016568389681192) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013431976714698912) (lf 8412670172889455689804) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211559) (lf 138001998348358) (lf 3211559) (lf 3211559))) (node (node (lf 125355869642884) (lf 6040223768) (lf 104465953390654) (lf 125355869642884)) (node (lf 128106595131529) (lf 918828888023990316) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 1035951066711900256) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 6051252706886319079432) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 196619) (lf 8781370831999322030092) (lf 13221666949)) (node (lf 864788446912544912) (lf 954857684640038940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750412361) (lf 1117015860944044084) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 1103472078591655956) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 1026922978950807610) (lf 1071938082557329428) (lf 14026940557)) (node (lf 21475369022) (lf 1117009263874179100) (lf 21475369022) (lf 21475369022)) (node (lf 50033349713947) (lf 1008911876090445888) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 134701986922534) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144040758518464614) (lf 999895885440335910) (lf 1318945)) (node (lf 8412670172896167502018) (lf 14227767336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930430971973) (lf 9150611993433217990732) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 1130531062570352702) (lf 3375413) (lf 3375413))) (node (node (lf 1333122667058069512) (lf 1116994970222805016) (lf 127555697705048) (lf 1333122667058069512)) (node (lf 99740291179273090748661770) (lf 1008900881645305900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 136354877866086) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9664798852) (lf 9328869404) (lf 1044912086343942156) (lf 9664798852)) (node (lf 1515699) (lf 126450682724380) (lf 1515699) (lf 1515699)) (node (lf 1008921229322158224) (lf 9150449853951027707962) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 1130494776270176282) (lf 1040507) (lf 1040507))) (node (node (lf 46731190509573) (lf 1144019866924613643) (lf 1044936278955327514) (lf 46731190509573)) (node (lf 9445602264933595545760) (lf 125351439925276) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6241755165) (lf 7822338331533634011208) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 138001058709546) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531856) (lf 116553869918232) (lf 8781559997477323096102) (lf 123158188531856)) (node (lf 15503843527) (lf 1117018059967332392) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041039229092) (lf 8486511196778003169364) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 138002265997386) (lf 3350935) (lf 3350935))) (node (node (lf 837765199679471754) (lf 1008918473160097816) (lf 7674755369545411149892) (lf 837765199679471754)) (node (lf 42336231399437) (lf 1035930175722176564) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1130480481410842632) (lf 7315693645) (lf 7315693645)) (node (lf 3391851) (lf 891813890416492552) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 1071931485487562760) (lf 548899)) (node (lf 8707709976289488486564) (lf 1144037459110920216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1117002666804314164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 137997836812296) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 1026915282369413164) (lf 828752501322055700) (lf 112711552835717)) (node (lf 9224227824150620029098) (lf 1035933474257109020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510330785989) (lf 102261695660090) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007229) (lf 1103490771094913056) (lf 2007229) (lf 2007229))) (node (node (lf 50029859676187) (lf 123154631229530) (lf 8191210140623480274976) (lf 50029859676187)) (node (lf 8338874188302428700867) (lf 116553870114856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 9150593976835685220424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 134704134488144) (lf 3375389) (lf 3375389))) (node (node (lf 55528894308389) (lf 918828887084204056) (lf 130854233178222) (lf 55528894308389)) (node (lf 48933703852041) (lf 9150422824656682041388) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 125351439925338) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408201) (lf 792710509358055432) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 2684551179) (lf 8559955859918876213260) (lf 4630618117)) (node (lf 11745452199) (lf 112155286634524) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1117009263874179124) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 138001058463756) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 1138740) (lf 1071957876316946452) (lf 1695919)) (node (lf 11732696719070832476190) (lf 1026932871938015260) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66526426865737) (lf 7822320312737077985344) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153061709118554302) (lf 1130507971080994852) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 18143888187405) (lf 1117015862219309152) (lf 96768029818916) (lf 18143888187405)) (node (lf 125907840311491) (lf 12885426216) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214430625952) (lf 9371900864724097204300) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3326247) (lf 16443179096) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 7113965592) (lf 936856486981271620) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 954857685043019820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738601) (lf 1117015860944126048) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211609) (lf 7674566185375712411656) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 9328459804) (lf 891809492638416908) (lf 319495)) (node (lf 3959857203) (lf 1035922479140667420) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502292496) (lf 1144039658134208564) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528440295513) (lf 96766956363796) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879587985) (lf 102263910383674) (lf 7674566195271317061658) (lf 11879587985)) (node (lf 106115691389105) (lf 126450683035676) (lf 106115691389105) (lf 106115691389105)) (node (lf 104576584816600607743361050) (lf 8412724209487914467392) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 1130507971215212582) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 16643981319) (lf 891813892429758502) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 125351037190184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280612) (lf 13691076684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 138001863344196) (lf 3506485) (lf 3506485))) (node (node (lf 58827831894059) (lf 1026926274868150296) (lf 7305793463174249873470) (lf 58827831894059)) (node (lf 927853687049044106) (lf 125355869110316) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930564976683) (lf 1144050653250650218) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13422952585) (lf 1138716) (lf 7010456383720266088468) (lf 13422952585)) (node (lf 1564851) (lf 139646432870428) (lf 1564851) (lf 1564851)) (node (lf 5704933395) (lf 109963645616186) (lf 5704933395) (lf 5704933395)) (node (lf 2089211) (lf 1130507970409906202) (lf 2089211) (lf 2089211))) (node (node (lf 83418980840614172431630340) (lf 954875280517398604) (lf 828752502127362080) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 126450951569436) (lf 1597507) (lf 1597507)) (node (lf 123160135106764) (lf 112163608428616) (lf 123160135106764) (lf 123160135106764)) (node (lf 3244303) (lf 1130514568553513002) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 126450682527768) (lf 101166882308138) (lf 2886000675)) (node (lf 48933166964805) (lf 136347495776296) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 1026937270387376212) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 1071967769841221706) (lf 3473729) (lf 3473729))) (node (node (lf 59926403915789) (lf 1026937269984591896) (lf 8781587035567761784900) (lf 59926403915789)) (node (lf 59928820162573) (lf 1144016568389681204) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 1130488177992351752) (lf 15906676941) (lf 15906676941)) (node (lf 3539307) (lf 1071957875511640072) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 6051198665889813790732) (lf 1597573)) (node (lf 8707709976289488437388) (lf 126450951569432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1008918473160097844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 1130534357481406472) (lf 1007699) (lf 1007699))) (node (node (lf 918828891648401546) (lf 1116987274916986924) (lf 828753600833699860) (lf 918828891648401546)) (node (lf 9224227823600260169882) (lf 918844280247222300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1098999269653364884) (lf 123157785346106) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445858999802391134396) (lf 936836691678330912) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 50031738740763) (lf 9329000538) (lf 7674755349754201849888) (lf 50031738740763)) (node (lf 55530505183301) (lf 136347495333928) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 9150611991234194735176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 138003608895582) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 1026915279751708696) (lf 107763951403076) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 9150449846254446313516) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999206) (lf 1144040757645852762) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342667) (lf 792714907404632072) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 102263909990424) (lf 828747003226963980) (lf 9463472261)) (node (lf 16040452263) (lf 7113867292) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 126450683035700) (lf 13893198023) (lf 13893198023)) (node (lf 1126034062429536434) (lf 936825696159399948) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 7674728321559367811092) (lf 2214731789)) (node (lf 17114341567) (lf 1117004865827602460) (lf 17114341567) (lf 17114341567)) (node (lf 53332287234073) (lf 7822338327135587500096) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067257) (lf 1130514568150859812) (lf 17249067257) (lf 17249067257))) (node (node (lf 10478164980977407000588) (lf 15301959780) (lf 855774095059959844) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 1117002666804314152) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 1117004865827717196) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 138004682702958) (lf 3162411) (lf 3162411))) (node (node (lf 11745419427) (lf 864793387331960856) (lf 108863999901766) (lf 11745419427)) (node (lf 1663051) (lf 9150539918246993887276) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 9372063005305799114848) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 828752500516749320) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 102258473926663) (lf 882806691430170636) (lf 40134926016521)) (node (lf 1466531) (lf 1144008871808172060) (lf 1466531) (lf 1466531)) (node (lf 123709085556937) (lf 139646433312820) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988130267224) (lf 1103489670777962516) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3422773267) (lf 1144016569262653498) (lf 828755800259641370) (lf 3422773267)) (node (lf 106115557171377) (lf 139646433181724) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241869909) (lf 9371954901322555981888) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 1130517866820010022) (lf 3178761) (lf 3178761))) (node (node (lf 87045020344130017658339344) (lf 17046790270) (lf 999900283486847014) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 136347495645224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132963) (lf 139651667968076) (lf 130307766132963) (lf 130307766132963)) (node (lf 3440955) (lf 1130514570432561222) (lf 3440955) (lf 3440955))) (node (node (lf 90068884532267570048622602) (lf 954873077803057176) (lf 891817185730150462) (lf 90068884532267570048622602)) (node (lf 113263322349706) (lf 11543593004) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288176133265261609034) (lf 16845766773) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 882802293115224072) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 9328558120) (lf 6272613642368306118676) (lf 352267)) (node (lf 16711688377) (lf 954865381221548060) (lf 16711688377) (lf 16711688377)) (node (lf 1744981) (lf 918836585679126586) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 137999044771866) (lf 893021) (lf 893021))) (node (node (lf 14228299908) (lf 1035940073810214988) (lf 828755800662294560) (lf 14228299908)) (node (lf 5570617411) (lf 139646433312796) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034719) (lf 8265096218100487585864) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195157) (lf 1103509463463952426) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 139646432673816) (lf 891813892698193962) (lf 11476967587)) (node (lf 57729796874311) (lf 900814488306352172) (lf 57729796874311) (lf 57729796874311)) (node (lf 56631493189671) (lf 9371981933915436531796) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 1130525566220091472) (lf 3178821) (lf 3178821))) (node (node (lf 1351139264859242508) (lf 1117009263874179096) (lf 8781560015069509140550) (lf 1351139264859242508)) (node (lf 130306155323595) (lf 1008911876090232884) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324327) (lf 1130494775062216712) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 891787498916200456) (lf 286725)) (node (lf 103915460059277) (lf 136347495645208) (lf 1044946171204403274) (lf 103915460059277)) (node (lf 130306155323589) (lf 1116998268757737524) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630414) (lf 138001058430984) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1663115) (lf 9329000488) (lf 7453205263087864905748) (lf 1663115)) (node (lf 11585104751532957909034) (lf 1116994970222805020) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133264076821) (lf 954865382698156090) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056381) (lf 1130494776672829472) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233353) (lf 116557561413716) (lf 891813892027105312) (lf 48930482233353)) (node (lf 14161584323) (lf 864785690750451752) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382577569822) (lf 1008916274136957000) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424537) (lf 138001461411902) (lf 3424537) (lf 3424537))) (node (node (lf 15235080355) (lf 123151745089560) (lf 882798991359115306) (lf 15235080355)) (node (lf 48933703852101) (lf 11543150636) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777123) (lf 139652204838996) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342661) (lf 134705744511064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3359103) (lf 7010429357724455305228) (lf 1089541)) (node (lf 4228243495) (lf 16643981336) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 1144026463994478644) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1103472078054785036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647215) (lf 116557561364532) (lf 101166882127892) (lf 647215)) (node (lf 1564735) (lf 1035937872303685660) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 126456320278586) (lf 1827027) (lf 1827027)) (node (lf 69826438225983) (lf 1103509462792863776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 139646433181707) (lf 8781397866791225835556) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 102261695397928) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 139651399532616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 138001461477438) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 105557411659800) (lf 882809992917844030) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 109962706092076) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755045) (lf 1144050653250650202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 8781316786604770230280) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 123154631229464) (lf 828750301761896460) (lf 11074117765)) (node (lf 864788446912544912) (lf 837764092583575580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 1026943867054456884) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 1130488178797658132) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 102260621656075) (lf 936830092259754004) (lf 9731940489)) (node (lf 17114325167) (lf 1035944469373550620) (lf 17114325167) (lf 17114325167)) (node (lf 12691900407449987383320) (lf 116561118134336) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17248821441) (lf 1103509463061299236) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 15436177510) (lf 101166882275366) (lf 4228112411)) (node (lf 117111747289221) (lf 116554273030184) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 9150593979034708475980) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 134702925807678) (lf 3391789) (lf 3391789))) (node (node (lf 57727112241189) (lf 1026922976333217816) (lf 1044946176573243466) (lf 57727112241189)) (node (lf 58829979639883) (lf 11543461932) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 139653278580836) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162463) (lf 792724803009429512) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605869319544422404) (lf 116553869918219) (lf 1044936278015803404) (lf 79791760605869319544422404)) (node (lf 11363716796102272647188) (lf 6040223772) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8265082710607389065360) (lf 864793389076840506) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905574121656) (lf 1130534358286712852) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 29139004497941) (lf 1035933476740448320) (lf 909823892087455770) (lf 29139004497941)) (node (lf 141300197630113) (lf 1117015860944044060) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321693) (lf 1116998268758081600) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 1130534359494672422) (lf 3326217) (lf 3326217))) (node (node (lf 15033704592) (lf 105557411463192) (lf 882796792335859750) (lf 15033704592)) (node (lf 127007486189767) (lf 1144037459110920232) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 1117009263874228308) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 1130531063107223622) (lf 3244351) (lf 3244351))) (node (node (lf 783720904639398026) (lf 13422362648) (lf 7674737355146901635140) (lf 783720904639398026)) (node (lf 44535388921869) (lf 864793387331960884) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 138003608412254) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 1044931879700856840) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 8560226073697495678984) (lf 548875)) (node (lf 103915728511117) (lf 123152416636952) (lf 8781695128555888640080) (lf 103915728511117)) (node (lf 121509793800333) (lf 1026930672914726964) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712428351662) (lf 1130514566271811592) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000833945388945089052676) (lf 139647305891880) (lf 8560009907512451268628) (lf 81000833945388945089052676)) (node (lf 103916399583387) (lf 105559156588572) (lf 103916399583387) (lf 103916399583387)) (node (lf 102762974708232082422267924) (lf 1008908577555562554) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105533) (lf 134702523744288) (lf 2105533) (lf 2105533))) (node (node (lf 10330573015638421438472) (lf 14228217940) (lf 1044936279357980704) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 11543085096) (lf 15235342531) (lf 15235342531)) (node (lf 139653010940110) (lf 8412724213885960978504) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244315) (lf 138001998282822) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 94561490010136) (lf 111063023878218) (lf 1351717)) (node (lf 48933166948361) (lf 837764094731173932) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777063) (lf 15033172058) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 1130534363923857512) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 7674512144379207122956) (lf 4630585349)) (node (lf 11879702695) (lf 3489988636) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1035944469373550644) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 134701986709516) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 125353654517812) (lf 855785094202769428) (lf 1695889)) (node (lf 69823216705583) (lf 954875276826345500) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287332425) (lf 136351925076026) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544365527102) (lf 138000521789476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888236557) (lf 1035951068926492768) (lf 891809494249029668) (lf 18143888236557)) (node (lf 117111478853827) (lf 954868679756480552) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564941984) (lf 954875278302806092) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227943) (lf 138002266783818) (lf 3227943) (lf 3227943))) (node (node (lf 56627600613411) (lf 123151745187864) (lf 1044939579503476798) (lf 56627600613411)) (node (lf 128107132035209) (lf 112161729380396) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500754985) (lf 126458870415456) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 792721504474497032) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 1138712) (lf 828753600296828940) (lf 13221798021)) (node (lf 105564995960976) (lf 94564040146972) (lf 105564995960976) (lf 105564995960976)) (node (lf 53331750395977) (lf 1144037459110920244) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 1130493676355878932) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1035930178205564986) (lf 6272613645666841002010) (lf 10805715081)) (node (lf 175926223028256) (lf 1144030862041055260) (lf 175926223028256) (lf 175926223028256)) (node (lf 104576584825608357357961290) (lf 12885639232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 138000521805862) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749213) (lf 868363) (lf 1044931881714122790) (lf 35736342749213)) (node (lf 7822338331541218279556) (lf 1117009263874179112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 9371972922318135263308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 1130534361105285182) (lf 3391797) (lf 3391797))) (node (node (lf 1400875) (lf 1144016568389681176) (lf 130854232637528) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 123156845821996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080077512) (lf 139653412798566) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408225) (lf 747672310840082440) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576452) (lf 123154631229468) (lf 5903651739295679725588) (lf 109960827576452)) (node (lf 12819308711) (lf 7113965596) (lf 12819308711) (lf 12819308711)) (node (lf 1008921229187940496) (lf 9371810782835944980538) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007723) (lf 1130496975293464602) (lf 1007723) (lf 1007723))) (node (node (lf 46732801187861) (lf 918844284475113544) (lf 855768597501820954) (lf 46732801187861)) (node (lf 9445602264933595480224) (lf 15301640220) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101305045) (lf 8265060189303468556360) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 1130507971483648042) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 6040027160) (lf 8560226090190170095654) (lf 1335331)) (node (lf 1035941177416278210) (lf 126450951569448) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9003056068993060733092) (lf 123159530176596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 1130525565817438282) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 13690830872) (lf 909834882774548548) (lf 1417261)) (node (lf 59928551710733) (lf 102261695397940) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 1103463281693196296) (lf 7315693613) (lf 7315693613)) (node (lf 3441003) (lf 936849886690279432) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8781695088973470040072) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 125351439925272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1144024264971190324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 1130525561388253192) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 1035922481624170540) (lf 7010501419716539875348) (lf 774698310208405636)) (node (lf 9224227824150620029082) (lf 105560230330396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 117112149942421) (lf 12482986042) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 1130512368859136032) (lf 1941725) (lf 1941725))) (node (node (lf 32437539397651) (lf 125351037190155) (lf 8560145022098342395936) (lf 32437539397651)) (node (lf 1613893) (lf 123151745187880) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 9371954905720602493000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391773) (lf 138002669371472) (lf 3391773) (lf 3391773))) (node (node (lf 55528894341157) (lf 954857684640038936) (lf 104465416519742) (lf 55528894341157)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 15301640282) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 828739306377019400) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 9328459800) (lf 8781316788803793485836) (lf 2483200005)) (node (lf 12819226795) (lf 116553870016540) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 1144030862041055284) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 1130507969470382092) (lf 1859795) (lf 1859795))) (node (node (lf 113261375783050) (lf 136348770959412) (lf 855765298966937620) (lf 113261375783050)) (node (lf 12953575611) (lf 1035940071326973980) (lf 12953575611) (lf 12953575611)) (node (lf 48933972287513) (lf 8265042170506912530496) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153061709118423230) (lf 1103489671851704356) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 51129505521685) (lf 1035953267949748324) (lf 1044931881579905060) (lf 51129505521685)) (node (lf 125908377182403) (lf 1116998268757737512) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1026932871938129996) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 16845832280) (lf 3408169) (lf 3408169))) (node (node (lf 10847144904496058220550) (lf 426008) (lf 107764488273988) (lf 10847144904496058220550)) (node (lf 1044945627757707400) (lf 8265096202707324796972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 57731139051561) (lf 1144037459111002208) (lf 57731139051561) (lf 57731139051561)) (node (lf 3227993) (lf 6125057697579801018376) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 94567328481308) (lf 96766419206156) (lf 581639)) (node (lf 3557187619) (lf 94565113888796) (lf 3557187619) (lf 3557187619)) (node (lf 12396644407632502259728) (lf 15435874356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872496543863466164312) (lf 138000521658388) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027071633) (lf 12482723851) (lf 720660608680460314) (lf 14027071633)) (node (lf 106115691389089) (lf 7114276892) (lf 106115691389089) (lf 106115691389089)) (node (lf 104576584825607806998102042) (lf 8486511185782886891584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3449251) (lf 1130511269750145062) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 16643981323) (lf 909828290939273254) (lf 53330676293661)) (node (lf 8412670172896167501956) (lf 126450683035688) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678058756990325784612) (lf 1117004865827848268) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 1130525565414785092) (lf 3522869) (lf 3522869))) (node (node (lf 58827831861283) (lf 105560230330392) (lf 7674728344649111994430) (lf 58827831861283)) (node (lf 927853687049044106) (lf 9150611975841031946284) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801067) (lf 139654620758136) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539297) (lf 7231889363602151653384) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 136348770959388) (lf 693635712381304852) (lf 1138699)) (node (lf 1466535) (lf 864793387331960860) (lf 1466535) (lf 1466535)) (node (lf 1745107) (lf 918836584605384762) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 1130512368456482842) (lf 2056379) (lf 2056379))) (node (node (lf 1220740) (lf 112156226453515) (lf 792724804620042272) (lf 1220740)) (node (lf 4765294659) (lf 15435874332) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 9150503904843137646664) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 1130517867088445482) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 7113768984) (lf 891809494651682858) (lf 3422904355)) (node (lf 57729259987013) (lf 16643981352) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 125358553464916) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 1130534361910591562) (lf 3506497) (lf 3506497))) (node (node (lf 1351104630041640972) (lf 1035944469373550616) (lf 1044942872669519940) (lf 1351104630041640972)) (node (lf 59928551661581) (lf 918839882200645684) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 1103469878763061256) (lf 15906676909) (lf 15906676909)) (node (lf 3309933) (lf 855758701897170952) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 6124985642184786214924) (lf 1335435)) (node (lf 1433647) (lf 15435874328) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1026932871938015284) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 1103463281961631756) (lf 1007667) (lf 1007667))) (node (node (lf 918828891447050372) (lf 102263909990452) (lf 747678907909849108) (lf 918828891447050372)) (node (lf 12953559227) (lf 954873077803057180) (lf 12953559227) (lf 12953559227)) (node (lf 1098995421161226388) (lf 9150593969139103825978) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089087) (lf 1130517866417356832) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 737287) (lf 8191291205416773091360) (lf 50031738707987)) (node (lf 55531042054213) (lf 954865381221548072) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 126457259802696) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178785) (lf 134705745100904) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 94565113888792) (lf 1044949474571255888) (lf 125905692565667)) (node (lf 128106595147973) (lf 7527172396562072010796) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 868442) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178833) (lf 828743704423596040) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 109960491499544) (lf 7010456379322219577356) (lf 10000343173)) (node (lf 16040583343) (lf 327708) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 7114276916) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 1130517865075179532) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 864793392365174842) (lf 8560172037099036901396) (lf 5435957261)) (node (lf 140200686117039) (lf 1144026463994478620) (lf 140200686117039) (lf 140200686117039)) (node (lf 66526963769369) (lf 112163071557696) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067233) (lf 1103496268921569316) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164982626875768844) (lf 1117018061242564708) (lf 8560226089090658467876) (lf 10478164982626875768844)) (node (lf 125908377215173) (lf 954875276826345512) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1144026463994593356) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 1130511271360757822) (lf 3195179) (lf 3195179))) (node (node (lf 15503515811) (lf 900822184887795736) (lf 1044943977549987910) (lf 15503515811)) (node (lf 58829174317131) (lf 9371900847131911159852) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608659657) (lf 126459138850916) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391835) (lf 7010501413119470108680) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926082057) (lf 102258473926667) (lf 891813890684928012) (lf 40134926082057)) (node (lf 12550824099) (lf 102258474123292) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 16643981364) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956185273) (lf 1130517865612050452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 954868679756480523) (lf 7231889373497756303386) (lf 5570256915)) (node (lf 106115557171361) (lf 1026943867054456860) (lf 106115557171361) (lf 106115557171361)) (node (lf 6241869901) (lf 125357211287616) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 134701315194918) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 2684583960) (lf 1044936279760633894) (lf 87046200935750735069642768)) (node (lf 12027736546106405347334) (lf 139646433181736) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425541) (lf 1008922871206723668) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506491) (lf 1130517868967493702) (lf 3506491) (lf 3506491))) (node (node (lf 90068884532267569981440010) (lf 109957203165208) (lf 936853182003937342) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1116987273641803820) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 138001460928574) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 891809492369981448) (lf 3457381) (lf 3457381)))) (node (node (node (lf 614411) (lf 102263909990440) (lf 792721505279803412) (lf 614411)) (node (lf 16644571321) (lf 102260621656092) (lf 16644571321) (lf 16644571321)) (node (lf 48933972369477) (lf 112162668904506) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711434936395595868) (lf 1130525562596212762) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14228299908) (lf 112159515033676) (lf 765699903489130528) (lf 14228299908)) (node (lf 5570650179) (lf 16643981340) (lf 5570650179) (lf 5570650179)) (node (lf 69825498701855) (lf 8412670170690432434248) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227925) (lf 1130531061228175402) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 94560953106456) (lf 101166478983210) (lf 12013838499)) (node (lf 44535120453641) (lf 918828887084269612) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 14227947604) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 1103509466014089296) (lf 3195205) (lf 3195205))) (node (node (lf 97318390292645) (lf 1144030862041055256) (lf 936857580050448454) (lf 97318390292645)) (node (lf 114912724082829) (lf 1026926274868150324) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 1130496974085505032) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359091) (lf 882780299661443080) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p39062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc739539f830608d40f64c318d0e1a04618925f25020bba9cece731446040473482e31ce130c607086850c5218cc02784a114df27e44da8c3101d229ba4fcc9f901ce03ac56449f993f203bc4bb539b8416092a9ccc659272f19fc404881d10351cee3fe873aa72b18cc25653938ff21bda32dc63f08e612e426e865a8db31b643d753918c9a19629c7c5350a1d1efe40e87be90172034405538d8df202a29c5d2c51ce94e269628e728f5720743d553878c8a095413253858cee32aa9c1c5750c0d4e0612a8262a6ff3d0c2168f4ea6fb032496c537b8cea08fc9bcc43b0c19209e414882725611bf637e88170dbd4dde73785d91cf14b4606792d0a49349246fa53758cea111c3065373887602da9b8c4470a1d4dbe17d8016a6db031c98a536b847e4da633a860c9c97392c9b48e21025a388a9b4c135025e391a725ce4b1cd204c471253518c8a4d429b3c0af0c194d4612a9350a6cb3a240a092c51cdd4d8e0ed80a925f21cfa39ec8150e794d86063806ca6bf00f4963535d9dea49fc779535b815a05929acc3d9269e0f7c014808ea6af05d42bf81baa6ab201439747238e461b8640286e0a6a7383c93f8e0ca6a3098c95082888eb320a43ac4f678af215fc7b3534f810e49fc1ec8e3907fe3d7a9a6c64504c64abc32c534b9db615fc7ae5349902e1baa9a3ce6d1cf215fc93f8e76a463189c33f92310ffd4d167af84ab1ef91b4605486f50da21cbc0dc53438e5a4d0640b873ea67f0154995533d828204bc054808f26331bc440a86e8a62b020498a46cb80521b4c03281b50dba0054365878906b94ba621a92e88e5710b42188f5c8dab1e4c05486d50df51b4e39587330d961b4c36e879126314cee36893398dea02a299bc0a90de21bd436586d10dba1e3498cd31900c94cd6402878ca6671ccc3e68790a663015402b8ed8a65f05bc0f6532d84e23ce2995c17503694ca678793278afe4c9a974c08125d14c9e17d8360a64b10b421893239e2649fc7875321943e28a498fc5fd14454c7693f8f62a4b7010492d4e4f80da00fc0208e4ea637021c21a80b6a63300241ae531780f601f473752d981024b6298ac03d012d4c4e0ca8b86a5bb02a496e86dca62309bc776530f8ff21c42967c6870d0219dc33a80c9259d4bbe977872aa61b2054395530b902e1c32984c6870d0619dc10c821d260f021411b9302a60b0874981c17d03d94c0640a8788a5ff108c02b814901521bd497ec6d10f1a0d6a97dc70d25f3205c37952f78cee19d411882d905914bd638f815ea5cf4b9c37c52d18d0e1a0433b867525a14b6e96d812f01023912979c2d505914bc60238096a5df205436e52ed902e1bf2975c3a5095906b604281ac90af04bc42b52e987fe0f62935c08724d54b9e0d992e58da61cca971c03d00d91fb640e87eca5c31ccc05486d30df106b611b81e8834b069400d81aca5bf05d40d952dd902a1bc296dc12d025e399c72292d9808a025a96bc42f08564b567b4927f1eed4b4e0bd81c2a5a302b406892cf85e60b22966c6830c6218a402080430ae14b2e00e802303454b26021923aa58f031c03846db8d56209c36d8819903219fa962c6772587020c095521d8c9a4872960c2711e794afe325833909e6126a950d2a10eb119963258664a57b06140c3863ca577191c2e086608cb712343d7865b0db31b6440852b989ce055428e52b7862e107295ac64f0b5a195a959c11b02714ac632686aca5234a443ac52af90121d3e40e874ea55b191c362827d0cc94aae0bf8024a553056c16752a78f5620743e752a582ae0b3a356c66d0d591d463a882cf0daf1b5c3b952a3904e4a86414874ca53f0994937c67f24de1d4294ec63f0cb54a6e38c87ad901a1eb23dec7bd10521c5235ac6750d694a6602581a6a52f1f0c3ea875ea52b1ea4949c8290f794a464148806a51f19dc14b829904be079a946c719251720343a85289831608e40f35287846a079a3e8c51b08df202c40687d088cb1194057846e8cc71af43315285852e49ec941c08502fa08dc0f3528181a201b21eac30b07a949fe043843d06160f7293ed27d201a0df4803527da4ea403c1c09004853719dc150829aa4f719dc14d4763902a1d8a93cc6750d8249de151869ca4eb0e4c1bd90088b130dbc2c4863ca4e702cc012455b8c82156c938c67f0fba49be406881e82ff05fc0c0863ca4db021c70b926b887e0f72934c2a1195d499e0678164a4cb111c05b526389e21062334c6c50cd111562108454a4c3033c0b3525f819e01b23e3c8150f8d4976278841ca4b70ebc03852598c8e199292bc525087211b292ac0d100e1494e1d68070a4a30354927c2e3049d49362288789102a1e7a925c2330c1d0f56043843d07a914a629485270d39492670784cb1c2d491e0b281670d8e148c34e5239810e0c1491c5245886e0e74921c30306dd4906292923f8872143a91ec437074a0dba91dc0d3075601ba91cc3f9086a0f5291bc67f059a206c40e8770a46b137c33883c50bd248ce267867f0f7a48c64148818a45f08e40f4522d8c7e19642aa922b90121f6e40e87daa45319fc3a587fd1041489e319862d0bf24896278869ca44719c426f83c509a9488626d84d0a43f116c23180b6a43b19643558807243720a441352198c7e16e425d865ca42f11e401252158bd62dca32bc63f0cad) (ReplayFast.packedGroup 6 0x4f7603d84cb1ed6030c0a48053084a02a437a88050f1a1bcc40b873f0e1a1bc440a879f016602bc2228f5d06fe4f740ec941f024250e6009835aa7bb014c0b7801502ea0d749ee8edaa83f1a1434181ef283e025c04e80490825507e7b584250d0a19d43418677083238ec0458c8309f611429b7c4cb029201ec9b7944726ba50eca1c536f8cee3dac77a8425010a1d6c0f6943702de05f4a2141d388764da208fc11f023a074c9b79403a65a3d2a9b7c07b0cea19dc1418efb010a1d6c11c944703da3b8c7b7816f02fa089c76281c5005a4dbc9bc8f7ca6df014c33a80c308424b8405485750de6184440b84450d9a4dbc7b141d3a83e074ca10823f28a11bae220860c83a7507c265811f0236047403d8053085e512ca29844b08764deca018f43017600a404383d907ba0f7c17a808f0dda1bac40288170d9e1bcc00b81d30151514e265941f0d0a1a0ca20808708820f641ee82f5060a10740449451043e08fc97f9402a8a3132ca20944f88824da2a25c675289610eca1f8eef289b08fc306544b8d0a1a0ca20808708820f64a2383dd1dde0c1411f8271083a02dc06592cea8833d0c1388f2ea83f132c08e807b0cea19dc1419441283e02143ad823903da05bc0be94471eba510c21b860ca893033410e54478cee5116042823903da008c22083dca887014c33a8f5d1ed63b6c75e84450186109411381c50c2215d497054418506132c08d811d00f6014c21794392876112c06b843b287e3bd4a17808707b202ec01480b707be023c10f93c2a87710bc265807b0d0a1a0ca1b808708820f641ee802305ea0c1420e943b01924bfc05b82391ded50de02986771dea3dac042875b0472030ca1b5439885e132c03d80530cea50e4225843b287e3bd4744942f010e0f64060802907be4cf410f860ca87f10eca1ec67504721832a1cc42f099601ec34286830cee50e4043844107b20f7401182f5060a1074044943b25fe50bc11c81eca5ff01ec061837f25fd50ee33b821f016e07b40658eeaa873014c33b8e991dea3dac06080850eb608e4a1bc1ed06fe3b6c0be82271d7a50d605481c5005a1bd43708064a86739049748f7ca86339149748f80a8073d2c7a28e370996500aa17cefb1c5a3bdc26592e91de950b61418126a69f3da474b872b084e04bc9a7542b8dee1fe43e58eef1d123bec78086a70a06145477c53e18d4e4f82a14cea91e9e4b6c14181ef024e00440ec540f8df602a26f3c4e1050619ac33a86770bb2132c26683c9195a07740ef83cd1bce1a8ca0754279f16132c96a5423a76e3bcc2cc9422a84b509411182251e8216647a75425a76e3bbc779859927bd508e9ae842d1e0150769ef941ca8433d047a5927f09963d0aa0fd35d09963beaa0eceef044a3d3aa09c3dd28260c1479f45078d4e141aa0dc3df07b1506602980a90dee1fe43b486f5100a1e3437988170e7e0de417b835d0aea070c0b793d783b24f5c158541785e64ddc74043d18bb20f42a0ac6750d4e132c56e53df84464f7aa09c6f5100a1e3417a802300a60de49ee835ca8231b843d14a79825e29e2a07c17902ee17c491845998cea16621e4c2230506004c00a81270792077aa06c6a705694cde0299336a8171b541af54098dee1fe43b482b4a80f49fc7b7472b8e563da42148f76a80b1bc40545403a5d23d0aa00c2731e4d4ffe790858d1e1d4ff61418c8ea7f749fc7a053f9a7f208a41158ed4a7f33b9c1138f4ea63b4c747b753e98dba4fa29fbc6a70996141a9fac6751dde3bd435384cb1b394fce35393f185060ad29f7c5d919294b8697081b4a7db3bb49d88eb2a7d7176477753e986de0dc40324801903a200431353e782ea0a0c0f781d8a7cb014c0e2802d00c13d261ca8f489d933c049d88ec8a7c7088c78345998b3218429f0c5d91edd4f7e1158f00a7bb15d40e153db8a2e115a96bc43325ad4f663fc87689d0b3a249d88e84a7af0b2c9eac1ef048d4be600b80a925f21b323a2c7cd0e893cde0838f36a7a719dc7578eeb2607021498153cfa79e3a029d8c17d27614f4605a846ca79f0a0c7804781900a1e029e6c17d04314f2e1168ecaa7931db43c953c7810219dc10181e8a78b08cc30647138ed61f3438953c3a63202a29e0c047040a4efe0be81a2a77b205c9ddc6f301514bee05492fb02414ee677582831e0d4ede042875aa76b26d416853b3825e300c71a53b18cee02140ff81eaa75f014c05d808d00c64eb637086eca7570a0c0ec539180fa076239cc63f27211b5e36b8738a74b0aa4166539f8d0e1a0c33b821d043639f611681ec8eb719dc9cf42f3a58a0bca3a1c81d0eb518a63fc874285e718a473493a50d0e1a045118afb02a633941798e4784e20bba314c6291c8e39f46fa93a9807e497a9d2c6291c8e4e949d3c03f25014e966fa8e7d8c52391c5b993a11cf94e6e065939aa7470354127539d8f4e4bc63b686ee9cfb39b40e28e6b1ce7012c07b4c31845e093a601c0810196082c97849b590161dca314c9b501c21a143148633093a27e24dac9b50cea19dc5f78c5d180639cc15482711ce926d67398c31136a39c41718e69020639f2618d39d1bea2dcc9d180e7186239ac0ca8e7101a201b49668aec98634e746fa8e7304e230c29d1d39d1bea19ac33b89c9274639ac9a882a718614e8e5b98195142e39c49669280a743)) (q (ReplayFast.packedGroup 6 0xbeca41c05306b60e0c77c546986fe0d6aa19d4770456051c08f947d078251a4a19811ea90312ac76c54698456051c714cf1300f6014c05486f5100a1e3417d8e2906b60e0c7704e2985f6014c05486f5100a1e34a3443c1810a01ec02980a9023e19dc11693b11e7207a40f681ef02de38a4a3283c11eb9519634286750d02110c28780b701b2035429a43c18de6205c36686f1102a1ba403d80531d7638e401683c09c5301ec02980a90de6205c36686f1102a1ba4714802d28fe3b6c71582fb28c951fe029857f038a4b82714c6f3102e1b3437888150dd201ec0298ebd1c520bec0149465a8ca0232a3ec22b00f6051c02980a90dea20143c68ef51d964c9ca3dc4ab1de54c9e0299326a8ef047ca018f7728ee51e6255872aa8ef3c04042875b054e4fe40a3807b00a602a437a88050f1a51c4a3ac4ab1ed151c617d947128e70e0c7c4547180a60d6a764c6f5100a1cbc78080850eb63b9c15393f900a63b240e281710365500e33a8447280651be11e860ca807379ca1b9403095651b47ae8ef3084250fc7af546d8852108c77a943f1ed550de1138ecea807379c0a3807b00a602a437a88050f1a500ca19c4ab1e1d500e33a844700a64b9c17d836106b615d41c1861104723be2973cef5287e50da6f3c6750df3111c9e2411f823e4b9c6f386f928063d5ea19807b028e0a0c7ab54338176030ca194f579eae3c729c2c6750cee32c42fe8caa9eaf49fc7ab8f8b1ec610c4112805301521bc440a86f5100a1e349c286f70ff21da437988170e7e1e7c11794571efa51b4a218575038605bc0ef85fd056951b604382f5285f0f6c1ef8452a70b3e2c7b1843100a63b8c2bf835e8df3047c9738f8b1bce49fc7b1843100f63beca1786f91e96051c9c2542fa5ce3bec6f3942f045a3c729c2d3851e393d5e93f8f6306f20dfc7ab92391ef94e1693f8f63010e08b497f945706fe3df26f3c11f25ce3e2c7b78de7018202ec7528f1d1c824bdc7a58f391df617641419384a8cf3b8c7c586310cee3d8c9e3c5a3265b15fc6524f39845a4f1a6f3d2e71ede379c7a592e726593b1633a867704623ce416446f980f6014c33b80850eb608dc77181ed045205bc0be8ec5038a06cc39987cd0df202a40a08f1d25ee3a926f3c11f25ce3e2c216807b00a6051c11580a90de6205c386873f0f32519c9db8efb0bb20a0c6f381df00220482a33c11f25ce3e2c216807b028e014c11580a90de6205c39f8ee328ce3bec2ec828302ea077aa33d2e7023e3e2c216807b028e014c11580a928ce3c72a35c0a90dea20143c69326a8d315fc1b05467810a1bcc40b86cd0de2205437492e700f6014c33b822d278e07a40f68e4103de05bc01483c1a7e602341e094658232005aa31c0a90de220543cf86f5100a1e34043837f08a60f7c1ad82f507b55186a2b92f71d3d517e1388ed2a8bb3d0416482d51e59516e33a867728a73b54a2982c8a8af021ca2b5459860a032c20e5457886a515606c80b6a8a70b547694f4fa5823d3a973d2e724fe4e52a17c087017202ec061942f016e10d478b93c71c7d4fce0148090a5cf132c973945509964b9c9f9822f1e2550d62888504a7e7047c2658f770d4e4fcc77a828325ce087c96b814900f6014c76d8175281202a402986750cee0ad43b38805139e1cbc02d81b2a8131a9c141814928114fce97384cb28a54b9ea1a811f09963ddc96b814900f6014c9738ef5044a515ca2c8f4327e64cae060932b1d31516677a86750cee0a0c35388dd016e03647895457a86a514621b9394a7d302bc1274ca99eee18c433a867719514b9e08f84cb1eee4b5c0a4807b28a24b9c9f4545181763c4c9e38e3aa86b047c265945128a63bd4a1a94559e8608c47894ca98b464d2c6545453845a3c4aa28c4cb1ed6030c08f8f7725ae052403d805328a24fa477a822527e702a437b87f90ed24fcaa25c2791e8532867b586850cea1a0433b85311d32145c65053f38cea19dc9f9944b1e854fce112814927e54fa60298677010a1d6c0f68edb004605bc0be82291d7a02a40e2802d0de24b8440a857527d24d2aa28c4cb1ed6030c08f86750cee11241ac92e71dea50d4a10944b8592512679782d51e2550d62658f7705061a9c33a867719614b9e059811f09963ddc96b814900f6014c33b875b03da3b6c0b7817d04523af405481c525cd047e08f94352892513aa1ac11f2892074c08f9435289308cc78e54358cea50d4306543b8842014c17d943aa887014ca1dc37f06b950d608f8f6f1efa50d4a014f3985aa3ce2a1ac11f088a3d8c1bf82fb01661084061807b00a619d40a392ff1df6088c05486f5100a1e341ae933b8aea182297fc0530cee1d6c0f68ee302fa089ca1a8ec4823f4bfc08f8233043e02d405884cb029201ec9ee927f07b24ba41fc83dd05ea510433a86070aea3c3c029842f267650eaa20c0bb1c6150ee029878d06ba0de478553dd84663c4a97fc11f0466087c05a80b109963c4c93f83dd05ea4bfa9b7c79f08a54bfe78b92ff1e1d047e33a860d023e132c2209440a6574bdc789411f8cea4de408f46eb8d0e1a0c33b808503d207b405b817d2891047e08f867526de088c37584cb029201ec02986751ed6030c21280a90dea20143c6872f27ba18442ba943b1eba16642c68edb1ee60724995543b884a507e029837f06bd) (q (ReplayFast.packedGroup 6 0x77408f86750a1e144408c8dd91e9e0dfca44548b86b219dc9a5857f010e0f7476580231cf95226218948787820d7a1e9c43106b21bc437a8815100a1e7c3c6845106b60d7c1ef82f507a64d2aa2ec37f023207746ec8f4f0862047c33a850f0a22014ca2dc2fb06b60f063c488150f3e115a0eec11f088607741e08f0ea8a72dc45b985fd16f10f0633a80b50cee046408f844328ba077608f843903ba3c5c33a80b50cee046408f843903ba3d1416482d51e65077608f844703ba04647a783c1044a10fc20f807b00a619dc78985d9264e02a408e8caaa64f1bd4402878d25fb0dfc029936483bb046408f843f264e512ca2993270232047c2238f4f078208941bf841f015e02d403d805305f617640ee81c302de077c97e874083bb15d4a1d878b0496205c0f7873f03b9514e993811f087e0464a25841f00f6046408f84471e9e0f041128053023a50ce05486f5100a1e341bf936585f60d6a993c119023e0f0421f80b50cea19dc99393651e860b2416a8f2ea6cb047c22384430c62168c08c8f4f016a19d433b85d9194a15fca2953278232047c2238f4f0782089420f80b500f6014c08e80a90dea2014397935728b50f0608c86f9023e111c1e081191e9e10fc221841f0c62168c714811d270a4c4633b8ca69c5338a4641c2291d9d0f0608c83c10df34edc9888eee8783046408f84471e9e10fc2218439083e01ec02986310b4650cc37c8c8307823ce47778ecb25ee08a499393650da90f0608c8e3707824bdc0a08e2499071a14341808907ce106464146f98cee1be2641c6750cee31f464185fd18f550ce08c841f016a01ec33a8677023a046ca198a7907823ce477782c905aa3bb21e0c119023e111c7a7843f083e38b41e08e2aa867046408f84471e9e10fc20f8ef51db60f0611483c094f300a417d83e7011e1bb4402878d2865046608f8675023203040618a79290e49042558e96a90f13dc9a254318872110c7af4a79823e046406080bb018651e404093dd278e0a0c05c80590c6219dc1ac8a79290637649ff94310b464ba41ec8edd080215fc12083b318e5520e11780b694f3047c21f8a78a8f319d471f92411c494ffe1ac86310cea19dc6ec85a303a6490474c8ea91d0e176499641d39ed63e042ec81d2a7bb19d474692411e2d4f1e33a93c524823a2479c8e24a78b38fc79c8ef69daf3c0479c8e4494f3046406180bb0142047c029843928d23dac78b8e3f05f63ce477b82830bb205dc40b878b06b619dc02e8b2682ef1c3439f879902ed074e1ac86310cee4f1c76e41199dae0a0c0e9811914f2047c21f927f278a376478753c5887e49fc1de86750cee4b542138f5f24824d3c5424a798232047c0e98ed7050610c42118a791eab021c21f83dd060a19d428783d9050619dc6ec8f1708ba090463a4a79810e047c21f83dd060a19d428783d90cee3d6ca188f8106f2490422e8a791d51046608f867503a610fc287808707ba0c1417a927f1dae088c0a3807b00a602a437a88050f1a3d5408c948126b23c3a9c1c38b08a14d6604383dd060a0f64341822f28ae02dc065925c8233074c043811f087e0f74182927f0cea143c1ec83df05ea3b5c111807b028e014c05486f1102a1e7c37a88050f1a3d547a8802f0de6205c36686e90a2205d400b811926b23d841ca84509eab014c1ad824187060de47aa41d3823e09040e993c52705166611e8598a78b3b5c12082830cee0f1c6554dd98cea4f120e9c3590852108c3958f6b27ba074a391c0690e460582120ced70446051c08f807b00a602a437988170e1a1cfc3cc82411bb205dc9c1c4ab1eb93766120811f0d4651d46ec92338cea51ba7b6c22f26d1376608f86750d463b5c111807b028e52040ba94751bb2376e30380530aea4b840e493fe9bb308cc351936928e91a8e22184471ed1090676b822300f6051c02980a90dea20143c686f3102e1e6439f870d0506047c27b866b048205dc6f184cd05fa0d6a266c3831ed90bf639f870d00f6004c00a82fd0242077c27085d3246513260578179816a092a0bbc2830446051c03d866b0cea19dc26684c9079217641e681df11aa077465683df0be200440b9817902ee07bc3518121011648c46ec8ddb008e027a37cd34b194d090608f867504821be47bb844728dd1be676b822300f6051c02980a90dea20143c686f3102e1cfc38683c9290608f4a3c42418df23c4c76b822300f6051c02980a90dea20143c686f3102e1cfc38681cf054e047c33a83c9286651a4a3b824127060d82a41ced7044601ec0a3805301521bd4402878d0de6205c39f870d023e0f24a1994768df3047c33a94830df23ddaa41ced7044601ec0a3805301521bd4402878d0de6205c39f870d023e0f24a199477046651e6a39835aa8ef014c33a946906b60d841c185750c223e22a34c439088e3e02a19c05328d13b5e0a3811f00f619dca19808724fe10fc1ee80231dae513ca2381ed045a3c3c2188f24a89f0ef49ae84311e02513c1198eea9daf10fc04383dd060a0bd4011927f054e014c33b94770eb6511c0f693f9045a02a437a88050f1a3c94787805306b60d841bc857f1dad51de21f808707ba0bd41de805326ba520c3c688050dea02a410f944f27bd50ce08f940328f251dc1158147023e01ec02980a90dea20143c69433276e3bd4a3d9485a76e) (ReplayFast.packedGroup 6 0x1bcc40b870d022a3a141418eb5a872049a742c07b028e014c05486f5100a1e34764947d0afe4ec499b943b038a3af23c9c44b022a01ec029879325fe3e147428f4b1daa3d040a4927f1e8637649fc8f4f01521bc43798815102e1b743cc8f3f1e923ad27c2c42508424c72742c14725fe1e4c08a807b00a619d433b8dd927f202a437b87f90f96526c7428ee31dce1a9c64d89290a060a0c28b8ecb1d0e08b479ec0d5016d3a1693f807b028e014c05486f3102e1e6408a86750cee3a141ca8f3d1f0a0a0c64d940b1f113e1637b87f90f961bcc40b8799028e045403d94911d913cf603d814700a602a437b87f90f961bcc40b870d022a004c09382831f0a3b22742d27f0de6205c3cc811500f619d433b8e8527da0a0c64d8f3d28170f44a494f3da64e522479e53eda4fe1bcc40b8799022a01ec33a8ec92932502a742c6f3102e1c3437888150f3e1b740a3811500f6014c004801300c601940938123038a0a0c9f68e8529130354a44549b8cea3d8c7b494998d4e3692a4bc05301521bc440a86dd00ca001c970549581aa059a97fc793022a01ec029866b0cea02cc05a841f25fe3d2c6ef8f41029249fc2228f4327f23d3c05486f10de6205440b86e90e1a1cfc3cc8f3f0012004c00a82ff0602049ca4a8eef050a17646d081db079e1a842f883e32461525633b8f3903d238dc0f783e701213cfe1e883cb1dde0f9c79c8e369d6b49fc7a180530d0a1a0c17a800905f2019479f81c9038a3d3475a839f0ace013c601841906a1524e3538f6ea923112c34286750d06502c3538503089e0f2c69f935d1e721062a05cf6f1df60f2c79c83e71c814bfe3c98053022a502c20f807b028e4fe4054948f28f21bdc3fc87cb29224bfc1ca8147083e3e162838f84a91f1bcc40b873f0e1a051c03d92d51d920f24a475491828e107ca45cee30a0e3b9a97fd48b25fd523e37988170f32107c05780b3022a01ec96a83cb07be0f841f38f5b1c8a012404c52ffa4fe1bdc3fc87cb0de6205c3cc81150cee4bfc764828306ca31c297fc147083e02d4059811500f6141c97f8f6f07a23beaa45c6f3102e1c3437888150f3e1b740a3841f015e045403d80530012004c0318065024e048c0e2828327da3a14a44c2e302c93a16742815508ad51e608a86750cee3d8c76c8f690d4e326c1418ef327623aec0e28b5ea817051c20f80b5016601ec33b8441088a3d7476c822701521bc43798815102e1ba4386873f0f324f9c1e5800907924ff67798f3903d238e40f78090a7cf089c05780b300f60f7c1f083e71ea238e479c80491de64f9c04d534b828e01ec02980090792019477981c527623aea3c9c07b00a6108c1bf87931bb24fe49fe8f4b02924d2a9fec7931bb24fe41bf842300f6014c0a3934b81521bd4402878d25e138ae7658f391c554c9e22586810d0a14c408a86771f163aa4764851727f94bc61ac835b06be0bd417d948d26963dda3c9c37f084601ec02987931e963b540a492f11e9e4fe42bf940aa5e302d4211811500f6014c33a84411e860bec978933b28754bc63c5878d102e20143cc86f5079602a41f3822125cf38dc79c8eee8f27108c1ac844b00f6014c0a3879327f2112405486f5100a1e3437988170e1a1bc440a879f0dba051c05780b306fe108c08a807b00a60d6c1af82f50012004c1ed8063024e048c1ef828308a23b2428881550afe059c74347938882051c05a80b306fe108c03d80530cee047c0548223044e4b9c76582fb1e7207a41ad8e2b03de1e4c1f392f127e5047e02986f30dea205c402870d0f1a0d6c08cc147022a01ec00982fb024e0a0c9734115823e046408a80b9018202ec061932727ba51e411892f701023a7c9c2c439016d045608a811f270a12ac1388f2ca8c34dac7a7545b8cea143c342868125ee14d29c2c115023e04640eec4ab1e81045608c811503ba09e478343d381521bc437a8815100a1b743c6806300120d6a0eec3d3022a077408c811f00f6014c9c28f4f08623b84641878d100a1bd4054814127b9512e2bf9310a64f19d4993538583ba045408c86f8a64f3d149208e9287a7047c33a81dd0a1e144408c807b00a6108c1bf83d3276e48cc7a782791dde089422b87a30f4e20143b6878d0df60d7c054811d27090f4e1bf8423022a047c33a81dd0a1e144408c807b00a61be47a78c8328960474054932707a5512e9c294888df34da411f8f06822b0d6408f867503ba143c08c807b00a604549ac945b27fe3db47a7872b0df20894a4380a928c2512aa43c14104f23a4aa30c2fb045e014c34286810dea20143c683610aea070c00f948301b214d2a2dc115023e19d40ee850f26b20464a25805303ba047c33a850f0a220dfc211945aa8bb15d4a43411583ba046408f807b00a637647a7843128ba522c770878d100a1bd40548141022a4ffc74c8e93046251829ffc67524824bdc7a24115823207746ec8f4f086201eca2e948b00a6047c770878d100a1bd40548115023a05043c488150dd219dc1de93ff278e00a404783c515053b86218835900a63b8417a82fb291a4d2c266835ea91b021c1ee548b843e08941148ecb1dba0214a2a4ee18862014c1ad8361070615fc770545d823207746ec8f4f0862047c33a850f0a2201ec029837f28ba0f4ca46857f29163b5411292f701520504743548d80a6)))) (q (q (ReplayFast.packedGroup 6 0x1a040a685170a6204620b0c0df08820dfc08f8f2681bf110422380af01ba08bc9db807b00a6058406f80a9249e3a4c1118e8882c3112c06e93b7022a01ec02986850d02053429880df0152046428b8f4b04463bea08cc6750cee323c6c98d8d03aa0abc77740df81ba08bc33a933b0dea20143c686f3102e1c34a1d944302323d0a06ec0dd01be107c0b08dd904624b0496b8431085a4d14a2b872b09563dba0b0c41f0896108ca2d8f8481bf0374118811501be05842be8edd01b2515c6ec80b71db64b04042891d0bb23b2a2bec0dd022a037c0b08dd9258219dc118867505920b542be8f2d1e6649fc06c8f2f016e021448e85d91dd915f60b080df01ba19dc118867505920b5408a863106b2376496085a30afe3ccc48c945482c3037c06e92f7022a1a14340844b28b614c40b08e871dc6145c6c74161a5ee07741188675054e05843068f4e81bf037c06e8677046219d416482d50afa3cb421b8f3281bf02cc06e823125ee15f406f814103ba519474b40df8afa037406f92c1016619dc118867505920b547698677046219d416482d502c2519479641618d46112c33a82310cee0b2416592f70d0a1a0429881611d891a8e33a82310cee0b2416a92f71d21058603d8053045202a437888150f3e1c7c08a86750a2e364c6c681610bfa1b4402f93da8afb037433a82310cee0b2416a92f70afa0504748457d81be03749608677046219d416482d51da619d406e82310cee0b2416a82cb25ee01ec02982290afe02a436886f1038a20547488eb30e3e3cdc9d9815c81bf19d406e82310cee0b2416a843b1e66037497b844703ba111433b82310cea0b2416a80df1e5907760a481411d49037e06e8677046219d416482d501be3b4a0cdc22125bd037e06e84410cee08c433a82c905aa01ec06f82210f263cbc17d943b0cee08c433a82c905aa045403d878b102e1e641e583e71dda3ce471a40df80a602a437a88050f1a1cbc06f9443002a06ea06fc2310f25037608a80dd01be107c6ec937f03364fea06fc6a301ba3d1408a80df1e9610e46ec819b03b9037e35180dd1e8a03646ef8ed5022a01ec029866b0cea19dc0a480df1bb24fe47a780a90de6205c386873f0f32066c7a0927f1e86090405b822d1dde05d42ec83d1192a36840ed83cf00260bfc18082850d4217c409184ed2461090604293eb1239066e7a78ed50c620d640cd40df8d4603747a28ed5022a18c421b843b1e82168c06f8f4e81bb1a8c08a80dd083e15f46ec8241095638e620f86750a1e04543958f5f010e0f6491c924108ba3d449a78f61071e2a82120c41f0cea143c08a81110cee0d64218872b1f02021c1ec9457247211741168241279e31c22bec57d25ae3e2c218842d280e526a2bec41f1bb103760a386a300f6014c06e857d1bb24fe405486f5100a1e3472f8ee129020374351857d028e01ec0298dd927f202a437a88050f1a397c77086f1102a1c7c36e86750a1e144427b9345248212ac74b8f61020e057c9f2812f1d76300c71c4e5f80a651d4a3992f08afb045431884390886111ca3494311dba066e2d180de81bb1a8c08a86750cee066c6ec80dd1dc63b7477386a701b2326c49480b705064f2a06ec14700f6014c351819b1bb24fe405486f70ff21f2c08a86750cee03741ac927f0afa397c1418c9527c2326a72fce5f1e933df477d8ec181b24bfa72fc1471bd704542834727825e50522bec14700f6014c05486f3102e1e6439f870d022a19dc7c08ec925aa0364141817507920f2c464812503b20f7c04581ef013a391206ed3f90d46045431885a32936037406fc57f1b35037637988170e7e1c340a3811500f619ac33a86771f1637ac7c08ec901b20a0c0ba8c951936049409381d919261a94a1480db01be03740f785eb0afa48c4733813326fa39120cdc1470d46045403d80530cea19dc05980b51e924fe405486f1102a1ba436e8727265e51e421b8f7d1dba3e043538c9b05063bdc9e293b103da07a40148ec1003605bc0f781c527ca066c04680e701ee397a997c14700f6014c05486f70ff21f2c08a863106b2168ca45814700f6014c05486f5100a1cbc05a80b3022a19d433b93fd0afe324c6ce82830d4e3bec99781baa7fb51447c053ed8792325464d8125024e0f2c2ea85db0d4a4f9e27680df01ba48c27a4c0b5028e1a8c03d8053088210ec2228f6b1dba3d7c17d822701521bd4402878d06c21e4e33a933a8d473d243518ed50f2619d49f3850f1bb214440ee837f07823a129f3c11500f6110c223843f1e823d3c7a1857f05f650ec79f934b8f164cde40b87988d471a8c7a4c41f0846109c2108dd925a91a8e3c986a31bb24fe42558f48a5ff021411680b69e9319d46ec807b028e014c05486f5100a1e3474286f3102e1e6439f870d0de220543cf86dd0a1e144476c8f691ec20e5422883df1e923d7497ec08707b13d2608a807b26960f9c1e88e391e723bca742c05306fe4bc2351c1470f2601ec0298443088e10fc9fc80a90dea20143c686a31db24bf476d46a380f6051c02980a90de6205c3cc873f0de22054374843f088602d405981150cee3a141bf86a31eba4f9c1e783cb0bb200249fe4e8580f6051c02980a90de6205c3cc873f0e1a1bc440a86dd088e110c21f81151d0a3d749f3934b07953a1603d814700a602a437a88050f1a) (q (ReplayFast.packedGroup 6 0x14442878efa8da3037408f8359022a01ec029863127f2168c37c86d101511be637a88050f1a3a121e8c3590c62168c33a8f071d9e3c9478e86a70afe367206ec11f0cea5134008811f246603740a386f881bb0dfc06e812780f6014c00893e301521bd4402878d0de6205c38681cf022a4ee475a40dd80223c1c775944701b9047e08a83d1276e047c13c8127028e05847a78eef087e3d0c3b4c5d91b3d049e08a83d1276e047c13c941d06fe01ec029867501521bd4402878d024e176c1418f4f1b4a367c2fe835e8bb7045433b8c96824f19d47778f011b4a367c35385fd1df650ec21f8ef4823f0f44223811f04f2058208fc3d104f21104008807b00a6049c9f180a90dea20143c6837f00a6047c9b28f42824f0f449db812687a30d6408a863107a2168c2ed86d1828e3d3c352c6751b4a367c2fe8d9a8bb700441e885ff00f6014c05485db0dea201439786a525824d5ca2f46a580220f442ff85db039e04541ac86310b4619dc76793b91e4a15fc64946a19e0e0f8c79245ffa7f2320c96045db802202d4059867707a23bac0f6802300f6014c05486f10dea2054402879f0f1a176c71494711eed176e1bf942e87a3004422383d102923c721e8c0110bb60f441108ece87a319d405a867707a20b24220944900f6014ca1945db88820dfc05a801100a63b3c78993d305f600b40e280650dba20543c4835a87a311040088f0701bb0dfc008807b00a650dc06e412780223baa06ec11f0151004608a867501ba4edc1178011083e049c1e8942326d24b5c2ed8f4f085a0abc06c80b7125217fc48e45dba5ae045433b83cf050638e4464946487a3049c20f822f06b210a421782af28ae376439542af8cea3df47b593590a1d049e20f86750846109c2108f8525aa143c2cc93591eb9004606e8011024e051ca4392f727fe0582093c0dd04f2049c00880dd045e4edc08a82ff26d209041e882af079109067a28f4f01b2515c12080b6855f19dc14183e311920aba1e4c6751e023bbc77b86a701b224a405b42ffa8620bfc18083c9099a0f8c1e744cd9e8a10dc7a043e38cea19dc14186a719350f2617f8f81086e3da2180cef7086e3bca17fc43b088a3d7a093c3010022037411793b7022a01ec0298675024e4da4a0e80a90de61bd440b88050f321e3417f83c90ed21a8428793590da2133417d80df28ed0f2603d805301ba4edc1178011024e4da4a0e80a9022a19d433b83c90506326c46486a7055f02dc06c8f80824f004406e93b700f6014c09382af283a02a41f18f4508723d2a1f1c6f3102e1e6400882af01ba4edc08a807b0f261a8421c843f28d2037c7b542af888e10ec7be41278022037411793b7022a01ec0298127283a02a437988170f320abc17fceef1e8a3d3ca2b80df1e850abe03d8053015213dc00881150cea19dc1e4828319361a9c9fe412780f619ac33a8677088210ec7b58f451bca3bdc17d8223050602a464a8c9b0de617542ed86a5102e1c343cc8127055e0492008c0dd045e045403d867700220bfc0a3948725ee03540b080b70956020404388c91e8238dc7a1811314f10bfe17f830184f2037217fc01101ba08bc08a830105fe48cc1e88f4f1e963d0493f9465048309047a143d1845e4edc08a86750cee0f3c287947526b251ec1418c9511921764a328f5c879f19dc7b18efb1f1649fc14193ef1edd0bfe03d8053002203741178301284a02a437988170f324edc08a866b0cea19dc1e783d11bbe3bbc7a78f4124fe0bfc7a14301802203749db811500f6014c33a837f07c60c04a0e80a90de6205c3cc87691dde3d3c7a580df0a1e4d647a147698dea20143c686f3102e1e6438680dd276e045403d80530cea1a84287935906b61b44009942c8d43045403d8f8b1df63d5c06f8f6e87c7004406e822f276e045403d8053079e507405486f3102e1e641e88eef1e9e037c7a1808728250f4600880dd045e4edc08a81110cea19dc1e880d5016e232449486a7279d0f4637b87f90f9613dc06e93b7022a19d433b93270d4e326c28182830a2e3a221e7c01106033db406e401181ba09e400840df85f60f42008c01101be051c0b084431e81037e00880dd276e037ca0e811500f6014c33586750cee02a437988170f321da46ef8eef1e823d3c93f84431e863d2c17fc5d91e7e32546d083cf05fe0c0414286a107c60f94918476981ba4edc06f941d00f6014c05486f70ff21f2c00881150cee523c283857d0506325a2becefb08863bca008c0dd0022051ca00401181ba4edc06f941d022a01ec02980a90afa1bcc40b879900223d2c7a7843f1e860bec79f401181ba4edc06f941d00f6014c05486f70ff21da437988170e7e1c342be80af045e04543c98283024e00449eb4793a76e3bec21f86d18dea20143c693b7290a3bd22bec0df01ba500403d805301521bcc40b870d08960d6427b844906fe02bc05980dd045e045433a867707920a0c64d941918e2049c3538f5b01b60c1473383db009a0ce407c43c98dee1fe43e581150a0e3b2206fc0dd276e045403d80530cd619d433b8447088211140b080df1e8237847798f631eba0a0c1118c95193602a42ea85db0d4a1bcc40b870d0e7e1e64092812707920abe9f383ca82c3051c0a48f4a81bf01ec02981610152037c15782231e4d0abe06e93b701be3bb208cc44b0d0a) (ReplayFast.packedGroup 6 0x4fe4095801100a619dc26683bd010e0f7401182f5258a3a04736934708620d843c887cd0e6639f4008805326ae39ba266c11527f24b141ac872b0022014c7408e6d1cf20abc2bf82fb27620d84735879102e207143e6873303690abe008941682570abc09580b5022a4edc96282f380220bcc73d8e8128ae4dda095c011055e04ac26692c51cf610dc73b412b8166004433b8439025639ea266c2af016a004426694570bfd13360088127022a4fe4962841f016a02cc00882f30cee3a047368e7926ee01fc9d88f3903da39ac711816f017651fa157c11500220abc26681270d964edc9ef86a48d97004415784cd024e04549fc86a4899b02d4059946509991a9696280c3083e02d4059801105e6014c33b8e771d0249fc9bb8e7927623ce40f4807f1cd6388c0f780a9005a0f9c98c8090855f045496282ae8d433c042bf8eca855f030c20f801105e6014c740822b055e4edc98b9377087e049ca3142af80223a04115837f0186107c1798e6d0afe1a849bb843f055d1a86008805327623ce47358e23038a1b2a157c0111d0239b42bf83590c62168c11580c3083e014c33a81271cfe1a9c4a5811f81521bd4402878d283d0456008938b0cea08cc30685070022047c08a85fe823f111405984cc822b004422086a5258a04549db8011088e049c20f85070d4208cc7378223023d045622080b3022a0aba352d2c51cf10456059867702560452351c2271d9504560088447024e107c28386a1046619d4736822702291a8600880c30bff4b1473d45dba6021b72283c43b1bb113360088677079304ac73b42af802219dc0958e78824f052c9628e7e823f19d408ad33b00bb014c03f86d52875004608a80110172030c08f812728823c5c04092e92656090496082790bfe3b3c78784370d4a3bac2ec8b5900ba07243688d08848308fc9b94127823e004406086a2823f004406180c1022a047c157812727ba1a8478e4127855e045400880bb0186047c09383c9045e515c2838f4f1e8617645ac807b022a004405082af023e141c7a780c3079208bc12084cd0176049ca2b8f4301be1e6c402878d05f6014c02e835a8a0f0abc1418115002202ec061811f024e02e41e486771192520c21b843927290f261578115002202ec061811f024e0f2471b8f4f1daa4ba47a185d907a22d64157811f1e9e045400880bb0186049c71b92e91e86176402e81c91a120e8c7a643d19daa3d3c31885a31e8215fc6cc43c98cee045415782831642045433b801100b62712157c115002202ec061811f024e030433a82af28824f747838f251dd6020478e875b0d4e3b3c1e88f0f16be004408a867500ba07243688d0c855f045400880bb0186047c09380c1278e4b9c15793b7045e3beca2883c8855f004405d8e2b0182030c9e3811f1dae045409380b90cea0abc283949b1e921a9c49480b7045a2d7c00881150cea01740e48d0d07463bfa283c6310cea0d642bf85a31b3a1a9c7a442af822a004405d80c3023e049c31884370bb5049e31886750cee3c5c7a28f81278a0a0c1f18c9519363df42ec85fd1ed6324c93f843f055e168a08fc011018602e408a8677023e10ec6ec850728823c1c0408283016e08f476781271e1e2c8400881150cee01740e48c710da30e8c7904127823e10ec6ec83590022030406193dd2729047e00880c3017602e478b8e3f0466020405b80dd888e11149ca40118022047c3758127023e004437580111e0e1b4408f80dd1e1e4c8c21586f881bb047c06e8011085210bc7898f551e391b4608f80110da21bae9928f248da3047c3688eef0dd64d741de842b28063bea375d44f28d91b4620f943c8a0f3c5c77582390dd5047e06e8011022a3c5c08f85071e4a09e476785ff1e1e4c8c21b86a51dd617645ac81c91e420e8c684805f14051a9611b86ea8bff09e47678f250d0e18c4341867706b215fc2d18d9919262d5c0e285ff039e17640e88f1317864ba410c45ff9dd608dc9e94507823e049e15380dd00223c5c2fd843b28c1047e008807b00a63c1c0a381271e4a08ac05486f70ff21f2c08f8f0f1e0e3c940a381150956141c78e411f80223c1c0a3807b00a6049c792822b01521bd4402878d01ba04542ff93b7023d17fe7928f1707a210e477041278022037478b843b246603740088f1708763c1c0a38ddd022a01ec029866b0cea19dca1b80a90de6205c386873f0f32049c7879323287a12ac77593b927da3c72093c0111e0e051c06e8f17287e047e775812707063c6a06ec01101ba108c210932281bb0374008811f0d4a09e49608f0f0bfe01ec0298ecf0da202a40a486f989563c72368c0530cee1bd4402872f0da23bac042823703da4f4c0b781c503651b4693f8f13022a1da2352c011023e03747838f0f1e4a12ac78e814700f6014c11580a90dee1fe43e58dea823f037408f80111e1e11149b5411f81ba004403d86751e0e3c3c0a38445287a16647758ecf286e05d46ed40dd822a18c41ac80dd023e09e496085db8b461a9208fc0dd023e0dfc08a80530cea176c0a381611e9e143c352851128b9176e06e86d1276e507408a811f06fe01ec02980a90de21bcc40a88170f3e1e642ed8f4f1dde037c491845328363d0a2edc0dd0da24edca0e807b00a602a437888150f3e045408f837f0df20a0c2ed46f98cea3c046d284570d4e))) (q (ReplayFast.packedGroup 6 0xf441f184cd807a497a1f1c4470cea143c28894370d0e1a14341821908323bac78b8e3108420a0c0678055028e01ec33b80bf07ce02a45c686f103e22054757879f008211441b8806e87a30f64342868308323bac1418e311e2e19dc1f38c7709963c720ecc04124bd049606e83cf286e04940638055028e01ec775828302ea0f4437988170e7e07640f7931487a33c5c21080a9018a3a3217fc3a109590496340868701ba0bbc34286750d06106417f86870d06086434286810cee14c47758283024a132c53f8c77191e319c5c7808b02ae38921e7c0111c050bfe223938e83a7004470e92491c2e37e41f18dff1e721c9c6f641258cee39047528f7d025e0f9c53d40dd81ba00440928df481bb03740088e09024b049433b8085045a0f3c0f640dd80f6037433b8125010a08b40f481ef1e724ec40a382ff07ba0f440e94449874e01c20e9c01103a6383a1eec0d9086e02da1e8c125010a19dc11681ed05fe006c06880b706ca01c20e9c0111c3a10b46fe805503a50bfe0a3807b01ba1cac9988677024a021411681ed03d207bc79c93b1272a0c0417f83cf81a20bca180c0d92709037609280dd045a4da217fc01103a6383a179c01b00d9074e0088dfd1c2237ec6f6822700660f9c05f8127a7860242092c6310cee04940939417028e05847a18ed51dde3d3c25585d90b463d041e8857f023a3292093c1d31cea379c09341d39bce05820bbc0111c120d64a1082ff074a01c401f803d1c962b5a092c301099a505c35083cf06021334a0b812503a612ac1ac86a105e605dc7a18e9328423d3c2ec82ff074a1a8c56b812f1c6d0bfe7a58e930d0a1a042988f450a2e36320bbc4ab06b2505c98b828305fe05dc76d8e99263a015496b86a7194250241d280a90d4602f471d4177850612ac1ac8677085a17644688c95099605dc75288170de602a405e80c51c824d141d286a285ff0a0c25583590cee3aa4a1382ff074a1a8c53f812f1c890bfe7c586850d020bfa0e9c6a103a60f3e93386350af9074e31885a30d4219dc1e781d31e850f3e31885a305060f3c76d8f5d28963dda1e7c2830c62168c06886850cea1a0433b83cf0a1e14d435283dd0bb232947b38ed90aee3b921eec6310b4619dc7738f691f123e3c1c0857b1926329463983c508ba31ea1e7c2830cea19dc1e785d9195a1a9ca3343cf8c62168c06886850d023da47c584cb0d961a9417fc5310da23e02092c4cd06021a1434086a1024a0bfc22184370bfd0bfe35084490a12498217ec5d91955049618084cd0d42107c05782f3262e18c4335867705fe13dc25584392662168c0928f431bc63b6c7ae83dd1eee0a0c2bf80a919261bcc37a8817100a0bf43c6835d06e201d2092c4cd0c624c5c18086a105fe12ac2d1843909ee0bcc33b812503a73b547a08f4f0afe17641e88ca502362bd2092d331083e02bc33b828303a60f3c64a85d91d52031405486f3102e1c3439f94290249074e0e99344879f0a0c31885a32662107c33b83cf0bb205dc65288170de602a40628e870afe3a5a1e7c41f015e3b9c7548175018a02a437988170e1a1cfc0ec81df03de0f1496d8121000a036c99e8e671c8a01149b042ff88920d6421b82ff1e863dbc7bb82830d4e328217fc6810d0a14c420f82f305fe3d2c7718f8b1d4a3df41e78055018a4ef40bb42ff89960bfc3688e931e9e145c2ec8d8c8da319dc14183e3191e145c7544449815e18c42d1844908961a943688f431ede3ddc14186a719511b463688f4b1f160a0c2ec94668da318c42d184cb05fe1b2c1e885d91e9d1b2e33b828307c6324c773857b1f1d1a961d785c9259a01c2350c0110c6219dc6fe8e091c1e387414185d9192a492425585a3265a38322bec2e304f5133606e8dd887bb3dac0628e9887933d140628e9286030bcc98b80110cea37fc77a8ecb00aa0f24780842d0602133405483dd002237fc0688e6f0d0a1a0477d857d00ea0e942ffc52b24c1133677a8f01085a3b2c02a86f50dee20143fc878d0f9613342ff8efa899b3bd4780842d099a39ba1eed24107ba3bda2becf010c623bcc2d186a127e90c0677a83c91e0210b47658055002237fc0688e6f05e64c5c31886751d120c042be80a9017a03147168ef7010200f435183af074a16747b393f51df6143c22e80988d4700f492a457d9e0210b476580550dea20143c6857d0bff12ac77982fb0d420d822becf01085a3bec265942a86033a2477a8f01085a3b2c02a82f30c6215f405480c51dee0c0421c84370d423bec2d193f48afb3c042168ecb00aa1bd4402878d0bfe3bec2be843905f61a8477b835d06f63be22ffc6f70ff21f2c21684cda7ee3bba1e4cdd91dea141c77b84211d9601540088dff05e64c5c2238445079202a41eec0bf1c5a0f6601e936087933bd477982fb1cde3bec2658421002237fc98b86f3102e1e641e583e107ce3bc4716804326c10bce179822304423b52179c6a31ddd04ae119824e822b1fe43804011a58a04ac08a80110cea19dc11882c905aa4e22157cf131dd617647924115822a4b14095c0111ce10456008938b022a1a14341812b07924edc11792c505e60abc225808707b20f74a2c94828793004433b84cd0bfe021c93f83c88bff133408a92c5002219d473b8e811cda0abc04293b1045a51947358e7f038a1a9c5bc44cd822a) (q (ReplayFast.packedGroup 6 0x1f763389220851b19cc146428b8ce60a2a144c6730511197631f865c8917190c24546ab8cda1aaa357c66d0d5d154e32085528aab19042aa4707901a1c1a3eac80d0fb91e6640e87988e8f20743a34717903a1c5a00bc805002d1ede40287b68dff201437f4797902a50123bdc8150f2d1de63bd87788ec31dec3b047578ef61d5a38ec77b0e391c263bd87088fa71f543e947c38faa1f0a3d7c7d50f5d1c6e3ea871a8fd71ff43f847e78ffa1f9a3efc7fd0fbd1b3e41486ce8fd320a43f5476d8eda1fea3e6c76d0fd11eee3b687ba8f4f1db43d347878eda1e1a2f9c7cd0be51ca63e687288f971fe43e547b98ff21ee2392c7f90e491b3640b86cc8eff205c3bf467f904a19fa3cec8230cfd1e6640d867e8f27208433f478d903e19fa313c8030c4d1b3e3ff86268be71fdc2f940178d9e005a366c6cd002d1e26141814704460ac20cdc05503351b560a086d48ed719149c04769810a4a223b3c085250d198e32386628cd3191c334475b81ae495a04fc081013d026e040809a8adb19242b643d7810e0f5a1edc08707b507b604281ec83cb02140f241e7810a079a0f4c08503d107ae04281ea8d7719d435d46b98cea1ae214bc677052d1ace33a86b28d6f19d435b46618c8e198224ec64b093902660408098812f020404b409d810202722b5c6490ad515ce32485728adf19242b745718c9215c2251c64b0945127e325849e8937192c24d44a18c961282333c6470ccd0a7633b829c853319dc14c42958cee0a52094c083025102a61de80a88e9700449a9473f80824952399c0d324b51cbe0088e1c8e57004470a472780223842391c0111c1d1c460088e0c8e1b0044705470b802237fa380c0111bf91bee0088dfa8df300446f846f7802237b237ac0111be91bce0088e088de3004470d46eb8d7e1a7236ac07b01b604b4090466b8a320e5439146298ea616663fe874a85fb17e410a41df80fa051c14181df02410bce2fc841285e3011407b41df83be18a438842e981ae11a20eec7cd0ed505de113814705064b7c15a872f100a1d9a0b0c2f10d1e0ba2054d2c50d420344054808505e605da054c6a101ba4bdc1ec80a901a215f47258afa8153037497b82310d0a18c434180a90956379c2d192c1282e17647658e891c5a3bcc097857f10e22b5418083c508322ada054c68501ba4bdc35080d10d021a0c0548e691cfe505c7118507083239ec298851707ce19ac55940a981ba4bdc3508231015203440b084cb0cd621b20b0c0b30cea183417e40a981ba4bdc0ee86a101a208c403f80b7083e16647438ea51d12389402a8221099617649608507088a058474f8e9701520f9c17d86fb07961db43ce459981ba1a8436a80dd0b321a84068868725ee1a0c33b8eed0afa392c53f81d1149e049410d46d58462034405b841f00fe132c1e28ee31df6390402a8221017a4cf4013806c8d4304642ccc0dd0cee08c433a92f287a3205438540dda58a03721e4c21b078f032c12742fd8d423bea0bbc6771cf904660088e0681bb03749d0811905fa499c06e868102ee1a1c13982ea85fb037400882731c0d05de08c80dd276e1a1c341817703b20bf4266821a85fb0354117824a82ef03541178177049d074e011835482ef00441718e06823305dc08c8f0682ef046478980dd023205dc0e982830cee0bf479241d3a76e3baa0bbc0dd047a0464340868705de4edc91980b3088e0f1c1e841198232037400886f31c11046608c80111c1e1bcc06e411981ba046437980111c3a00449db86d48233046406e822f26e905860b08e9f017e38920b0c0c5017a38fa08cc0dd276e4c5c008863302c2074c7048f431dde3d2c06884cb02323d3c2ec8177095904667a5842b1d264edc28385991e8a0f247a081190a2e015c352c0a90dee1fe43e5850083a703740e98f6f0d4a3ddc35380dd276e3bd474c80111c1e1a1c33a86830de2049471d821b1d7a04bc0f88a5c83a7037437581d30de7034411793b70d0e1a0c09286f10436092a378c0d125c51bae06e86a5a72a16662228598824b010494040dd824a03747384503810a48ba092c0dd024a3c1a157c04100e1049606e81250a061a9415746d58cee37fc14182fc855f19dc15793b919551b4622185a28d9703240b246a5810a004433b8e03019e0764351801b007a4e7c0f546a3802201b470146a18bb23e2a281c0dd1e26037409285028cd7392c2bec03f00d9140e340868705de50dc7678e8d0dd63c9402a85031e3a15f402a814700f638c405e80a90dea20143c684ab265117fe04286870d0619dc98281e88a0750dc0a3807b0cea132c3538cd31412056c0ac850301524e4c3e541258d061a1c06e8125010a08e433b81e903da05f410e801b00224d8470143c780221a1433a86810cee380c7468f1d018e132c05b843b0a623c5c28b8ccd191e0aa46c9412581ba3c4c06e8125078e3bac14180d70cea490400886870d0619dc3198e031e3a132c46481d9042a3abc5c781f11c6200f404d937d00de48ec95f8e571e163c6c2448c84878f037476780dd024a50dc1e3857d80220f6470143c78d0e1a0c10c8eeb0506015403d80110cee380c7468e3101a602f40978a47150629fc0f883c5078e4cf40188e4e87c71bdc05443d19dd60a0c33b8e8d1c623c7409784cb14fd049609280dd1d9d049606e83cf024a) (ReplayFast.packedGroup 6 0x3bc421528781d2039c45348699066216c0758868a50b0f142f0527d891a49d613292678eae1ec2932c6c10d6d496e12782128b0f161c31e50cf8f261f7c2a9507181020214041903b219e04d48385257843202c4055824ea4ab14fc31e522f8032007c0d4504992a217ac44d493d927a179c4a8503fa09240fa869d0b7026241a2824d22f210604c4824503fa07e434a83ac75720e9494e285852ea49f11b420c524984aa4a7a921c4fb09a11ff60148063275a1ff236cc6d9091948ee05880ab04953b3e767878ca4673c1c24550759026196281fd075026a40fa917c12d025e409a825c131209548ae11a81830385488611792d2a43b012404d51878c8a1d3c3cc81f504d13e3e2f581d110321d6414341898312062c31e4f8b81b211aa708c3031c210d8621682fb0afe0d827c4c57f06bd3e16113814b26713e06065820301353df632886aa9eef08b41254f6f886e11a27b5c22d1ed53db68c3822d23393dae0ff817d03c90a16339828510013da62d98d1e9ecf16b42d38d1a904f209c4034f6388e613427b0d22b0cb13d7e29d85589ebb0f9c1f090289eb70bec21483831c97392c1ad4f57888a1aca7aac02907ce023a7a8c04b01f93d3e2ec83cc9e9b1f4c3ce4bc380722f0a7a5c085046e02da7a4c38f0912130a37ec38f0912018c37e80f29e8b013c0124f4382e607c49c84f418a8a18f279fc245054617e404982189e7315c42fa85f7013d3cde218857706b93cce05a80af0386006c038430b887a0c2a797c5df054e073c14a42518196026a124c251015a0922796d28b0ee53c9e15b825b05293c9662f8f21963616d46284f1d8a72155278dc1011fed3c5e277849a9e27170c3304f0f893618dc2b54f0b819a11aa185c30b06dd0d5e3ea87ee869b0d3400e83569e0f1ebc3ce4f0189f6136c28e4eff8bce3a4a77dc7ab0fb6154c310848a9df30aa41454ef7868a128277ac33f1de711dc24f4ef1867e128a777c7930fd61782776c6370ada15ac0278307069d3bae2778ee788ee1272772c3450ae13b8e3ae8ee1a5164e1a76ec2a7052d3b6e38d879c9db3150c0124ed789f6134a76ac7c11d9f1eb42464ecb8c9a4a72764c23705913b162a18ebd8a820092743c4e71d0d3aee0a6852e9d6b0a8434e4e7d89ba39f2759c9b5059d3abe077813c9d531fac3c94ea58cfe184c94e4e9fa72e195a74cc25505193a5e0be81e69d2701fc03e8e7e9d231adc35a82950472111c3054e8d90161fba744d39725393a1e03d80791d0b055c09d4e7f8a76178273ec47309a939ee04080c9016d39d602480989ce34bf4a46830524b939ae02581a89bdb035c6f64e69a6921e2a733c35d0bb6019272fc0d72709395e09a808c9c9f19240d44e4b8bb6018a722c03d01313906119843b0c1514ce2fc841a8a5b14cc346852c8e430234390815e9c7f034471dc04324a538e605f803507e6024271bc24b016a11a271ac0d9049538c601680648b27164c31e4e2d846602da715c5490c7938a6285852a861b0c3c186863c9c4b08c416a8e1485cf20a41a742e185ce0b8434e4e23886e0dba206c47709350846108840c9c3b08c406a82d9048d386e06a81649c2f05c459093e49a1334240db4e1581b2093a708c39f06dd383e21287969c1b08c41e34e0b85ba1a72704c6bf0a161ada703d3ad011d380e26d878c9bff08cc1234dfd8466092a6fdc0d908d137e611893a29bcf03546f34df5844a4ce26f8c0b508cd37b6292816a9bd71b0435a4de784620b641274de589e61a726f1c283028e04826f0c25b24f5377e16a8231049d377611883009bb711dc95f4dd98a3211426cec2f706b536660af808f0e434d243904d8d847e4992684d33306bd32b637f86ec995309541434ca587e6023a650c4f30939324e3b882cc990710dc2334c7b819a102c04c4c7380460d42638c79725e9319e3cb936e978712240794b8f850a48c25c6c17f03552d66977819a96af11149214b218dba4c340d94af5808201b2411c8230e812b5617b835c956f14a40b6440d881a026a10bc445016d084e10b8699042529e6181839f06a5291e938855894074a4c26749c5819a102404d494b86060d4a494c67f11a31de4167482986120c1c31e48258d7e142c35941df8262077a411d35503351d969a0876483bf036c0ef4821a6660d72335c0530cd5049e03c8126903f0154970481d817a4cf202ec42900b91b4e02b86d283bf088c0ef417780aa05da40dc07d2755205e061938281bf01fc06f481580ae4d5a406c079275d2016336921c9007169493e47ff8cee4a123fec07927e51fee33993508ff3012c0d147f7815a4b3a3f8c39524e90196029806480c3014c030406780a6019a031c05300c501a602980688bc719bc2f145e18cde17822efc66f0bbd177633785dc89af19c426b44d38ce2134a267c671099d155e32085568ab319042ac412180f604820d9c0550365024603c809083b701f40ed412380f6048a1aec05706b9023603c808c879b01fc1e6435b80ae0d6a1b0c05706c10d7e02b835e836f01540db41bb80aa06ea0dac055036906e602a81b8879701fc1e5408f80f2023a133c64504cd0996322826484d31914134448f8c86123a249c643092512463218490891b190c24642638c8a098a32cc63f0cb11aa633686a8850f19cc14344d58ce21352268c67109a1))))) (q (q (q (ReplayFast.packedGroup 6 0x43be2f485e71a95434e27584e91561412e86990eea087410c82590d6a87313bc24e543793e213844b653ed943227bc19089faa7bb0dfca014f678a7e166a401cf671005303e068824e8fe33d9c80787f120252a966078cff01de2a927b3d3ed27b9346668e8f671a3150ce0638d8ca58f00f41d792c6a86305c411381b29c8b031c722542f807e03e2a16c1ff0ace069e0be81a6824f02fc2138126a5671384959542b8c7a20a4a14c5470049509e2c68eb28ecf060c3b3542580760e242a78328a8471acc1645421a842508c522819514a5508e0c8819314d550865168a3b032e28ba304c01d01ed181e30380b50c11507631586310c6e4af4a0dc22f038550661c383f3006a02fc21182f7269e1e2c99a877f0f460c9c2598450a82f0bdc2118e390dda505699a835aa827059c93b8164a81b17b42a952e38afe4b8aa05c4f309415026238848aa80f1374239848a9b3300c46cc540581c23baa7a6cf4d0a3d410e09a812d2085500ea01838b07224802a01d1e7072e47aaa00c135017a023a9ffc6ff0e1d366609a8d98995b00c405e8caca7fb18dc25053fb89e6128a9edc37d27b54fe629f856a891f1eac2474e0b85ca382a9fbc75704d14fd632c92af04c94fce1bf91c8a7df0e548dd53ed87060dfc1c2920ca7d705d440f533f84424cfa70bc1c51c2d4f9e4138738a7cb11dc78b53e381521c8a421c4dd10854b369669386a7c313cc20653df8c3209929eed3dd072a0e5c90153dda3fe0e6490053db86ee3ff29ebc53b0bce15529e9c53f0ad94f3e2e785cd0a7e15c240ec07b10394f2e3a78268a78f13cc77353c586f246d2656c13519593bde23b84f31ded4f0e32686a8a77b0aa495843cb85f60f2a9dcc80927671d3c13153b1832a1daa9d7d2d50cb932b60478cad01e54eb68d88fec9ccf1d449c3401589c61472003c015000e399a9d5c02f00c64e86194939f8efe1b7a8d8c37f071646c29cac6dd26020d6a734ce69011d4e4e2fb9278a71f17dc34e538b81d63e8a9c4c1c51fc54e169448262a7071dfc19353818c1a16829bfc779105d4dde3a78264a6eb0a7c177536fa15a3e749b5c1c921354da69339386a6cb17dc2b953618a7e167a9acc6e30f1e0dfc1ad800900c51b4e36981b4a6af07b40f3935384b64d461508296a69f0bdc1ba835aa68b05c4971c2290369029e1ae80a703694b6e00e80210046485c24f4f8f8f021e6a75dd27306dd3ace222836e9ce3100448fc30507ad1d760a5822b281914c623d83130c79118600d80f6878708840dd43bf8696012c2b841d782b60756759865c81db193c30b863f0d7e3824412850b054e08fc076932503aa164c1918ca711b231ac6448603016e32ac08b8c75096a0efc63f84610a62053454289cb09d6075a1dfc6170c2613a42f492e286470b0c70441d781d20b3c24687ad0ee5075626c84f1058617ec63f8c97268a32aa08bd21f0a5503b6327811701da372208bce09104a03b49a7823f054e142c30c86170c2618fc3018d9f12a22bec08d82890eba1d7c3b087ad0e361f0c33f84d5022e13bc2788d7f1aaa0fbc1f5813b0916053425a852d243e348a08bc3bd0bca3824412823f12a202dc28586bf022e355423085311cf6498a08bc3ef1d7604ea089c16308c214c2076d34f1c12209411f85fb054e142c32786190c2e184c30a863f1ce213bc278935726a24b6c3018f8f123e248c4908d3b016e17a405c867f10321e743b087e90f5e0a1c14485dd03ae0754089811707860efc99c8017064603b42484f8f89e24d4430c86131f1e4d6434d869705024d1408d8903051202dc3af87610e3619fc2f38d4b26a614b406680d9043208740cf81eca6a713c49a884ef26ae053409c80e926a54b6e6cd93451aa139c6412850b0d7e39c421d852a9ce3164c70486190c7e184c153934f1f1e209411f85fb0a161afc33a86170c1639c49b080811136248c4879345120614ac299845d062e23cc25a848b0f5221d43ac92daa6c31afc285852b1c12209411f80b70a161afc9aec0d70a5d4d665e39345175d4d5e6b293451a614d4e502934513dd4d4656c9345157539c6043948d25fa151423d80b704ea118431e85310d2239ec738534f89b24d1c2c9c50b104a382435f86750a5609d423b864b095a126c2c99244a68f4d1c26e84e115954d1e6b284eb15b14d163098615078a17a43c987eb0bb93c9e14f8f26985b30b49a2897301d62b129a2c0e701de27d2616c9b114d603a4616533d8386007c05b533b8f7a04ea998c677053e1a72997c4770c7949de3639276a65b00fc039532b8b921982994c53b0aa54c9e30b861924f94c9615e9264a647193432b52f58a7e4bd298ec3310686009298cc049013d49be322926ea62f45148ab85d922c14c563628660a60b14fc97cc3690b3d4bde3c6928b04c54bd62df856aa5e70a9c35a52f18d8a1992918c5390c8248c2973c2fb25f14b8e18d9232a5c3117429a46278c4e4b7e3d7848aa5b7046c14452d7a10241cc0979024a5ab20243a79386a59f0994966c75710264a72960c081010a086410985f7245d4a263ef8752a4df49bc3b548af90121d3c3b54883915e06440cb8882915f21f40c988aea0e314ec2aa5045810a41c4822812f026241f2822d07101020214810812d20894a1e1e285dc90d312cc421c473091920ee43492871076) (q (ReplayFast.packedGroup 6 0x560e2a3863cab03065c0ca8b10aaff55fc6c884e115cd55fe26d84e715b555c631b9570aafb0d1c20e557ba4f60a5c11b81e6aaf355e453484e1187155e626d84e714cd520631f9480aaef18fc74455758bd62f02ab9ca8f09b62a42ab8c1bf0b453a7e31f8e9eaadf0e4c1c6838123cd55b632694e8aad7096c93654fb809a0d42a40d4fb0f1a1864a405569a53a063c4014d538c9a193c6a94e6f862e0384737556783222d82737d5311cdd5596ab28abd09ca2b9aab2c4ed09ce351aab0d56109ca139c55a556389da28e2ab0cd4109da2b7aaafd55f1a9213b4574555f89ca139c55f555daaba30742768a68aabb13942738a62aab7307c2768a6aaab3013c02584a09dbb4ac40888edcaaaf191c33b825b0c79524ea4981e6aaab555426d84e1158555566af84e71581554e12d829c9ec3179c7b09328aaa317bc3cc52dfa5be1f82583c197032a2c1a568c4eb15a1553e9389328aa9b03ac24654938a86524aaa0c7572a812b4626e84e315a1552e3ea8772aa93193ca7d55478bfa1944354554588e648caaa1c3211df5550630c8262aa7f03aca62553d825249eaa9dc0e9137554e6315859aa5ef191497b55379012039c9e55505aa0a1f82746ce8d0bb93b662b9856d06923b62a9ac195161154ce0c98b14aa634a24134552f8cda1934a7d552d82b63d32a95c7730e0e043a919c643246554a67968268aa4f1d9c7255525a986099aa91c089027d54863d887090215547e1b484acaa3b055c0a989aea7ef4fdc33f55198f261faca8c551b832e09a2a8cc53d0bfa17725bfc5eb0bd22dfaa8bc29f04b60adc14b5515a45207eaa89c4b12a2303bca62550faa1e544455784e51585544627384ed1a55543e27484e309d62acaa86c0470131542e0ab8928aa0f1f843f187570f5e541c13355098962531699394c4aa0f189424855058f5e124a957d2af0cad41e683c9091025e40daa81c1951e3954063aa87570f5e19fc30e8490a9ff0b0c35b54fda8be1242a7dc6451d1153e633b825b1e8153de8ef91dd06e64762a7ac3b100860ee2468c8d1105d37860948de0a9e719bc29d85e729e349c42aa5471916651c449d4eb58cee3ad2a77c6750c7953b621a846c96d316e42d68b68a9d7055c0a98a0aa9d3200c94e54e78b662aa2a72d48d086a10724eac9d51525278e4f18d0f0982282a4f1c4bb097e278aa71c15712ed279668884bf13c9538631f864118a5537e35e86b6a9bb4f3c2b954db845a07b2a6cc01d01f9535e070826488bf117c05b54d58c8e1b0c34e54d3a76a4a7232dc0eb0cb539fe2f38e7ea9a30c4ca4654bf8d821aca400c66f0a7a193c40094bea99f19cc924c64524914a461548739252232a2a66c7af0fc1521e9c392af0e71062e0c5817d0ad920b6a43882ca99712c425a8d12a99318dc25654c786764bd2a62d29d28c320243a787ab28c1530e312848ca983035c23653b9a7721972932c2bb24c951f6336947ca97f202432c53df8f321e34404928b27be1962a5ec441297714c4a4654b982ae04fa9fcc5bd27f13c1e7838490a96f17f468f54b580da0ecaa59c5fd1b5d52c62fe8d7aa95f03bc075897ca95b17f462b4803a79620223f8c8030fe152ae0778ad6a95317f440254a781de03ac4b354a5809e06a2a51cf2d05a15286074865aa93f00740d4549d88de1972a4dc46f0a3d209e413929ca93314f42fe85e2a92705f42b85491867615c2a47c349291706842b8548790161ce2a42caff01de3612a40d28b04c951fe31f8643186951f63cc88090e711fee15487faa8f719b43cc8809264551e6116824ea8ef202432b49d582aa2752a3ac49328e7499c1344eef8c823bbaa38c6451ddd51b60ab8138a8d312bca33423582b6258a0c1c183046a07b2a33c0ef02ae422aa32c15719d13e0e2f38da89d473e0c28985191d45518e2f38d769ddf19bc2f38eeea8c31234a2fc62504c93bbe29d8eeea8bb19b43268e88a88f4e5c32e4bef8ce619bc5f74f839d42145c7c15433895e12c460a542d8cda31763378c5ca80312c425989b8a7e331442f38c5a83af12fc0eb4721817a1c82335c0c30cd5003e01c800e9b3302f46cc535981864d627c2c0551f094f7611193f080bb030c02e53db88964f729dbc08128654cbe1c293da90d31374434526d8c964cba7c4c4311f113da62d38f68994b02fc652525381b23dba7afc2311e793b5e35f92529caf00c472b4e9389b63b5a40dc2231035037e21480de902b089440a480d80522032402c63f10093a06027942c9cf300c4a004e7784664942737c5e71ebd084606682108893034422447f781961fda008c01124d939b603d807f1cf249fc73b807d1cde4edc73694471d0218c474943d38d820f4aa0ec58b2839516e35e8660a4b31b0c92c4c7b808a31eaa2cc6bd0d69515e023809ea8ab15fc369545180f601f474c4889929e22244595131888e08e405b4fe1a26207147f04e938afe168c4a248898c8a3a4c33785e511321e4c03c807d0b3207ec0c888889d2719bc2f285f712763aa4749544f90161962725c25b04f50f4e15e86b481eb16ac0c985ef1e39003e24480f480070f4c001800f1c95001e00381b6a89718e42cf5449819a0272a21c441288308e430546d3800e1b4a1e1c175078550fe35f86b6a1a71374869543da38e474c2ec9180a1df43bc6e085ed1aa9) (ReplayFast.packedGroup 6 0x55c273851cad3b37442f48d5aad37087410d824303d95a660218072a6cf02b49b356978102021c20d56958506132c464409b818e026ab49c541066e15aaaa2c4dd09d223e2478c5730ada15041a7484789ba551241fc847097612fc41f4847908e1304478569188e61242b47c4f70a5d3a9675284e309d233bab46c543033e15b20c5c18b03d95a2e8a09013038a45c20fcc1d103f15a2612a9682ad0f0d1420e4c9b8ce219cc64d5677866e11e42504c79acee323c26f8c78ad0b17c42f58c7cacef136c2728c768d5b186435648918106021493d4839907221ec02f8890a2f3021cb3b5057a2f2415c0f89134ad070aa41445681815602c4123567f84fe09eab3ec22d03d1079611681e4acf707441435679809e15aa652c035194959de1828024a8f718fca3d567587b615041828570ace708dc0f6547f8bb2076a6f1d48d01b91d463a88262980f1914a3f4b37980e2cdc0c88b9c847708ec0e1471381b6378c38993dcace3110c1b7566f85520b3a59ecb3d16ca113c5a2566dacc218f2b35c02b00c559a62f881fcab871394ae1566783221daab32c0ad0591598e1be83971fd9598612e8024938b01244e2565f815a02bc30848018c7e20028a6c43908cd3f968a681c91fc9597611e81c299fb59744ee84bf19f9597625c84b113c1584e8c591e5050643c268ac4e5089e147a509cd151426584c6b8565b84aa4ee2b2cc4ad2caf18ec13d565585520a1ab29c0eb2115000e02b800281fb013407e5651815e05b2b27d14703923f6218ac47b062922be4578738a867196439c9432ac9b308c2278c12905b20b49e1429182220a4461084d2ac972e9c25b89a0ab1f065cac745dd8a7617722d4c5a91b9959262d985b51675591e1b483b6ac8b19346d24d838cda19bc6c156439aca137c6984cf7864233daa9ac1972a6938a635f8e28a9ff142ca7f5533aa662e02b04d609103159069bf86aaaba31b0c95d4d678d864b8269ecd3d09ba137c6994d3d9ace13a469e4cf7863e33da162c2c52ba20a52ae7c66f09be573aac5d58b0aa958fe31e94298a8a50a2b1ec333094158ee31284d0ac6f0384b1b4edd9012201c3df921b1dba1342b1cc4b11865209e3268826ac6f0c5c2514b8d809e2e32b1ad2930fb958ce25f89fa8bbf073c2fd85deac63073c0fc562fac121d32b16c321063e33d2501ca030fb158aeab18b40ac53021c05b54b3a96636eab13c5a50cc139be2068e6f1dcd530e25980eb0f1a4a7c3d694c2ab2b56542f585e717a9589629d85deac47136c3cc554f8cde553a9c2c193130141c69c29070ac4319c43378d94ac3f19c43378d9e9e5b3cb4132561d8d7a516422fc4470d6d116622c845eac371694a2d5619819e01d2a79c64129e5585e02280fc8ed319dc3b456158b86516ab09c4bd1a0556662fd84f72b31584611c8deaaa5b190c259952ca8bb18fca2e560f82b6569ab06c47b0c79582e976878aac134a4c26852758ce219bc69c486981d649d443455c3889e570ab03d31d0ad558161a1856ea51f0aec9474dd58cda19bc6ea5603887e0f5ab00c53f2bed57fe0758868abfb0da41dc474182e6005c3a09390abf705f4ae9553f897254faafcc53f0add57de1b4859aabeb1344610c4f70d6d2eae0ad82d08fa31f4494e4b85970a17c42f48bb8970b34bc2f58baa96ff2dfc6108b848fbb11cc3ee55f3856e392aaf8c473244557be00d8023069d57b6253863cabd7185c91952558c924952752cced09ca33f26d0c66f1b413a26752875704c6187c30c8e88a48711cc92155e9ab7e1e6268acd151425579e6bf85eb1775358e338866f1ac5579693f84acabc72d8c2dc8d129a2b12cc25b8d14a867193c62c4c0d9b2211cc6b84c0b9816305462684af1869302e60694330976302a606cc0d096a30aa509ca1313d212bc4fe524f8102021c05580b3249d484690691210a2e4842aecd5d9052930fe338866f187d578658d85b91825577e2d78c56abbb18fca23520989f617f41e29208984317c461051e18106021414c511588ee53ba888d11123c2146488a51118a2a144c88855dba226477c28b91e2abb3097c01255d78a860632947c299010a4a3a94fc645253d575615386b69d4b204c75254e5a9ca106aae9c22d03cd4a3e36082bb251e0a64ae8c2390d691da614a87690c79573e40c9293244557361a2891eab97572c2f485eb1765572e5f085f11ab157266e985eb17c9571e30b84d4ab8b376c23655a1ab4217a42f58baeab8712f4a96545fa8be1342ae0c44f1a453cbe29e85fd1e5e3df2adfcd9f0bd62f1aadecdd10bd62f8a5efcbdf0bd217ac5d84bdf97be17c46ab55bb8bd234eaa6bc4710c4a535aadcc25304c556de0c88262ab6b150c29f8eba979f17ac5e755b3847a167aa63c5f5298d535ea6b84a0ab6305fc0d155af8a7e55aa6d0c66d0ce23682ad6c1112b57096c1618296ab53096c1618294aa8b19c4aa255a78f3256963b882d0ab4705a484855279e4e0adca9355a19aaa17c45ee559f89ce139455c559d868a126aacdc30507b5566635e86b2ab2f11dc25655959b8217bc5ee55938d2e126aa40d4810c26187c9675591868a4f82ac7c7392b1b48b440486232765562e30c9384ab130384773558782aa04e278ed2891e3951b6273946caad719dcab5556d832255b2ac2c197032a2c2aaa3c4fb2a8d))) (q (ReplayFast.packedGroup 6 0x3a9e25583b297072c5c623819317052f2eac295671795389e31182629c0b192432385c69bef0e8c2e74df3add2018a5a4c6490c8e173a243d3010f65118e23186930d2a1a2432384870206041476e84b9097e37cc7478ea71bee09fc13882ef024a0344741807516920ebc29a4df3890e118c76e84b9097e53d432486950c961a446f983d903b2033c03a8e05169230b4b9a8165016a389cb5b821c9c4f1924325942101ce54ca5a4c6490c9635ac5a481951855381606780751c4e3ada6f9c463090e04147028edd097212fc323827f0c963ae45328c290252545c6f9811b17d13ae63258649185a191c13f94f50d26039c51b8ac32e662b3c094971b2a2e29f275bc06d03b2010c75b4e2787b207647138ec7075e0e9c75f94191d713b767bd9720890f121c3238a26890f26dc32589fb096a279c2588a1101de121c24084892e6e53d4231862f0d2a5aa4b9484f712be25f44b7971b0e723b744b257378c92192c61657298d261a2431684ad2e5214aa2edc5db2d99562e2f7958aad531a4c76bce09104a38a67148ed7047e5aa2b9ac6930d12045e08b80b6ae6738244128e291dae0afcb544f7b8c8e12e407580e914e539e69a48e789d373a8c7bd8e9aae634c043be572f8846493692696cc9ef7145428c8f7aae5b10041aa40c7876e0ee4063972b881239d2b94c39d07463d62734c0bf2d9a0f9c7344aa58c92191c552572781865aeaaa7c5e72a9d5c96021894a822f142408b4d6d9ada12fc4fb57218c8e192c61a89fd01ce2b32506c4b109722832ad9cacd01d629caa7ac64b1075314e25884b914212bc64bd8acd09662b9a231c4632e3e19243238a3f01de3c92231d71f0c92191c23185b51e4a03ac5134463ae3e19243238463096a3712231d71f0c92191c2318aa598a603bc57840c7819a031c1dc4463ae3e12c42318aa506d25c8a552c6490c962a92231c6491a3618b425685a50c9218aca7a846308725c84ad997238c92191c2d3446388c636a2b90c64b107602daa7ac6930c921a241dc94f524be14d46d4571f8c92192cb8f8d770c8e192c2da8d84ae3f192c5a656c980725b22b8ec3690b9d5c6e0ca88aeae3319cc91b431186225232979c5fb25e5562e0cb958a9df73beca3b55b3ab66166a639c01b18e55c5e022809eae0f5c1c7735715832a562ab89c5f725955a8e2fb856cab3b13ccace514f888e5a8a7f3cfe7229e071489b425784ae0992ac7c64d0bde563a9e1c4fb27853e3e34b869b04310ca617c83cd1f1e0ca204dc03d01355c466f1830501b95c3e23b8ee72e1b5bc424d4a0389ba11cc29d8321281a0f14501570b9dd613bcb83c04d09354346223944ca07b5c1c868903cae1317d42b95707826a40f2b82c227037151562189454a74300bc17c83ed27425c0e05d8064a6bb050c062940e88bf181c22f860aa41708e40f651fda32644ac0e39146a3f71b04b5086b6a2db4d74295516b8c8613ac3cc5169a2d245ac8fd857f241545a68fe91690aee45b28fec57b0af247f2b80c01d00e15bfe8189077025e422ab7cd029203e40ac218817105ee0dd4971503da08e04b481e50d1826243422d3c5a72df22ddab7ecb6d163a065c58856fb8322064c62945a7adf62dac2d38b70adf716bc2da8dbeadf337142d58dccadef16dc6e256f5805a018ab79c4df15b15bc602680f6addf09c406e56ed8ca6173ab75c17f0ad91bd696286f4add31b8c3dc84c2adcf0bec214835cadcb00a403156e389de14d23e4c04f004a0cdc3e4506b884e10c483556e1a59214d2b6fc1710369576e3c386eea68b01040d481a30bee15aa888c6c30a69285688895da8f9b00fc07b45bb8af24d1439a87cd0b75276e50a8cdd13b6055454d4a15adbe2ba40a98a14adbf056c0ab897ca49708cc9f4924aa83b507491085709bb30dec6ec56dd860a580ab6dc4b909d655daac6d28d2565562eac686152b155636ac68658adb303bc985c4eb2989074e02781d303552ede21084528f93013c0d545018a02266c25889968a0312fc25c8bb682471404091930b0f91579631f84ed28f9511e31f84ed288d4bee93595e49e170ffc78552978d861982002d29709a1000603d8001000a4beab6bc57f0af246fab6ac5e916855b4e72f843709595b460428081042621eaa12c3e128495b3e217934ead9b10a417d835aad97036c0a081228dfb00ac37e56c985ee0dd4b63c489064d5af6b5e8770ad8b0a9c61056c389c65422158c22705615b069468138a5474a8c9c3537fa6fe59bab5fc43102e24b8ab5ec7432d1b0954144562586f247ca938d2712819535e3a7867304aa1b3c3cc84d929ad1b6636c8656aaab17dc9fe8570a6b3108c9ac53dd828e4f726b3c4f11acd17762f385dca9c3179cb124ad195a25552a47c5f9291d4ca62f393289dcb17d477252538746494a72bc0bd1cad326e2fb968c882f19b464d44158c8a53821c0c4170d2e105201bc03707020bdc2a7848906550d862bf836126674ccc0dc52e38afe208497156bb871600bc03156b980824aaaad2d4a3270d461e8c395a4aaa31904aa856b7848a090c05b56b589be1e322c9c4ef0b255ace0a9929aad6300fc03756af8c0a1ad2b56c0ef270d5aae026834ead53035c9b956a7a5665a969469386a537138423980e9091a4a6c95956a384663cf2b50c2bf016d3cb6796966ead3f) (q (ReplayFast.packedGroup 6 0x29125c0c0e701d22e024cbc99712c203bc4c74fc58ce219cc64a4fc39eba42f27dfcfbf218a0fb48174fbf87e60f848164fbd85ee3cda7dcc57d1dab3b5479a4fb7884614641bd84569f5b00741b74fab809e0d523fec0bb0ff938ce323827f1c653e9e02486490c963e9a7cac3e11f2a17647d4c7a1266e0f327d3c3052e593e561f08bb69f2706544af4f2d8c8e09fc72c4ef181860e5422b941100c53b562318e589d77118c7c34c938c5657da229d39d08a5319e1118c66966748ac910821a958f0ffc1ea4987930e44ec8af81c51fe5261e4c381c9038e3ef24c3d12503963f224aec975158e03ac536494dac9e464a4a3d4af2a7629d2205c0cd0816453249fc1c703923f0a49bc93f126d25062398ed5099d24fe49f815b02aa28c249fcb3102a628e249bc987130a055c4af48fb9fce23ec49b8fba9267034cb58490f89120dd44ee49078a9e33fa47fcb13160e2cca47dcfe70396071c7e348f986fe0dcc80048f581a22366021807091930e248ff489f81a201d244dc5e92b9d22560ab92b2835706ac45a41f58bea07d2441c8c303a223fa43ad0432dfd2196073948083eb13cc1a29696835706ac00c884f10ca07d425f893310af03dc77541f590ae07d449184e110e907d60d589230ce207d43a687550eae1d6438d88131d96257433188d904aa248c427887502364acc1448155054e382449941f5816202ac00c808501064e1c134826511b2094c30c89410536093444d957701ee07d44414865909e243c25c80eb261621d242bc84f01ce21d241dc4ef1de120e63388673119120de41b88fb09b623e241bc4df09ca24523b2d545120e137c47a460f867e10320d5c959128e06ac05980210032007c2d288391d76516c287860f1bb61d92307c0b10b4a006400f88390166516c33086c5010a1a3c4a38de1059202ac0b5860f0a1e03e441d886510ae276c41b81c3112a01b49b58fe51f4e1a9c7d048398b4a20e4447c6610d1a5c3a41cc93f015602c4127883890af021c0419083211a41bcb4a9086907324fc4a3801901f220ec432894d015605ac00f85a51072068c44f92c090730064055806f010202141098857107225244414865815605ac042904520fa20cc432815b10dd215e04280810426020c7cc8f9b111e215c7c8494d86d206aa4a4c1f12125251e2d2929712b1250614f889091170af4704488189ce542a43fc2551e5921f62d28385280506ae0d580b10156256449f887d10fe093c960487f911624fc05580b1048e072c00c801f03462504139912a90fb1a3cb13485582a6039c83f483781060214aa9887f003221f407b88371102215405580850106054c073816520de41f41419082928302c40558019003e091c0d18936927f169498a49378392072c89148cb88524b9a41ed3352d9906ae0d58895107a02cc058860b119523362fa89369197007c05881c3128e23344658fd0926f493c19d969691cb23240e8891c91bb096c44848cd8af215dc8a448cb8af6402a44bc0850106096c14d4895816202ac2d2824f262a25620d5c1ab0b4a3d9c4ac85a52e29223e04080851fa63e540f88fba91070204811487ba03a153c81447658c0e1d920d5c1ab107b02ac00c806c8ecb251c481808712ba24cc4a892091245198e04280830ec906ae04280830356198c3b2c2c32aa5198e0d5883d1fbe21ecb90857b0d3e02c40408019010a007c04185a50cc6070c0d48fb71f8a3eac7c9817303e209c47e593dd0eca206a43dc019010a007c04185a5126e2524467931511ce22140d488b1032a1dac7d48fb90e9e0a0c64941ab907a02c42d281ab10f625244a688cf262a0b2447382a90162006400f81c3110a06a47e581c71f7d21ee0d5883d1fbe16942bd887b0b562234058801f262a0b240e1888f10fe5ccc7e5487b8162007c49f8941119a4c5416488e50552070c7e541ab907a3f7c0588019010a007c041825b053606ac44b857b10f6225444181c31f6d21ee7ef857b0032007c0d5883d0b5602c400f81c310fa21ec0cb8fb6912f006400f80850106096c14d81ab1e4e02c405589371162225c0cb82471f752306097815e907b1694b40883d016602c413c9380907b5a0441e8958917f4cd41ae489f8d1e198241ec083010a554c2d293150156006400f81a91fb62374b9988cd10fe20f444f88bf0b6e065446095d1119605b40ad8facae67006400f81a9010a020c15488e511465ccc44048dd8032007c0d480850106250446e888f11765cce0ca97329fb702c4055824f1fb55cce7d482831f715ca604280832e510a66042808305420a62b94c29f05315a06b0d89589fbf256404080b101560064042801f0b4a4c540d4925b2d023f7ab90c93f0b562232b8ac0b30162516c3064ed98bea3b62401c5b5032a200c39c4e238616388c20c56e98bea15aa9fec4f3068a4ff477256a98cde17a42768798ac8316d4b8a55d989ce138c5624c8f991e138426e8a7c991f29fc2758c848dd719d43754a819502323c2738a7e9503138426d8a809b272b742738d92aae755cc27384e119995616150802503c65762a45c5f70696522aab3c21b01960262a99c543033e3b92a7ac2a92c8259ba072c25901ca09929d9c4e70f313dee15496bd2cdd3b76324864b1e1229e47864ebf86424ca275cd3b30c46155a75bc0c31e2906de0b881c5036d) (ReplayFast.packedGroup 6 0x597400d936b00d906e60b990370892408a0b9d36b078240d40b985750aee40ac0dc902f0af2407c9159021035616ec80d836706e20e8481490310a3213fc21e948320450d9e0388f331f5906e6069923c82e71cc48178367205610c41e09035259240a41bb82f706ba1e449728173203e08a406983c1206a06e41e181c7204221ee811901d0c0308b4300417390f648ac811922102e521ee2fd83c106ce48242d04173878240d4398902f259240741b3902b086240a41bb82f706ba1e2c9a080d3035640848118173290608bc21a902d0f97092c0f7947e8e6340c41b3902b078240d41be953b086216ec80d913b1f6d10ce9ce902c86cf0f0481a8433015e10dc21e902f205a408c39883670e7e236481483811eba57e443d838919e11cc62198437205e16ec80d84432066145c2968dae8867408c21983c1206a06acb6f85bb2036034497f940329064084118901f00fa05d481380552d2a050c1d2902f037654ec9aa96fe88670f0481a81ab0866407c81180d1290510ce81184ab20664b9c81386a70b76406c0a28433078240d40d596df01a24bfc810933f22921cc4a9d87cb205e0e94a1a846ca5cf0f0481a81ab204608c4a0143c1878240bc45fc3af1043034c03a43c18b76406c8118e3f01a2509c9739739078240dc819843f095640c445f88210e7e4072973c5bb203640b4973948120550f06a408425204638fc81493eb2a7640ac1b982f707820d6ab9cc4410466500aa40d02301a25202a57c043075a01ca9f5c5bb203614648184ad588460dcc56a5373a042050c9ee4fe58b1a182a39ec73d204539de11e858f267939061818fe48e7b40d421d8e211c3e03641198e410e7a11a47c48e25a04a036470a8e0b0bf2092a39ec58f203e4dcc7c8857506e20ea48189029005e409473b8e252036409c6fc82270dba1cf498694af20393e2623484f108d91d7698a901a82ef3e448118233045e08b481b901f204215e40e4933f0e6a4f240bb902b070a3e220bbcf91204608bc80f81c9046640dc2bc822d20424cfc39893d90462409c25590330d4e1d740bb93eaa69f02e4a9d902f0356408c9a7903707ba02dc81584352e720bec8165739870a3cdab9bc0d9269d5ccea1d902cae5b38948125721a6a21d9c14e4ec1845240dc21d8ec0ae2b1104a46540f829609c481350bd829642f27d4c513084a3bc23b6c0530a261094a9d87970f3e205ca0f940e89ff109c225902d1f7e503c2ec82f91f5106d62bc8229039206d439a87a70eda13fab80c5c70b4e40d2ab8c25d2ae2560ab7fc42704564ce2a44c055204201f436e8797204a206e81381432912406a39ec6dd26020dc471283a30752409c8159029044e0bdcafb902102ea1cf41199037086215fc1ae473dabee408471290270dba1cf471a81ef2722206c9f555f7845a57da45fd02920560bdc2118057010e0dc4a9d843f2dfe40dcb80901b2e2a0344a01948325fe08c480f9021204e15fc0a188bf27b95c5622583b2ae03112c2dd83b2adff10fc225823328060ecaa0fc3df07a9503ea9d844b205a3efc2108450889311141199403003206ac2249034a6e70ebc06c8074a69f08cc9b94df98182041c031411f823e052c0a2902720364e046fc411f86fe54ec2188057044a01f43cb86dd281e047c2bf901f24424074016934f00c9047e03e82250862015ca9d811ea81f015ca9d940f2792507aa3fc22528fd2cce2ba96ff203e08bc127824b05462ccc2fb85c704fa4092b7fc5750afe40dc22396f98466182ab6fc21f2806408ab4ac1c7203a1cfc8115681a5ca0f0aa9dc0c3018a54ea6cec3731b3957de0ff8e34ab9f06240f6554587f211a2a9dd01b0b763e42a85d6cf0a0a1f2c3c7460183fe092a27fc2290392107c2218437087a1804819902f205a0e5c061904509fe115a003c385039215ec003541f8aea507a9cec43f20654d3e910939d203916ee90485baa47b0e94b80923c8b77407c9a79035019e542c81b9023024a01d4036901d06e2010c0e3887b0b75542e8118233019e4c54127534faa7640ac9a7950b206d54ee1d39618a84b0be4a12550ba04a39dc81154af838a5b7aa4bc0d9205e108c212908d20554bbe9778064a9030e9c03a5455874e1644799836ea84f006404380ab035640b481a8071075e40bc1d392e72055500e06880b6a7d7406414092c2a7bb01f411193389d8308848118ec120414e760e292d69e8b20a47a252e7a5ce031441e87a31f6e40c29c0c2d520494dae0689022a69f408c71f9029086240c49a7879125ca049480e9381045e4daa9c0d01f045215fc0b881baa6d74e8c98ac2e320492086a4192ff203e5be44109020a617030c03252e786f640c296bd01f241309cc8124311887e0c428a6c3a111b1452603e93eaa277410c3d1512386fe5152862d27f205942f68359026a11b12ac819506b84e24092822c07f0842525a821d33506bd40f67c88383206120864109035038e049480e4821913e0dc471f9029074e0ebc815906b0afe0bdc4108814a0173b8cb464fe78b7e17dc9e74fe5873e509a7efcfdf1ffe0dfc8f84fdf86e60de48064fc58cde3f12509ca1319fb33f4a658fdb898212ec4f94fd392da25c4258897a9f9712e425f8d6a9f8f40f496b4bfd96a20aa458f4b8189622ff425880ef152129164a389fe932f265c5c08a4d01d6)))) (q (q (ReplayFast.packedGroup 6 0x1b74003902301aa406c06c902f017205cc7c880df0392071481a901d204a40c41ca81070a3237e4b5d84c3004e40a423e8e810ace408453c82212056108c00182711035037e003902301aa406c06c902f017205cc7c89031072a041c034405d886a05e2003d2d701be40bc811805d000e109c2109037205a08ccb144007823a001c810822100fa05cc7c880df205e54ec81181b500a6077499c411da04a408c6ef881a80bb001c8108175044205cc7c8902501be40bca9d902300ba014c05a841f088610f42229033205a40dca07807d271a1d143e5400782e63e4400381c510f5001e06f902f2a76408c02e81b5204a001c97f811d083e110c21e8445203a40cc816903702e201fc114940f103d001e81280df205e54ec811805d036a001c81a81731f22014c810807d04424cfc9aa92e50256047c05b841f08864e34a079032823f40840438885023e40b2095d02100fa54ec0b98f9100a608cc1189037204e206cb7f411f8b1a40dc2ec8886823b180481140dfa046001c81a805d086e047480f80df25fe40840ba873d206e06d412481ef07861cb49a0947f2189047611785912679037e003903500ba10dc1d1873d206e4bfc8108f8924a60f7c0da81b907fa101c8169029085a176417c83cd03ba1e6a02ec1b5000e40d47108e1f2056047c02e873d206e037c08e84691f1204ac71283df086205cc7c8822d204206e41fe8407205a40a42ec8379079a4d2c1ae412b85f60bdc8168179205104761d4902905ee05cc7c883a9205200bc818837108620d749e486e7036d037e17a8007206a017408f902b02e63e4406f902d02f240a41bc902b000e40d408f805d01be40b40bc902905ee1cf481b8431036a05cc7c8805306ba047499a972d0256093c813901b045a03049b9417987525512095c05d02e63e447108e1f038a092480e820d04122ada06fd02b000e017439e9037086206d417d80df06ba1e2c9a0824f049208b40f7902102ea51fa08ec43125c65afc0ba901d2bee408206fc1732079017608f805d25fe408202ed02b036a05cc7c8902f02f240b4a1d879125ca01741e1901e80bb04ac0e7902b036a05cc7c8902f02f240b4a1d878b266e047c00390351cee520c7939037010608942ec80df2032017408e88d4825705e4816902b205e04ac17acc31203d04ae0da81731f2250ec3c5934102ea088402e812b204a40dc40d947f04624f520bcd02b205e108c0b98f9106fe54ec08f81b500a605e497f9021049e409411890271036410c9ee4179823e021ca41901f205605e4716903683bb4d541e14179884605cc7c8953b00a608a417a81c5203a409417182d52036409c0a1860120424f749aa8814823f40ac05a824f02f2107c0da800702e63e44904901f262a406c0608301205e047c81b844708820774819902d266a01fc7c29381204d047e0b98f9104520bd40e2901d204a07fc16a90211036047c02e8432860305cc7c893152036030420f80b50166014c39e8301086a3b0481b9033205a051403f946a85eb05cc7c8953b224507760b98f910e7a1104b99902e8373388470f8e0b204906d6904901f0aea001c81a81b5025640dc2bf902b03720c2c0ee902f24a6491421b82491f1214ca0eec1b528f2001c81a81b5025640dc904901f0afe40ac2ba81b9061640b40b98f91204207748148e11016a093a0eec5d9089610b4017838b1f7e0ca42a585c88373482480f8007206a06d4095903704520e8c81781b925fe12ac810903300fa0f020dcc443087a40cc816807f078106d6904901f0aea001c81a81731f2206d46fe824b206e02d410f8231045a15fc810902b1c2240a401781b90b920dbc18582f5205a077481792531f1217d420d41dd885a05cc7c8953b07163e520dcc007206a05cc7c88371074640bc818953b084e52240dbcdf90eb906d6904901f000e40d412181b7205e06d40dc902b03ba408403e8221211a0f061cf902920620dc40b98f91217a1db20eec36525fd06e60da80072412407c12181b70aea40d42bf8b33206e40cc0ee81b92e010ace01685db00c90776817842306e254ec0f78007206a05cc7c8854b033a40742b381ff2052408417b807d2702409ca0a8f84836b001c904901f048615d481a85cd036a40ac2bf8b33206e06e69c094df0c0d06760e28171005a4c2c0ce87290dc906d600385752412407c0db902f061606d422181b9088a40da0dcd033205a108403f953b059605cc7c8805304524e0481386a702964e340ee82b2836b06d405b41b78aea40d439e90370afe40ac21b83dd074606d6010836e800f4b5c00381ab0af215ec81b902b0466085a0bbc1b7005a4bba003c1731f22001c0e492d6800f4b5c0039037035605cc0da8177016d06d611481ab02e63e4405a841f03720f0481583dd088610f48179033205a0e5c82281b50292052c0ba9019204e40841498f6b02e240721e0c3850da506e60b98f9126664d3a003c1ab046602dc0d59737205e05cc7c88441205a1114815943b0f224b9420f953b25ae05cc0038f9082e705cc2ba936b19e2408a0b9d36b037240ac1e090350892407c2bd8173206e06ac2dd901b0e62408a678c1b9205605cc81b83c1206a06ac2dd901b0e635cdc1199739205e02dc816953b08460df422382fb20660d7428b93350f4611447ae84ff808601b2224c173206e) (q (ReplayFast.packedGroup 6 0x4da44215315a98a4c2e0758978a5df1a6c34a86870d1e1a648b694130a5d4b9e9c381532d814b9697295b301d2039c61a52e593fa25ec07789b8a5c7039c52246ad8d5a5a0a15ac2b5144d4b8627284ed15c9024605e8090a5af055cb37505984aa065482c524989d603bc92452bf8966519a955d31d25e93da66dc84b31b0935266a48abf205e34d23fdc1950ff53b2e7b48ecaa5475a947ae528f81de2742659c0ef12cd32365448c8d205e32ca933d4c51387270c53e80eb12c9270e07780e71385494e6449243950a03bc5f84cd99432179c5114a0f844e088c8a249d793ae33645718153141d48f650889d902ae25e2916cdb928ca2bfa545c9691516056c5515229a5464ef2904c12d2cdd47fe9338266a3cf0aa44134cc5952603bc662517b95de31446bb95111b8945ce31786350c76573a8a4d4e715dd3d5e2868f56a28718e431a863b0312060c905859ca2772a8c95f8ab29183050446050118bda40424dac15b13690c4e18997149f6f03147db494189ba250247cc37d11f107e62f581f8a26f16d4b8d4eaf89d63aba742c4e71d090f2e21483caa24f03647994d9d88463672290c511080d102e290840a9bff03646ff512389e658f287bc0bb2dc9434601497029e1710d478550c5825a5b2a089c4f1022542f623b970aa11b19d431886070b3e111493f944d01b90336066972a8c4f190c313507186e6505a835c2a32d3541662f390709d13191474450458c8654021b0c22906c11c4e0a38712a0870afcb08503d89e24b8281bc29f251d40d62a095b4a0671374921503184ba560a817c4eb2a25044e36381129f1f06940d4817d1f1d40b60648e74a05718fc3228c4299070e74641502980964aaa460c0bd11813f7e1178f3c85b710d4aa242d385a60b6c34e4fbd86ee3ef20eec1dd1fbe0e0c1bd83751ff907760ee9029071e0e1c8025029a3ce0e547fc41dd83ba47a2813d3ad2375409627885f508ba0cec20949d793ae05540ad8a9693af538c4eb4efb89ca0c842588efa99e312fca4e92b8936b59bc4da8cf08e8b138caf58744a04718fc9d95021838648842a1856ca03f4f2456a501d81ea552c168418d837e063280dc4f10dd54066270811b2c11405e29f8ee4a02313a4aa14fd186d2565a7cac0e90db13e4631f947c9f0b17e475a4f6b8c924e3a7b4c9b52cdd07760ee91fe9cd706042b08e6a9ebb03bc27581388aab15549448e1e9e9f369408d8b009e8b37342fe8dd09e6710ec2364ecf999603bc54d4ec1811613b491481fc9d0306440c98c5099ff19043218cfe9cef151c0f64e2d89e6126a712c07d26c538863b893a49c3f09541334e17a28a0a0c8a84e118a7219aa707c6431d9d0c2623b8ee7093601341a88309060a09c413680dd24d937f631f9398930b0aec4c292649bc7065468c4ddf806a0c9caed808e9a3319143c9867f0fbe1d5c68c4d6d8bde065c3ed874f1a33389c2aa410d80a60432678c4bf1d9530c6271864529852da625d8eca966705e42ce4ab7ac5a340418e8d308d631ac48684a7982062f0a506c0e701d62a324fbc33b2e11261636082ed05d6453c35a495da56220ac3a187bf2c760a2208ec42d023924fe4ae893f01d203bc4d9493f93ee039c61748cb81920272443c6c7266121ee217851506b6121c26148358f161b7c1ad80a100c5207e0e5854f00ce4e7c19546fd81b61bf240dc07f1195186e3c6861b0aa520562b5854129c91f2e2f685e91b851e6e76d92b28edb03243b1c04501311d764ed8169221916a66f1863c81bf037c2d485b316d116a62d48dc48927065424982688e8b12c474f473da1e63ebc0e290f68e630104039472d9d8a15ba394c31307b51b9632292368da71b4c8b99143038a405a369c93f1fa2072c893466b864250321a3c3472815180630d922c8b7714fc2df96048a8b185c30984eb1d9d124e9448556889315141b5859a880f101cb22443d8bf2084c10e869b0542511420c4433815e142c99281650a59107e2758aa0880f03b46c743c181d203ac534430b861603a40758a7086172b2c0738c3286030c0456080e718510c0607480eb14cd0bd65068d6c825704ac82c42b595fe039c62f42b188ba4972127cd3b0bda365a104c29f05d9079680890150d4e3fda0eecfdf0716401a0dcc4eb01de4da424941b78be2022c2769514836b17dc2b841b3819a025a0bcc63904f505ce200959a825745ec0f89136823f0314707411d85f23d3a06fcd191ed23492052c0cb04063dda003c17b1e89000e00381731f22408c06a901b0006041c8184003a412407c08f8003000e408c06a901b017205cc7c88053014a071480e902504e2409c0a182270f2e01f48108f6b01be0b2c08e411f800e525c81140dfa412407c0b98f91014a071480e902303fe0922052d209203e000c9868763000e408c06a901b01b240bc05c81731f22014c06f88350dc2047c16580a5050241ac81381432e0a089cb7f82b50aea40dc34f965e814b482480f8003261a066c81087c7000e408c06a901b01b240bc05c81731f223dac80e8e172862525c0528229204e40dcb3286b10d3e40cc28b8504823f482480f8003261a066c81080072046035480d80d9205e05cc7c88985048a04740f2816f036640c4052866a823b482480f80030ec6001c81180d520360a0415b902702860ac2001d2d70f66) (ReplayFast.packedGroup 6 0x17a4611400180b61f0400082a30d361a3c0a89373000a083c8b684f70a160aac4be8acf09722c0a155c2ab141227fc43689ba8557054c15584b91b4e273c63142ab986e209c6b4420fa5de142c09bc947148a2b3c0738c36800b00043e0805b02a24dcc00292e525de13dc15492b1105e1de4b37810312f20c04096813712b9081e08d8300800b016c3e082a3000205449b9869b0d1e001427b916c800b0aa40028207041e26ac4b189ad09d62172107c4b9041e2992103cc4314e626e40a98206800b48a415589fd12f6281c275811b08e60014b4442aba45221fc0a98afe841f0aa40a9820718864dfc95842078552046c959871524361d6435641518d365c3c150868f0d360a8c000916d2586142c27b805b01f605445148f4f160231844a08da482a30a84151800124b24a5c02d87c1040e083c07d830b02a2095e61984b7182505460a8887f02a62b2a107c9fb136e28144bc825502365ab49509682840f1a3c7898207136e28144c589791432046c3fd42078d1e03ec34d916d258613dc92c9297040e30cc6b28acb02362502103c15114e2054cb3787710e2e03a40a992b318810546154869b0d1e03ac43f814d020e14d445f82711f41016e1508a8505421a3c34d82a322da142c65882a117e21f0433682a10d1e083c34d8001252e5c3c0a882a322da142464785a50d32016c100820704ae0ab420c8b29139631fc1558f13194617b46f142ad8d1e1a6cb8780fb196a259212bc20f04ae4962155cc89096e31d202dc68f041e4964151869b00b645b428482578d2a1a1c13694ba830306040d4405b8f82083c94b868f24b20a84151869b03de0aac6378cb50a5e095c45f84ab2e1e09cc07d89cb02a6421c83d90851f3641f48489083085a0154113817506c2016c2ec82ad1c4932d66f6916c98df1a64322866d0d1e0a84151869b0a6a059406480d50426498c0c782690eae39cc7758c8f0cfe2b6e65585e918fd0aae34f82ab0a5614d4284935b0c190aae34f843b0c1a4d6c11982ab12cb21544e5420f854609fc9b9868f0d360a8c000916d05424b0c34a86870d3203ec4b2815120e6083c29a9413151b0354853420f854225940a880fb0a4a42040978003041e429a4b2c96514fa12e45434a898d365c3a3e0c69b2e1e1f024f8c40727e91f063e092ee939f046c07792a29387326cb0347c180020a8415184f70a164b0c66780fb082e1a3c3e08c6517f22a344e8811b04aa13840738941199213040ac8265253e32d40a6874d0eaa40f4949871b197a134c1f7813c9283039c34d868f252e05640a681070a6a22fc7cc47c1953231ac23984dd0f81218608d88608f83301408d87c090db138408d847310c358bc9c3485d823625723e0c4d101de3b843e0482782360562352c2a124a50b266698c0919963b3c998413380f6132c21586a480034dcc0998001054203ec977850925860b244138875041e42aa413c69b0d2a1a1c34c941301aa42aa164c2a1258603ec34f82a310ba05349ad8e7b104e0b24825485d85420544180811b258603ec43a820f21d10c0618089f101de26b2413c1510552209c073928e904f2fec4d3929b17f105460a8881b938626920a8c0e701d22fa2099c2a30d361a3c8b6815100020a84151869b0d1e142c96181330a6a206c413885d1412046c43093e501f64b8c83b4861819a5bc443a485d82a6039c669811b07ea41da413c81b0d3604cc15092c30a16054400090d70236282407382ab2115206e09982a10a16054400082a318de273c0a980e707ea422a099c2a10a160544000869b0d2a1a1c34c94130192035409989cf01ce42ac1fac0fb037342f407b415989c204e438c871525164a4ca2f41338a16149420b92c304aa05349b980fb25c6431c00190772d4e04cc6b4929f03720fd418b925d1a7d054600082a105464bbc2858c09188a26ec5fa815325364dcc61b400185420a8c34d868f0002216c0a8936914e905463478a5f14c21a6c34c815914e60544155d70f01f5054652f8a6105521a7c53386711dd6299432184dd02a214ac29a8509029a4d6c73d82c92cde24a483491df0ee20fd43d58a63256e501a0acc69b0d1e3b2a0a8ca5f14c20aa434f8963252e496413890b722da490488981012701000615082a30d361a3c43092ef09ee00041538151104e095c54341518d361a3c97782a30542218400084f702a2479c0ac8eeb15b6095e138925882b31a6c34782a30542218434f80012cca059429a82c904623b2407d84771e2e0334739821282a30a8c4bc937310d9000615092ef0d1e1a6c151886112f24dac29a9373258613dc07d8a8924ce29fc53b885d191e29f44e1815102b211cc24690b720ee250425587b1055643043ab842904ca095c00082591035499e07d886d0552499c85b8adb02024a5c9c0c8bf1fed2a26889908b15120aa4506536b85421a3c34386950d360a8c43089790d320534a0980d526e62a2443682a9232d2a2653f8c8f14fa270c2399521091921b65478a8d141a4cc2430c86d26d621849b48a8890db21b49b48adca6d745b4285936b159e4dce85e8856a2db45b40b2852ea6d7251c99853698a161acc714ce290d6d3b2e76591e7029a5a3a56dcadb25ca2b349988a86a4cf4d8c647926714f94d8e326929d10264d3e3bc93a4a67f4e1c0a9958ca6673114b5989baa663))) (q (ReplayFast.packedGroup 6 0x59b21f7c4db15b1083e086830100b60004151869b0d1e083c27d84fd0a3e0fbc9c3874f0ee22a8426d85f3255225a22f9d3870eaa1f4c15382a9155a1adc27b85f3151614722f9c4bf12d1147e9c3874f0ee21d543e9871b04aa19cc34784e702ae4a9496b8895253e0a9c28f8d0d0d6e13dc28e84bf13bd147e34d860f1bb6093a27ec05b021a083c27d800115a2542418093870eaa1c6c56588951ac913ee107810d00b6000415195732a1232e4663869b07df10341a083e581ee3b9a107c00105460f941f78cb70546000418088e3021a016c1078cd70c9e095415193f50b5e2cc21f7c3e500020434180805b270e1d5c40983ef09f6046c6838915041e362c2678b5289f7043402d8301270e1d5c40983e500022a8c437820f15c2133c51c43ef821a016c18093870e9a1d6494983e504aa000434d868f05125a2415384fb07de2a8c574860f0d6e2b4456184f71ec513ee0008d8e87df043402d8301270e1d343ac825505120a9cb448e990eaa1c6c94983e50ce6000434d868f09c24a7c09e808909fa183c27d83ef1cfa134c6108d7289fb345c35b84f709a6175468844fb821a016c18093870e9a1d6412a8289054e5a2494980010d361a3c30784fb1a56352423995f489f71a6c34c833b102a14cc2d283bd2b8e4fd21f2c10d06020954339805b00020a8c34783e519aa2b7c6878d8909c2046c9c3929f0e9a1d5494987590e360a24b44813d054e36ac35b84f709a2134c23983ef1ad6376c6a043e587ca179c0008db287cb043418082550ce6016c00083e5299e2b4423b93f5080e138426f913a87cb16d494f8ad107ca2a8c2708d0687cb376cb1543c18c7e4f7a180c2a1000232741508a8900b604340008a8106020f042588c8887830a84a628a7d02ae0a32180ca8905420004540810d00b60a8ca848c64855b055408542ab9bb643ba146c2d129a61dc430c9376850f1adc3e984f72d3d043653880010546016c150810d134a26b44d789a70236081e0ab946d0e361ddc168410d855600046258a71000255e402d8c4102aa12fc339863f02364acc3cd87190e2a1c74405870725261d643eb929d0cba043408792b90a3e185c30c8397018613f427c84d505120a3403f83e518cd03c606782ae80b7016c00080f12af20a8c15686730d361a6410381ab115a228c45588a710b6055c258811b0ff60c02103c05b000203c4156865305420a8c1438c0b258605a41e084fb040e435c0aa8157134d13ee32982a314c2258c0ad86a48603577432e88090e2e1eac3df94071cfa40cc18b83eb077a30246138e850112106a143c05b01e213ec143830114cd13ee00080f100b60f04abc82ad05462fe44d5815b136a12fc61b87fb00b603c479084fb16290a1e00080f100b60f04abc82ad0ca60a8ca008287134e258c413815726661fec4c08f210b5e083c4d9428781e2194c000805b07825004abc82ad054603a4530815b104e29d414387fa878330ac1e089ae89f716bc1078c2e850f03c45178f210b5e083c53640f181c21a6c77382a301e2331c15180f101de2a3c2398001170213ecab982ad04aa19cc34c8287031e17cc2d2865d10121eaca038317036a14fc54b8801152917ce2b993d30ada0c5c54a85370c9e189a143c2a301e203bc5478001170213ec2a59573055a194c3b587550eae1ebc40994070cba4a7418b88330c9e0a1c54a44fb81e20ab400082a309f611f45c080ef198a28c42da81952cb513ee02d82a301e2331a267c64f0b5e19621f8c5bf27a503c607880e701de038434d8ee713f50c4e6bf85e91a6103c634d80e11dce2b2c00080f115c9083e2df894084031f3c3b8815b0f824aa2078c2a101e24b0c25882ad0ca60a8c13f919121d60804141917e81e328fc56c84b109c611f410782ad04aa194c078876b27721d542da85af0f5e501c18b8af7050f1a6497a917a81e311cc07884b109c613ec1078371055a095431f81ef032a0c4c4179719059a1dc43bb87430f561efc3e98287280e133c28d83f1284a17542f98784905f11cc25884e30ce61974aee880910221d0c3d587bf0fa60a1ca0384cf0a360fc42ea842106510c4e34784f70d66063c258847d0ca6000415082a3258605a4616827f21d644342658517238a47241899239036913ee07080010d3621b477384fb15d212c456744fb81c21a6c77382ad128e12c441784fb158120be9de934f105d251e32682ad05520004070869b1dce2b4410782550c7e21bc51c913715be251c39c85a50b5e250457049478ce6202440387430f32486c14386ab0ba62b8a436c2ad000221b49b18ae892831a6464d92aa90db0ab44368827160121b69b18adc90bb14fc0da4833955216e451f482789f6479a3fdc65d10221f4c34781d50f835b1428e46ad8b7228e21b0d6bd059d083e070865300021a6c1078ee71425083e107836102b61ab2107c7c106c20ab412a867301c21a6c343896f12d2136c3fd8973041e25b4413893f0a7e257c90c85b910124ee43d5818f280e0c5c0da482788e616b44008976841f20cc23b84a12cee3bdc1a5896b2cc249544ba820f12ed1fee4b485b31f264ee23e0c36102ae1ab6151800102d2194c352c27f22190d860008a110002039c57242ad8d36038477386a485570a845f8420f8bd255220a8c0e114ee2f9c0778ee718c9016e34d9588800b) (q (ReplayFast.packedGroup 6 0x33d46858d1b0caa348c680961b06420f14501959911c5195667a8d0121de33fc4de8c751a36342c6918d250a760f14239832109d248ccaa7889b1dde19545c747198e3220924dfc64f1bf926f63378d229373340c67b8d1c936b0ccc71649b3837e16724d7c0d9290526ae17b83268db3184c30e86d8934f03ac96649a58bd24a1a107c4b901d2083a4c2d09b1f3a071484949838c9613bc375497d8b864a5a4bdc42306b525de271952c92eb19c4b5a496f8bda3bea4b5c5ed0a7249c24b4c5ed1bf925960a2815e8a5713bc295495f853e0aec8f0898491f323e48079625240123e69ed88f92011257663a844f18fd252682282650c3e189478349478b860cfc330868b0d1a3c3a4a0c64b092e40a248ac54302f615b2471d32906ae1772464cbcb17050bce722936d09e20bca456c5d9231d22ae34486930a55229e79d88a39146592468d85b916d5228e69296f716ed21b64368ee7278e1a5c9e9835090df000410e486d86a60d3c2fa93d290b70d9c398483386ee2322417d1f724060dcc906482780f201fc8204815a2360fcc82647fb8c4e4b0a3ebc2a105291f1e27784a28eef485c2504595ac1a0092195c48900720caa28fc4b116990d9e020806d015a4b4c3bb817b06ce163c2ca934486cf147c1b387c68a3f010403680ad25a605ec28f81a88f8f010403680ad25a61ddc0bd859726891f062fc82b08f372bec2f48aba8f0b09cc8e54777808205ec03680ab263a06a238cc6bf1c51177e34c868b0bca0b0cad485df0d691c2602381a88d5b1394ab146a59b76375c630902f1b0d076e0ba822103b519ae32284eb01de4fda313c129053917cea598db28bab4b8455d855789ce351228fc5bf1ecd0d9e1d394550b22008c1b380ad038514160429130812314e40ca809089fb192c6f244fb89da13a454f44d1a3a65b5c8af43cb861625e407789b686c3252400143019e8a375a156c3cb26965b32144d46d09ce3b6a107c4e906425414335415982b235342f88bd682b317bc2f68bb082a317bc2f68bae829f06549d885ab1e39043627b9234812316ac2ab403bab3a18dc772400180b6024457f800100b602440a884fb054200ec64f957f0d36053c08680e10511053e6c8811b0d1e11f407796ad0e9a1d5494987590e360c0201dc05b0122368c01d811b00b60244934403b89f6053c077847d02a2055c000805b012255fc32282a10d1e3d7438c87150e3a1c6c94587ad25261d643bb82cf054e056433887dd206619fc27b803b0d6e323201dce1f00763a620acd6ad1931053e0a881570002016c04884fb05420a8c34d814f02b205a44e6827f01ce420407b804d08190566048805b1b4613ec0a883290236055c02d80910d361a3c1b08f7b054e28ac35b84f72b1205620a7c05b1b0a024634782a30542000427d81510d365c3c048814f041e07bc56882ad0d3227ec0ab89cf01de11cc15681570ce2191426887550eae1c6c3d7867f027e210c2488089095e0c5c1fb86610ffa05a407d89c11f3622fc20e44d181de09a40b480fb130606544e38f1328d226fa156c0e706523224aff84b30f621c24156432981ce0ca2107c4fb02a21a6cb87809100020a8c0b480fb12f2056c56584b32ca5053e56c869b2e1e35940488151000213ec15180ef02ae1a6cb87816901f6422c2598a048123000434d82a12e1e2b440a884fb03de363c34d970f193a2b9408d8091029e039c4f9414fa5ce27ca048c11b08e603bc4e796ad029e1d343aa92930eb21c6c3d78e7d09a25a24757849108560fb401a80910a0a1f1c374415180020a8c66d81510546333a0a8c69b0546083c15184fb054205446358a990593046c4e796ad0a2a58d43a6415185460a8400084fb05921a6c0a8811b153105460a888430f621c2427e42c9aae61a6c34782c90e0a13f627e87b10eae529c9c38a77055a26f227ed5ff1966210a164c47308fa1d0c3d587bf10861344819815109ee0b24aea968c89f70a8c27d8c0489f3055427c44fb8d360a84b87800114e22fc46258c411866055c4db84f989664a6a1f7cbfb14c2046c5f343eb8c82553a194d6a5112904360868d90807711cc42187dd1cfa124425784f90baa0fac2a8803b06510c06b46968928da0a9c6de8d91181a57d2144cee71ae1083eb878cc6821b4e1c3aa871b2566054c508405b80020a8c02d810d0602083c1f78289152213f4518428987de083c086830100b60a2425d84fb275d13f696a921889f716e41518b3485130fbc1078301021a016c00082a3199a046c14485b916610a26666957309f60a2426089d285130954347938709fa1d3430b92930eb21344b62828889fb4abc9c344fba90e33721f7c20f021a0c0412a867300b6000434793870e9a4a4c3ac83ef09f613f4a4393f50c2e101c270811b253e0a2474c84d109aa0a9c27b85d50d6e36da27ec68f00b60434180820f07de13ec00085b916c513ee9c3874f0ee21d5c40987550fa61c6c25d8b6928da4a94b4f82a709ee1adc7a743ef821a016c18093870eae204c107800107de2b4427d92192a1228da27dc6ad158612d432e43ef821a016c18093870eae204c107800107de1ab432e84c112e10fbe23b810d00b60c049c3875710261d3c10783710d1e12ec5b4865d256a0fbc27d8af9040225d227dc1ab0b4a452434a86870d325a4c9e9853f0342) (ReplayFast.packedGroup 6 0x18dcac9451f99de147c5b14cef8b5e0bd266ec5f71385196e7398ef483830aac0e084490cb6331619f840d1dea1a5c6624cb59af63236b6c8af68cb707042da85af1b5e2bdc62b902f1af516d632d85b496fb007496585f719b926ce0568e7491a3070c11782148f93193c6e745b58b6a2d3232dc65b0b5e35ec2718dae8cb72d8c2718b4c8c1b485458745b596c62c6ca898a3e8b3b02b405a846a8893112459d85af1a3d11262dc85ad16e1070615589b306ce07021b6c04100da216c9b3859c86cf14fc0d585a506d24d840df931d06ce15ba0e0c1c10556169429f96a3034217dc64d81ab06da5a4c012436d83820aac2d2853f2d4606842fb856b1936192432981ab196a284c224872b066a2df20e0c2ab0a7e19240d585a503824b2c1b684770b2e15a402787c92cda245446845978c9206ac2d2856b0d061a5c2da436d8382063caf082ab0a7e194c2d28a1306da4d840df81a3009e15acb7485e5191a3a221b6c1c10e62194c509872b25960aac29f864903560db402784a92cd90db60e082ab0a7e16942b5869906da096c09487fe86db0704155853f0b4a5ba4646856b0bca1cc43298a130e56578431f84170f1a4a2c254818f2b7249520e0c2ab0a7e06ac2d2856d2bf21a0c0e0833724da097467b41c185561694afc96990a7e15b42fa89b30ca6284c1b68f6726c21fc49b381c10ece092c90e90570cb62ea21b6c2ab0a7e16942b685f5191a57e43298a1306d60db41a780490b2e0aac29f86490b4a15b434195f9062e1794a2e860d24aa11c46d092331b0d183612d826b2286105c2ce95770c1a185c1198cee991b323475245978556169429f836d0c92194c50984a90b2e167430682332321165e1b6836b0b2d32362dc8c8d169933de29f834b186133bea2e905724662efa4d9c2ab0a7e06ac2d289b30bee270c2d2853f2d4606842fb856b193606ac2328335004926ce2d282ab19de26cca63846b26ce5802677c43708763d9a4d9c5a508ca17d49e9853f2dd2013c0d189b326ce3cca66ec1ab0b4a4c74762856a99af068c48a930499a717a462d4cc581ee012c6624ccdaa1a0862665d66124d9332623b8c66998b06ac2d285730ada0d2c7624cb79fe242c4080910c996b1cc4b4c857288930d3c776844906d64dc42564cb38bd20f14a8c4cb190b60eda4faca0b096227d2647c4ed1a592d56b338b54991b138c2748b4098df02bc2874c678c9618f4342849c98cb4f8c1e7489b8236226a631d7070049310e01f84a09863192c90b966c86cf0d9c1da4c2b858202da610c00104352f2e073815321011c2610a8709043125d6b548975158116a6325849d2e0e4cb408c966c8b2f09dc13c85970b512e0634b853490cb42f41a893e48b6b40a4250454589d654fa0fecd9903f90aae32982ab0b4d123e074854485570aac2da86530356169443288a3091e2d34b8f8477217a4f941979661004a58fca1481bf11a342344d9448f855616d42d288650ca6228c5e58b790c9a262c25c848f1e49219615585b50ca6228c5b1898b097e23445a68ddb0baa2d0c51f85ed10ca3c92468c2ab0b6a194c4c58b6317023c92355c8d10d55123e075929d29d24b3c404854f0c4a123a606d325088e0f4a605c6732aa10aae32985a70ca6228c15581ab0b4a0da45e58a191b8e365c3268aef294235dc277840d217a0cbc0129429171d2f9e846859c97970da4704850b299209e42cf4baf8be23b02430c4e110c1082615b8208974313ac26e8ad2971f06fc2cf4b838c0a180c05b4b8189c654fa155cda9055629f45778c5119be055c50c84bf01ce0a324efc66d0cde370a155cda915de194c4518ca30ce6277c62882550556139c94f80e714312df6b30859493bf57645778d772a2631424c9c47b2c7d196e3268b7d13262e8432d8ba289f7277c27d8cec96d312e47ca4a9f89e214d24d3c4b9134d107e20f8a9f09d6138467d4b53831207aa598c641219d2c562f7960e96070c5c0708ef289ab4cec26a4aad83a25382504c45f0d69280e3ec87e929c115562aa8add15511556556945b0b4a155435e8a090cea26f468d8c131676280c6f14add89c2342a556cc131a4a346c503964116752a2623b963e941326f45448c751a36344c4f38aa91826139c12a80e7140e4a7a501c5e51406282415084fc8ed31da435a4aa1954213b42738cee95432a8c2728a9c8d73508c35c4a97815e059254aca95152e0f9c1f0905c952f46cc1f99060952b418c8e183ed23692a463cc8200951f344c25f89e687930f2410a4a8b82fe5292544c5930aa929f6094951694ef032c04e49f38bde27ca2aacd010aaa346c6898c1313ce26f45038c30948b13c476b4a2b82a60b422aac55514561af4a7f4a2b9a4a28ac191855494572aa4689902f182528262f68cf4940f179c6914a038bde2e9a4f9c1970cd5277e27584e91539274e0a980e71ccd27362fc927892df13a4190896f0c2a185c96f940c938f4044a3b48e3a7624a2407a465589ba11cc07591ff2a9908de0f6920b046e1ad220fc4dd083d155668089c711c6195468d8d0b18ea27345d385ef0d7a279c60980eb032e19842d285550a76348a4e6c647054617e480d8aa91a2613e44f349c79a0231d46858cb918262aa44f389c182a6273a471cd011a16228c6928d1b09ba26f469185e71bfa577407694ca8cab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6676c910a9ebb449482781f1228922b68ba88ad23293d3e20e92fc9e8b0c0c3f84f218bb2484a47cc1ff2bf521f643e88f89e0f3f5c80185d91ff538de06c8e36870b0e147834edba04e3b6c9e28fee9e3b3c747f7837b1fd93c761c193ee9e1f0d1423244fd8bea13f2783cff323960dfc8df4b5d968a0f145ae4efb8bf2504a776d4b71a4d1ac635893790a593b862278d5a9db746c41b98fea9db30e2c8824e67a38245842bd91d29a53179427e95a099971cdc0e6441fa86e130420f49999d8a332a3a0c7411a522aba4cac99909be26526b8ce6709da35c2525ca4b09da137c5274a4b949613845d64ecf9d9e13b426f8a7e9d9f31dc2708a7a9ac3358453384dd14c9358627584e118512e865d08d6109c22b12559c4e109be2aca765c555182d3b26b449209270d11be25d8d1508de486230dc6591012202c3ed861a9d830214752c08124ad188631084908eef4ff41a2953303421dda74cc0850102086a4bad35f1f911d062f489748bbb3bfc2ee8e7f044a1d02744c5eb170d3a169af8e3f0439399e53184df14cd390e53884e11881097e150825e99ab19bc66a425f84be078ca9e4e298bea4f3cb844e2595fa279a5cbc155172d387e29f926c9bdb24c474388729bd70f2c8584d1d82a629a2661c21b29b60872506c3cb21012746a538a0d13a12dee27395dc960f2c1c47f819316f532f665e83c519850f2e1e5830b13f52e6e2f58b9a846b547411a4cd58bd64eca558cd1d156129a654c815b15c9275653494eb13aa33526c5c0b51b15379632296a892df12c44b746018c2618026b9c0c51ae537662918ed89b9316fcb004dc38b7e4c126dec49701f9148e2a08522904f01ec4134da788f2448a6ccc64529ad364e33990188e8b12c43a2461b8c82186a40fc02d103d36462228fe49b1702ccb6941238292048a6c4c22f2041180633c86008dfb041437e411f828a047a6c1c42f2a1505de0e281769ae7108c6ec4a938ce649ba14cc2992b0929a6549897302b62b7a11ac23514d135c62708c1a9ad7007404a804d29c91b6602d95dd0db2358a6b4cd372bb935267e295dc9a8320dcaee49ff896a13044ff4b699aee45ac5774afd896a13044fd4a258c3a19bc6c18afd16d22892574cd9309b613845744d3780b619cc309861d0cde2a0c6438b69139133de67b8ad709be2ae267bc4e109da34e263ed59f19ee13b46a145b58ce619bc2da8e431506022c63e450d9bd61434b5042bb8576282214dc1cf053534d619f93e4891f18fc24796da9a5b253c77f893a84a3082c1284d2b89ee3f42658d4631afd31fe65884ed18fd34a62708d289a3b136c5594d179a2e29942748a629a2f13ac2768c189593345c56484e91571345e27584ed1a5d344686996429a1f5804982823d26f1341e2768aee9a071a345044bd3ac72312a593c6730cde2c9a55acab517a5323e6be84b914412f4e6478ac4947b36c425f8a20946b28d42f48a3c93eb3f2c4fa4b41976613945e94acf96822b3c2748abe968313ac2768d348d5b1ab45a084e714692ad627584e9156933fe056816699f717ac6e14ac389722b0a67bd59f15c533ce68384eb1a0533366668214974b33d42768aa8973f33cc5cf85e9174933ce2f585f119e52e8e5cf84df1745335e2fc84fc9577335cb798aba99af13b42708d3a998b04a481b45b98a7e16e265ac4c109762842544c64b151121f643e932f1ff20e248024385acc63fbc1c291ba99632b4c26f8ab498ff138469b48d18c9217d480d41139c12142c08996a08b6b19cc3378b908b2f49ac3594523866a5ba228fd22b11a110ce65893608557148c1774163ad6e058c15182ee800b001462d41c1804a3b14b06405b80b60704aef8b1a8383165caf0805b8556016c6628c7f00b607040d5851f1c122094163921f0866182a2d7ce09104a0b1c305451f98fe147c2da85af196931fe02d8597855606ac2d2853f06d24d840df931d2bf24d141db44499b9217a46a8405b8892070433a82ab0c9206ac02d84772062165c4d3c33719ed165e29f85a52bf215acb8985968b730d14b74405b83820aac2dc8cd701d612e4b6194c52bc613a4704888b01da0b0c4d3805b18fd16e65a685b91a01335e4c585b913cd016e32485f52036016c1524b818d162e02646c25b1e5d314e2fb927697cf288c2f589a0938719bc6e945a998a658cc6b743679846316c1e28c40838307041b384ef055619240d585a50c1e11dc85e84492b3a3c5c29f83372cda566c06e85a904de2f9a1b6c66d175d0d9e1b685af06ce35ec2d78c57143e12e4646436786da16e40e082ab138617dc66b85b903820aac1b38d0113ce349c5d384b901d655b24e1c36d055616e40e089c319af0d9c60949c38556169429f836d0b7207044e183678b4a0da41b38f6726c2116ca3749c39a02279c69384b901d619344e1436d86da2c6c5a6898b097203ac303945301f643324e1d5690ad90db615585a50a7e33ec67f89c30ad20db4b2349c399fe33ec155853f035616944e192f5009e335a686c1bf0b2933fe67f95e1169a5b6451f4cfb855606ac2d293d32bf21a0c67d85bb0662598429f8649035616941b48595037e4d82683cb3f09da28da681c4e9146933ee67d8cff967612d45a64cfb855616949e985f50bca57845a18b79169a13a4a974b7d80462df2677c56f0ae6) (q (ReplayFast.packedGroup 6 0x8cc22f45b5ab4215944ff8a7700b6194c2e685b5145b3444aee49ff8aca194c79395d32bde150c8484307abde0d3c183830329f2060c90585a291975a6429f8649079e269c5a9818c8acb46cc29f86490aca17dc1518215043a06d49608e75009202bc46583372b9a59843fbd26d01ba09c43fb49b38cee078c61848cbabde0d3c4d9830729f115964ff91b30a7e15943608a7d201a063433a88cb2b42016c329865d10121d3c51689a729ba1a5c7e2847724da128412980e104ca442a516c8391a8127fe2b285931195159602d8a7d082e1594ad091368acb19248d98a7d082e232cad089ff0d062d4c9f2805b263215940958d2093ff14fc2b8834b10ad232e8d98a7d2b42016c32989ff0d820af41e9900d1116543c69b8a2d0d32232c1774a2d8a7e4f4c2b8858f26325a6451649ff94fa56844ff950f1ad127fe32491b314fa27fc341869716a6470436380fb0a6a512482b51c1a366192453e89ff0d062d4c465c0fb1196415a0c6c25d03192d4e0f5850316a612a4ab849ffa36614fc53e84172b42016c2b8831713fe2b3c6b451b38ca647048d0c5f7054608548d091b2a383016c32985cd23621b0415e83d3141202b411e8239013a01d409588fb161d46c602d91b1237729f4ad08417226d46c69b991b091e31734a6e804911e146d615b9672a3671734a6e8c9b136546c602d865301f617341e590caa3430adc8bfc25b1c5527fe326932310121eac4ff5057a0ae265c8554e0b85a6382c13d48af832222ba81ec5f117c92e1639c8f9110122e145bf9085207a1d3c25c96ad2cce25828bdd5c11b65452e19f9130a29303bc32bd32728c2195a8a1c0ef078144ee2588b7aa26f1754aee51318b7e57e2891c0d10439446e2fb821ca21735c4aee51079866210c62050eb854640b416b81b5025218e414b4a8f996a2a3a227c5d514e2308c6258c13136e197422781552935426e07d83cb00051d963b2909a9ab3312c25d8c129823304425d8c488aaf49d42ab8798845318fc3cc947b0cde3562093c229024d43a634d821c954326f455095dca17733d425d8d44a137136476b50638c26513a1e4d47b1b0d06f691581bd0791409eb77863c9c4b35e43b180ad03d926ce83589b303d9343e51484b91b0d2bf67128afd09723402682c5bf1a1e57f25d6c55f20c63b12564d5a11ad127fe5649027170a501c5d685e9178927ae4ff8d05097227aa247c4b9091d2e7e5cf84b517092ff65fe8b2ea12317342b7508daabe28824e3d5d305aa0a52107c20f097218544e35085ad0a2e4a1dac87d076a155235cc6b92bb9418e04280ab016202cc99e806d20c541ee22c841c9f273e4c5b94187830e3b1405881c2a0ef0214831c1ab0102418a412c3d9117e0e0235cc9bf05e9142e28588250d7140268049656a0e7021404080ab0162496a831c12b11f65b426b4c05b1ad11ae635f86b90a5928b682b8f63145916762ce8e1483b74d0c0ed4b118086497cb704a4194822d140458b10a0c328ec4c48cf116c141763218d849407280c9eb504d825255ea668ccc119ce0f146684e2b82524d42128c17f1c55038e0238250802f038c00b5041a0822daa11bc675031208da15fc6c1057e5aba7e9c2d514112b0e7e984bf1585412e0708ef6a08b487c29a496b864225aa820c5ed168540f658785f1168540deb4593a72341409e5c285f10bd6501c69c50219ba2179c6e250198b4a3d9a35cca9726b6182c35c4d4d815601ba4dccd4d1371291e3208a4696cf2d9c6ad5011977a34cc0458acc98e731cc4148548a01b140c0d686b4a013129c13886b6a00b36a42f68d449b63539402281b3012e104c05794d0959318fc74f86570e832b24869880910161d02690ca4b2bb9338e111822122c5288631f947b1d3e193c6a98a2119c63484ae18db0a00726fc7c88c8e9ffb056c7fe4bb58c2a3d9a527ca4f09d613845da5001996a5772527ca4d09ba293a7ffc15302713ff60a98a5096bf2d7c5f14ffb875214d27fcc1650a693fc6a76841a9fdf53dc7f791d706f647527f7c375070e476a7b4cfb11ed244127f5cd87106752c46bf46db8c2a1b6a417c82f2ade3fac8f9837b23d520be417883323e20df48f44feb870e0dd49004d79aace08526a6cfeb1af20c6c18f8d4c9fd70c7418f8d329fcb22740e888da9f9727bc2f68a189ed30de48834f678c8253c276cced91f613266338867319313d3e6c384b11b753d167b48a2696cf0c846c2415182a22f542f88d4a96bf17bc6e248ef810e020454a88ee96af3d141c64b2d96ae1fc2284c5090a59290e342868301ba5c447a7498d8b9e3d9a27ccb51165a2d9c4c68b5f09f2290a7c4c081249e021c05580b31f120e027cdc6071f353f0e0f88be29f373bb48e94f6791461bc27a2cf4506a53c869038f212315107e25a841f1f352dd6045966896bb2d745ba438d9f963d9c1cc838d07263ff2412c825087616ba4c9c99300493efe7df8fc321753f2e7b38fcb071e0e1c8074fcba0020e548f94f9b9f2227fa7c9c5e716d52c2e24d86970ae128b65168b0b16f62c427b3cf671f260e241c590129f2740341c8920c9e3b3c747c94f7b9ef63f227ccc04f06a13bb67768d229f2b13bc93b45778aee15e42bd91c08aef45542bb91609f2746f49f98ff09ef745541bf91589ecf47dc8f883971ffd3d8e8a593892269) (ReplayFast.packedGroup 6 0x197440887d308be2a8427d89db06fe423227dc66d0baa288222fc5e91a4636cc4eb8d14883f4dcc02843ef8782305a1bfc66f1a2a36da1acc55715610aae5fb83ef2be22fea0b2c6730cde321a028c37f0b52027420f837f013a016c02883590555014602d809d06fe117c57e80fb0bee096c44b84fb0ae215cc71582a70582487c7628d0f27ce13dca64852d074e0594064805089f7117c44b837f15fa00042fb83431af2078c98e437f813a016c1bf82aa892b17f44eb437f8cfa0dfa22fc09d00b65684155c2ab2a1e1ae4309861f0cde316c4fc93f485570aac20fc3230a150dae36c95dd05d719c43378c3f2956358a16cc2a9194d0aae6d082450c9a193c5678af918b2450c6be42458c7e19643a08dfc833b2a5c284418b8d82282204ec18b06d60af416c818b05560cfc1b582b7033a02742fb8245036a150c27d409d86d60adc15e809d00b614a20cec18b05560cfc1b582b7057a027420b805b083e56840ce88091dea103407084d9078250ca155c36b057a0adc04e805b05d60aac32e864d0c9e354c4048af91b96379462c42abaa1e0aaa20fc5f70546125410a436b813a062c1b5833f226233bc20f850305ca117c2b245038a061a2c34c949505d9159620f818b06d60cfc898809d00b629f429485f7036a091431b8543093e1d8c8354529833a2024227c6590e721f2220fc18b06d60cfc898809d083e1b045048cff081a1a6c177441f86d6062c19f844f2262027402d841f1012143e32c87390c9e28f2281cd210ae1113e0c5836b067e44c404e844f0d820f4c6068a092df233fc177869b0c1d113e0c5836b00b60cfc32e8809083e113c2fb81b5048a18e42a18e2b09f741ac3b18ef4889f016c04e91ba883f29f40c5836b067e027402d8649033a17dc151821d042a06d431b86312b9e02b467f876305de1a34aaa419d882e18fc0ce955d2abe31e435688af14950dae1b5809d0b510dae04e950f03160dac1f885e514fa35a21b5c09d06d61b041e98c0d2a1e5be43058cff04720bbc79382a315910dae04e805b06d6543c18980052db24c521b5c36b0c2628b20ced5a10f3102760c58d350316067415e82d9033a0adc15e809d00b60bae20b83591a22400a0cec18b1a6a067444582d903150676363819d08be027402d82eb1a2236848bf900306b30c4c00284b907962b6ca438a2885d7027402d8a7d1a22105cad082ea833b222c0c5809d0d8e016c324819d0bee0a8c10e82ef1c8a40b4b3a8d0f0ae2344406e87390a6e14a440783b30fce0d647c8864d0626112425c85850b02262c51185d11fc1067604e95a100b634440ce42eb970a26fc647419d9f22343a04ec18b1a6a06742fb818b07e2016c04e82b7057a105c175864f089228b2175cd110557105c1bf8e9e848703bc3cd409d831606742fb83f1013a090c3638a09033a0a8c36385f72cea03747b584d900b6113a0cec09d14ee062c02d95a114fa59f469b85bf09925be41e9841714590276363818b00b619240ce82bd264a02742fb82a3055649e204ec3d3013a44c42df8cc52632140c69b409d857a03ec3638a7d14124034056809d20ad0676363805b033a17dc15182eb042a08740c18e450e563d8c7b584d9083d12560da85432ce5107e20b8a2d0626001451a80ef0ac90dae6888a2d28f628920cec05b03390b666e48d050b764d9c036419d9b425684516418b831630341e9819d0ca623c450987f72df214fc16c8245036a39d446c849485b330341e996f90a7e1b0433a923b14fa40340c689a708ee2c2a0c5c7f7033a194c16c85f705460914a6e8e75043602141b58a13031619dc32b436b8fee0b6412286530bee537473a82a30c9213ec7ca867703150b663fb819d0ca6107c16c883f14fa59f423b84c90a1e12b44f5853f031a0dac585834b004927ae2e6836f066e33ba32bc34b066e266216cc41f0fee13bc363923b1c6e132429a8fdf05b20b8cb2b86568fef13ec32989eb0bee0a8c10a821d23424f4c042853f1fce522c19b8e752cc202bc97e87f693d713ec0ce865311e220fc53e847713d6232e29f88cb161527aeb8785cd0d2e33bc2b6834b175923c69b984fa8caf5c34a1c44fb95fa0672175c6c70bee0a8c10e82b705d643ac177441f833a2e7c02d89eb1f22107c27d418b8bee537412288d90486086c24a85cd031516d60c689a68acb0c4c32b8004833b15942da853f033a09140da8e7511b223c424ac5f70546086c042853f036a1924a4583371366598483581832cea4f8c0c484951c1523c60ce85f7054616d429f81b50aca091473a821b048657bc53e81ec889f3684aee837f862600148a4953f12f106762da853f0aca016c324865314fa59f40c688f10cea48ec0ce89a729ba1a5c32e88090e9e164c23b91150942094c0708265089d06762b285b511e238dc53b83d3057e29f4b3e805b0a96092c06880fb1a6e36442c783cb213642648528fa3218e427c86081f106fe0672478ca7d2b42016c20b913711e216d429f856514fa59f40c6923b113e4f9439589a691e329f420b95a100b628b22dac5650ca616d447885f705460914a6e85cd1cea0d2cb51821b010a3b12478c56513fe46c22dac5650ca616d42fb82a3048623c42e6821b2d46062c31c82b71c5534de07d918b228241b486581f1132d3486a0e817893ff1b0415e845f87a6))) (q (ReplayFast.packedGroup 6 0x34bc0b28ab8855729ec5318aaf0ce60f0424495dc82cb03bc134855129f904360868165058617b418e84e509da0aacaae964114710aae26f84e50bda016c35f85210d6a33dc15586590bf614ec1f48e8c863b05942f6805b0c2a0c5c18e810d06d70b0c12d8e2b0c960b0c12d8477081a1a3434d8768863b186c18e805b0bda562cb20810d02ca0b0c12d845f0c7e18541908b0926a21f5c08881cf06d60c8c5a5866f1dde19fc1f6871d027632f41e281571abd0daeb208a36863b345c2f6805b06d618520b2c16509be13b456c416580b602740b287cb0bda3e4431f8615063a3b2c62e8dfd0c2e193c62c8fd1188a13dc91a8c5a82cb016c245805b0bda3e44b20861506422d42086c5ed021a05943ec84df1d9e4b8402d852119ee19647b0853b09f51f660b2810d0f9717b43e4416582ca186e27684df09d22b020b2c10d00b617b4b20863f0c2a0c840b28b1f1bfa185c5a58a3711362d1a155ccf7080e3d82086c05b013a316c5f7810d0556186c6b885ed00b618fc1f58dfd0cfe577418b831d0c2e193c38e85550fb2164c3fb87cb187212fc4d647d997d62fb43e5cd2b2469186e2f6863f1a2e0fac6fe83210c2e2fa4532889b18510aae2f6861b091635c43e5410d98b62fbc2f6805b08be027453095e509da30241558bf90bda18fc1f58dfd063a185c327855518023f440868bfa8557316c02d8ebf0fb24a4c15547c980b61f223e5c6730c7e3e4430a867f14ea0c5c38e93e51de631143e58c4e8fef193c5368c49187a3bcc3e5c0e111291f2630a8b030781122e2f68d171f22122c30a461b94be57945fa46158c7e186c30a8613219d1d762c98c268e83334c60f46d9936212fc62346018b6a31422e8cc7f07830f04309861f27e9083e6288c3314e2308c10789b6831b151c0c6456589b62aca23cc4791369154e3378cb282c702ac0b144338b7e10ca26ac4e109a904ce0a481328a530e4440f445f80b6117c04e863f0aca174482085290d5a180436c8723164e1e4c6fe95dd07821f7c30a80e10aa60c5c2448ef316991c8e15e917e8db34c9427b8b17145e33c44c04601a64a13dc83045d1813a1744877964108be14a499284f7189629c467889b68ba3117c04e888b2ac229f42e886010c2657746d484bf143118066fe867319451746802932509ee2bbc6788fca8b6b17b46114585896a45222b2c09d0aca14a40a885852c82562c5874585aaba2c6c0a88b87032611222b2c09d0a5229f45b5809d02a255846288ca31526155e0c88bd48a53222c22fc05b08bd142e6a789df1b562bcc3e58b7b097e286a27dc809100e0c5c6cc445f8a1613ec22f85292c822de2294c5ed1ab9142e27d809d1b8d142604e90ee89f7117c04e90ef09f61424b208b428a1359047c884ed147d13ee6a58d0709f5140e7e5953f1aed13ee326866d21de37f2260d64119e63e42245c321186d117e630809d0ca63c9462d8739101218fc61196a914e111263008bb51bf90dae1908c32860f08fc17740a998b606545b7409d813a01441b590730a7e06d4324830729160cdcb309115013a01441b580a9060d0f2629f81b5066e522c33b89b30b6902a629f948b036a0cdc2fb90732cea59841f896a32ad6387c00080dd1d0a599408c872304de02a473a9308860f0f24028853f06d606d42fb83f10c920004af78cc300920c1c6bc43c980a214fc1b581b50bee0fc402d867704b60a8492a83c9025256aa1e4c47115fa0c5c32e88090f563444245831307910dae028836b229614fc04e824908be55ac22484c108ee232a260c593107d125676d88ee88bf027402d805106d6194c13f95a1089256bc6d0824908ee232c042883f1dd6038422f849522ea239426f8882892b2e8c260899488bf3e441e088ba88930274329827f049246421b5c05106d616fc04e805b0ca6092413f919286d72bf402d8d112b420daa20fc27728950dfe81e8bb286b3064489541bd837a147a114c2c305310146114805100b60d641bf841f0c1e3bd434d84d901c204a4ad58fc5078237f43278c56883f19d42c9805b107e5c3c32b869b09b23bcc07081292b563f141e08dfd0c9e30421bfc35900a208a42c9805b2b42001422480010c9e1964404874f06fe107c77a43ef808a38921acc0510452164c02d83ef06b201441f782290b26016c970845f0c1e1a6c09495ab1a91117e114805b00a202741f785930a0605a42328c7d13ae57748bd8e9c86b349d431f865d2bba0d6440443ef80a208a402d865d10121d3c1f7860f1dea001434d841f81c24e1c09495ab15b50fbe02d865d10221f4c02882290b260274224845f0c9e1e6c6a28cbf02ae534a114c41f0452014402d863f092a0fbc3078ef509b203846d083c10f322024a1943ef80b620fcb87868509b2195c6d08ef301c23e4480083ee892b014423b841f04520274329805b0bca568422480010c9e196440488130ef20dfc19f8b0b0c72150c28f827f04f60a9c1668ceb295233921bfc63f0f3632d485d96a913c908a627d805106fe107c04e865300b6197440486070c1e1364114844902d209fc3ae91cf092a4432281c66f226d13ee028837f083e027402d860f09b23684aee84490bd2193c67289d729a50dfe20f805b06fe197440484fb0baa08a227dc65d100e486c2248d5d1aaa17f46a293c31a750dfe20f809d00b6) (q (ReplayFast.packedGroup 6 0x95413e8d13137634044348d0a937726ec9788cb893770f244dd427d9826279c13e8a3318e909f64e0853f13ce09f465c8c13153a344c0ad8a74953b29ac4e04a7b832254a24e0c27d1972279c59d8c1313822e9c0c886291551270668f83c918261914693800114f6344c36189c118ea342c33b89eb19ea154c6914a7b8792349c68f865104fa32e44f3815b1dda53d463a8a7784b609c47154a758792349cab58d011a1603ac477c4b311dd29062a088fe87930f24609495f944a5be21e4ca4118ea257c65c83230791257e13e895e8793279c68983c901ce2aa21e4c6bd148231d459d82011a020f240ad94a304d10f2612d82c30aaa23cc0c78191174e0a841e48e908403138c07584b30402269e3a787ab134d29ae2de92969483279c6098a339382344c554815501ce5a9c68549c1a4b2270413e8cb89383279c60989c10b2626ee4dd8d269383304c4f38d011a16270455449bb8552274c55449ab8f561d3c8b5816589d605924d4c0e702aa5a9a4d3c2650c4a55324c7c05b2b1d18a6073952914550b9e3248677134e096c17341f9832207e4314966692c700646a648ff8342067c01246e992c626ec4c7836d13511ab688b8fb3039243ea0e3c1c71481005e1ec80170dd2034c8d68103215e4cb435686668dd3005c036803f215e040c8d646ad874e52bc8d6905b2356469ca0c91a88363169494b4017802e169433086c30d8a29a200bc01703621704996807501a229ac85441b1a3324e9c53a411f8d5a23fc5ff81911731005e1ec814d023e1b0c00b812500821cc403680ab015a41147898f8e802f047c94b811f0d860f640a688bf295e14b454f81b1265a01d403980af003a04a4255827307ae40fc7f78a33154e2a7400b8fbe8363170c0a686c3117e14d427783d9285e04a481f92ad0362508489e8103212d06c634d8697043608741168c0e823f09f45344017820641a48b18055036206bc018813500f2040c8ef91d907e6329437686e9023e478c255878123b23fbc8ee89ab05ee005a53ad1e5020642e2536ca6d1e3642da536c103020e3e82534ca6902aa347466d4a6b8b8201d48cb80cf02064402531c5bd2d45297e02780491985106604080870831292e02d864d1bf9154e26f8552947b17d4a484a398d8e27ae32489ea946f19149fb44a5894a05fa51ac0fb210128be21083e1102d28b66618e0d0429289605a93e8944301d445f80cf2221282e1ec912300e92806b2894c093ff02b46f849f98d16197c2b949eb8bea48924f4ccbb155627a45e58c1493cb014c02b8fec80a34ff402846d1888e1b424edc05b100926fe0378e3b188526d67f2895292a306ac0438085287a254a481c9030bd22542306c60d0f1925ce4bf89731e2d06360f1818c838717dc91581c3283a02b466649b3a45608ec14a420b841653924d6c523193600940d08dd8932b17dc00d81a1012a41aa4c0c5f703420d2ca6e497f8bee150c0cf857092e718dca45921692d7182496d48f1a6be0e02477cf01254e210a472cbe315fe2ebc6ad48cb9b9a375c6d18d5b0aa637420b0c6c102c1140e0778503252a210a45dc1f122ed22be5cd8ce4913715ac2b6804f0b292256321864518650d2619a83492cc1220e63681f919cd207e25483b28fef2ef40778a5a8fb30654a7947c998b606543e4419383264c4c58741938326065c58d47cb9fe211923e4cc5b032e2c321b0c36121411b6636c897f032a263a0b0c3d3057a303450496f919fe0582298c53107b51f0632084e912d50d466508351093d1dce12d82a10ed30b141618a088ebb36e47708d248e8306246bc46d9832e4e12356c54b160d186ea568c5a8c2b5cc44d5420d8bf2083408645dd810a020410c45d19cee060c2cf42afa6be0abc1a9c0d308390cf604a833d0f81008600c802106a65a5a2a8cf21242236ca29dc50b205114ae2e78f868a17008ca4f4509834a117a281c11b20650c4622e84f1067214ac78b87c70a6a0c449be838089f717bc5c344c185461b1c9138f168923124426d84e115c912466c784e715b111263008448821b0434107809d1a95123e40488130e9e1d0c3bc8ec8841f043404e9621091e083c260850909f6027402d810d2ac23e44285849107d20f040738a0b254a0a9c070863f1bfa185c773868d0d6e13dc50b923514011246086809d2ac2124227dc05b021a027477580e10ba1130602d820f021a0274535955b0e82130462d866f00b61b64a2344c18b263e4462a449180b62b7c56986712bba12fc4b9420f80b602740868ab5185a12441e0820e892302740868ab50a063142247c45f013a043466f448b80020a921f7c3bd0bb90c761f78cc285570c84248410d85560c74284810d2c821ab43e4410d821a308a1f4c63f0ee21dcc8318798863b0c74155810d013a43bc3ae859309de016c55f83e909c234fa1f4c6152c6e0f0218ec05b013a43bc55d8f908557043402d82ab2a1e0fa418e866f0bce0facaee96410782122459f431d863a2ae21f4ca631832316c60e866f0bce44ea18ecd2f205e350a155c31d05561d9456742ab863a043402d809d07d20aac2458323157d0aae08683e900b60274155848ba1de59041e080ef167d0aae55c85e705560faa1f4ca631832316c33785e7091e26a218ec10d00b60c7433e84c11a2d0c7639c88090f561d3c7c885e718b6) (ReplayFast.packedGroup 6 0x1ccc1ddd15b22b200dc8a983bb07620f548ab83e113da146435043abae4e0f8417c93830dbd0a0e14184650756116c8ab837122a60be423e8037081a31ec827803507da0c9c3be878726021b9cb6690f722aa0e947e4445b850604bc22d43ab850604bc1d5845b886a11aa1d5c45b07563f241b88283025e320c8aa915b08fa455c343915d087211aa343c2fb006e21ec0b690f90eda413a243c4870989116e2328283825e0a0c8aa84372b890fd617c832685074f848ad803708120fe4827915725923f240b6c38302070bec214939521ed00de097810321f20a0c8ac915b08b600dc0b692ad142611dc6c594c0806f00dc7e4915b020a0fd484e458998564b0a22dd147020643e41419159025e1c0422e845b25fe379c1419159020643e4292915d0a2200dc7e48687209e02ec029915104f65964507858907aa436c09991568e03040c87c812f02cd00de1419159020643e4380852522ba456c96491530d460ebc1d2915f22aa5b3c3c5877f2752076484e803722491c0608186a1a4c243e2343c3d90d0d13067228efb26d90a0e14183d909811a1e380868689830a0c08190f90e0242749be80450eda3f24350812f0d9603e426081668d430a0c08190f9025e3b44769874b0d4242723a5c76d26fa103c20894128e6704bc27f472f87ce4932220c233088202da380c6a11f9114ee917853a850704bc141915309fe3f248ad81052de24272377c05f04f919a60b685a90cd23d12229c5a91e890e0605f8453011d0a0e097828306e20e2c03a8fc88507413c1f983170896040c87c8701228e0e040588de705064e8a1c0c10321f2109c7e483f3070207bc71c86ef0f4e205c28894948703040c87c8de722a2109c7e4805307e602fc03c812f07021e7c125821f0f2e051c1be4381902e14440b34283a2a2020c04280872e52436c8a283810506230a380d04f0e020064020803f224a4274397915f0a9e451c1f98035020643e421387330f020cb4244915a8e670fcc05f810321f21e8c228851124c11cbe0978075074e456ca0c91548e171c140874427884e10948b0914f22b91c06097806c8a470fcc6ef41038a463f24097915b020615f484e46a3825e01d2343c2f1213904be09786868d4304148ad463387ce0c148ab45ff80b6131a2c4c25b258504be05580af015a04bc2ff45078842455a097c6a31f9200a48ad86330b12141c8ac8df90dbe4d2409791530e021a82097c6a31f92456c01485891bf21b7c9a4850722b204bc652470187be0f9c37a46f78dda4cd46ce46f5adba455a350c0b9025e023a319c50722b2457435086328de74574350c51322b518ce8ae8633209e1a8487c80d5228d1a86379850722b210942c480b9015e1a843d1845107be0f9c1f99157123e454a350c0290b121b8435046f39f921a8e06891468d4337e48ad4687a09e18ce06591468bff43e479e91468b370f7c1f3859a8b13141c8ac80af1da23b4c1b8915b070e0dec1c9915322aa457c18185ff095216222ffc50722b2456c1c39153072a3f24021837b22aa0c0c05596608b370f548ab453389564552291c10722b5141e06c9146825f04bc1bec12921b50cd67328e630d3907feaa580f4829325fc64d85c32bdd049e369895f11f5024e534923c8067598413d40118c62523c2fb80110a4615ac19d803308124d7c39386f104fa0e4c39540338d0e00cc03888f5015a17fc10c40338c6219d43788033077a49fc1fc948d0e961c9c220837d0b363bb4397403381ba3194137811880231a142fb8093002207fc2b3820512921072008c6770126060c34386350c6218cc1ef85f703de2aa419d83351d0a1bd437d870100aa141c10e86f727c600cc1fc944500221c9c3978149024d141e10183ce812718c4a4786870bee024c10d8f3905fa05cc71f86a081271a1c34286310bee159cb4b8093043214cc20e850724fe10d406c87330e5e1c4405b89af0dea1c2c11887010b461bcc2bf82832621024e6018631291e024c35149498e660f3a321c64312911b6e36d8b3091df0554477426784ce541c3aa85590c431ebc3104aab818231c2554c6490ae21a0c31e4aa7acbe01d21c6cb2d07192a8613f90b0953b2d146128191176129d603e8df4940f3b14b7441238996048a3fbc7f71711279e0d28ec7137b26f4b7e49c191f62dda4dec9bd2df656045c449bd96da5bec5eb49bb99f62f623b7c45f16b909f613e8aa8838319240e043c9839e178a13ecc13138209f469283c9021a063c5d2863f137a1dbc479c67f2a8237f23b7c3c919ea17a469143c984fa349447983c91a3626ec68084eb01de40bc68984f113823b5c693873910121d3c3d594fd04d20c5c3b749c184fa016c69249bb8792564468d476f831e38a21e4ca0704fa34942a585551a4e016c4de864d15ba37f213ec76f15520f2413e8d1b13ce304c073815316760b3c0ca9528879309f468d89bd079231d46098b3b032a26ec6808a070cd62aa24ddc27d1a36304c59d81952ad614dc13e8d1b137a348c5038e6f0d1a136480c866087930f2469382a90edf4ab465c427d93ce304c1e48d27137631d44e08d13255a32e40ad827d054e4aa43b7921b14ea14fc68f8eed1ef909f64e08d13137631d49568cb902b609f454e8d0101d603ec0b49080953b096c332868f146704a414b49c184fa49624ddc27d24b2)))) (q (q (ReplayFast.packedGroup 6 0x3f24015803700ba018437187b924723d248a9405d9f9204bc08e805d05b625344c3839d01c6455482780f900d2436a08ec51122b6002484e802b006e454c1c784891be501c6004909d005600dc21a843722ae3d6c8aa40298bb6018a009d14700e20474038834f03de3f2422d8013009e002484e81d301b6436c041800b22b202fc0188037025e023c87b83df07ce1b848ab830522f2580c0be915d228a109401490f9088238748b09151029629d2038d15908b604bc009804f0012427403883a122aa108c8ad925f21f20dc4018815f0c660e02009c089025e004c0f785228027456405f8009213a00c404686ed266a10fc8af845b084e010c0e980db21b6020c0098037025e01c492f8371074243e48ad91550a321c84211835d028605142bb91511b1a457221fc42708b604bc71d44278b360d3e7e48037023a20320e9c45b22b2002484e8031006e456c24b8305084e131c7e4808f21ee20341ef86df03de4bb4079847d087e166c02781d3069e159c1dc443f80124274018803722b2116c8ad8497084e131c21f8fc88b3707bc044812f0a47451c7bb8f5c898f116c097914d22b2116c8ad8497084e002484e8031006e131c1ef852301e61c0c3dd96dd22ba144c2614523a2b2125c22d8305098e0f7c021847d069e0eb4291915f22b24554211845b22b6125c21380bf006e115c3d187b70bfd148e23e915b025e144428c866921f1131e8ac91550846116c8ad8497084e002484e80310701109e1bd842722a9125e8ad845b22b2002484e8031006e04bc8ab83e7092e3f24263837111b1131e22d803700124274018915922b6455c1f384971f9204bc734914d22a9125e1ca808e88b745648a9845b070e456a22dd15922a600dc004909d08b6456a234c6f71949116e65286ed0dfe02fc2448bc30026148a21fd41f011d057e2118009213a00c41bd838107ce455c1ef80bf006e14647db87a50e4a057c0a2960322b900a6004909d026a145c014442787aa0dc409783f911b204721fac009213a04b406d803722b62f0c10243cd825e4c6c21a8009213a1c3c36a914725fe08c470b40f9886a1444043812f01f243e41e6814b0b1245421e6d15b086a021c8a397371ebe45848a886a71b06081691c915281f301e421780570012427401b812f028a02f409a8c71043e4c6a034c009213a04c48ad8009213a036c01b923922a65b3cb058bc2806b5c9ca088a2e8013002401a93e501f500be0178df8801301a48ac800922aa456c9648fc9070601a48ac92c91f920334827804d006e43dc37187b901f211f407f40f9a2b600d42888037098501a6004915522b600dc097837b00d21e8c370820522ae03e482790f70afa3f2207cc4010ec501a6004915500d253648ad837b0846112c02680350a2200dc07c8fc90186116c228904f07be43dcb5583550dc60ee43dc8567021a131a102d15b06f620f2034d15522b60dec21180350a2204bc034830508f2455c73a904f017e1cba034c49708fa45548ad837b084600d4288803709861ecc3db93010f465b348ab84ad087e580c73883df209e02fc2284009809a04bc00486151f91002601a800922b20e7492c80fd092e01a4ace83f480d30e7421b812f08d10026004904f0b3600dc8ad839521ee1b9c3d386e30e4a02ec01a851108a210848ab8129010e436c8a388c1084e43e2004d15b006e04bc96c8763019a10041ef915922ae10843808fc901860e5422d87a30f421b8499b96f500c601a48928009180608141e6894d1c8222b2380c04d025e18561d0807088b703348ac812f0ec6456c01a851101860e54141439f8802455c210803706e20e841cf8fc922be030c14187a30f3e1b843cb8069043e116cb274507871e456a1c9d2c91f910a0e1ef84010a0e1142014c0bb006e43dc01486e322ba1c944b241a7873a3dba08ed1591f920e548ad408fa1ee02ec7034035811e1854097803507fe1d8a01ac0351f9203e6097857c806b18540478435050600d47a88371209e00dc097846b07be1ff47ae92ff228d023e04780f9209d023e047915f035604bc2be839305060edc7e4915322ae0be430a8371006e43dc05d83ed0dba1ff49d5877b03de152c2a791250096069c8a2811d228e458411983dc811f04bc2be8fc922ae18541418371006e0e8c8aa80f9011d1bd610f80b681f3011407c46a18a9e4e82343cfc9006e019c87b894d130e300c8274103819a413a047c103209d00a60628037005243dc36f9349011e3d541ef86f48c2b18541c991528c2b456c8ac8037025e1a1c8ae8513084a15f47e497270dce1e9c30a88168d0f0c5c141812f0afa3a9a30ac12f07be0fcc3b1904e88b74e6c4c343f58b9e228c8af428387260a0c8a9915b1f920eee1c7827c81f300d407c4393806a03f2141c12f2d6100d601a915b0506456409783bb070e0e4c1ca915322be3f2424b8499137d0eee8ad828322b20eec8aa8035006e12ac8ae851313c10eee8ad828322b204bc22d915b050645641bd8035006e278201ac28307760fd48aa8ddb06e2456c8ac847d006e04bc3b1904f006a454c1d68fc926b21ee4261845b8a32059c87c40359b3a00d41f9861487eb376c1b8915908fa00dc09783a7073e3f248a9802f2e4e0f543b186df22ae2a543bf83f487770a0c6ed83bb067e116cafe86670b4e457a22dc2831bb6) (q (ReplayFast.packedGroup 6 0x4bc0188013209e00f48a9800b07be39d2005c0310026413c017800b00a625d2005c00b0062456428b80c5001e455c215814500fe002484e803700d24ce49dd8c71268204b486d808d007a454c181812f0062004c827803d22a6012404b81ef01024b0c012829905020a4c0b79391228901a60188013209e0204097821f00e2023410b916100d2451a046c03122b24554046837b22b50236007915705f64cd4018897b22b101c6018800b22b2145c062800f22ae1e8c22a4069843e00c4009904f007a454c024812f1da23b4c115822522a245147c082030822103c169824c807b00bc0188013209e002c8ac8517001e455c01b803512e900be005803122b2145c062800f22ae10ac004909d06e200bc8a9803905f20f8422887a30f025b1c8ad402f805e45540188013209e002c8ac8517028a003c8ab807f025e0e847e48053073e39d2017c3710062004c827800b22b2145c062800f22ae04bc17d803d22a625ec99a87a3005d00f6007915705f6002c01891590a2e031421583e108a21e8c99a897a8063003c8ab803122a6002c004909d22b60df406d812d099629e49ff90c4806300c49648fc9007a436c041915b0182014c0079157001610ac0a2807f006e04bc28a80710dea2aaa02ec39922b500f67e480c1001242740298031001e455c005842b028a01fc01b84cb218a4c3c1e883e30e3e087c0ae82cb1c2a451a018c009213a04d4081400ba2ba003c8ab800b085214ca005c00b22c201748a8915d025e00f403480310a0a283a034d15d00ae14ca01ec0c5017a4564827914701025cda018d15d00164584223805d22a2050c007915700fe04bc9dd879726921c7c018904f010202dc11991468063050c004909d006e04d40098e5702ba07bc8a382cb1bfd002e02e91510286456c007915700fe002484e822b0016454c01e904f006202f400980690726014c0464069a2b64574034808f1f9101a61b8800b22a604bc46c403d8016454c8ad803d01c601a47e440e3825e0e541c1915922aa10240d3408da5ba37e201ec00b22a601748a8822b22b64574255915500ae00f40669158807b003c8ab807f025e031428c935d0f4e00be1418e74801701748a8822b0286456c007915700fe002484e8037091200bc7e4803d00160234827806901c60f7c72240e3801e455c17c8009213a00e401b83270f060454079812d06f902361f68cac807b003c8ab807f22b601748a88143045600bc7e48009213a00f4034904f017a0fb473c93ba807b003c8ab807f22b601748a88143045600bc7e48009213a122418b915d011a031405e9159209e451c01e92c70422457c071877d26023ef48aa83a50e7e102c89285730946241a071c00f22ae0be4004909d091200e419583270a9e0f7c0719124811b003c8ab807f028608ac0178fc905f2002484e848900724ce43c0832707be0fb4722904e805f014c1c780c125ba00ba02ed15b22ba003c8ab8009213a04bc02e84391e96451404691530072122417c815f1f92014c1c780c1005e1b7c370877f064e0fb482780811b1a458453a81410b12436a0afc009213a456c0469153091245740079157006e04bc0af9161276e3634827808307da32b406d90da82bf002484e808d22a600e48ae812f00ba10e47a59145029a003c8ab8225228e3774041808121b63f1c827883107da2072046c05d072645748ad808d011f0e0c299408d8182002484e802b00ba456c6fc86df269203348278135011a07bc8a382311c6901768ad8009213a00dc8ac851900ba3f240158ef080bb004c827915b22b24574007915700124274047915500ba454c1f0815f03a501768ad9159025e4574009904f010236348b08069011e4554007915705f605ac8af83ad00b9074e1f096c882d705ac79b405d802601720b5d3350f463eda047c12f0102110c05b8231228d01a61b8935e80bb4d7c82740138012427409a8012801f01a4827805d007a003c8ae812921b6456c004909d006e04bc04c83ff080245648a983870a2612242618009213a036c01b87b525da2f0c096808e80bb003c8ae8069209e456c1de8fc900ba45648a383ff158e038c8aa83830012427401b80cd021a454c24484872d9d023e26690f8801f05ac034904f001e002484e8405080604a486d812f1da23b4c047812d282643e2047c069209e05ac004909d011e456a007c009213a01a4827816b0802454c1ff915927f60f7c09490db01b604bc04b8009213a456c2448039070e00dc01e80471f924494b9386df0efe4bb41969535001d05ae0b5801d2c0505ae034904f025e02620afc7810f4635ca047c40122a64fec2448aca80bb3f24061805c80d30df403490f90012427409a8013079a1bfc1fa4069a2b6002484e80691f9202ec09490db02621bf4102801280d3023c03483a50d45052e097914c811f4554047811da2b6002484e8037025e01bc02191531de6243a047d15522b6002484e803706e201a491c83af22a6457c244808f22ba5b3c3c787b901f3016c262408f8a4a4982034c009213a004c030c13106f901768ad9157001242747e4802b006e01747d4915880bb456c7e4812f086a01742358009213a00ac01b812f1da23b4c1ef83ff07f60fe41fe904f22a60e3c047813521f205ac170914680bb456c7e4805d08ba0fe41dd915280bb14448ad8009213a) (ReplayFast.packedGroup 6 0x5a8c2fb8343066214fc28f802b006a08540658b77130e00dc2fd8301005209fa01bc9870da6049c303823305ca3f4a01ac203138100ae2fb8c9b00025a8c29f851f013a00d410d8cc3045a2ddc0158229060100c616186b48057261c36981270c0e0b9415d4017810a020400b85f71841005e0d58081010a48ec095889c801f00ac018834324be005c00584ff01a209fc007868b0d32391a018c02b001609fc00b85730d2e183c4fb93650136002c04e91310d321a2c2b785430c7200ac018857d006e0b5c171804925ca00f2024d04d03d500f60a68639052a0d845c48bbd14b62e544e78bc8806f301c69e92e5006e092c11882330d6a232a01bc2ef236a0adc15e83612586181c180907914b500c62a18541013a02b405780d301a2079c1eb809b01f64b947df8361176100ae00b89f7013a002c01880370ade15cc89885430d165974a0d823b0d6a00aa01bc03107b2005c4fb809d001613fc06880350ece44ac8ba8fc320a500d6000911a80630f6400b89f7013a002c6e18031006a01b427f857326ca1a5c307803f25ca000c84a81c7216500d66e680ad015e034c068860b23fa00d45a283a107aa2a52014c50d297d005e42d8dc30082192403680ab015a02bc0698ec519ba00dc2b5860b0d061a2c00b86b3034612941d84017808201b40558ec5006e15ac34b860f0d161a0c66e80ad1d2e281c42d8dc3015e182c06981d907b2063c0058649076214d41b183d5004a129400b805b0b5200a200bcdd5060200f400b920e807b0c046ad8db915fe20540aa8a26806f010403680ab1d8a337405780ad03b2049442d8dc300160cec19f931d02fa03f401b803d0092373402d893f21590126ad0806d2cbe0f6479392c3082e0124327805b0489012618092e520f22bfa01ec60b07a500de19f804100da03f41d080af015a216c6e1800b04fe00dc30585af006a00e66e6893f05ea42c201bc00b008201b413f83a1024a216c6e1965f006a373402d9192806b00c4017d6d71ccd00ae1809194805314b42a8401780b64174472400b8cce09cc00540138ada0d0c0c3400ba52e516c4a386610d16005c005805915a21a3c362800f031e010403680ab01a63b141d8802f06764efc6f08da1112a56843c6928b0e0e004c3748a93103609a2009c09306160422007c5730ada0d0c27f80ab1d89002e00b86610d021a2c4a39297005253242b68f51002e0ee4a2d9297076e0cec330868b0d0200a425686c50d1e5324017856d031e18ec2ce844b128e003c09487ff2b42368456888950016004c49b84f912520aa45fe8977164500a61db834306760ee4324843908d602ac98e8ec5094e5baa007c6610d8a005c1dc83b706764a5c2ce8947001d005e25486610d1e1a0434586c50cce1924139826d0c7a150c00b8085003202ac0588ea500da091c0d19076802f150c3338029002e516c330868b1b4249fc1b19297128e1a3434086c50c923b1498e89f9031e5ae447f8f51008e092420d95a10016004c27c82a9165100a6330868f0cce096c1388a32802f00ac33086c500521a2c1b2836909560d8c94b89470cce1a340b480fb04e6005c5088a15074a491400589f90492082c7c54017806a0e8400b89f9024a440201aca6d0d5900be7608cdc805319843629297128e00a4015c2710ccd00a649b816901f60f2c841401394622c4c3358b2e801f262c005c3cb26dd002600590f900120f7c01a9153005200bc1ce9159001e004c8ab4009806e00c47e4802f06e2002484e802b005200d48a9839d22b2030c03186e70f4e003c5db9156806b456c0178371001242740188fc9005600a40079157006e12241d59159074600d436f8686806b002484e915b091200dc0188fc9001e455c17c8029005e00ac1b883ab22b20e8c8af8529224a04bc3bf832707be0fb4a86904e805f00c47e4802f22a6141c01b8009005e3bcc84e915322b612244ee402f807245640079157005200d47209161085a00c47e4915b072a00f48ae8513005d00f62558028807304bc014803d209e10dc0079157006a39048b0842d00124274255915d08da14441be80db0262048a01ac0350072456201ec4091edd00e6014924522be06ac0188fc900ba00e45999737228d00e6014843722be06ac018800b21f2003c09782411e963d7c98b894d167100d68af8009213a00c47e4802b0052003c8ab80370842030c1cb80630dce1e9c25586f308ad00c6014814b22b600c48ac8029001e455c004909d006e454c01c82f9070e0f8424483270f061ee401a83a701f2457a01ac009213a454c0079157006245641f0915b09120e1c01a88f119d900d60048ef280634b248ad8029074a002c87c8009213a00dc8a9848924c24d7c3e3904f00c225b2014d155001643e400791570012427401b803122b200d49308fc91ef600ac0618028806b00c48ac800b21f245540079157025e3b447698511006a00f482780bf07ce5cbc1b8811c807b3914260840f05e500d60189159001e455c8aa84291f923dec0174031801643e401880090a4e427477383ca8063002c87c800f22ae455417d8009213a00dc09792611f9200ac8ad816d0706413cb668835019a1e3c3bf91530f725b2424483df098a5434107402f801643e400791570012427401b802b018600d403191530dce1e9c22883df00270f9c816904e8017))) (q (ReplayFast.packedGroup 6 0x1bec28592fb2ddd0aee27580ef0557065413484930c421d5214cc2c90a050a562de81a6852706540e3428d8bce292a01dc03b01390a1e151801109f90a0e2f684e51bc509963ed81951d71093625e84b71add091e773868d0cc9090607488ee847f0cfc4b9423b89d20aaa115d4af104908a63258f9482c71b1c0b142258a8e2e3a110c53f14c5087e26e9690826707d4099421b80c2317a10bc2dd138d0846b4b907a841f08fc358420b886644c20e9c0ef08e6046c43096c52015071e4c58b1b147e071c59a80e703a508161ec88bf075a0e9c83291c9236e11a48de41c793164ab40e341f9863609f20e9c1d303f24dcc5a641f983a608143b881f8840b28fc27581c70e9e1eac132861f0c4a26ac246929716d612dc2e1827c83f328ac51f41d3947e0b2c5b1816903a62d340eac0fb257d074e51f8b6309ce054c0ea8b2904b6074c13487550e9e1c6c3b8946d29724aa408882a726a22c3c8c3867116b5074e2738645031e0b443b8874f04ca187c3cc81d316e5075651f832916b5074e7c9803b2da9071e51f8b771636039c02d81c7166a054c0e98b63097e0a320e9cb7703a6202439c865901da2de20e9cb3516362ddc3a782650c324ed432c41c796ee28fc58d80e7038e2d3402d81d316f20614a43880916521c5ca8b811103aa4dcc5b141d581ce139cac341d396ee28fc0e38b4d00b64c9427b8cf10b262d8a0e3ca3f163615145bb41a78cee14fc32485f7193603e412d899283373b9c3468660830f18fc479418580b61ce20b7cad10b0a35ba0b6c53d134905ae2f4928482bf1af43b9415d8c924e4a0a5caad25e659ea0a2c0c316e105065128dfa826b4d7c03a969906a504ce2798776825f06546b68cca825b375c1548ce88257274453041279dca0272092ca812bb9048e35e955705864022005c5c3001504762788f84822b0a8464641099ce620ea081c0ef0c8503e6b3c856c81e7246445888fd119e137c54940e3816202cc30840cb89da03162f8878c818715dc26840bf937a3ac2015c6d9005502f623c8c62813713ac8a4408d80b61962030c05d1866023402d805d0cba20243d58060811f1924629408d897226da038c2a917e101864db830b220d017602e8c2300c2312c272810d031e016c038844918a101c602e810d00e2196c13e407180c2312c02e8c2314e22c6c2378155136d01860308c5127ca0c5c2c98c610c9a316c034c05b1ec1018602e88b5013a4f9477583370ace250402d83672b363dca02ed59118a213cc325805b18b64fc40308c6100ba30144e68a7d07a62e1c5f885fb03a2064c501406382220a9c9a940619c86016c7c8405d80ba164c625405d94e2018c0308ddb182601742d985ad0b4a31442dc8c5680c71afc3608c4b180a01a4030806280d31b0435f8c4b17a63014031ca7102ae016c9da865c80c314446ed8d5880bb055c0ea865d054e0a1c40840558c6e158c2504053861a12b2024c4f129a900de3988a0a806b174c019c2a913b500ae4ce89b103222622014c1a500522f54628827f005500a60c981a5005100be278810c805709241ac8b6a8053092413f912a804f2f3c6d9401796ca36d45e88c9f03f23132001c0171b86004c007800b0c920dc408c8009005200d4017805b16fa37342bd803700922c7401590511f2e417c0cd8033261a009436e80270096019c77a800301d62d3a024c02f002e00240058dc300b637342bd8579001e25340e48fed1fea0d94b7c4037802e004c014802f16fa23fc0be81eb2506392a015c017001e370c017805b001600246e6857b0af200ac7f68ff506ca5be47ec402b805e005c004800b1b86016c6e6857b0af20dc4015918322fa0d94b7c9174806712a40bf402f806a005c004800f06e23fcc017803320ce00ac8c04035801e046400980290c92011c7628cdd034605fc25483b9138a0eda019c01311f2464a017c017001e2534014811900261924017801b0046326c0bf8033099212a411880b701b20ee2017c029002600bc0d08ebd19b900be00b8dc300524c748dc800f129a004c0d182490992012cb7c8ef52166474c1e98feb09124732015cb5921a100a600780171b8600a40048085035646041108ff30102419c05d808321da021c8e38055001600ac0178951287a12ac42591cd23a212fc099402b816602c400b8dc30c1500a604381ab016602144428943129a5be4a1e4017801e0dc400b857506d227940148083010a020404381ab20ce3fcc8c091c7237e43b405d96e708524cd413c91af028e4f72014c017002605ec1b4931d0865005e009800f02324b4c058817b263a192400b82770c7a12a41db401780264b4c058817b2442002c75e804b1dea464c02d803c802727dc04e800b16ee004c6e183f10d0616ec324853f001627dc04e801722620cc4b36863b1a19004e4fb809d0016004c26c860f1a79004e01489f7013a002c01a85fb060200ac00589f7013a00d418085fb001e23ec00986b504de3f648c981cb2255004e34580130ae500d600589f7013a005c0078649006e23ec01a823d2cba181c305801b0046150c48a81850cea111c396899929de1a2c35b826f1b7a00f697290a6806f27dc04e800b0052003c12484c92df21b4c6c483d30d2e183c44a88ca806b46947f481cb227100ae1e982488053002c4fb809d002e003c64d800126ca) (q (ReplayFast.packedGroup 6 0x214449a88db116e26a443b40bd800211dc27985f9017a07d49178cc2812b097412d8225000211dc2fc8095068e012c6614225800211dcb83869714be3bcc739831c840b037c2e28f9a81e7228c07941d787ca06d634b81a91d3106ce78e827c82f309b41234161a6be448c0374121865e3bca079c75d239500f643e827c8073117c44f875d08ca44fc807916f038a071a00bcc4b136e08d40aa8a60801304340b4827f245a002488290f51f62442482381c507da2d12009c19317a9003e7448c5a800f5854003866300260a9c15e8839002e20dc481800f11d61b9445b4017a98e17d40fa88cd0d36256400b8ec12091005e56881ab07d237f4327892f11ce4a944384013800e02c400994c71a062332009d615000e198c4ac800f9206082c41b8839035602740c78dfd0c9e03ca003c017000e003c15e91310d82282405683d3181a5be499286750c92058400986970d360b7c1774013802e0af43608007001e44c45049043035a004cb0a840d180e2b4415e86c11412410c7938fc50b4a0f4c11e8c0d2df233fc17786990ae2534401c809d0b5208ac32e8f631016183201ccc0715a256f4972821b004719fc94f875704aa09a459581911729005e003800f2262585413f80170046096c725922b0ff65c82011c007001e585400b86750c92008c2b885e50d161a5c2fa86b7081a0274af68ad11932086c12992e5253d008e003800f2262585413f80170046092400985a50c6e150c0bc965d0d6a1a342068fc505ca03ec01e803902421ae43278be72bce5284adf4023800206d42fb81bd02f1005e003800f2262585415382c3002e17dc4bf96730365005e00985a504fe005c6ed8ad10046075c7e286b883af2f9c01381d7115d005e124809d002e008c89584e5153906ce0008a2c804732641248f032b7a0d3c91b8b36801f003c16180230c92006c96182bd000e25fc33a817f0cb6585413884a91ea205a40908fc707b206cc1d9412185ba2b0c6f540478242312a011d615000e196c00782bd040a008c16386750c92116413a94ef0b2a010440f4023801e0b0c7e286752c2a196c15e802325860a9c02382750381011e0b48c0715a2063c0d0804704fe56840018fc7069e169456195dc8047196c7a8400f8cea192401186370a82003c8148ef4801f008c2b080072c2a081499284ab001e0eda102c18f1482086c6038ad102d203ec10295bd25ca09a43ab867f0cde275c724420580b605ec0c382eb078105eeaf3953f17cd008e0038023003601040258ef302f61b041e9932509ee58540c786490416597480494ef04a6081410d8453144e361432a8da2840b094c568805b0b52197440488110e9e1f4c13189b7189614740a6826d196d05ee0258ef30342006c324818f2c2a082c102805b044a16a40bd42258cea59fcaf6965d0d750816124804b008209fc8c8918d214e3f64244810513f905ee32e88090e9e094c19340238cea1924b0a817b2c1a09dcb0a817b000e0d8c18a847b0046370c112820509590c9e1318060840b370c33a8649000e0d8c18a92cb19ba11ecb06825b2c2a13dc961860904fe3bcc172816900720c9c1ec8fc705ba2b0c10243278766112c7858fc705ba2b0c3278cb70fa225c216ed2e515e242c2112c3d32886068c0d6cc0d264a1b0433a864905465adc2fb821905de0324923417b8cea1924b3080250c7a05ecb3f84a72649001eb0a832706860cc4b308007035a19d411282dd2c2a00042fb81bd2cfd0b7619f81ad2c2a0924229827f232108961a183312cc219241b485bf044a264a0d6d61506860cc4b308007064e19d432480130b7e157c194863c800f0cb416186750c920cac1a183312cc216541539615067e301c568833b1f8a001c00085f7033e085404e81cf2d3a20643ac8c5f195232ba003c2c30c920d0c198832b1f8a0cecacd832d0cea59842ca82bd054e585419f8c0715a206b4003809d2bae2f7c137923719a2463a003c2bd058619241a183311f8a19d4b3082a72c2a0cfc6038ad10676063c0038dc305ba2f7c1a742dd867e2b4419d831700b60b7402d8ad118962dfc3a28dfd0c9e30ba196c2c306620af41539615065a23fc124434f8f2648dc2cc888317390cb619f8c0715a20cec04e8c992d3a48dc674432b8ac6157c00943298d820f4c6069009047a182a193c3430662598433a86490ad2159c2b1889b0c7a05ec001827f0d820af4804420b86d2082c2df94c706620d0c112800f24e64c74afe80ab08d50c6e72c8e5b0d390c16464802b02aa508217ec4f112fa17d409a4099815a4f4204bc0970132000417e42df85be491a17dc39504f90be603a8073015e3eb2133c4e9032a17b4190826685eb0f6457a821c85e70654a9842e589b2126c56842e181d651ca16ed5a1030d085e12d82172a4d0b6e9c38c9c85af11e46d841df83be25844c881571335077e7fe8b97149105d6a57932d1de504c633f8a470eae389a090c76b1939038e7ba8ea881b7017c0ad81cd0dae0b42041d1cd01060214040808721e2462c836827304e245c48f2961302ea051c16b90cb01b604c40ef81210e263c84387869f26aa038c2ba83c285af4734042918b04e609c467180832c2602048368e7322e2450481b88231e850b4e30c808c83ff07fc16642c9934213c436185f924b2000402492270bf2152c0e38135032a) (ReplayFast.packedGroup 6 0x21ac0738844819b255c0a286bd0c8e01dc03d807f00f222240eb84ef1d6a1c6427b81190f8a134c43588a9118e514405e875f01c21c6c09d814d019904660a2888903ae255c35e864709de3ad404a807b00f21c743b08119027a514442c813b02a626da09ec07b00f2217c09d813d029a070a0ebc957028a01ec03f81b30e2a4a4c3ac81d71cfa134c45284f728a2537c16188c483af051445494510646231a0d9c873121a01ec03c81d6828b01ec03f8079028a249c43c8009122239f43e2871d0365070e07080cc828b05140e1893083af3abc45941c392ae1b0c439807f00fa070c3fa87f30ec21f0c0eb81f5040a1384a38420592ae191c04a807b00fe01f447089171df23bbc46384d909da3e1447b41f5924217dc4ab86c303861fcc3e187f50ec2191c04a807b00fe39f448684ef1d6a05e20ebc07b00fe246c73e80091211070e696894f12ae01fc03e949914d625120a2c873012a01ec03f8079028a249c476815709aa11cc0048910828b01ec03f81451d0e1c5494981bf9d2624820d9ceaf117105e603d807d11ae3be447441618bd224020a2c09511d10336b7187c7019a48e409488268283093413e412180f601f413890dc823322f4a2888a081e74b1473640c39cfa1ef475740bd9dc6514204ad2ad12ad0206329802880df194c02d958b0435015615c8cff26e9014e4db9387139500f616d8c4a80734f3410e402584d2086a004c4770102002401286311ce6319a012c0090c96000c0128477151500967398ef28013002401284772e1a00240128ddb0006020400084770c961a5c34284ef093249b405e836b04be00e42a4801d061e014c91f8c6f296900e61b48fd1247e1f341d940259bb6000c040800108ee192c77381211de6332434b868506823a6454481b28013000c04a808108ee192c01e8eeb0012030c01293fb09421a5c342810d00aa14c40868001006e09cc23288a30eba00e490288fb0edd00960618009007a3bac001809501e6009422f88a30eba11943c2402580de03cc0df8001007a11dc2fc83471b4e3a6401240f380de0024061969900060254040803d1dd611dc32580f3068e00042fc8e99131a50aa079c45f08ca228c3ae8039233d030e01e8ef3001201bc040803d1dd6025423b864b01861a142798f4102d20434436922d008609fc88689e9221e0e647d840c388ee00f424e4031806208da037c003012a172c01e8477194200f47758003012a037c23280c300de15547768607241e04343ae40c3800211dc34186850de21284021816080df00f40018081000211dc325926d18e612840378697061a06ca037c08124da00f4001800108ee192c250887d0d2e058400e81b2807b000c04a808108ee192c03786830bf249b407980c3257a04642e2854910524f9401e4119818603cc040806f0d0649b42fc800308ee192c7a0858b29f6219401ed32d08ca00f2061c0f300de17e43418003010211dc32580c31e8253ec4328465023200242d093672d6200f208cc06f0bf2000c23b80810d06192c7a0886508ca53ec0798095265a173c1da40c381e601bc2fc8003012a171406185930aaa119499687f08187000c03780950bf203cc2e2869701864cb447d83090c0e0512061c003010201bc34180950bf203cc32585310b8a4cb4061845f04fe05041c282048187181c6e68301018645a4369876f04fd03ce32584770102000c03786830bf21a5c18694fb093501beb78847700de1a1424d406f800211dc325806f1c5a02f60bc831c80df020400493e500023a6404a864b14ee1f3407b8045043a5254037868d09e608240868531245a44147d890f5221e411c88480bd03961a82037d3e5000602546b5810d00ab11940794009800602542e7400380de000c00485f700023a6432b809529b90026040806f24da158c9f285610342000c2a085430e6239cc77b88ff24e640d405584670079000e77a8e731dea376c001808100de49b42a185f7012a000418e917f056e09fa001c08100de49b42a1847724aa17dc04a800100aa376c77a833f1e2e000c39487cd01ee15840e18045063a57cc0044055810201bc93685410a860254000805509de13cc08c8981004904662fb8019015602cc4b18e99206a119c2b1849480ab020423b806f24da17dc0008119094201540fa4119812a260407b406f8d0a183c318948b0022020423b849b2b36037423b864b03ae0464968806e83af18c48134095810211dc325809503ae0d1411286810c621994acd9026844b075c2fb809501020004936856303eb3a6432b41d7ae1e0254040800108ee192c34b868d0d0a13cc24c866524da20a40d99031257629dc52f835083671524128817980361d0204ac081000211dc2068e2d1de61a5c34686850cca198493684611cd629dc18e4081812a020431c948b01ee3bca05eced91ed227fc1ee40958102097412d8635000211dc32593e11de6126c29d86970639020612e8635012a02f404080250cae0ccc181832f26be4dcc0bc92ad04da06ca0bcc0bd03ae0bc40bc41d7812a097405e8081004a18d432b9373065e0c0c9af833304fe06ce23285cf070a155420f8204817b025442b809504ba075c012830304da096c05e832f08ca01cc0d941d783ea097404a800103ad07d612e825b0c6a00042fb8657067e330c0d5856701063b04956883f124a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b40fd805b0cba194c67e800700510806076808c83f707ec02d85a90cb907ee02d8739111607de687865c83eb00bc06241f1acca290a0f4c89300de24b20ebc64b02fe2e3494c849e83a317d4b43402fa516202c01741c3830e184c30f934c801b003436641bf801a0f8a0ddc95d193906ce6ab8bb103a232020cdc321032a17b413386230c4a1564a66823a82c317bc68c410f94421a6c01b40dba55a333c6d28c410d7a2d6c0878bc70322281403e81191b1e589c06d4119a4b209c4704410f9882281403e8b5b00be04640048d65096e03ac0798705021e054c56c41198922058408c8d6482c3248c6d2847d21a6291456841198b26369203ecda500fa368c08c827c829f09a433e87530fbe01e208cc119188257446cd96151b2e2d6c4918323192e053c522824e82330464b0a8d9682334ab46c781611aca333c35e811918810586a2d85a518822d6c0ca854b1bb6002469d8249034a3ab414141198402281203ec11900f904868178d6482334c9402d84f71116363c56c8cf1140901f60b0807d1882325c13e81210a4204640d98d97033631020d9c09d031e06ea08cc521124634ec12785f1013a2f1c0c7823f00b60462090cc97188206cc127809d031e04840ddc76b0eae204c04641b39a76363c2728a93031e02746cb819bac82071a03ec16100fa310464b817904aa016c0048d6515b240bc07789f080fb05846208c9704fa531c6cd805b0c9e1964404874f0ed6063c03e800682c305840c2c2c322fd05860b0817980b605ca0b0c16104fa531c6cd864f00b61964404863f15b256fcb0f93b30f32363c9a386bf062105860b0827d010202740c782c304b62f1c69d85f1000e148404688090e8e58c4313417398822f1cac58d9682c309f40b0832300b6365c6c78d3b12de00246b241618646001a0a2c65910121d3c08c8269209604f208cc65910121d3c3b58a7f0232321209ec05b0cb220243a7876b14fe32546f28c7680fb1afc324867500fa027431c8541204a52f42cb4133887a0432090c521000d0466077902f04d2101c83a410181c2066a079c0eb134d033675581f11dd1030e03a80d1232502f61bd827c81470dd413e409586e609f203fc5c7147a173203eca3d013901ee25b827c80f316aca814077984a29cc0458b88806333fc72f402f85a6098a006c94f005e0034018805b012a063c086402f801a00c402d894f1dfe1fbc40587d5030a1974994831727c201dc01789110972214a03bc07f00fa2b44777400d929e003401880770fde202c0c2895a80ef00c408c82cb001a01dc4a2807b00fe24ec4ad818510121d0c3df81790cee096c4908e7d1c3e243203bc07f00fa52644ad400d80f601f400688090e8601dc15382c30516235a03bc077128a003440487ed0e861c5c08c80a3018601e42fd86b50d7e37b2051c077128a003440487ed0e8e1c5c08c894f116602f40d9853d1132177c15089831bd901e603f807d027901de006880912761d0c03b80790cea096c92a84710f7e01ec03f80a309ee135c49040a38e2e50fc6f6811880f319d401881190596194c06680a324aa09fcb2b818300f1028e29f803102320b2c329807f04ba028c0c19173241608b42d1827f24fe463a051c03102320b2c329827f00f30464165807900fa414436582f121fa428c1ec81011fa901de16382c30a7e03cc01881190596194c03d807d024e4b0c9818076801b00c402d808d0cba193c4a2802f001a096c33a80310146001c09940a399fa387c4f1400d80f601f4090800d258609cc86e400d8062023432792c3001a028c03d807f00f201f481d90e321b205cc93f92e90376437c87090e5203e1cd2090d2c3030600c4046864f128a04840f48e77028a49fca2285a2828b01ec03f88270406439a090c031011a193c4a2807b00fe02d4116860521ce49fca6885a280ef09fc86e402f806201dc7048ed706464b0c0179307024104ce42484bf1255046608c893b11660a4c01881191276016c04a894e823304cc08c8031030a0234076895a8267071c08c803112624864267827d0416251208cc8e910121fb40998d2c81e71efc3a1807b00fe03cc0a29451023105163df8743118a51440794133828a20243f687bf0e9e1d1c38b88b3129e02f444c81bf031e21cc03d807f00f201f4757826304d2243431180e10bc204cc0b041bf853e19dc018807b00fe027451c8723126206fc4ad40bd80f201f42f580bd03f5051646b88090e8651440308030827b14f42f141199cfa231a079c07b00fe229473e88a8819b26dca2889ca8187316ca2888d2812b4f5c1ab8efe806302540188898812b025445980bd8322071a04ac8b310e601e403e81f70e924a2c13480e7109900c600480bd012a01ec03f8079006222a4450885918962294239815709a900c605e8ad112ae051435e864701e6025403d807f00f201f4066816901f6030c4828d6f11be2104743815701ce26a438a84d520de41f484388c5252611c414894bd0061030e061891311c2080442240c380f601fc03c80c2819b02f404a807b00fe218c43588671cfa1f1438e8dec817b033408c80bd027a21ac26e8866827b13842758904823322a42708858817b01dc4ab8145019a136438c84f70d7a191c05e81191f0a2aea08cc85f09c2231a05ec07b00fe514405e875f01c21f0ca1c847109ae) (q (ReplayFast.packedGroup 6 0x192432389e68167192432385a7016309fc79d40a98c8e181c1808f8c810f05c40e28b211c61021632580210c92016c3038f8d1fd6021447c8ec7010e029401788090fb61fb470880a918b60654a2940a98a72073c34986910bfa179c2f0932918c235741de8317032e106c1018be4814b37042fe8dc6810f19246df805b11f23b1c0e7864b0042181c7c68feb0d261a4401788090fb61fb405493291d7e39fc18b8d51077a029420d40858c96008402d86071f1a3fac6f480850c9236fc32580211fd6191c0178809043626ac57b408580b63bf432580210c9202142fe85d31b8e318401788090fb601e40e340858c92370402d8de918b600bc40489ab15f5020e324862f0d2a191c3258085010e02c405981ab112237a477e8f710c1624f47c685d91286254c4858c5b11aa247449c864f04aa020a0c5c9bd1c99060e154892882f70654314416fac9a312a0b3c5930041040e2758102810711cc041415d989605bc56f4147854e59fa099c7990cf219bc0d08c5a8043194c010801f024b03ec13f816901262832089c4b51fb502360468b9281e3194c10d8cd92a7e32c2076cfc52bd102e65278d612b162e82010c01f0042194c05c8323054a234401440b980c20c8c3b2805b004204340c780b90eae204c07640b98412070a010c02f10121d3c31f83231f8a0084086818f000a1d943cc4005800a1dac56d4021800213c42fc88d11dae13c4010845d0831020e26e9230803f222c00f407f8ca6027403f96a2803f02e4151801f0d820af4041825b058a07ec50440838106007c05c815d000613d2041c2bd0d82007c00380b9050e016c15185f70c9233f407881ad1d323e242b3808281e308dc0c190088173007c05c8a7d1f8a222c003959115a2016c3298cfd2bba035e0bd821a804f009c25895e680a317d480b812709e601441a282d6819312d404d40b9911629f4ad08fc50baa18fc9cb802e81571adc22386b4803f00bc404874f015630341e996f90d820af4504888b14fa1a7c00f837100fa19c431f8cff05de0a8c05c95952c4502e6464804681570af436086b50c060afc53e801f01560a8c05c8b832d6e058c17781e9019e0324004836902664c0c2858f3f1f560eca05cd2c1245e083474c40ab81561a6c34c95950d3e007c1b8807d0ce218fc28480d72d2e1064017833908ba02e206bc5092b2a1b0435a86030d3e007c1b8807d0ce218fc0898ddb15a21e6440480ec8157565436086b50c0602ac2848a7d0d3e007c1b8807d0ce2044c6ed8061005e20242d483cb0e9e4e1c09240b995a24e5a055c6c1015648ec177888b02cd007e1e980b92dda062c00f810d018603c42858eb31f320ed2061c43b05d1007e0c580b90ca6037c0a382a32dda155436085f901ae0b8c79d901b224e007c0618f572d6d035e0a385f903160a8c2ee81b50eb610ec06b91fa836b062c05c96ed0aaa58641c6418b8172051c15186c103163034305401f8546007c00c81b50831062e1198306828f5bb402d93251116051c0c581bf03d21a6c01882212e1e33f2110c1a522420c148a041e9a64a0af4360803105dd06feb768509037e00742aa847900e62d5a0dfc5552dda02e4606836f037e5a6441741bf8aaa5bb460680b906de1fc2061c0c30709062e1e98233057a02e40c541479116016cb76855503d212ec04140b991165bb405c8554824b016c09240b9805e20443e9932509ee0f4c15e805b057e0b2c09484ab2a2e174465a91e521e2584c8c580832406051c3c48c9d1502088c5c1805727b2146c05c844d037d08265bf876b210907f60fe8a36840b2b4451b41db83b60f0a0d0c05b038505ae3388e02829305240d0809d1ac60a8433b85f704120c4c10294d509b205aa104cd331b02301c104420595a205ae44a87988293225c762825b112e19dc3248149013a067c2ca4149840a1fb43df825b02d61914112825b112e19dc32481490b2905ae32486770c7a11c460c8c2f18b614f4614922302d6044414d4205912e07ec1028295186908160fd8645040a068411082259a663604104d6a91599081633b825b018a225c324899283f7031429f825b112e19dc32481fb0b2905860cb81608403191454841f7a53e189470741f58cea56c20c6d5a1038503160cf818c811b17ac655408189e20044047405d805e202402d863f0f323e444e1402f83ee02042c9800900b61ce45f2802f03ee02042c9805b0e720174ac58dc6805f07dc040859300b61ce4ac8803b031e36940fb80810b26002402d873903ea00bc5c5837f038500be0fb80810b260174046861300b61ce431f802f018907d627084df157d03160628d5c8103016c39c80811b7602040fb800900b6197439c84bb097e07d44d1806f143507d6100808103ee002402d808d0c261ce431f95910076082c67c818f1752305caaf81f48403020402d850f0cb90206100808103ee002453e8c9d00b61974046863f0c2e101c65a932509ee19d423b80271b2608140eb85551bb60432102c0071545080604081f70012016c32e84bb04fa001c6ed85088103016c32e8081000e2a3a040c1f7001202020fbc05b0cba16a410081f683f70684a47809c83ef016c39c81f681db03b402d873903f6369426e8d8683f703b402d87392b92018404686130c7e1e3494580ed00b6023430c873917ca56dc0e340ed811a) (ReplayFast.packedGroup 6 0x5140c78051021901069568da302422b62018d227287100b602d95bb1f210066016862b0062010402783a70c8e192400c8691075e171c2d1885b00861a4c34a83d9083a0874014850904e602ca027c6930d2a192c07d86910d121924323804f0b4e0f2c19a404f8062324c0204043816200b434986890c8e192c5888452808319243238b49114600b4020893301621a4c34a86890d2202fa020c27d016219243238041009e2d244518f59070e3dfa020c03104fa02c43248647169254e406f8f6506f63dfa018c02d0d221a540188649034a0104727801907b200e2018c04308c600c401680190c921a5432386911d8626f41ec821c8087192c07d869100321a54021821d00621924323818a80870f640164031806200b402180cf00321a4c32486950c8e1a44032806700b60bd41ec84ff04fe142420e83af1f0d019e016961900850196032802d010622ac033882081070194016804303b2006434a86910c5a02a4256821d042a111411c8e7a80cf00b431692eb115501962fd84f700ca016c416406580321a54348802d008607640678505042a192c0338083099a0192041c021134612e45df406780ce00b402193a91cc1019e00c84631e31010e32580210bf6010c27b806700b620b409b406780ce00b434986910e6204d40864067808613dc32580210bf600b434986950d121a440438e6100b60cd441683af0a6a3d3a021c02d0c5a010c97580870086020c00c8067010a3c6432584891d3635ba042c087005a1a4c34a86890d2218b4256805b074e0cd2033c067010a118c72e40878c9603ea042c02d0c5a0bfa033c02d1ea60eb402d8f868087020c325802d0c9218b413e811300ce02147a98043129612b2042c64b022619247bc8ea3071235bc18f815c80cf019c01640838d261a24297403180623cd4323864b08a5019e0698f32809f00b4324864b2e4900c601886930d1214d401680cf1f7100c601686490c56191c01883af074a3cec042802d00620ebc79d81ab047a487a018c6490c8e173c3238649114d00b60e3804f0d22006434a86490062020c0d28709003608640338575005a191c3258f151c023ba47668eb7010e3c7c2e78371014e3c2476e8fa71e323c44050943b01fe4f2472986e72cd5029e2ba801906d23c3456a96810f21028600c864b020a3d44729404f805a006432480a1034a05f49e081ef1c9e013c0258f151c0238bc7848e5307e60e2c3fe81051e31028601881c7010700647008eab038a3b32033c0190c92191c2e385a71e3d013610d81c70326155a018c01904e63c12016c067006200b42d283b706d20132018c031005a1694033839d018d00c604180a1034200c40168067073a0dc400c840901763c3475581cb0565028600c80a107f23c42050c02d00ce0e742d280c70107192c01880190d2a191c348821d01fa04347558e2f1ca6404403b80830fed019e060802c80cb00640668e2e809b5c8c016c031005a0064755402d8032380402680191e1a028400c802d07523c7a016c0ab009a02840588019076e3c2400c82f7005a071478282731d9900b601683710aea006403286dd26024c341ae80a708623b342c78f2280cb0dc400c806500ce02ec08282f11ca502c600c8f18814f05c405340a1809a1924323852b0032380413e801907063c32026c0ab009a19243238df6809b38647c383690d261a54344869104fa0284058804d017f118c19a40bb803202ec71740ab8032381478f4031815600c2043c01903923802018c0310c92191c2d38031010e0da42d283b68063021c34986950d12192c3488031074602fc7a88334817f021c01883a31d7500c604383b70c8e192405f85c7245e021c00c86950d1218b413f827105de547c2928030810f2d2413e80c11c32028404340c18c92191c45140b18c92192c1ce894a8157013c00c86490d2a192c34881a50a16393c1aa8409007102861cc838f1eb1021e7a983911f0d02162cf85a68107065c552401981620064055862f010a035413d82e3010615d434986490c56191c32586910c5a03442d184ad04661b442e78371035a021c23180a11d063934083961701fa289c108845e8143118c32580a101f63942050c171038a05dc05080c11a123a52043cea11dbe3d1c76180c1044e021a0d6c649245e5adc0d240d18162020c32486472e3902c6055862f010a035413d82e301061a4c31586890c8e192c97c859f095614bc50980b11f0d0066055862f010a035413d82e301061a4c34486470c9600641b484ab113e14bc5098e1280330214041862b0c5a168c25682330da20684068806d0032500a0d0c64b1c26118c07d8dee81ab02ac16a80bf8c9603ec76a40858c9609cc0428eb11ea23b52042c0850c92191c0c785cf04f21a54055868904e60bb406a822f0c8e192c348824b1d325cd42298f34810b09cc34986490d2a1a24323864b0d223cec02d8f251b0a289c07580848167192432381a5017d02c6324862b0c8e169497c88a2815718bc32380ab046208bcb3f40aba746020c3248647005238541e381ef015615d4323864b06e20da413f8e331d1e3cc4795842320e20d7c794878b269203f472b8f2c8157173c45180b08107192432385c7010502a6324864b13ea01bc280408581f60c6a041c6490c8e169c059808503423cec16a80830d125adc05580a88343))) (q (ReplayFast.packedGroup 6 0xa12078c02100de0344030825b0542016c0fd80f101be26cc32980c915f62bdc2fe81471009032601081fb01be096c44b867700b6032413e833d038103c644b805b0e7220243a7864d0cda02740c780f104fa08fc0a482450203194c0128243043503c602d806f00c2000c0688d1101921e6c7c8403194ae316cb338a82804300840378aee804303c40768021003200c2078c02100b603b4aca8f9081db13840164031805e202c03789df0c7e26ec3c6402180420024037810080430084004806f15da01bc6ba8c5b09d601bca9f8a168043006403789df004201bc577805b0e72202400480f916d213ac078402180de328c010800100de016c39c88090e9e194c31f8aef043603b4b5496ad270e1b1c6a58d7701c200c2076c06f0ca62bbc10d848f19bd00d639c902310110086010806f0ca62bbc01a902f043500d603780ec804301bc6d4401f806a595200cc0210032194c00f80090051006601080090032008401d818f023a00b40b3805b189615940c64019804200ec77b804b001211dc00c411d80420024017880b004218fc016816b2b2a5644ad0410d8ed6063c01d410b84b21b3a037c06f00120f2c030802f10120a4c9e5410989e655f2037c06f005e20243ed805b03264f5c5ee410588fa008426e805c820300846e340fd81de402a07cc0d101db00246bb40d181da0a8412d800301a20dc407c8d6f01fa35ec29e81011b0a016c01780210c9e202440788071b0e3fac3f687e724362014797858127860a9c2f482ad07921f5a080c00301fa03e46b792ad020103f62fb8897018a4aaa07cc00312fa36140fd80031af60a8412d8d8500b600bc0108809100e361c7f587ed2436201479782a706261f5c81281cf077a5262068c0ed000617dc150825b0cee225407c8cc701fa03446bd81051b0a016c01780211012201c6c38feb0e2e1fb490d88051e5e0a9c33e8acb26a604444fd83cb1ffd041608c80491b0e34c42a9802c81a317dc44b82a10cee07ec6c2804901a103f6076800301f2225c07e82951ade0406663815f0c0e3fac4fd815b01ff03ec1e595a281fb35bc6c2802f03f600844038d871fd6486c9e1802c81f3000c44b82a104b64ab46c2802f03f6007c40488071af617346c387ed24363cbc4d6831281bf17dc150825b01bd03b66e080031afd037e0cf81e32bae3c9c0de40a98bf213c405440db83ba0ecc13e400d801a1e2a06ac69721d1034e164899c81a317dc29f85bd27f2326c07c82e6803300640fa40cd80322d4a065c0192035031e00c85948183006481440bf80323e1205dc019110d02e600c85868167006437540b1803240c2055c019285502a600c9276814f00640c440a1803205fa043c0190d39021600c863c8107190458a407d803600742a44069803209b431e406784fa12d40108d8680bf11f4075820480a312f413e40438b7e069a020c31f04f900b6502802d008609f4020805100be376c086818f02122b4c61d9537005d017e56c8c41008215146b2405180be0104021827d00ce299c0a980691bb630a425c805080d3019c020805b008601f40168511080e19b46b889691835019e56c8041008601f401788090e9e09f42a280e704d2200c0c7810d1bb62d1a020c041199e368c021827d005a310403392970b86365a033cad902f6071a02fc041199d01460208bfb005a144420394d2809f03cc382810a80872b640168043037200b47758043838e03ec62080e706e2017c02184b71ac9010e7d1935f2c3204a443a402d805a363c620849115b2325c0218da3205e3594027818f007600240bc404f8ed61d5c409802e8087310464b82550082333c56c81570c8a3f1406d92d70552060c43f87710ea2179407080ef0e86063c2458d652caa3bcc0e781f3278e2f1c127834b1af100b60218da50cda00b46d18c4109222b640278bc700a2365c0b081970bde27cc2d28a3702023592028c04f178e01046678d8f15b2055c6208645008636940e3819105a20db43b88d3b0e9e564413480ef1ac9013e56c8c411b1e01046678169140a00240ea8d64808700b434f80db1b4500b60168021001200bc404863f1b1e2f1c56c8cd51b3d00b602d802d02e6006402086530d9200b456c804300ba179475a824f1b1e018427981208087006426c8f850ba900b66c78ad90ca6010c02086c90cee0a847b584d9043636948178d9f1aca335c01640439b4a2b646c7866d005e202431f95bf276501060208d8f010a310402892ad1b4600bc404902b009e010c9a380ec809f02140338c4100a24ab46d1801f1b4a193402d804f00ba02e49f2831700d2020c5e04085810a1b1c6208051255a368c00f8da50cee0a7c4f58086810b310402892ad1b4600bc404874f003e3694326810d031e098c09e8253053e3c9c0be904c80cf019c02892ad1b46007c6d2866d005e202c8158bc515ae032c69c4067988201449568da3005e20243a7801f1b4a02140334083805e20243a7898f0105021e5e3898f1b2d021600c84f10bea2f1c0e388872cce325a041cb551921019e5e2898f1b29019600c811c80a300249568da318824d1c6b2953f140901069568da300c214449568da3003e0104248805c80834ab46d1801f1b4a00bc404867d14fa01040048043009e32545e28c0b1b29013e33e866d051a55d2021d2ad1b46007c6d2864d00b6) (q (ReplayFast.packedGroup 6 0x3c9c10b805503cd0136b8784f30012013498c97171de500ce0048032809b5c3c27980090266000c01ac035006700cc02d808c806b0024026803480b7065c016867109b2021201ad70f09e600240998003005a19c427784d90d36016c01a8085946e2c0c098405b8266105400186710356016c12d82972a2e49ec15381cf036e029202dc085193a059c0aa80e700b64a34a8d41ab8266046c81c8a9300ed06867a6806e81a3152c068419f805e049c10d809b0176009c26c869b0d1a1a5c08194cf062e0c840fc804700064bd4010866f253e094c3b4408b83f2022a0b5c021028e11948c49205078a05aa045c0df108d017637781c680b74acc09f805b011601720c6d405255a049a0c5c18718ae36bc50f8af71352329a098c6410261062619f8f0e830f05ec0e3418386e20d6a0bfc39b04f905f61bc827c82f716c413e41798b6e09f20bbc37704f9037e257827c818b031406f40678cea019a0b1c4f303a102be0578162800b14fc00241738c8a01dc71e40638512018c4404171a25e22ec82a414b805a138404d40f581f605a44ea8c2d2115030651d8b1913122d844d48b24810703043e481c715a219c40b880f5172231a404189c881eb09543b587530fbe03d45dc8869133d03d62f780f5029628720b8cc9d1b5a238c5e640c195a2071c0ca8171193a35bc12a80c10caa266a0b8c5e70ce2052c93789ca829719c41008cc705c257fa065cc4b193a232454940c1832e1dac3a9874d0fd61d6412a814a815717e406540a5818202ac44080a48007000c6e2416b800606ca03bc00300ed059e0018a268047000c011412d800604b20b0c0032ac9057e0018dcc82bb000c59e4159800626d20a4c0032909051e001875c828b000c5b3413d800626e209bc00316bd04d6001922c8267000c0ac412780064b92090c0030569047600183008227000c6ea410d800656f2082c0032041040600188b681f3000c4ac40f18006255206bc00318d903260018ce88183000c66040bb8006356a055c0031a8d02960018abc813b000c573409b80062bfa046c00314b502160018bf28103000c446407f80062272037c0031b7101860018dd680bb000c640405b80062e52023c003195d00f60018c8a8077000c543403580062e22019c00314e500c60018acc805f000c6c2402780065a72012c0eb299d00860018dd0803f000c5f14019814a36fa002c67704b60212001c019006600f401080050a7e049c0c7801f14fa105c001802f10121d3c02d863f008e00b426d806f00c23e443b5808c800b001400c803315d201fc01295cb00b90096060803c800b020401380191b4200bc404874f007a00cc010805b0ca600ec0c78047006a00148258024804f00b40178807243600cc00c81c700fe009c040802f10121d3c405863f006217ac0b580470322312a040ca7d003d01fe01e8003004100f600f8a7d006600bc404874f0042016c030808100fe044c258827d008e327401e820b04c25ab42408ae110022b8a040c02f101201843a78c8907964e1a03fc1c700320084019801f005e2024030805b0136105c3a78ad1010217d4542876b2cce063c52c82a3132a3a6404e8ec500fd0276008802f10121eac42e83170692502405540818c7e1e6c3cc406fab921e62013ca5714ba2944aa38a54803f00640198021004e007c02e800315a1007e013802f10121d3c32980190066008410d808100de31ac086801f198d001604e818f0009020600c80210066009c0378653043600bc409877910121d0c3a7801f010202ec764810d1b0d02ee00c80210066009c0378134803f00640108033004e01bc329821b08fa035c00f92432d863272037c653043601bc0fd80f908fa02ec06480d78d4a2c02064c67d2a7e00bc403921b142240bc57b9547005902ee6d9902f15f5009e32980330176086c06480272bce5b6452c85eb15f5032605d80c12b4102ee02d80bb00663e442ea803315a20306ac8802081770924019802f10121d3c32980190042071c31f95c9017617d4080879909b22b444668ddb068a38a415793fb08ee4b2c1e780c08177572401788090c7e02740c78133013a063c5a080bb1ab9019e057867703e100ce06b80212b22006401980210192572406b81c70c7e03c403388090e9e1e64080c61f0cde2f84adb942c80cf016c227865d298e019a078c0f1101200ba078c67b2b922c048b58d868193035c010802f10121d3c00180190ca600cc02d8b010436361c04d80ef0972032402940d7803200bc40480331aba374c6308de5160102ee01788090e8e2dd4580403380b619b432680330176568455d8dfc817700cc010802d0ca6564405d84dd01ae041205dc05b2bce4d1c7c84081823a0182019c05b0e7220243a780210bee00cc040809d031e03c433b80bb0452136409081011f21048602d83131f2103c60108033010202740c7805b0e7220243a7866d000a02740c780611576061a019c0f100c200cc33e81212a7e272c00fc05b0e7220243a1874f2d5a095457d801f15310486010806100b61ce4409877910121d0c3a7811d0242008456d9591191100ce010806101e2016c39c88130ef220243a1874f00660474090813580063222090c10d1d92331a08eca85021a2b2a019c64d0cda016c6fe873910121d0c31f916b15f62a6454294872d1200cc94884830bae) (ReplayFast.packedGroup 6 0x122a067c0231ff1033601189d68193008c53440c780462a5a062c02322d90306011935a817b008c92540bb9ace000a05bd61d000502d6b0a80028167535400140b1a9be000a057d45b000502ae99580028153516400140a78cbe000a052c6bd000502863618002813f008c54d409d8046331a04dc023153102560118cde8127008c4b3408f80462762046c02319c9022e0118ce0810b16f400140818b82000a03fc023049101de2e1800280df008c5cc406b8046336a031c02319d5018600280fa80bb1984001405b8046024a005c00b000501560118e1a80a306c4001404d80622b12025c03112d9011e0188aca808b01ec020817e80874a5c001403f80820faa01ec023180900ee0188a648073008c0b4403580f63fda018c0ed006235dc0118003038e331c00580fb13f60f2c0a980351ade05a4028908a806b000c011800b13f61bbc66381530796225461980fb0d8604640168d872d4e322401a82fd00ca09247ce403581a234c45dd819106d900c60188d6f1866071c00192970b4a1f646bf40318046144466381570a9630cc0e3819502d203ec1e58e49196228da00ec02307960072017c0ef261500a602082aa804f4964001402582ee02548644023a55a000a00ec169012628d2008c0eb01e61c2a003c0fb2115000e002800700c2000c10d40078d3e001c008801c800f086c023802f013619cc0039248803f13740164007800e009a008ca7d003d001e082821b000e026c0178149005a11cc00880470236273c43080fd026a13dc153943f0259004608680070006007a003c10d0436000c0308011015201bc10d809b005e29f402382990059000e003888b000e1afc001802300ca0072011c127000e00b40b38023029600b433886450006009401d80d71c12122c0a982a70156234409b8928804b052c00184f1004a179424580b2804700f4663933f0061001e0178007013a008c64e802903a600b2014c6c10249008e53e8124800f059c01780eb0966001c011829f24ca13dc01695ff0f524a4cad687dc804703ec0b481352115001e01781670966011c0b3802f01d64cc40164003805a00a4288821b00460584013867304aa4bdc05d8005005e022c00382930005001e0148511000d00a607c806f000a067c76b4023804600740234023830a011a010c72b0c62170438880bd0e4e48e406e826f26f6168a00fc01f020a044c01080030c82052c0f78281013603c406487930f1a1fac94587ad043603940028149005e018c51b94fd00de066418b8041028a0c642fc845d09e20fbc209401f84360014322814b0042044c017801f0f32206441587e9013601843358103022a063c18b885d02bd007e01780270192026c06282a111ba096c33b80230a7e181c08e816702a603fc278801e8047523c063401f800a007c09380fb02ce008c03d8aa080470074002801f024e03ec0b3800111ba0c8c01182c1243e067405b827f005201ac1ec9281019e2e04107886f007242d40d48043023900a607d90b11f3e041c5469080804745fc00e401f8cee0074047818d0d8e02a4000800501f6237479382b703c202bc08b834d027a228c2e790be803b29f410d814b0242007c04d81c70192064413487530e9e16643b88b75059a0b44515814302ae587c08681fc80130bec7dd4005805200144a3801d0b7a002495682492b2211dc0ba802327ca10344b58ef305ca11940b484610d2e1a3401680e101ee036c3fc866507aa0efcb38836f0c72568405a82710252524c14e803f009a077c00b8035126d00fe0dd94cf02dd00d60c891328047001400e8029128e05d400492ad049211dc1a5855f079e01a407b8246803b223c002c029001211dc0b3801d00460cfcb4c800500465bc47754005868a0cdc19f8189028e1c9c01a80050a7e02c40668c310346040403f8159010206448944035828e057c2e6818700ba403a011cef301ee007685e8029003a00240a580231bb6183c10580070d1a1a1434d802d02be044c69483db0042047430380bb02da0f140714023804642f4014834b003600d4004847700aa1a2c346955929b9008e014834b007e012c71490bd0296002408680e1008a00843378465028e05cc011821a807f002400d81eb217a00a41a5801d08ee3bdc25084650d2e1a1401683db007e14fc70f85710176515c1368a94807f17340c5816a806b00a40048035217a059c02d803f009601140b48135010a01dc225816304fe05743778fb0810b00a401a90bd0012082c003811d0c0e09fc124919480ef04d40b4834b004219bc00e810d00ee13cc2fa8109202e388c3e580ad01b2524c042910302fa3eba042c171003d01de0a5846502e644647da83bb0341016e01a802906963bca01ac02901ee3bdc775803502d204d4232814702424222026d11f223a132c86a4035805203dc77a4029801211dcb87868d0d0a136401684f30052199433085a5006a05440c986711ece14dc0344035ae1e13bc01492ad02d20024342847703ae00b433884f309b22754124815121e63a2c08f88c92c1e00aa019c16913aa1cf40604029801200a4019801b08ee5c3c342800909e6027c05080a70266000c79392c3006900ceb8780090d0a11dc0eb970f09e600240998415000600b433884ef09b20134088879d00661c6c02d8167026a04ec09c80e700ed016e34692c300ab)))) (q (q (ReplayFast.packedGroup 6 0x10c625400f801e006c01e80af18c205340018c570ca20054355400f801e006c01e82a726a604440218c4b040e29c2007c00500862b4400d8c4b000a02bc630866d007a2254007960e8037010c0028035013a00742598ad10036071c0258095032a51d42a680328097071c02d800b009500462758153002100d6002804315a200d4023815b0966013a025c00502822b443778011008d00d6021801d803a19b401a8005038e35bc568801b00be05040ca800b1b5100d60028043038e35bc568803502821bbc02d8010805305e401440358086002c7c18db2803b001400e804315a202bc6c38dbb004312cc0798771175500760578062803707dc30e861f24f90066002804a802b005400d85fd18b6071c046869f144615d403b8019032a00749e5877114562bea00ec5fd18b61a7c511857501d600147f5401ba63e17f462d801b002a16942ba869f011a071c5ee86ef0322073439b873b0e9e1dd41348bab01c203ac2f98eeb1fd5006e2ba869f264215d400a8035003600742fe81c7000a008200ec575002a00d400d85fd038e1bbc029801d24561f5c04682a91955006e004807300ea0f6445f8731113e006c0568067042603549ab81ed051e3dac055405380aa15fc0298fce80ab00d42fe85750bf6014c0f290072ce20014a6c8a6f1f45014e002807b0aea20ca01ac0350bfa00540e382a718b600242d285750d3e19b40468a231956014c03b8019032a07fc5ee80051afe03ac3e093cb01ee1dc403280cd059d014e0028a230dde316c04682a71afe03ac0298bdd14f60b32029c0eb00f600242ba80ab054217dc01b80fb1f4500d62fe82a718b6023451189d315f5009600280c8802b005400285fd0aea186c0e38a230dde35fc075817b0aea009417c8034804b35fc511807b038e1bbc075817b00a6009401ac0fb1f4900560058005038e00d42fe85750d3e00646bf861b0086288c0ca80eb0be64f2c0ad84b30ee21f3c00a86a7255100d60e3808f00aa00d42ba82f9000a027401a807b0dde05ec8094055800a027401a817b007a023c07586ef00f6014c8098025ad324cb44108025217d014e803932d218500d601e8005008601ac047809d096603ac00580950b560654019d1411ea2432a010ca231afe1bbc01a401d84d60072004c0a70039000e002801d000601a402e80812c3202142ba834d0066036c2c8800900a60154030807f24a208b40f783d500423f5c78381da80430bec8fa9185004247b2030cfdd05f6466a02ad16505f63f32029c00900ba02040428003069a467400e805d010258640018085069a00cc00491f900d2036c2c891670aea01fc9288f6d03de0f548f780218bb2076a004c05d010a0204036800380ba0204b0c80030042164493f8c648007000c002805d0102586407d8055019200244db8b05132e014a001c1c70072001402e80812c32021407d8055019200244cb80530005002601c84f1001217e406880b2807f316c01f8c50805700c45264009803a0174040800500d2586404280a7007203ec02a80c900ca06944cb806100fe00ac0698009226901b655b8d4b03f235da034c01d00ba020403684650a4e01a2010c01d01021cac010870d01461c42036c01d00ba020406c84f100d31d6c05380c480bb0174050803880c3071c029c6ef1f3900ce040858d0186036a00bc01d002e02bc33a827104da02a405884a70171005e00e8271016e02a4a208017003a02c433a84a700d1005e05880b7011202bc07680a50cea001425580d1002e02ac2af855d0a82021c504948d09ea026411580da802f022402992c3000a005c06480ed15a200b40548061015e169405280b5141201f406b80ad00da060407c809700660f2c1098083130a2c24aca84b30195005e076803900c21a7c4db8c4b0076005c25990ff2116435c88980e90e25022602980af0cea096c16180dd016e02a431b80b9288204a4aa94053803a02bc13780a90b1e029411e8a0880a300c427580fb112a014c02a805102a6392416895a70ee21c5c3a787ab027e022405f80890bca3144a7e802d07ee039c6a540bf8bca059407e85b480a301fc27581c700a226da029c03109d603ec72a80ff0202071c4db8105029a01460288fcb27da040a028c9b701da028427880bf0176272c02980510e9e388450d41058142569416889cb0ee201947e5916a820303fc07d8e5500622254080815305a21dc43a7916b04d24fc2080c1531caa13ac0c782d10ef21dc433f87172a46179443740ff81f6395401884eb034a424c015815305a21dc438b87ab22d604fc2f28151011203f601680e79086087c03d83170561032607d81ef079603f4064807f038e039c0d280132125039e0f780e70dde3e749af807300ea1cc41b0801b015a079a064c0fd079603ec0f7807f0072032483f40fd936e07bc1e581c701f601fc72a8979006206440f78be70cd50146028802881f303ec0e389b713962614616905914dd035e06b96f880273a0400940279ece378c29c8c56803b009c002801c81ef35546ae85fd1aa103d6050852e81a700ac8994023804604aa001c0d3000503c601180f48067008c01940838046020a010c0210005019e011806681db046400140e792fa000a072c10f0005038e95d8002802f008c00b40dd8246000a024c049000503660118a0081af008c51240d18046) (q (ReplayFast.packedGroup 5 0xc4077800b003e28a4009c07b0025007e00585f7000e007407286f90aea005400f80278c0e433200fc0090c8a01ec000802d13d627bc2a98a22803b00e402d908b01be01ec508401b800a032452c80050036002c015807f001e03bc07d964b2155006e002802b001e003452980ef00de01fc07d899d00a200e442a40138dde0042006c00d003100260048006801b003c017800f038e00742d58195279614e432280170026006c00f807901224f5c33c8319064a11fc134874d1ba61944085800c803f003c17981c6803b06540a7401b802616ac0ca93cb0a72006c04893d706320c9499382690eaa1ebc24684751ba6003641587e5002a1aa42c08583085e015c0d7800d0305006e3f087e30f5e1d5ca9240138b5614e40208492801f071c00780070036021462b400f8026003c0058c50801f003c62580ed0aea007c6308015136e1bbc00e80bd113e405200ed1a3154e3f8a007c035004e14442ba803d0d3e194400a89b702b653d45f88005136e007c01d80fb00720074007908a804f009c2ba80378b92001a013c00b0035007e003801b000a01dc12b89b680373144009c03f006e006c27d807f0a96069400380090b4a004c63091351d5a03b400f8c4b004e038c06f403f806e006c27d854b000e00242d2866d002600fc0718041003e156a01fc005000e00f400d807f0a9606940099135170e19b401b84fb001216942e48c57004e407426c8ad1090a05347fd912c8037001401a801b002a010c62b401b800a30cc01a869f0cda001c00485a50c82152c025801b009e000c0718041007e180461184e90db500fe0028c330082001c2d2854b007e312c27880f509ee1abc41587db2652316a01fc0051866001c2d284e3007d013e002803500962fc4619803d0cda001c2d2854b0b92315c32887c129ea308c0a680bb0469012e0028c330cda001c00485a50096315c3e08c2300ca00b45388c4b048226da025c005008730cc00380090b4a038c0208c5b1ac20faa01bc005186500d600b8c6080670204003401d8542001c03b85f70dde01ec01b8607202900660028046800f010c0028007003203244d04019800a001c42780af1452007400c89b701f600e402d83cb211e21fc4e5800b034e061c50f401d800e023a00cc0af000e26dc00c801d1452286433689ab0ee2001c047804300b60b4200ec00712f1006e63080710079001e002830b000d003e00280c9132d001e002801b015e071c6308c33007a001c5f8800f0dde01ec00e952b2cdd003e00280af18c200f4154866d112a010c5688c4b02b624a400593f0800f001400d803d1866003c0218c4b02b612cc003401d82b6) (ReplayFast.packedGroup 4 0x4bc0cd8bdb000200546a8401f800600340198a1f000600cc2598008803b002c00c401b8006071c019800f001a006c0ca80091f82287c739938a8037000c00580331b7d004e16c8dce8017002c001c003000e02140068a1f0006001c042800f038e0034045800900262bda002c00500a100260028d7a800700140048003038e344400d400995de0014026800f003200240e34003800a000c0268019001e071c577800980262862001c0370012001400e800f0006071c54f844b008e001c2d28041057609943ca89790dde011200ec00515a2071c00dc005008e001400783cb005100660078095038e00640038005013a169404080410576026a00cc00d0115005600485f90176117402484f1018e030473d8067019d003600a800d0032025200ac017003600140078019013a03bc005857501f60074013801500c50076002809d00f6023a00dc005038e002c00c809d0aea005c049802301f6027c377807b002a3e8c55390cc8033006400f800d15dd006600f897900320014005807b008d006600281c7000e006c2fb800b003e003c4bc86ef003a039407d8fa301d6006200ec005001603ec00c83cb0039007e002801701f600c40e3801b001a003c00f8a19005636a425980f080570014007801b038e03ec00b801f006203bc028401f800a))) (q (ReplayFast.packedGroup 2 0x6540028aea80270b3c153801322fe2f6a00dc00b0032003c075800d038e00b426e884301e61ec43b88757145609a40ca8aea802f0034004800d1b5e002c00c8017092200840074017801a287a00ac00d002e373a003c01b0003000c00f800f001a00cc50f800b0006001c0e385a5006636bc0048dbf01d6) (q (ReplayFast.packedGroup 1 0x4002800f143e00240088af6800b01640018033001a002450f800d002e005434f8007001e03ac00d81070016006400781c7004a004c3b8874f04d2) (ReplayFast.packedGroup 0 0x3a000c019800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39062 : (runProg 6 (evenMask 217) (s39062,get4 s39062 0) p39062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h56 h64 h75 h78 h84 h90 h91 h107 h108 h109 h117 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s39062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,Z6861,(R u1 Z3 1)⟩,⟨Z1104,(R (R Z4877 u76 76) u109 109),Z7825,Z1104⟩,⟨Z1957,(R Z5347 u90 90),Z1957,Z1957⟩,⟨(R Z2850 u56 56),(R Z5986 u24 24),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4140 u84 84),(R Z7072 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1447,(R Z4972 u78 78),Z1447,Z1447⟩,⟨Z2140,Z5540,Z2140,Z2140⟩,⟨(R u126 Z3195 126),Z6292,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z557,(R (R Z4543 u56 56) u120 120),(R Z7435 u24 24),Z557⟩,⟨(R u1 Z1678 1),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2423 u43 43),(R (R Z5669 u56 56) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3417,Z6492,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7650 u28 28),(R u65 Z847 65)⟩,⟨Z1826,(R Z5198 u90 90),Z1826,Z1826⟩,⟨Z2634,(R Z5784 u117 117),Z2634,Z2634⟩,⟨Z3635,Z6688,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,Z6889,(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z4897 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6032,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4263 u90 90),(R Z7107 u24 24),(R u7 Z306 7)⟩,⟨(R u126 Z1535 126),(R (R Z4994 u78 78) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2187,Z5571,Z2187,Z2187⟩,⟨Z3228,(R Z6334 u108 108),Z3228,Z3228⟩⟩,⟨⟨Z620,(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7484 u108 108),Z620⟩,⟨Z1729,(R (R Z5107 u84 84) u109 109),Z1729,Z1729⟩,⟨Z2482,Z5701,Z2482,Z2482⟩,⟨Z3470,(R Z6528 u24 24),Z3470,Z3470⟩⟩,⟨⟨Z909,(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z7728 u24 24) u108 108),Z909⟩,⟨Z1848,Z5248,Z1848,Z1848⟩,⟨(R Z2664 u123 123),(R (R Z5834 u109 109) u117 117),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3690,Z6739,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u76 76),Z6926,(R u65 Z64 65)⟩,⟨Z1177,(R (R Z4919 u78 78) u84 84),Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6092,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4376,(R Z7154 u108 108),(R u7 Z339 7)⟩,⟨(R u91 Z1590 91),(R (R Z5013 u78 78) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2262,Z5606,Z2262,Z2262⟩,⟨(R u126 Z3294 126),Z6384,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4692,(R Z7562 u108 108),(R u7 Z707 7)⟩,⟨Z1753,(R Z5141 u84 84),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z5732,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z6576,Z3521,Z3521⟩⟩,⟨⟨(R u91 Z961 91),(R Z4815 u76 76),(R Z7753 u28 28),(R u91 Z961 91)⟩,⟨Z1876,(R Z5286 u109 109),Z1876,Z1876⟩,⟨Z2700,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2700,Z2700⟩,⟨Z3737,(R Z6802 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z162,(R Z4068 u78 78),(R Z6995 u28 28),Z162⟩,⟨Z1296,(R (R Z4939 u78 78) u90 90),Z1296,Z1296⟩,⟨Z2071,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2071,Z2071⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6154 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z440,(R Z4439 u109 109),Z7336,Z440⟩,⟨Z1646,(R Z5037 u78 78),Z1646,Z1646⟩,⟨(R u62 Z2358 62),(R (R Z5644 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,(R Z6436 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z783,(R (R Z4734 u76 76) u78 78),(R Z7596 u28 28),Z783⟩,⟨(R Z1791 u43 43),(R Z5172 u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2590,(R Z5762 u109 109),Z2590,Z2590⟩,⟨Z3596,(R Z6640 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z1051,(R Z4842 u76 76),Z7788,Z1051⟩,⟨Z1925,(R Z5309 u117 117),Z1925,Z1925⟩,⟨Z2744,Z5926,Z2744,Z2744⟩,⟨Z3782,(R Z6833 u24 24),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,Z6867,(R u1 Z7 1)⟩,⟨Z1113,(R (R Z4882 u76 76) u109 109),Z7841,Z1113⟩,⟨Z1963,(R Z5351 u90 90),Z1963,Z1963⟩,⟨(R (R Z2873 u117 117) u120 120),Z5996,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z247,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7077,Z247⟩,⟨(R Z1470 u30 30),(R Z4978 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2151,(R (R Z5548 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u126 Z3200 126),Z6304,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z567 u11 11) u28 28),(R Z4575 u117 117),(R Z7447 u28 28),(R (R Z567 u11 11) u28 28)⟩,⟨(R u65 Z1695 65),(R Z5063 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),(R (R Z5683 u109 109) u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3439,(R Z6502 u24 24),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4762 u76 76) u84 84),Z7680,(R u65 Z854 65)⟩,⟨Z1830,(R Z5206 u90 90),Z1830,Z1830⟩,⟨Z2642,(R Z5817 u109 109),Z2642,Z2642⟩,⟨Z3642,(R Z6700 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z6893,(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z6048,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4283 u90 90) u109 109),(R Z7119 u24 24),(R u7 Z317 7)⟩,⟨Z1557,(R (R (R Z4999 u56 56) u78 78) u120 120),Z1557,Z1557⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5580,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R Z3232 u64 64),Z6348,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109),(R Z4648 u109 109),Z7507,(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109)⟩,⟨Z1735,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1735,Z1735⟩,⟨Z2500,(R Z5709 u109 109),Z2500,Z2500⟩,⟨Z3495,(R Z6538 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4788 u76 76) u90 90),(R Z7734 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1856,Z5257,Z1856,Z1856⟩,⟨Z2669,(R (R Z5840 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3707,Z6765,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4027 u76 76),Z6937,(R u65 Z68 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4924 u78 78),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2024,(R Z5398 u90 90),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6111,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4392 u109 109),Z7165,(R u71 Z362 71)⟩,⟨(R Z1603 u79 79),(R (R Z5017 u78 78) u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2304,Z5615,Z2304,Z2304⟩,⟨(R Z3315 u120 120),Z6400,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R Z7581 u24 24),(R u7 Z720 7)⟩,⟨Z1757,(R Z5150 u84 84),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z5737,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3530,(R Z6588 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z980,(R (R Z4822 u76 76) u117 117),(R (R Z7759 u28 28) u108 108),Z980⟩,⟨Z1888,(R Z5290 u109 109),Z1888,Z1888⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3752,(R Z6808 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z166,(R Z4084 u78 78),(R Z7005 u108 108),Z166⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4945 u78 78) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),(R Z5517 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3123 u108 108),Z6236,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z453,(R (R Z4459 u56 56) u120 120),(R (R Z7349 u24 24) u108 108),Z453⟩,⟨Z1653,(R Z5041 u78 78),Z1653,Z1653⟩,⟨(R u62 Z2365 62),(R (R Z5650 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R Z6450 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R Z4739 u76 76) u78 78),Z7612,(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1799 107),(R Z5178 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2605,(R Z5767 u109 109),Z2605,Z2605⟩,⟨Z3610,Z6652,Z3610,Z3610⟩⟩,⟨⟨(R Z1073 u117 117),(R Z4847 u76 76),(R Z7799 u108 108),(R Z1073 u117 117)⟩,⟨Z1929,(R Z5330 u90 90),Z1929,Z1929⟩,⟨(R u62 Z2780 62),Z5947,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3800,(R Z6838 u24 24),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z6878 u108 108),(R u1 Z15 1)⟩,⟨Z1118,(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z7849 u108 108),Z1118⟩,⟨Z1969,(R Z5358 u90 90),Z1969,Z1969⟩,⟨(R Z2877 u117 117),Z6012,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z270,Z4208,Z7081,Z270⟩,⟨Z1485,(R Z4984 u78 78),Z1485,Z1485⟩,⟨Z2161,(R Z5560 u109 109),Z2161,Z2161⟩,⟨(R u126 Z3204 126),(R Z6312 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z4587,Z7456,Z599⟩,⟨(R u65 Z1703 65),(R Z5071 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z5689 u117 117),Z2454,Z2454⟩,⟨Z3446,(R Z6510 u24 24),Z3446,Z3446⟩⟩,⟨⟨Z875,(R Z4771 u76 76),(R (R (R Z7693 u24 24) u28 28) u108 108),Z875⟩,⟨Z1834,(R Z5231 u117 117),Z1834,Z1834⟩,⟨Z2649,(R Z5821 u109 109),Z2649,Z2649⟩,⟨Z3649,Z6713,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3898 u78 78),(R Z6897 u108 108),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R (R Z4908 u78 78) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),(R Z6060 u24 24),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4296 u90 90),(R (R Z7133 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R Z1574 u27 27),(R (R Z5004 u78 78) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2254,(R (R Z5585 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3257,(R Z6362 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z657,(R (R Z4663 u56 56) u120 120),(R Z7516 u24 24),Z657⟩,⟨Z1741,(R Z5120 u84 84),Z1741,Z1741⟩,⟨Z2504,(R (R Z5714 u56 56) u120 120),Z2504,Z2504⟩,⟨Z3503,(R Z6550 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z924,(R (R Z4793 u76 76) u90 90),(R Z7741 u28 28),Z924⟩,⟨(R Z1865 u108 108),Z5266,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2676,Z5846,Z2676,Z2676⟩,⟨Z3715,(R Z6783 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z87,(R Z4044 u76 76),(R Z6972 u28 28),Z87⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4930 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2052,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6118,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4405 u117 117),(R Z7297 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5029 u78 78) u109 109),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2318,(R Z5630 u109 109),Z2318,Z2318⟩,⟨Z3322,(R Z6410 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z764,(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7588 u28 28),Z764⟩,⟨Z1761,(R Z5156 u84 84),Z1761,Z1761⟩,⟨Z2579,(R (R Z5744 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3566,Z6604,Z3566,Z3566⟩⟩,⟨⟨Z1032,(R Z4828 u76 76),(R Z7766 u28 28),Z1032⟩,⟨Z1897,Z5296,Z1897,Z1897⟩,⟨Z2722,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2722,Z2722⟩,⟨Z3760,Z6817,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4104 u78 78),Z7056,(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2083,(R Z5524 u109 109),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6252 u24 24),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,Z4488,(R Z7393 u108 108),Z460⟩,⟨Z1657,(R Z5045 u78 78),Z1657,Z1657⟩,⟨(R u126 Z2388 126),Z5657,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z6464,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4744 u76 76) u78 78),(R Z7628 u108 108),(R u1 Z814 1)⟩,⟨Z1818,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1818,Z1818⟩,⟨Z2611,Z5772,Z2611,Z2611⟩,⟨Z3615,Z6666,Z3615,Z3615⟩⟩,⟨⟨Z1082,(R (R Z4860 u76 76) u109 109),(R Z7808 u108 108),Z1082⟩,⟨Z1936,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1936,Z1936⟩,⟨(R u62 Z2792 62),Z5960,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3806,(R (R Z6844 u28 28) u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z6885,(R u65 Z20 65)⟩,⟨Z1126,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1126,Z1126⟩,⟨Z1974,(R Z5363 u90 90),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z6022,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4243 u56 56) u120 120),(R Z7091 u108 108),(R Z295 u78 78)⟩,⟨Z1497,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1497,Z1497⟩,⟨Z2180,(R Z5564 u109 109),Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z6328,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z606,(R Z4632 u109 109),Z7463,Z606⟩,⟨Z1720,(R (R Z5082 u84 84) u90 90),Z1720,Z1720⟩,⟨Z2472,Z5693,Z2472,Z2472⟩,⟨Z3454,(R (R Z6518 u24 24) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z884,(R (R Z4776 u76 76) u109 109),(R Z7703 u24 24),Z884⟩,⟨Z1838,Z5241,Z1838,Z1838⟩,⟨Z2658,(R (R Z5828 u109 109) u117 117),Z2658,Z2658⟩,⟨Z3663,Z6732,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u76 76),Z6918,(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),(R (R Z4914 u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),(R (R Z5390 u90 90) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z6076,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4311 u90 90),Z7143,Z334⟩,⟨Z1581,(R (R Z5008 u78 78) u117 117),Z1581,Z1581⟩,⟨Z2258,(R (R Z5595 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3261,Z6374,Z3261,Z3261⟩⟩,⟨⟨(R Z675 u30 30),(R Z4680 u117 117),(R Z7521 u24 24),(R Z675 u30 30)⟩,⟨Z1749,(R (R Z5134 u84 84) u117 117),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3510,(R Z6560 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4797 u76 76) u90 90),(R Z7746 u28 28),(R Z942 u27 27)⟩,⟨(R Z1869 u108 108),(R Z5273 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2686,(R (R Z5850 u56 56) u120 120),Z2686,Z2686⟩,⟨Z3729,Z6794,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4059 u78 78) u90 90),(R Z6990 u24 24),Z141⟩,⟨(R u57 Z1245 57),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,(R Z5411 u90 90),Z2057,Z2057⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6130 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4412 u56 56) u120 120),Z7320,(R u71 Z370 71)⟩,⟨Z1640,(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120),Z1640,Z1640⟩,⟨Z2348,(R Z5634 u117 117),Z2348,Z2348⟩,⟨Z3337,Z6424,Z3337,Z3337⟩⟩,⟨⟨Z775,(R (R Z4724 u56 56) u120 120),(R Z7592 u28 28),Z775⟩,⟨Z1765,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1765,Z1765⟩,⟨Z2585,(R Z5749 u117 117),Z2585,Z2585⟩,⟨Z3589,Z6622,Z3589,Z3589⟩⟩,⟨⟨Z1044,(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7772 u108 108),Z1044⟩,⟨(R (R Z1921 u109 109) u117 117),Z5302,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2735,Z5878,Z2735,Z2735⟩,⟨Z3775,(R (R Z6829 u24 24) u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u78 78),Z7067,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z4967 u78 78),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R u121 Z2117 121),Z5535,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z6272,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R Z4524 u109 109),(R Z7413 u28 28),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R u1 Z1666 1),(R Z5050 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z5662,Z2403,Z2403⟩,⟨Z3388,(R Z6480 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R (R Z7639 u24 24) u108 108),(R u1 Z830 1)⟩,⟨Z1822,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1822,Z1822⟩,⟨Z2620,Z5777,Z2620,Z2620⟩,⟨Z3619,(R Z6674 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z4864 u76 76) u117 117),(R Z7814 u108 108),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1951,(R Z5342 u90 90),Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z5972,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3823,Z6856,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,Z6862,(R u1 Z4 1)⟩,⟨Z1105,(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7828 u108 108),Z1105⟩,⟨Z1959,(R (R Z5348 u90 90) u117 117),Z1959,Z1959⟩,⟨Z2868,(R Z5988 u24 24),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4168 u84 84),Z7073,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1461,(R (R Z4975 u78 78) u117 117),Z1461,Z1461⟩,⟨Z2143,Z5541,Z2143,Z2143⟩,⟨(R u126 Z3197 126),Z6294,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z559,(R (R Z4544 u56 56) u120 120),(R Z7436 u24 24),Z559⟩,⟨(R u65 Z1689 65),(R Z5056 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z5670,Z2425,Z2425⟩,⟨Z3420,(R (R Z6493 u24 24) u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4754 u76 76) u84 84),(R Z7651 u28 28),(R u65 Z849 65)⟩,⟨Z1827,(R Z5201 u90 90),Z1827,Z1827⟩,⟨Z2635,(R Z5785 u117 117),Z2635,Z2635⟩,⟨Z3637,(R Z6690 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R Z6890 u24 24),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4264 u90 90),(R Z7108 u28 28),(R u7 Z309 7)⟩,⟨(R u126 Z1541 126),(R Z4995 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2188 u108 108),(R (R Z5574 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3229,Z6338,Z3229,Z3229⟩⟩,⟨⟨Z621,(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7490 u24 24),Z621⟩,⟨Z1730,(R Z5108 u84 84),Z1730,Z1730⟩,⟨Z2484,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2484,Z2484⟩,⟨Z3471,(R Z6530 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4783 u76 76),(R (R Z7729 u24 24) u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R Z5250 u109 109),Z1850,Z1850⟩,⟨(R Z2665 u123 123),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3691,(R Z6744 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u76 76),(R Z6928 u108 108),(R u65 Z65 65)⟩,⟨Z1210,(R (R Z4920 u78 78) u84 84),Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R (R Z5395 u90 90) u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6095,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4380,Z7156,(R u7 Z341 7)⟩,⟨(R u91 Z1592 91),(R Z5014 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2264 u43 43),(R Z5609 u109 109),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3302 126),(R Z6386 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4696 u117 117),Z7566,(R u7 Z713 7)⟩,⟨Z1754,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R Z5734 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6580,Z3522,Z3522⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4816 u76 76),(R Z7754 u28 28),(R (R Z966 u67 67) u84 84)⟩,⟨Z1877,(R Z5287 u109 109),Z1877,Z1877⟩,⟨Z2706,(R Z5859 u117 117),Z2706,Z2706⟩,⟨Z3739,Z6805,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z163,(R Z4071 u78 78),(R Z6996 u28 28),Z163⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4941 u78 78) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2074,(R Z5417 u90 90),Z2074,Z2074⟩,⟨(R Z3119 u123 123),Z6162,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z444,Z4444,Z7337,Z444⟩,⟨Z1649,(R (R Z5038 u78 78) u117 117),Z1649,Z1649⟩,⟨(R u62 Z2360 62),Z5646,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,Z6440,Z3355,Z3355⟩⟩,⟨⟨Z804,(R (R (R Z4735 u76 76) u78 78) u90 90),(R Z7601 u108 108),Z804⟩,⟨(R u107 Z1793 107),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2596,(R (R Z5764 u109 109) u117 117),Z2596,Z2596⟩,⟨Z3606,Z6644,Z3606,Z3606⟩⟩,⟨⟨Z1054,(R Z4843 u76 76),(R Z7791 u108 108),Z1054⟩,⟨Z1926,(R (R Z5310 u56 56) u120 120),Z1926,Z1926⟩,⟨Z2745,Z5930,Z2745,Z2745⟩,⟨Z3783,(R (R Z6835 u24 24) u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,Z6868,(R u1 Z9 1)⟩,⟨Z1114,(R Z4883 u76 76),Z7842,Z1114⟩,⟨Z1965,(R Z5353 u90 90),Z1965,Z1965⟩,⟨(R (R Z2874 u117 117) u120 120),Z6000,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z267,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7078 u108 108),Z267⟩,⟨(R Z1471 u30 30),(R Z4979 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2157,Z5549,Z2157,Z2157⟩,⟨(R u126 Z3201 126),(R Z6305 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4576 u117 117),(R Z7448 u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u65 Z1698 65),(R Z5066 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2433 107),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3441,(R Z6504 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7683 u108 108),(R u65 Z856 65)⟩,⟨Z1831,(R Z5207 u90 90),Z1831,Z1831⟩,⟨Z2643,(R Z5818 u109 109),Z2643,Z2643⟩,⟨Z3644,Z6708,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z6894,(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),(R Z4903 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z5375 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6052,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4284 u90 90) u109 109),(R (R Z7124 u24 24) u108 108),(R u71 Z318 71)⟩,⟨Z1562,(R Z5000 u78 78),Z1562,Z1562⟩,⟨(R u107 (R u75 Z2233 75) 107),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R Z3233 u64 64),(R Z6358 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),Z4651,(R (R Z7512 u24 24) u28 28),(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨Z1736,(R Z5113 u84 84),Z1736,Z1736⟩,⟨(R Z2501 u108 108),Z5710,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3498,(R Z6542 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4789 u76 76) u90 90),(R Z7736 u28 28),(R Z915 u90 90)⟩,⟨Z1857,Z5258,Z1857,Z1857⟩,⟨Z2670,Z5842,Z2670,Z2670⟩,⟨Z3708,Z6766,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4036 u76 76) u117 117),(R Z6942 u108 108),(R u65 Z69 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4926 u78 78),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6112,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4396,(R Z7168 u108 108),(R u71 Z363 71)⟩,⟨Z1606,(R (R (R Z5018 u56 56) u78 78) u120 120),Z1606,Z1606⟩,⟨Z2310,Z5616,Z2310,Z2310⟩,⟨Z3318,Z6404,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4707,(R (R Z7584 u24 24) u108 108),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5153 u84 84) u117 117),Z1758,Z1758⟩,⟨Z2560,(R (R Z5740 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3531,Z6592,Z3531,Z3531⟩⟩,⟨⟨Z986,(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z7761 u28 28),Z986⟩,⟨Z1893,Z5292,Z1893,Z1893⟩,⟨(R Z2716 u84 84),(R Z5865 u117 117),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3754,Z6809,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4091 u78 78) u109 109),Z7017,Z180⟩,⟨(R u91 Z1369 91),(R (R Z4946 u78 78) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2080 u120 120),(R (R Z5518 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3124,Z6240,Z3124,Z3124⟩⟩,⟨⟨Z456,Z4464,(R (R Z7358 u28 28) u108 108),Z456⟩,⟨Z1654,(R Z5042 u78 78),Z1654,Z1654⟩,⟨(R u62 Z2367 62),(R (R Z5651 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,(R Z6452 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4740 u76 76) u78 78),Z7621,(R (R Z808 u78 78) u79 79)⟩,⟨(R u107 Z1805 107),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2607,Z5768,Z2607,Z2607⟩,⟨Z3611,Z6656,Z3611,Z3611⟩⟩,⟨⟨(R Z1074 u117 117),(R Z4848 u76 76),Z7801,(R Z1074 u117 117)⟩,⟨Z1930,(R (R Z5332 u90 90) u109 109),Z1930,Z1930⟩,⟨(R u62 Z2781 62),Z5950,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3801,(R Z6840 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R Z6879 u108 108),(R u1 Z16 1)⟩,⟨Z1123,(R Z4887 u76 76),(R Z7851 u108 108),Z1123⟩,⟨Z1971,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1971,Z1971⟩,⟨(R u57 Z2938 57),(R Z6014 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z289,Z4228,(R Z7084 u24 24),Z289⟩,⟨Z1487,(R Z4985 u78 78),Z1487,Z1487⟩,⟨Z2162,(R Z5561 u109 109),Z2162,Z2162⟩,⟨(R u126 Z3205 126),Z6316,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z602,(R Z4623 u109 109),(R Z7457 u108 108),Z602⟩,⟨(R u65 Z1704 65),(R (R Z5075 u84 84) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,(R (R Z5690 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3447,(R Z6512 u24 24),Z3447,Z3447⟩⟩,⟨⟨Z877,(R Z4772 u76 76),(R (R Z7695 u24 24) u28 28),Z877⟩,⟨Z1835,(R (R Z5232 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2651,(R Z5822 u109 109),Z2651,Z2651⟩,⟨Z3651,Z6718,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3976 u76 76) u78 78),Z6898,(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),(R (R Z4909 u78 78) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R Z6062 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7135 u28 28),(R u71 Z326 71)⟩,⟨(R Z1578 u27 27),(R Z5005 u78 78),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2255,Z5586,Z2255,Z2255⟩,⟨(R Z3258 u123 123),(R Z6364 u28 28),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z661,(R (R Z4664 u56 56) u120 120),(R Z7517 u24 24),Z661⟩,⟨Z1743,(R Z5121 u84 84),Z1743,Z1743⟩,⟨(R Z2505 u108 108),Z5715,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3505,(R Z6552 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4794 u76 76) u90 90),(R Z7742 u28 28),(R Z938 u27 27)⟩,⟨(R Z1866 u108 108),Z5267,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2680,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2680,Z2680⟩,⟨Z3725,Z6784,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4047 u76 76),(R (R Z6982 u24 24) u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,(R Z4931 u78 78),Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R Z5406 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z6126 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4407 u117 117),Z7298,(R u71 Z367 71)⟩,⟨Z1634,(R (R Z5030 u78 78) u109 109),Z1634,Z1634⟩,⟨Z2319,(R Z5631 u109 109),Z2319,Z2319⟩,⟨Z3326,(R Z6412 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z770,(R Z4716 u117 117),(R Z7589 u28 28),Z770⟩,⟨Z1762,(R (R Z5165 u84 84) u109 109),Z1762,Z1762⟩,⟨Z2581,Z5746,Z2581,Z2581⟩,⟨Z3568,(R Z6614 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z1034,(R Z4831 u76 76),(R Z7768 u28 28),Z1034⟩,⟨(R (R Z1918 u109 109) u117 117),Z5297,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2723,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2723,Z2723⟩,⟨Z3762,(R Z6818 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7058 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z4950 u78 78) u90 90),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u57 Z2089 57),Z5527,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z462,(R (R Z4504 u56 56) u120 120),(R Z7400 u24 24),Z462⟩,⟨Z1658,(R Z5046 u78 78),Z1658,Z1658⟩,⟨(R u126 Z2391 126),(R Z5659 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z6468,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4745 u76 76) u78 78),Z7632,(R u1 Z817 1)⟩,⟨Z1819,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1819,Z1819⟩,⟨Z2612,Z5773,Z2612,Z2612⟩,⟨Z3616,Z6668,Z3616,Z3616⟩⟩,⟨⟨Z1083,(R Z4861 u76 76),Z7810,Z1083⟩,⟨Z1937,(R Z5338 u90 90),Z1937,Z1937⟩,⟨(R Z2795 u56 56),Z5966,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3808,(R Z6846 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z6886,(R u65 Z22 65)⟩,⟨Z1127,(R Z4893 u76 76),Z1127,Z1127⟩,⟨Z1975,(R (R Z5365 u90 90) u109 109),Z1975,Z1975⟩,⟨(R u57 Z2942 57),Z6024,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z296,(R (R Z4244 u56 56) u120 120),(R Z7096 u24 24),Z296⟩,⟨Z1498,(R Z4990 u78 78),Z1498,Z1498⟩,⟨(R Z2183 u108 108),(R Z5565 u109 109),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),Z6330,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,(R (R Z4635 u109 109) u117 117),Z7467,Z609⟩,⟨Z1723,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1723,Z1723⟩,⟨(R Z2475 u64 64),(R (R Z5695 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R (R Z6520 u24 24) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z885,(R Z4777 u76 76),(R Z7707 u24 24),Z885⟩,⟨Z1844,(R (R Z5244 u56 56) u120 120),Z1844,Z1844⟩,⟨(R Z2660 u123 123),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3665,Z6733,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3988 u76 76) u90 90),Z6920,(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R (R Z4915 u78 78) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R (R Z5391 u90 90) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6080,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4312 u90 90),Z7146,(R u7 Z335 7)⟩,⟨Z1583,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1583,Z1583⟩,⟨Z2259,Z5596,Z2259,Z2259⟩,⟨(R Z3263 u123 123),Z6376,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4683 u56 56) u120 120),(R Z7529 u28 28),(R Z676 u30 30)⟩,⟨Z1750,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1750,Z1750⟩,⟨(R u57 Z2512 57),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z6562 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4798 u76 76) u90 90),(R Z7749 u28 28),(R Z943 u27 27)⟩,⟨(R Z1870 u108 108),(R (R Z5274 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2689 u56 56),(R (R Z5851 u56 56) u120 120),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3732,(R Z6795 u24 24),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4060 u78 78) u90 90),(R Z6992 u28 28),Z158⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4935 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2061,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6132 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R Z7322 u28 28),(R u1 Z392 1)⟩,⟨Z1641,(R (R Z5034 u78 78) u109 109),Z1641,Z1641⟩,⟨(R u62 Z2351 62),(R (R Z5635 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z6428,Z3341,Z3341⟩⟩,⟨⟨Z777,(R (R Z4727 u56 56) u120 120),(R (R Z7593 u28 28) u108 108),Z777⟩,⟨(R Z1787 u43 43),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2586,(R (R Z5750 u56 56) u120 120),Z2586,Z2586⟩,⟨Z3591,Z6628,Z3591,Z3591⟩⟩,⟨⟨Z1046,(R Z4837 u76 76),Z7777,Z1046⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5304 u56 56) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2738,Z5898,Z2738,Z2738⟩,⟨Z3776,(R Z6830 u24 24),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4124 u84 84),Z7069,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4968 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5537,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3182 62),Z6276,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),Z4528,Z7414,(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,(R Z5664 u109 109),Z2404,Z2404⟩,⟨Z3390,Z6484,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4749 u76 76) u78 78),(R Z7641 u24 24),(R u65 Z840 65)⟩,⟨Z1823,(R Z5195 u90 90),Z1823,Z1823⟩,⟨Z2623,(R (R Z5780 u56 56) u120 120),Z2623,Z2623⟩,⟨Z3620,Z6678,Z3620,Z3620⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z4865 u56 56) u76 76) u120 120),Z7821,(R Z1101 u30 30)⟩,⟨Z1952,(R (R Z5344 u90 90) u109 109),Z1952,Z1952⟩,⟨Z2825,Z5976,Z2825,Z2825⟩,⟨Z3825,Z6857,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z6864,(R u1 Z5 1)⟩,⟨Z1108,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),Z7835,Z1108⟩,⟨Z1960,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1960,Z1960⟩,⟨Z2869,(R Z5990 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),Z7075,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1464,(R (R (R Z4976 u56 56) u78 78) u120 120),Z1464,Z1464⟩,⟨Z2147,(R Z5543 u109 109),Z2147,Z2147⟩,⟨(R u126 Z3198 126),Z6296,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z561,(R Z4559 u109 109),(R Z7445 u28 28),Z561⟩,⟨(R u65 Z1692 65),(R (R Z5057 u84 84) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u43 43),Z5671,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3433,(R (R Z6494 u24 24) u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4755 u76 76) u84 84),Z7662,(R u65 Z851 65)⟩,⟨Z1828,(R (R Z5204 u90 90) u117 117),Z1828,Z1828⟩,⟨Z2637,(R (R Z5786 u56 56) u120 120),Z2637,Z2637⟩,⟨Z3639,(R Z6692 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3879,(R Z6891 u28 28),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u7 Z1145 7),(R (R Z4900 u76 76) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z5371 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6044,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4275 u90 90),(R Z7114 u108 108),(R u7 Z314 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z4996 u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2226 107),(R Z5577 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3230,Z6340,Z3230,Z3230⟩⟩,⟨⟨Z623,(R Z4644 u109 109),(R Z7491 u28 28),Z623⟩,⟨Z1732,(R Z5109 u84 84),Z1732,Z1732⟩,⟨Z2489,(R (R Z5705 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3472,(R Z6532 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4785 u76 76) u90 90),(R Z7732 u24 24),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,(R Z5254 u117 117),Z1851,Z1851⟩,⟨Z2666,(R (R (R Z5836 u56 56) u109 109) u120 120),Z2666,Z2666⟩,⟨Z3692,Z6746,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4019 u76 76) u109 109),Z6934,(R u65 Z66 65)⟩,⟨Z1222,(R (R Z4921 u78 78) u90 90),Z1222,Z1222⟩,⟨(R u71 Z2022 71),(R (R Z5396 u90 90) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6100,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4383,Z7158,(R u7 Z343 7)⟩,⟨Z1594,(R Z5015 u78 78),Z1594,Z1594⟩,⟨(R Z2266 u43 43),Z5611,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3303 126),Z6392,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4699 u56 56) u120 120),(R Z7568 u28 28),(R u7 Z714 7)⟩,⟨Z1755,(R Z5146 u84 84),Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6584,Z3524,Z3524⟩⟩,⟨⟨Z973,(R (R Z4818 u76 76) u109 109),(R (R Z7755 u28 28) u108 108),Z973⟩,⟨Z1879,(R (R Z5288 u109 109) u117 117),Z1879,Z1879⟩,⟨(R Z2713 u120 120),(R (R Z5860 u56 56) u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3741,Z6806,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R Z4072 u78 78),(R (R Z6997 u28 28) u108 108),Z164⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4942 u78 78) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2077 u120 120),Z5511,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6164,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z446,Z4448,Z7338,Z446⟩,⟨Z1650,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1650,Z1650⟩,⟨(R u62 Z2362 62),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,Z6444,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z4737 u76 76) u78 78),Z7607,(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1796 107),(R Z5176 u84 84),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2598,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2598,Z2598⟩,⟨Z3608,Z6646,Z3608,Z3608⟩⟩,⟨⟨Z1070,(R (R Z4845 u76 76) u117 117),(R Z7792 u108 108),Z1070⟩,⟨Z1927,(R (R Z5311 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2772,Z5934,Z2772,Z2772⟩,⟨Z3786,(R Z6836 u24 24),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R Z6874 u108 108),(R u1 Z13 1)⟩,⟨Z1115,(R Z4884 u76 76),(R Z7844 u108 108),Z1115⟩,⟨Z1966,(R Z5356 u90 90),Z1966,Z1966⟩,⟨(R (R Z2875 u117 117) u120 120),Z6004,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z7079,Z268⟩,⟨(R Z1472 u30 30),(R Z4981 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2159,Z5550,Z2159,Z2159⟩,⟨(R u126 Z3202 126),(R Z6308 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R (R Z4579 u56 56) u120 120),(R (R Z7449 u28 28) u108 108),(R (R Z571 u11 11) u28 28)⟩,⟨(R u65 Z1700 65),(R (R Z5069 u84 84) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2444 107),(R Z5686 u109 109),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3443,(R Z6506 u24 24),Z3443,Z3443⟩⟩,⟨⟨Z859,(R (R Z4767 u76 76) u84 84),(R (R Z7689 u24 24) u28 28),Z859⟩,⟨Z1832,Z5224,Z1832,Z1832⟩,⟨Z2645,(R (R Z5819 u109 109) u117 117),Z2645,Z2645⟩,⟨Z3645,Z6710,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z6895,(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),(R (R Z4904 u78 78) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R Z5376 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4288 u90 90),(R Z7126 u24 24),(R u71 Z321 71)⟩,⟨Z1563,(R Z5001 u78 78),Z1563,Z1563⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5583 u117 117),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R Z3234 u64 64),(R Z6359 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,Z4652,(R Z7514 u24 24),Z653⟩,⟨Z1738,(R Z5114 u84 84),Z1738,Z1738⟩,⟨(R Z2502 u108 108),Z5711,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3500,(R Z6544 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R Z7737 u28 28) u108 108),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,(R Z5260 u109 109),Z1860,Z1860⟩,⟨Z2674,(R Z5843 u117 117),Z2674,Z2674⟩,⟨Z3710,Z6779,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4039 u56 56) u76 76) u120 120),Z6945,(R u65 Z70 65)⟩,⟨(R Z1232 u120 120),(R Z4927 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2035,(R Z5401 u90 90),Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z6114,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4400,(R Z7169 u108 108),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5019 u78 78),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2313,(R Z5625 u109 109),Z2313,Z2313⟩,⟨Z3319,(R Z6406 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z758,Z4708,(R Z7585 u24 24),Z758⟩,⟨Z1759,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1759,Z1759⟩,⟨Z2572,Z5741,Z2572,Z2572⟩,⟨Z3563,Z6596,Z3563,Z3563⟩⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z4824 u76 76),(R (R Z7764 u28 28) u108 108),(R (R Z996 u24 24) u28 28)⟩,⟨Z1894,(R Z5294 u117 117),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5866 u56 56) u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3756,Z6810,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4092 u78 78) u109 109),(R Z7032 u108 108),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z4947 u78 78) u90 90),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R Z2081 u120 120),Z5519,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6244,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z458,Z4467,(R Z7360 u28 28),Z458⟩,⟨Z1655,(R (R Z5043 u78 78) u117 117),Z1655,Z1655⟩,⟨(R u62 Z2368 62),Z5653,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,(R Z6456 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4741 u76 76) u78 78),Z7622,(R (R Z809 u76 76) u79 79)⟩,⟨(R u107 Z1808 107),(R Z5181 u84 84),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2608,Z5769,Z2608,Z2608⟩,⟨Z3613,(R Z6660 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z1075 u117 117),(R Z4852 u76 76),Z7803,(R Z1075 u117 117)⟩,⟨Z1931,(R Z5335 u90 90),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z5956,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3803,(R Z6841 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R Z6880 u108 108),(R u1 Z17 1)⟩,⟨Z1124,(R Z4888 u76 76),Z1124,Z1124⟩,⟨Z1972,(R Z5361 u90 90),Z1972,Z1972⟩,⟨(R u57 Z2939 57),(R Z6016 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,Z4232,(R Z7085 u28 28),Z292⟩,⟨Z1495,(R Z4986 u78 78),Z1495,Z1495⟩,⟨Z2167,(R (R Z5562 u109 109) u117 117),Z2167,Z2167⟩,⟨(R u126 Z3206 126),Z6322,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z603,(R Z4624 u109 109),Z7458,Z603⟩,⟨Z1706,(R (R Z5078 u84 84) u90 90),Z1706,Z1706⟩,⟨Z2461,Z5691,Z2461,Z2461⟩,⟨Z3451,(R Z6514 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z879,(R Z4773 u76 76),(R (R Z7696 u24 24) u28 28),Z879⟩,⟨Z1836,Z5233,Z1836,Z1836⟩,⟨Z2652,(R (R Z5824 u109 109) u117 117),Z2652,Z2652⟩,⟨Z3653,(R Z6720 u24 24),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3979 u76 76) u84 84),Z6899,(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R (R Z4910 u78 78) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5380 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),(R Z6064 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7136 u28 28),(R u71 Z332 71)⟩,⟨(R Z1579 u27 27),(R Z5006 u78 78),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2256,Z5588,Z2256,Z2256⟩,⟨(R Z3259 u123 123),Z6368,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z663,Z4668,(R (R Z7518 u24 24) u108 108),Z663⟩,⟨Z1744,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1744,Z1744⟩,⟨(R Z2506 u108 108),Z5716,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3506,(R (R Z6554 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z940,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7743 u28 28),Z940⟩,⟨Z1867,(R Z5269 u109 109),Z1867,Z1867⟩,⟨Z2681,(R Z5848 u117 117),Z2681,Z2681⟩,⟨Z3726,Z6788,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4052 u78 78) u84 84),(R Z6985 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),(R Z4932 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u56 56),(R Z5407 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3079,(R Z6127 u24 24),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z368 71),(R Z4408 u117 117),Z7302,(R u71 Z368 71)⟩,⟨Z1637,(R (R Z5031 u78 78) u109 109),Z1637,Z1637⟩,⟨Z2320,Z5632,Z2320,Z2320⟩,⟨Z3328,Z6416,Z3328,Z3328⟩⟩,⟨⟨Z771,(R (R Z4721 u56 56) u120 120),(R Z7590 u28 28),Z771⟩,⟨Z1763,(R (R Z5166 u84 84) u109 109),Z1763,Z1763⟩,⟨Z2582,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2582,Z2582⟩,⟨Z3569,(R Z6616 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z1038,(R Z4832 u76 76),Z7769,Z1038⟩,⟨(R Z1919 u109 109),(R (R Z5300 u56 56) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2729,(R Z5871 u117 117),Z2729,Z2729⟩,⟨Z3763,(R Z6819 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z4112 u56 56) u78 78) u120 120),Z7059,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z4951 u78 78) u90 90),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u57 Z2093 57),(R (R Z5529 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6260,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z464,Z4516,(R Z7401 u28 28),Z464⟩,⟨Z1659,(R (R Z5047 u78 78) u117 117),Z1659,Z1659⟩,⟨(R (R Z2396 u78 78) u109 109),(R (R Z5660 u56 56) u120 120),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3385,Z6472,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4746 u76 76) u78 78),(R (R Z7633 u24 24) u28 28),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5188 u84 84) u117 117),Z1820,Z1820⟩,⟨Z2613,(R Z5775 u117 117),Z2613,Z2613⟩,⟨Z3617,Z6669,Z3617,Z3617⟩⟩,⟨⟨Z1095,(R Z4862 u76 76),Z7811,Z1095⟩,⟨Z1940,(R Z5339 u90 90),Z1940,Z1940⟩,⟨(R u126 Z2815 126),Z5968,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3809,(R Z6847 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z6887,(R u65 Z23 65)⟩,⟨Z1128,(R (R Z4894 u76 76) u117 117),Z1128,Z1128⟩,⟨Z1976,(R Z5366 u90 90),Z1976,Z1976⟩,⟨(R u57 Z2943 57),Z6028,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4248,(R Z7097 u28 28),(R Z297 u78 78)⟩,⟨Z1499,(R Z4991 u78 78),Z1499,Z1499⟩,⟨(R Z2185 u108 108),(R (R Z5569 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3210 126),Z6331,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z615,(R (R Z4636 u109 109) u117 117),Z7474,Z615⟩,⟨Z1724,(R (R Z5086 u84 84) u90 90),Z1724,Z1724⟩,⟨(R Z2477 u64 64),Z5696,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R Z6524 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z887,(R Z4778 u76 76),(R (R Z7708 u24 24) u108 108),Z887⟩,⟨Z1845,Z5245,Z1845,Z1845⟩,⟨(R Z2661 u123 123),(R Z5831 u109 109),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3670,(R Z6737 u24 24),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3996 u76 76),(R Z6922 u28 28),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z4917 u78 78) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R (R Z5392 u90 90) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6081,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,Z7147,(R u7 Z336 7)⟩,⟨(R u91 Z1586 91),(R Z5010 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2260,Z5598,Z2260,Z2260⟩,⟨(R u126 Z3291 126),Z6380,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4684 u56 56) u120 120),(R Z7535 u108 108),(R Z677 u30 30)⟩,⟨Z1751,(R Z5136 u84 84),Z1751,Z1751⟩,⟨(R u57 Z2518 57),(R Z5730 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z6568 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u91 Z954 91),(R Z4813 u76 76),(R (R Z7750 u28 28) u108 108),(R u91 Z954 91)⟩,⟨Z1871,Z5275,Z1871,Z1871⟩,⟨Z2694,Z5852,Z2694,Z2694⟩,⟨Z3733,(R Z6796 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,(R Z4065 u78 78),(R Z6993 u28 28),Z160⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4936 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2067,(R (R Z5414 u90 90) u117 117),Z2067,Z2067⟩,⟨(R (R Z3097 u28 28) u64 64),Z6138,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4420,(R Z7333 u28 28),(R u1 Z404 1)⟩,⟨Z1643,(R (R Z5035 u78 78) u109 109),Z1643,Z1643⟩,⟨(R u62 Z2354 62),Z5637,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z6432,Z3351,Z3351⟩⟩,⟨⟨Z779,(R (R Z4728 u56 56) u120 120),(R Z7594 u28 28),Z779⟩,⟨Z1788,(R (R Z5170 u84 84) u109 109),Z1788,Z1788⟩,⟨Z2587,(R (R Z5751 u56 56) u120 120),Z2587,Z2587⟩,⟨Z3593,Z6632,Z3593,Z3593⟩⟩,⟨⟨Z1047,(R Z4839 u76 76),(R Z7778 u108 108),Z1047⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2740,(R Z5910 u24 24),Z2740,Z2740⟩,⟨Z3778,(R Z6831 u24 24),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4128 u84 84) u90 90),Z7070,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1427 91),(R Z4969 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2136,(R Z5538 u117 117),Z2136,Z2136⟩,⟨(R u62 Z3191 62),(R Z6280 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),Z4536,(R Z7424 u28 28),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u1 Z1674 1),(R (R Z5053 u78 78) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2405,Z5665,Z2405,Z2405⟩,⟨Z3413,Z6486,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4750 u76 76) u78 78),(R Z7645 u28 28),(R u65 Z843 65)⟩,⟨Z1824,(R Z5196 u90 90),Z1824,Z1824⟩,⟨Z2629,Z5782,Z2629,Z2629⟩,⟨Z3632,Z6680,Z3632,Z3632⟩⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R Z4866 u76 76),Z7822,(R (R Z1102 u24 24) u30 30)⟩,⟨Z1953,(R Z5345 u90 90),Z1953,Z1953⟩,⟨Z2836,Z5980,Z2836,Z2836⟩,⟨Z3830,Z6858,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R Z6865 u108 108),(R u1 Z6 1)⟩,⟨Z1110,(R (R Z4881 u76 76) u109 109),(R Z7838 u108 108),Z1110⟩,⟨Z1962,(R Z5350 u90 90),Z1962,Z1962⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z5992 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4176 u84 84) u117 117),Z7076,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1469 u30 30),(R Z4977 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2149,(R Z5547 u117 117),Z2149,Z2149⟩,⟨(R u126 Z3199 126),Z6300,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z564,(R Z4560 u109 109),(R Z7446 u28 28),Z564⟩,⟨(R u65 Z1694 65),(R Z5060 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u43 43),(R Z5680 u109 109),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3434,(R Z6500 u24 24),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4761 u76 76) u84 84),(R Z7663 u108 108),(R u65 Z853 65)⟩,⟨Z1829,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1829,Z1829⟩,⟨Z2640,(R (R Z5787 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3641,(R Z6694 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z6892,Z35⟩,⟨(R u7 Z1146 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z5372 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z6046,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u90 90),(R (R Z7118 u24 24) u28 28),(R u7 Z316 7)⟩,⟨Z1553,(R Z4997 u78 78),Z1553,Z1553⟩,⟨(R u107 (R u75 Z2228 75) 107),(R (R Z5578 u56 56) u120 120),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3231,Z6342,Z3231,Z3231⟩⟩,⟨⟨Z625,(R Z4647 u109 109),Z7500,Z625⟩,⟨Z1734,(R (R Z5111 u84 84) u117 117),Z1734,Z1734⟩,⟨Z2495,(R (R Z5706 u56 56) u120 120),Z2495,Z2495⟩,⟨Z3488,(R Z6536 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4786 u76 76) u90 90),(R Z7733 u28 28),(R Z913 u84 84)⟩,⟨Z1854,(R (R Z5255 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2668,(R Z5837 u109 109),Z2668,Z2668⟩,⟨Z3696,Z6747,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u76 76),(R Z6936 u28 28),(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),(R Z4923 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5397 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6108,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4391 u109 109),(R Z7163 u108 108),(R u71 Z361 71)⟩,⟨(R u91 Z1597 91),(R Z5016 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2267 u43 43),(R (R Z5614 u56 56) u120 120),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3306 126),Z6394,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4700 u56 56) u120 120),(R (R Z7578 u24 24) u28 28),(R u7 Z719 7)⟩,⟨Z1756,(R (R Z5149 u84 84) u109 109),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z5736,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R Z6586 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z974,(R Z4820 u76 76),(R Z7757 u28 28),Z974⟩,⟨Z1885,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1885,Z1885⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5861 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3750,(R Z6807 u24 24),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z165,(R Z4083 u78 78),(R Z6999 u28 28),Z165⟩,⟨(R Z1312 u28 28),(R (R (R Z4944 u78 78) u90 90) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2078,(R Z5513 u109 109),Z2078,Z2078⟩,⟨(R (R Z3121 u108 108) u123 123),Z6168,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z452,Z4452,(R Z7347 u24 24),Z452⟩,⟨Z1652,(R Z5040 u78 78),Z1652,Z1652⟩,⟨(R u62 Z2364 62),(R Z5648 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,Z6448,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R Z4738 u76 76) u78 78),(R Z7608 u108 108),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1797,(R Z5177 u84 84),Z1797,Z1797⟩,⟨Z2602,(R Z5766 u109 109),Z2602,Z2602⟩,⟨Z3609,Z6648,Z3609,Z3609⟩⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z4846 u56 56) u76 76) u120 120),Z7798,(R Z1072 u117 117)⟩,⟨Z1928,(R Z5327 u90 90),Z1928,Z1928⟩,⟨(R u62 Z2777 62),Z5942,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,(R Z6837 u24 24),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,Z6876,(R u1 Z14 1)⟩,⟨Z1116,(R (R Z4885 u76 76) u117 117),Z7848,Z1116⟩,⟨Z1968,(R Z5357 u90 90),Z1968,Z1968⟩,⟨(R Z2876 u120 120),Z6008,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z269,(R Z4188 u84 84),Z7080,Z269⟩,⟨Z1481,(R (R Z4983 u78 78) u109 109),Z1481,Z1481⟩,⟨Z2160,(R Z5559 u109 109),Z2160,Z2160⟩,⟨(R u126 Z3203 126),(R Z6310 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4580 u56 56) u120 120),(R Z7451 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2451 u79 79) u109 109),Z5687,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3445,(R Z6508 u24 24),Z3445,Z3445⟩⟩,⟨⟨Z864,(R (R Z4768 u76 76) u90 90),(R (R Z7691 u24 24) u28 28),Z864⟩,⟨Z1833,(R Z5227 u109 109),Z1833,Z1833⟩,⟨Z2646,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2646,Z2646⟩,⟨Z3647,Z6712,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,Z6896,(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5377 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6058 u24 24),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4292 u90 90),(R Z7128 u28 28),(R u71 Z322 71)⟩,⟨Z1568,(R Z5002 u78 78),Z1568,Z1568⟩,⟨Z2253,(R (R Z5584 u56 56) u120 120),Z2253,Z2253⟩,⟨(R Z3235 u64 64),(R Z6360 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z654,Z4656,(R Z7515 u24 24),Z654⟩,⟨Z1740,(R Z5117 u84 84),Z1740,Z1740⟩,⟨(R Z2503 u108 108),(R Z5713 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3501,(R Z6548 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z921,(R (R Z4792 u76 76) u90 90),(R Z7739 u28 28),Z921⟩,⟨Z1863,(R (R Z5265 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2675,(R (R Z5844 u56 56) u120 120),Z2675,Z2675⟩,⟨Z3713,(R Z6782 u24 24),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z6961 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4929 u78 78) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2041,(R Z5402 u90 90),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z6116,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4404,Z7295,(R u71 Z365 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5020 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2316,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2316,Z2316⟩,⟨Z3321,(R Z6408 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z761,(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7586 u24 24),Z761⟩,⟨Z1760,(R Z5155 u84 84),Z1760,Z1760⟩,⟨Z2576,Z5742,Z2576,Z2576⟩,⟨Z3564,Z6600,Z3564,Z3564⟩⟩,⟨⟨Z1023,(R Z4825 u76 76),(R (R Z7765 u28 28) u108 108),Z1023⟩,⟨Z1895,(R (R Z5295 u56 56) u120 120),Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z5867 u56 56) u120 120),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3759,(R Z6814 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4096 u78 78),Z7053,(R (R Z189 u67 67) u76 76)⟩,⟨(R u91 Z1372 91),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2082 u120 120),Z5520,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6248,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z459,Z4472,(R Z7366 u108 108),Z459⟩,⟨Z1656,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1656,Z1656⟩,⟨(R u126 Z2386 126),Z5656,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z6460,Z3380,Z3380⟩⟩,⟨⟨Z811,(R (R (R Z4743 u76 76) u78 78) u109 109),Z7625,Z811⟩,⟨(R Z1814 u67 67),(R (R Z5183 u84 84) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2610,(R (R Z5771 u56 56) u120 120),Z2610,Z2610⟩,⟨Z3614,Z6664,Z3614,Z3614⟩⟩,⟨⟨Z1076,(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z7804 u108 108),Z1076⟩,⟨Z1934,(R (R Z5336 u90 90) u117 117),Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z5958,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3805,(R Z6843 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z6883,(R u1 Z18 1)⟩,⟨Z1125,(R (R Z4890 u76 76) u117 117),Z1125,Z1125⟩,⟨Z1973,(R Z5362 u90 90),Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z6020,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4236,Z7086,(R Z294 u78 78)⟩,⟨Z1496,(R (R Z4987 u78 78) u117 117),Z1496,Z1496⟩,⟨Z2171,(R (R (R Z5563 u56 56) u109 109) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z6324,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z605,(R Z4627 u109 109),Z7459,Z605⟩,⟨Z1712,(R (R Z5081 u84 84) u90 90),Z1712,Z1712⟩,⟨Z2463,Z5692,Z2463,Z2463⟩,⟨Z3452,(R Z6516 u24 24),Z3452,Z3452⟩⟩,⟨⟨Z882,(R Z4774 u76 76),(R (R Z7701 u24 24) u108 108),Z882⟩,⟨Z1837,Z5240,Z1837,Z1837⟩,⟨Z2655,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2655,Z2655⟩,⟨Z3661,(R Z6721 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3980 u76 76) u84 84),Z6900,(R u1 Z43 1)⟩,⟨(R u71 Z1169 71),(R (R Z4911 u78 78) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),(R Z5381 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z6068,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4308 u90 90),(R Z7141 u108 108),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u91 Z1580 91),(R Z5007 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2257,Z5591,Z2257,Z2257⟩,⟨(R Z3260 u123 123),Z6370,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z665,Z4676,(R Z7520 u24 24),Z665⟩,⟨Z1746,(R Z5125 u84 84),Z1746,Z1746⟩,⟨Z2507,(R Z5726 u109 109),Z2507,Z2507⟩,⟨Z3509,(R (R Z6556 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R Z7744 u28 28) u108 108),(R Z941 u27 27)⟩,⟨(R Z1868 u108 108),Z5270,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2682,(R Z5849 u117 117),Z2682,Z2682⟩,⟨Z3727,Z6793,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4056 u78 78),(R (R Z6988 u24 24) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z4933 u78 78) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2055 u56 56),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3092 u64 64),(R Z6128 u24 24),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4411 u56 56) u120 120),(R Z7303 u108 108),(R u71 Z369 71)⟩,⟨Z1638,(R (R (R Z5032 u78 78) u109 109) u117 117),Z1638,Z1638⟩,⟨Z2321,Z5633,Z2321,Z2321⟩,⟨Z3333,Z6420,Z3333,Z3333⟩⟩,⟨⟨Z774,(R (R Z4723 u56 56) u120 120),(R Z7591 u28 28),Z774⟩,⟨Z1764,(R (R Z5167 u84 84) u109 109),Z1764,Z1764⟩,⟨Z2584,(R Z5748 u117 117),Z2584,Z2584⟩,⟨Z3570,Z6620,Z3570,Z3570⟩⟩,⟨⟨Z1041,(R (R Z4834 u76 76) u117 117),Z7771,Z1041⟩,⟨(R Z1920 u117 117),Z5301,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2732,(R (R Z5872 u56 56) u120 120),Z2732,Z2732⟩,⟨Z3764,Z6821,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,(R Z4116 u78 78),(R Z7064 u108 108),Z194⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z4966 u78 78),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5534 u109 109),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6268,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R Z4523 u109 109),(R Z7412 u24 24),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1663 1),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z5661,Z2401,Z2401⟩,⟨Z3386,Z6476,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4747 u76 76) u78 78) u117 117),(R Z7636 u24 24),(R u1 Z828 1)⟩,⟨Z1821,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1821,Z1821⟩,⟨Z2619,(R (R Z5776 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3618,Z6672,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R Z4863 u76 76),(R Z7813 u108 108),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1943,(R Z5341 u90 90),Z1943,Z1943⟩,⟨(R u126 Z2816 126),Z5970,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3816,(R Z6852 u108 108),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,Z6888,(R u65 Z29 65)⟩,⟨Z1129,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨Z1977,(R Z5367 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6030,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4260 u90 90),(R Z7103 u108 108),(R Z298 u78 78)⟩,⟨(R u126 Z1530 126),(R Z4992 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2186 u108 108),Z5570,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3211,Z6332,Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R (R Z4637 u56 56) u109 109) u120 120),Z7480,Z618⟩,⟨Z1726,(R Z5105 u84 84),Z1726,Z1726⟩,⟨(R Z2480 u64 64),(R (R Z5699 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3469,(R Z6526 u24 24),Z3469,Z3469⟩⟩,⟨⟨Z897,(R (R Z4780 u76 76) u117 117),(R Z7725 u24 24),Z897⟩,⟨Z1847,Z5247,Z1847,Z1847⟩,⟨(R Z2663 u123 123),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3689,(R Z6738 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4004 u76 76),Z6923,(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6084,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4372,Z7150,(R u7 Z338 7)⟩,⟨Z1588,(R Z5011 u78 78),Z1588,Z1588⟩,⟨Z2261,(R (R Z5605 u56 56) u120 120),Z2261,Z2261⟩,⟨(R u126 Z3293 126),Z6382,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z678 u30 30),Z4688,Z7559,(R Z678 u30 30)⟩,⟨Z1752,(R Z5138 u84 84),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z5731 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z6572,Z3519,Z3519⟩⟩,⟨⟨(R u91 Z958 91),(R Z4814 u76 76),(R Z7752 u28 28),(R u91 Z958 91)⟩,⟨Z1874,Z5276,Z1874,Z1874⟩,⟨Z2695,(R (R Z5854 u56 56) u120 120),Z2695,Z2695⟩,⟨Z3735,Z6797,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z161,(R Z4067 u78 78),(R Z6994 u28 28),Z161⟩,⟨(R u121 Z1279 121),(R (R Z4938 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2069,Z2069⟩,⟨Z3115,Z6152,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z405 1),Z4431,Z7335,(R u1 Z405 1)⟩,⟨Z1644,(R Z5036 u78 78),Z1644,Z1644⟩,⟨(R u62 Z2356 62),(R (R Z5640 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,(R Z6434 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z780,(R (R (R Z4733 u76 76) u78 78) u84 84),(R Z7595 u28 28),Z780⟩,⟨(R Z1790 u43 43),(R (R Z5171 u84 84) u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2589,(R Z5761 u109 109),Z2589,Z2589⟩,⟨Z3595,Z6636,Z3595,Z3595⟩⟩,⟨⟨Z1049,(R (R Z4841 u76 76) u109 109),(R Z7787 u108 108),Z1049⟩,⟨Z1924,(R Z5308 u117 117),Z1924,Z1924⟩,⟨Z2741,Z5918,Z2741,Z2741⟩,⟨Z3780,(R Z6832 u24 24),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4136 u84 84),(R Z7071 u24 24),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4971 u78 78) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2138,(R (R Z5539 u56 56) u120 120),Z2138,Z2138⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6284,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R Z4540 u117 117),(R Z7430 u108 108),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u1 Z1677 1),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2411,Z5666,Z2411,Z2411⟩,⟨Z3415,Z6488,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4751 u76 76) u84 84),(R (R Z7648 u28 28) u108 108),(R u65 Z845 65)⟩,⟨Z1825,(R Z5197 u90 90),Z1825,Z1825⟩,⟨Z2632,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2632,Z2632⟩,⟨Z3633,Z6682,Z3633,Z3633⟩⟩,⟨⟨Z1103,(R Z4867 u76 76),(R Z7823 u108 108),Z1103⟩,⟨Z1954,(R Z5346 u90 90),Z1954,Z1954⟩,⟨Z2839,Z5984,Z2839,Z2839⟩,⟨Z3833,(R Z6859 u108 108),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39062 ok39062)
