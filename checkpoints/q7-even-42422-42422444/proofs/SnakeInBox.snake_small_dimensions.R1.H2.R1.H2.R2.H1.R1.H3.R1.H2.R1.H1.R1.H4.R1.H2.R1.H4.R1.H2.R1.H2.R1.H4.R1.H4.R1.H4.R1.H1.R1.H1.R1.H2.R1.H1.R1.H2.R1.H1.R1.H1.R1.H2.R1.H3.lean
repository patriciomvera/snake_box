import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644104312) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 7822239236948668891180) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 87970325725196) (lf 14966989007) (lf 14966989007)) (lf 16510632146)) (node (node (lf 1269899) (lf 900805692213133336) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 8043681241621995257920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 891813892027105312) (lf 135804653068487) (lf 135804653068487)) (lf 3195149)) (node (node (lf 14161207443) (lf 10469900316) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 8486484170782192386124) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 8781541988576371720240) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473749)) (node (node (lf 14966595743) (lf 112162400469046) (lf 14966595743) (lf 14966595743)) (node (lf 114912455614601) (lf 13288513606) (lf 114912455614601) (lf 114912455614601)) (lf 9076870068535266394278) (lf 9060614155))) (node (node (node (lf 1204363) (lf 954863185621057590) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 900814490588217388) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 107761535320076) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712130743)) (node (node (lf 6346382602072256233604) (lf 900814488306286616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953526455) (lf 8486484164185122619456) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 122056528871456) (lf 122610245066907) (lf 122610245066907)) (lf 3375389)) (node (node (lf 118209782210711) (lf 864776897476165660) (lf 118209782210711) (lf 118209782210711)) (node (lf 13490495683) (lf 9150548947436481200212) (lf 13490495683) (lf 13490495683)) (node (lf 1013431976714698912) (lf 936857586492899398) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440993)) (node (node (lf 87045020344130017658339344) (lf 12885770304) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410282221763) (lf 87970057289736) (lf 120410282221763) (lf 120410282221763)) (lf 13355938164705535475754) (lf 123151744958475))) (node (node (node (lf 13221568645) (lf 105560632983563) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 96767089967126) (lf 1728595) (lf 1728595)) (lf 136905708339384)) (node (node (lf 1695879) (lf 1117002666804314136) (lf 1695879) (lf 1695879)) (node (lf 4228309039) (lf 8265096218100487585864) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 8781442903887011250214) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 14698127515) (lf 8043735265026314502172) (lf 14698127515) (lf 14698127515)) (node (lf 56630151028807) (lf 981902374027870294) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906660517) (lf 114361960628286) (lf 15906660517) (lf 15906660517)) (lf 3441009)) (node (node (lf 2617548835) (lf 13691076684) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947084) (lf 12349145096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584211051) (lf 1008892084880637963))) (node (node (node (lf 40133852209157) (lf 117656804786262) (lf 40133852209157) (lf 40133852209157)) (node (lf 11215908654132681342992) (lf 9150485880549023481910) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262509879364) (lf 127553416003606) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249018081)) (node (node (lf 10805715085) (lf 1117015860944044056) (lf 10805715085) (lf 10805715085)) (node (lf 106115691389105) (lf 1035937872572366920) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 8781695105466144456742) (lf 6510338135) (lf 6510338135)) (lf 3342661)) (node (node (lf 14832345243) (lf 85769424027676) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 119854284488794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 8560226107782356140102) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 11611185285) (lf 123159932829786) (lf 11611185285) (lf 11611185285)) (node (lf 8117504253868195217548) (lf 122054918258696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13577312605488510992432) (lf 13690830859)))) (node (node (node (node (lf 548875) (lf 819749693805658123) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 91268860657676) (lf 16040714443) (lf 16040714443)) (lf 991351)) (node (node (lf 42334217805837) (lf 12214255640) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 7822338327135587500096) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108003719927611542) (lf 1071957877122252832) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 1286277) (lf 7822194192156302082076) (lf 1286277) (lf 1286277)) (node (lf 14161584323) (lf 1008918473831350348) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348688) (lf 122057602613296) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424599)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (node (lf 128106595131529) (lf 5903588682303826657288) (lf 128106595131529) (lf 128106595131529)) (lf 9076870067985174806694) (lf 196619))) (node (node (node (lf 1597587) (lf 100062672109579) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 8265060173910305767468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 8191264172823892541452) (lf 123709085573325) (lf 123709085573325)) (lf 1117028512710705334)) (node (node (lf 7527046286980775231620) (lf 864791188308672536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136352328261814) (lf 1008911876761583680) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 93469494558756) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490077)) (node (node (lf 963870386419851398) (lf 7822320292945868685340) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111747322053) (lf 981901274516242516) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214430625952) (lf 936859785516154954) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408231)) (node (node (lf 123705863954589) (lf 116561655005256) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982156300426) (lf 90169080578056) (lf 981897982156300426) (lf 981897982156300426)) (lf 1941613) (lf 136348502523928))) (node (node (node (lf 1351813) (lf 1008918473160097803) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 6107586579) (lf 999900282413105174) (lf 6107586579) (lf 6107586579)) (lf 761917)) (node (node (lf 7600842271574581133446) (lf 1117004865827602456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953575583) (lf 9150539933640156676168) (lf 12953575583) (lf 12953575583)) (node (lf 14832853205) (lf 999900283486847014) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 954848890426392604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 118210990497987) (lf 1008923971792142422) (lf 118210990497987) (lf 118210990497987)) (node (lf 15637979301) (lf 108864805060676) (lf 15637979301) (lf 15637979301)) (lf 3252619)) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 104462731952136) (lf 121510062301387) (lf 121510062301387)) (lf 7449960551) (lf 11543085063))) (node (node (node (lf 79174032212100) (lf 119853881704459) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751766673) (lf 8043735279319965663286) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 828759098794573850) (lf 14832804051) (lf 14832804051)) (lf 3187075)) (node (node (lf 11879456905) (lf 136347495825432) (lf 11879456905) (lf 11879456905)) (node (lf 141300197744817) (lf 1117002666804641864) (lf 141300197744817) (lf 141300197744817)) (node (lf 6376054863) (lf 107763548586026) (lf 6376054863) (lf 6376054863)) (lf 3293511)) (node (node (lf 990879889489084556) (lf 109962706092076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 123152819372128) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 130855172161606) (lf 128108608643271) (lf 128108608643271)) (lf 3539325)) (node (node (lf 10846928735012479320070) (lf 136354072559706) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898083468) (lf 828744804203675660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958563) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 981879282806915083) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 8043645201829859950636) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 96766418878476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974951)) (node (node (lf 95117487743109) (lf 14227767320) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015642742935) (lf 9150503900445091135552) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 8781532972581023940640) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 1237015) (lf 774704905331245084) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 9150621000632472748108) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401323032608) (lf 8781695110963702595632) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440987)) (node (node (lf 53328528793629) (lf 136351656640566) (lf 53328528793629) (lf 53328528793629)) (node (lf 8560226109437932765320) (lf 828744803935240200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66527500755017) (lf 100064618266648))) (node (node (node (lf 2483101701) (lf 918839882200645643) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 8043735273822407524396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 127552744914956) (lf 123709085556881) (lf 123709085556881)) (lf 206716307161204)) (node (node (lf 1302673) (lf 1116998268757737496) (lf 1302673) (lf 1302673)) (node (lf 12752076954) (lf 7822338331533634011208) (lf 12752076954) (lf 12752076954)) (node (lf 1810525) (lf 104464611000356) (lf 1810525) (lf 1810525)) (lf 3277089)) (node (node (lf 153933305790472) (lf 9150485866255372320796) (lf 153933305790472) (lf 153933305790472)) (node (lf 13490495621) (lf 9150593983432754987092) (lf 13490495621) (lf 13490495621)) (node (lf 1859779) (lf 14899675230) (lf 1859779) (lf 1859779)) (lf 3391851)) (node (node (lf 123708011454609) (lf 126457259802696) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388921925) (lf 91268592222216) (lf 44535388921925) (lf 44535388921925)) (lf 7584194637) (lf 10470121500))) (node (node (node (lf 73735) (lf 116555346771979) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1035922479409578028) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 7674728322658879438870) (lf 14295916691) (lf 14295916691)) (lf 1941725)) (node (node (lf 5435957261) (lf 981902372551442456) (lf 5435957261) (lf 5435957261)) (node (lf 864796144030826654) (lf 9150548940839411433544) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 108862791794726) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 10478020867438799962124) (lf 8265123215508996046876) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023060679) (lf 1117010363386036310) (lf 127008023060679) (lf 127008023060679)) (node (lf 127558517031076) (lf 114362363281476) (lf 127558517031076) (lf 127558517031076)) (lf 3449251)) (node (node (lf 1351717) (lf 14227996756) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 8560172030501967134728) (lf 112713566560397) (lf 112713566560397)) (lf 16040706222) (lf 12214255627))) (node (node (node (lf 109960827576454) (lf 123154362876000) (lf 109960827576454) (lf 109960827576454)) (node (lf 105564995960976) (lf 981884781841825846) (lf 105564995960976) (lf 105564995960976)) (node (lf 1761367) (lf 828753601639006240) (lf 1761367) (lf 1761367)) (lf 3482023)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (node (lf 141300197695649) (lf 954875278302806092) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025195727) (lf 855785096081817648) (lf 123710025195727) (lf 123710025195727)) (lf 3457357)) (node (node (lf 6375612447) (lf 119858310889516) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874309) (lf 1117019159479009382) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288199) (lf 122059750096976) (lf 135805324288199) (lf 135805324288199)) (lf 3441023)) (node (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 82472767504396) (lf 7449747535) (lf 7449747535)) (lf 974931) (lf 15435874315)))) (node (node (node (node (lf 1138823) (lf 94565516541963) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 7527172396562072010796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 936849886958714892) (lf 62127843418185) (lf 62127843418185)) (lf 7986798647)) (node (node (lf 95118293049477) (lf 15435874328) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311014) (lf 954868681233039424) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12765561280206010400794) (lf 8781559994178788212768) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3490073)) (node (node (lf 84022336846697872777953286) (lf 7527136358968959959068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 8043744303011894837332) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 909834889216999492) (lf 141302345490593) (lf 141302345490593)) (lf 3277151)) (node (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 828750301493461000) (lf 1663051) (lf 1663051)) (lf 136904835915977) (lf 116557292929048))) (node (node (node (lf 4630814725) (lf 981890277923356683) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 954857686519414828) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 90170020102166) (lf 941365585509941392) (lf 941365585509941392)) (lf 141303956185273)) (node (node (lf 1433739) (lf 1008916274136809496) (lf 1433739) (lf 1433739)) (node (lf 4362575901) (lf 918844282260521032) (lf 4362575901) (lf 4362575901)) (node (lf 6241869853) (lf 127554355527716) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 10671595675) (lf 8486421093999130017820) (lf 10671595675) (lf 10671595675)) (node (lf 14295801989) (lf 1117009263874359380) (lf 14295801989) (lf 14295801989)) (node (lf 15906709731) (lf 1071984267011932264) (lf 15906709731) (lf 15906709731)) (lf 3539307)) (node (node (lf 8265006124671624773776) (lf 116561923440716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 59928820162629) (lf 855785093397463048) (lf 59928820162629) (lf 59928820162629)) (lf 1941677) (lf 954848888546885643))) (node (node (node (lf 1122439) (lf 981902375571374166) (lf 1122439) (lf 1122439)) (node (lf 62126769446959) (lf 1116987273641852972) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 7674755344256643710998) (lf 14698569923) (lf 14698569923)) (lf 210014640652382)) (node (node (lf 3288604689) (lf 1008926169741606936) (lf 3288604689) (lf 3288604689)) (node (lf 1441187619047702576) (lf 9150566955237920948296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8265136760400524181660) (lf 8781587019075087368230) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506497)) (node (node (lf 10478164998020239958028) (lf 1008892085552283676) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7896134315035445444742) (lf 9150593986731289870426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616135) (lf 111063962566726) (lf 61029942616135) (lf 61029942616135)) (lf 3187075)) (node (node (lf 160531650748420) (lf 126458199326806) (lf 160531650748420) (lf 160531650748420)) (node (lf 114912724033677) (lf 8781541966586139164680) (lf 114912724033677) (lf 114912724033677)) (lf 62129856716849) (lf 12886040640))) (node (node (node (lf 221195) (lf 7517061131) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 100063075188790) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 96767761055776) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227913)) (node (node (lf 1237139) (lf 119857237147676) (lf 1237139) (lf 1237139)) (node (lf 1153027620231053472) (lf 8265105227498765598796) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122610245099679) (lf 1071957878195994672) (lf 122610245099679) (lf 122610245099679)) (lf 3342673)) (node (node (lf 6375858207) (lf 11543642156) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 10738376736) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805726941383) (lf 8781695128555888640080) (lf 135805726941383) (lf 135805726941383)) (lf 9059893259)) (node (node (lf 1035927981531652230) (lf 917610) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (lf 13651122103079349665842) (lf 917511))))) (node (node (node (node (node (lf 155653) (lf 16643981323) (lf 155653) (lf 155653)) (node (lf 11745452195) (lf 7896026213243641315372) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 8781370831999322030092) (lf 16040730831) (lf 16040730831)) (lf 991349)) (node (node (lf 1400971) (lf 85769020735512) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503480342) (lf 8265042170506912530496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951430) (lf 12349341728) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 981896876067078220) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 114361021104176) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490133)) (node (node (lf 10671579287) (lf 116560447045686) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 13959602256) (lf 128106595147913) (lf 128106595147913)) (lf 8781695141208057757862) (lf 136348502523915))) (node (node (node (lf 1335435) (lf 963870384875814966) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 900814490990870572) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 108861046964236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577781975)) (node (node (lf 7526974222789667537028) (lf 954857684640038936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622839) (lf 981890278997311552) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 127554087092256) (lf 122610245001371) (lf 122610245001371)) (lf 3391773)) (node (node (lf 819742003734659206) (lf 864776897878818844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747289283) (lf 8265123246295321624660) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 13289062470) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490145)) (node (node (lf 87046200935750735069642768) (lf 12885819456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416439491) (lf 8560009900915381501960) (lf 120410416439491) (lf 120410416439491)) (lf 13355938164705535279146) (lf 126452897726488))) (node (node (node (lf 1155205) (lf 1116998269764829248) (lf 1155205) (lf 1155205)) (node (lf 11879702695) (lf 8486484153190006341676) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 855785094336987158) (lf 5839167571) (lf 5839167571)) (lf 140754200363192)) (node (node (lf 1433759) (lf 954875276826345496) (lf 1433759) (lf 1433759)) (node (lf 11732417495893667069982) (lf 8486457146985404858440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820701) (lf 855785095410728998) (lf 6241820701) (lf 6241820701)) (lf 3178801)) (node (node (lf 10671579283) (lf 8265096193911231774748) (lf 10671579283) (lf 10671579283)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235326117) (lf 127556100358206) (lf 15235326117) (lf 15235326117)) (lf 3457393)) (node (node (lf 11208532131) (lf 13691125836) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 999900281473581064) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584211047) (lf 85769020735499))) (node (node (node (lf 9739988966106397196292) (lf 117655261069323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 8043699250522946633782) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531287651155091538) (lf 130851950936086) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17249018049)) (node (node (lf 11879456909) (lf 126450951569432) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389089) (lf 1035937872975020104) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338127) (lf 96768432144426) (lf 6510338127) (lf 6510338127)) (lf 3162439)) (node (node (lf 10805813389) (lf 1116978477548830748) (lf 10805813389) (lf 10805813389)) (node (lf 1646665) (lf 1117012562409242714) (lf 1646665) (lf 1646665)) (node (lf 65427854647335) (lf 8781587036667273412678) (lf 65427854647335) (lf 65427854647335)) (lf 3441021)) (node (node (lf 1417381) (lf 126458467762266) (lf 1417381) (lf 1417381)) (node (lf 8707800064226900869260) (lf 127552476479496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577312605488510795824) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 954857688062918700) (lf 286739) (lf 286739)) (node (lf 33538393350187) (lf 7379562415175108132908) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 7453250294686092181516) (lf 14966972615) (lf 14966972615)) (lf 8121147495)) (node (node (lf 80999653353768227677749252) (lf 12885426200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 8043699256020504772672) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 7305793446681575456800) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211535)) (node (node (lf 1745053) (lf 7895981168451274506268) (lf 1745053) (lf 1745053)) (node (lf 15235326147) (lf 9150593979034708475980) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348640) (lf 127555160834096) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490135)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035209) (lf 76974940848136) (lf 128107132035209) (lf 128107132035209)) (lf 1908841) (lf 1138712))) (node (node (node (lf 1597603) (lf 100064618741814) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 918828889097732140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573321) (lf 8781559983183671934988) (lf 123709085573321) (lf 123709085573321)) (lf 2039929)) (node (node (lf 81605370723245044590002182) (lf 981884780365135896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819194011) (lf 9150593972437638709312) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253801626) (lf 8560054952304818077732) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 8043681221830785957916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13758963909) (lf 9150566961834990714964) (lf 13758963909) (lf 13758963909)) (node (lf 1859683) (lf 13557497930) (lf 1859683) (lf 1859683)) (lf 3424615)) (node (node (lf 123708011454623) (lf 117661166649416) (lf 123708011454623) (lf 123708011454623)) (node (lf 981896882577490058) (lf 6272640657369000624136) (lf 981896882577490058) (lf 981896882577490058)) (lf 7584194667) (lf 10469212167))) (node (node (node (lf 1613957) (lf 112157300195339) (lf 1613957) (lf 1613957)) (node (lf 12819226795) (lf 1008900881645305900) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1044936278686892054) (lf 14430150867) (lf 14430150867)) (lf 1711431637323710524)) (node (node (lf 1140957193) (lf 981901273039798296) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372703) (lf 8043744296414825070664) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 1071957877524906022) (lf 14832853197) (lf 14832853197)) (lf 3424567)) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 127007083520195) (lf 9150593984532266614870) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906414757) (lf 8560181070686570725444) (lf 15906414757) (lf 15906414757)) (lf 3375481)) (node (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 7305793433487435923464) (lf 130306155323595) (lf 130306155323595)) (lf 7449927759) (lf 11543830572))) (node (node (node (lf 900799099506311300) (lf 119855828041818) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 8486457137089800208438) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916741) (lf 12349292570) (lf 14295916741) (lf 14295916741)) (lf 3195139)) (node (node (lf 14026940553) (lf 94568469331996) (lf 14026940553) (lf 14026940553)) (node (lf 141300197744801) (lf 8043735291414593568844) (lf 141300197744801) (lf 141300197744801)) (node (lf 6376054815) (lf 108863060230186) (lf 6376054815) (lf 6376054815)) (lf 3195211)) (node (node (lf 2214846491) (lf 112161729380396) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 1117015860944126048) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 8781695123058330501190) (lf 135805726957799) (lf 135805726957799)) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 126458870415456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 7231799293808627335180) (lf 5436465227) (lf 5436465227)) (lf 958547) (lf 14630838362)))) (node (node (node (node (lf 1204357) (lf 1008900880973791243) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8560081960708442816524) (lf 1712209) (lf 1712209)) (lf 974935)) (node (node (lf 112709673787525) (lf 14362001432) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 8043735284817523802176) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625001034) (lf 7674737335355692335136) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162391)) (node (node (lf 30238247673875) (lf 819740901605031964) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161633475) (lf 112157703094348) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 891817192172601406) (lf 123710025212113) (lf 123710025212113)) (lf 3473755)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (node (lf 1044945627757707400) (lf 82472499068936) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 66528037642313) (lf 105562176487448))) (node (node (node (lf 4630585349) (lf 954868679756480523) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 130851279847436) (lf 123709085524113) (lf 123709085524113)) (lf 141303956300009)) (node (node (lf 1433745) (lf 918844280247222296) (lf 1433745) (lf 1433745)) (node (lf 1392794) (lf 7896125307828606435400) (lf 1392794) (lf 1392794)) (node (lf 6510321755) (lf 108862657576996) (lf 6510321755) (lf 6510321755)) (lf 3195173)) (node (node (lf 1269787) (lf 7822338307344378200092) (lf 1269787) (lf 1269787)) (node (lf 14295867589) (lf 1035944469642133588) (lf 14295867589) (lf 14295867589)) (node (lf 1859747) (lf 15570763880) (lf 1859747) (lf 1859747)) (lf 3441003)) (node (node (lf 864779649745649808) (lf 13422641224) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388921869) (lf 8781397851398063046664) (lf 44535388921869) (lf 44535388921869)) (lf 7584194605) (lf 819740897712504843))) (node (node (node (lf 188423) (lf 116557293158484) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1035922479812231212) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 107762206408726) (lf 14698602707) (lf 14698602707)) (lf 17181802716)) (node (node (lf 2214731785) (lf 1008923970718318616) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 8265123239698251857992) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 8560199068592405823526) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 10478164998020239958042) (lf 8486484144393913319452) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 118211393151171) (lf 8486511200076538052698) (lf 118211393151171) (lf 118211393151171)) (node (lf 129757540286628) (lf 8560226106682844512324) (lf 129757540286628) (lf 129757540286628)) (lf 3473785)) (node (node (lf 1315075282931302404) (lf 136353669906516) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130305886871693) (lf 7674737322161552801800) (lf 130305886871693) (lf 130305886871693)) (lf 131407076245678) (lf 12885426183))) (node (node (node (lf 109960827576452) (lf 123152416636939) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995944592) (lf 1008906379203444790) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641372183) (lf 91270202834976) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 869299194036617376) (lf 954875278705459276) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195679) (lf 882806693846089776) (lf 123710025195679) (lf 123710025195679)) (lf 3490125)) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1117019159479058534) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 127557308317776) (lf 135805324288167) (lf 135805324288167)) (lf 3473791)) (node (node (lf 819750800901554310) (lf 15435907174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (lf 974899) (lf 1106026)))) (node (node (node (node (lf 1204359) (lf 94567329038380) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 7822320301741961707564) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 12349177868) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 112710479093893) (lf 868376) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974287310998) (lf 954868681635692608) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12765570287405265141786) (lf 114359947362336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522841)) (node (node (lf 84023517438318590189256710) (lf 7822284264148849655836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 936856486981271620) (lf 123709890896033) (lf 123709890896033)) (lf 3318163)) (node (node (lf 53328528744465) (lf 119859653066816) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829979623499) (lf 7231844327605877866504) (lf 58829979623499) (lf 58829979623499)) (lf 16712016073) (lf 117656804573208))) (node (node (node (lf 9463472261) (lf 1008911876090232843) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8043744281021662281772) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 828753600967917590) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140754200477928)) (node (node (lf 1695883) (lf 1035937872303685656) (lf 1695883) (lf 1695883)) (node (lf 4094009373) (lf 9150503904843137646664) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 130852890460196) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 120407194837147) (lf 918820093004709916) (lf 120407194837147) (lf 120407194837147)) (node (lf 7822338331541218279556) (lf 1117009263874408532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638225093) (lf 7674737351848366751806) (lf 15638225093) (lf 15638225093)) (lf 3285391)) (node (node (lf 1008911880453079184) (lf 119860458373196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388872717) (lf 882806691161735176) (lf 44535388872717) (lf 44535388872717)) (lf 15906480301) (lf 963856091224653852))) (node (node (node (lf 1237127) (lf 1008923973335646294) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 9150449851752004452406) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 111060741341206) (lf 14698569875) (lf 14698569875)) (lf 210014640652350)) (node (node (lf 5436088337) (lf 119853881704472) (lf 5436088337) (lf 5436088337)) (node (lf 1441187619047702560) (lf 1008916274808094792) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 122056931524646) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 10805813403) (lf 1008892085954936860) (lf 10805813403) (lf 10805813403)) (node (lf 8486430125394151096454) (lf 1035947768177016922) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616103) (lf 8560199086184591867974) (lf 61029942616103) (lf 61029942616103)) (lf 3219847)) (node (node (lf 11611185315) (lf 14362165334) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323533) (lf 111059801817096) (lf 130306155323533) (lf 130306155323533)) (lf 62129722695729) (lf 13422878792))) (node (node (node (lf 352267) (lf 9329049706) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 1116992771199991862) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 8560081971703559094304) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 1269907) (lf 123155772080156) (lf 1269907) (lf 1269907)) (node (lf 1153027619828400288) (lf 963882477557563468) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1008928926708973774) (lf 104465416306736) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375445)) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 128106595147973) (lf 1071944680097038368) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143297191) (lf 127558247841886) (lf 131407143297191) (lf 131407143297191)) (lf 105562176487435)) (node (node (lf 8486322024707295297670) (lf 16643981418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 84671790792716) (lf 7449862223) (lf 7449862223)) (lf 2023651) (lf 1106032))))) (node (node (node (node (node (lf 286725) (lf 16644137080) (lf 286725) (lf 286725)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 90169349013516) (lf 13893198023) (lf 13893198023)) (lf 958549)) (node (node (lf 1663115) (lf 1116978477548142616) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 900825485704495168) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917328870719638) (lf 999900283084193824) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260685)) (node (node (lf 1286291) (lf 7379472334386467536924) (lf 1286291) (lf 1286291)) (node (lf 13356277955) (lf 981896876469731404) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 8191291214212866113584) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 12819095707) (lf 117659958689846) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035269) (lf 1071971068376105040) (lf 128107132035269) (lf 128107132035269)) (lf 9076843046387410583718) (lf 85770966892568))) (node (node (node (lf 1597579) (lf 981884780365135883) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 7674755338759085572108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16577781943)) (node (node (lf 7527046280383705464964) (lf 94565113888792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136902151184567) (lf 981890279399964736) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 130852622024736) (lf 120410684874907) (lf 120410684874907)) (lf 3440925)) (node (node (lf 963857191810515078) (lf 9150449837458353291292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13758931139) (lf 8486484175180238897236) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005126304) (lf 1044943977549987910) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3514795)) (node (node (lf 87046201075363972919820304) (lf 136352327729216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8043708269824413548682) (lf 8781370829800298774536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13355929156955920744490) (lf 7113736203))) (node (node (node (lf 11074117765) (lf 109958276907019) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 981879283881033772) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 882806692101259286) (lf 6107603027) (lf 6107603027)) (lf 893021)) (node (node (lf 1695903) (lf 1008918473160097816) (lf 1695903) (lf 1695903)) (node (lf 12953575607) (lf 954873079279550536) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 891813892429758502) (lf 6241755165) (lf 6241755165)) (lf 3211569)) (node (node (lf 14698143899) (lf 8486457122796149047324) (lf 14698143899) (lf 14698143899)) (node (lf 98530627489893313900199942) (lf 8486511197877514797142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709701) (lf 130854635290686) (lf 15906709701) (lf 15906709701)) (lf 3482023)) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114897932) (lf 1044936277747367944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584211023) (lf 85769423388683))) (node (node (node (lf 79791760533807327459983364) (lf 1117010364392734806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11216124835161333678096) (lf 8486421108292781178934) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531287650685304900) (lf 8781695096670051434518) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 17248821441)) (node (node (lf 14026940557) (lf 126451354222616) (lf 14026940557) (lf 14026940557)) (node (lf 141300197744825) (lf 109958679838792) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338079) (lf 8560081977201117233194) (lf 6510338079) (lf 6510338079)) (lf 3211591)) (node (node (lf 14832378013) (lf 100067101294636) (lf 14832378013) (lf 14832378013)) (node (lf 44535120453701) (lf 1117012562409291866) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 122059079008326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473789)) (node (node (lf 11611185285) (lf 14630600794) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132620) (lf 130851011411976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577312604388730732592) (lf 14227767307)))) (node (node (node (node (lf 548899) (lf 963864887317676076) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 93467883945996) (lf 16040714439) (lf 16040714439)) (lf 8121147479)) (node (node (lf 81000833945388945089052676) (lf 13422362648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 8265060184905422045248) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 107762877497376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 1745029) (lf 8486276978811053899804) (lf 1745029) (lf 1745029)) (node (lf 13624729795) (lf 1035940071595622476) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600452128) (lf 130853695766576) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359067)) (node (node (lf 14966841503) (lf 12214681654) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249747652) (lf 5682272789415183171592) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 66528037642343) (lf 94567060045848))) (node (node (node (lf 7158066364012550996100) (lf 100063074762763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 918828889500385324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556937) (lf 114358605185036) (lf 123709085556937) (lf 123709085556937)) (lf 1693419988264583272)) (node (node (lf 1187979) (lf 1116992771199516696) (lf 1187979) (lf 1187979)) (node (lf 1556650) (lf 1035933474928508992) (lf 1556650) (lf 1556650)) (node (lf 990912328639266970) (lf 96768029491236) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178785)) (node (node (lf 18143619768329) (lf 8265042150715703230492) (lf 18143619768329) (lf 18143619768329)) (node (lf 112713432342661) (lf 1008922871877861460) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 13960151120) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 123705863938193) (lf 119860189937736) (lf 123705863938193) (lf 123705863938193)) (node (lf 981897982089117834) (lf 828753600028393480) (lf 981897982089117834) (lf 981897982089117834)) (lf 7315742797) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 112159246647372) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 1008900882047959084) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1071957876451164182) (lf 14698586323) (lf 14698586323)) (lf 2105581)) (node (node (lf 2214731789) (lf 116555346771992) (lf 2214731789) (lf 2214731789)) (node (lf 12819292335) (lf 8265105225299742343240) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 107763280150566) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 18143888236557) (lf 963856089278496796) (lf 18143888236557) (lf 18143888236557)) (node (lf 118211393167559) (lf 1035945569153761366) (lf 118211393167559) (lf 118211393167559)) (node (lf 129757943185604) (lf 111063828348996) (lf 129757943185604) (lf 129757943185604)) (lf 3408249)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 7674728314962298044424) (lf 121509793849541) (lf 121509793849541)) (lf 16040902862) (lf 11543085067))) (node (node (node (lf 900799099506311300) (lf 119854284357643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318457409680) (lf 954863184077553718) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804037) (lf 127553684439066) (lf 14832804037) (lf 14832804037)) (lf 3318163)) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (node (lf 106115288670369) (lf 8265096220299510841420) (lf 106115288670369) (lf 106115288670369)) (node (lf 105784551419033653416149022) (lf 111062083518506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244363)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 1117015860944175200) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 130855440597066) (lf 131407277777095) (lf 131407277777095)) (lf 3383707)) (node (node (lf 100617059360931) (lf 15033253984) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 7453160222693544607756) (lf 5436465223) (lf 5436465223)) (lf 958515) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 94565113888779) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 864785693569187884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 882806691430170636) (lf 62127843434569) (lf 62127843434569)) (lf 974903)) (node (node (lf 112710479126669) (lf 14630469656) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 8265096213702441074752) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625000986) (lf 108862389141536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227927)) (node (node (lf 30238650343447) (lf 9150404801462079504412) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 12752191550) (lf 141302345490641) (lf 141302345490641)) (lf 3490139)) (node (node (lf 35736342732825) (lf 112163071557696) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044949476249747592) (lf 5903651732698609958920) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16712016103) (lf 105557411430411))) (node (node (node (lf 2483134469) (lf 963875882433953856) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 828750302432985110) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303956299961)) (node (node (lf 1695889) (lf 954873077803057176) (lf 1695889) (lf 1695889)) (node (lf 12752076954) (lf 8043699260418551283784) (lf 12752076954) (lf 12752076954)) (node (lf 6241869909) (lf 114360215797796) (lf 6241869909) (lf 6241869909)) (lf 3309861)) (node (node (lf 10404098780955983101962) (lf 8043699236229295472668) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 117111747289221) (lf 1035944470044786772) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 15973417070) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 1008894837821505680) (lf 13422690376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928551710789) (lf 828759097586614280) (lf 59928551710789) (lf 59928551710789)) (lf 7315497005) (lf 864776894657298443))) (node (node (node (lf 319495) (lf 116555749425163) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 94565517049900) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 108861718052886) (lf 14430134467) (lf 14430134467)) (lf 7986733119)) (node (node (lf 3288473609) (lf 117654858416152) (lf 3288473609) (lf 3288473609)) (node (lf 35738356260913) (lf 981894677043822664) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 8781559997477323096102) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 981870488190664732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486173379) (lf 1008926170412744794) (lf 127007486173379) (lf 127007486173379)) (node (lf 129757942939812) (lf 122058944790596) (lf 129757942939812) (lf 129757942939812)) (lf 3506553)) (node (node (lf 160531180961796) (lf 119861129461846) (lf 160531180961796) (lf 160531180961796)) (node (lf 121510062301381) (lf 108860778528776) (lf 121510062301381) (lf 121510062301381)) (lf 62129856913489) (lf 12886007872))) (node (node (node (lf 1138699) (lf 123152819290123) (lf 1138699) (lf 1138699)) (node (lf 1515685) (lf 9150593966940080570422) (lf 1515685) (lf 1515685)) (node (lf 12618104422856248672326) (lf 828759099197227040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3383707)) (node (node (lf 3422740499) (lf 116558702215196) (lf 3422740499) (lf 3422740499)) (node (lf 1153027620231119024) (lf 9150539935839179931724) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025162959) (lf 936849889374634032) (lf 123710025162959) (lf 123710025162959)) (lf 3211601)) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 136347495825514) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 130855843250256) (lf 128108608413863) (lf 128108608413863)) (lf 3506559)) (node (node (lf 1035923583015338118) (lf 15435956326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 828747003226963980) (lf 6375989323) (lf 6375989323)) (lf 811091) (lf 868363)))) (node (node (node (node (lf 1335431) (lf 918834388602028086) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 8043681230626878980140) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 7453340366678639755276) (lf 62128917192777) (lf 62128917192777)) (lf 16712130791)) (node (node (lf 112711552835717) (lf 917528) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107986675685179542) (lf 8043744292016778559552) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610379350171) (lf 8560226086891635212320) (lf 122610379350171) (lf 122610379350171)) (lf 3244315)) (node (node (lf 84023517546408279848181766) (lf 8043645193033766928412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97926090784102505085681668) (lf 963886875604074580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345375905) (lf 13154844740) (lf 141302345375905) (lf 141302345375905)) (lf 3375457)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 7305631303900850290696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136355080093896) (lf 119855827861528))) (node (node (node (lf 1122437) (lf 105560230330379) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 963864885371519020) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 91269531746326) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1153058410315186360)) (node (node (lf 1302663) (lf 109958276907032) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 7896161336625625464904) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 8781695104366632828964) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 10537361555) (lf 918820093407363100) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 8486484176279750525014) (lf 1630279) (lf 1630279)) (node (lf 15638225061) (lf 108864402407486) (lf 15638225061) (lf 15638225061)) (lf 3375473)) (node (node (lf 1008911880453062800) (lf 123158993305676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551661581) (lf 891813890416492552) (lf 59928551661581) (lf 59928551661581)) (lf 1957999) (lf 963856087935844363))) (node (node (node (lf 1368199) (lf 1008923970718318603) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 7822320307239519846454) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 114359276273686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 210014640521278)) (node (node (lf 5436219409) (lf 123152416636952) (lf 5436219409) (lf 5436219409)) (node (lf 1441187619047604256) (lf 1008916275210747976) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034775) (lf 127554489745446) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 88521223397517) (lf 9150593952646429409308) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466154191170060422) (lf 1035947768579670106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 8781560015069509140550) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 11611185315) (lf 14362214486) (lf 11611185315) (lf 11611185315)) (node (lf 121509793800333) (lf 114358336749576) (lf 121509793800333) (lf 121509793800333)) (lf 62129454063665) (lf 13422911560))) (node (node (node (lf 614411) (lf 136348502524016) (lf 614411) (lf 614411)) (node (lf 11437260579116744491030) (lf 7527172407557188288576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631447) (lf 8781442900588476366880) (lf 122609976631447) (lf 122609976631447)) (lf 3293449)) (node (node (lf 1728659) (lf 126454307012636) (lf 1728659) (lf 1728659)) (node (lf 1597507) (lf 9150548943038434689100) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973726) (lf 107763951239216) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391829)) (node (node (lf 10805829783) (lf 105565330604086) (lf 10805829783) (lf 10805829783)) (node (lf 110514274869385) (lf 101166881873968) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805189808295) (lf 130856782774366) (lf 135805189808295) (lf 135805189808295)) (lf 117656804573195)) (node (node (lf 1400875) (lf 16643981424) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8191048000041778364428) (lf 14027448523) (lf 14027448523)) (lf 2023635) (lf 917515))))) (node (node (node (node (node (lf 548869) (lf 819749699241558060) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 819749697698054188) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 8560027917512914272268) (lf 14966972619) (lf 14966972619)) (lf 2023543)) (node (node (lf 1155085) (lf 11543085080) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 9150485886046581620800) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1044936279357980704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326221)) (node (node (lf 1745043) (lf 7527046286976412385308) (lf 1745043) (lf 1745043)) (node (lf 13624713411) (lf 9150566957436944203852) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8781587024572645507120) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 14966579355) (lf 119858981978166) (lf 14966579355) (lf 14966579355)) (node (lf 114912455598217) (lf 14899126366) (lf 114912455598217) (lf 114912455598217)) (lf 9076870068535266164902) (lf 1105944))) (node (node (node (lf 1335443) (lf 1008906378532012043) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8043699245025388494892) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 111060070252556) (lf 114912858317001) (lf 114912858317001)) (lf 16577650871)) (node (node (lf 7527046286980976582794) (lf 1116987273641295896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711688377) (lf 9150566950839874437184) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 8781695102167609573408) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473693)) (node (node (lf 963870385950048390) (lf 7527172387765978988572) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14295802051) (lf 981901274113589332) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214564843680) (lf 1071965575314260038) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3539297)) (node (node (lf 87046201075363972919787536) (lf 112163608428616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 927853687049044106) (lf 6272631650169745866760) (lf 927853687049044106) (lf 927853687049044106)) (lf 13355938164155175485482) (lf 9060614168))) (node (node (node (lf 13221601413) (lf 981896874993221643) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 981879284283686956) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 12349259798) (lf 6107619411) (lf 6107619411)) (lf 892989)) (node (node (lf 1695919) (lf 112157702848536) (lf 1695919) (lf 1695919)) (node (lf 12953575599) (lf 954873079682203720) (lf 12953575599) (lf 12953575599)) (node (lf 15101305051) (lf 12349390886) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 14698111123) (lf 954848890023739420) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 1008923971389489238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709669) (lf 7674737355146901635140) (lf 15906709669) (lf 15906709669)) (lf 3359091)) (node (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 1071957875511640072) (lf 114912724082885) (lf 114912724082885)) (lf 7584210991) (lf 1116978478823964700))) (node (node (node (lf 9740205138888510980100) (lf 1008926169741606923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 9150503894947532996662) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287651155091524) (lf 93468823470106) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 141303889002688)) (node (node (lf 10805715081) (lf 7517061144) (lf 10805715081) (lf 10805715081)) (node (lf 106115691323553) (lf 1117002666804592712) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376087639) (lf 12349423658) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 14832345229) (lf 105564659515436) (lf 14832345229) (lf 14832345229)) (node (lf 57729259987013) (lf 1035951067114553440) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 127556637229126) (lf 131407277777123) (lf 131407277777123)) (lf 3506557)) (node (node (lf 1351813) (lf 14630649946) (lf 1351813) (lf 1351813)) (node (lf 8707854107422429315212) (lf 8781695088973470040072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965) (lf 14362001415)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864884028997643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8560054939110678544396) (lf 16040845519) (lf 16040845519)) (lf 8121147447)) (node (node (lf 81000834017446539126980612) (lf 13690830872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 918839884616663104) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 8560172043696106668064) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 116558702723204) (lf 774704904928591900) (lf 116558702723204) (lf 116558702723204)) (node (lf 14161600707) (lf 1035940071998275660) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 8560289146082511536176) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391835)) (node (node (lf 1318945) (lf 12214730806) (lf 1318945) (lf 1318945)) (node (lf 936859236700815496) (lf 5903633718300100444168) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129454243913) (lf 94560952975371))) (node (node (node (lf 872488965) (lf 1116992772206690358) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 9150503889449974857772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 122055186694156) (lf 114912724066449) (lf 114912724066449)) (lf 1693419988264583272)) (node (node (lf 1187975) (lf 105560230330392) (lf 1187975) (lf 1187975)) (node (lf 1556634) (lf 1116998268758130752) (lf 1556634) (lf 1556634)) (node (lf 999919527894007962) (lf 8560081973902582349860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)) (node (node (lf 153933775577110) (lf 900805694897848348) (lf 153933775577110) (lf 153933775577110)) (node (lf 14295834821) (lf 1008922872280514644) (lf 14295834821) (lf 14295834821)) (node (lf 1892579) (lf 1044949475108126800) (lf 1892579) (lf 1892579)) (lf 3359083)) (node (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679437) (lf 7305658325498614562824) (lf 1679437) (lf 1679437)) (lf 7315742765) (lf 10469212171))) (node (node (node (lf 1105927) (lf 112157702848523) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 9150593961442522431532) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 7453367393773962166294) (lf 14295916739) (lf 14295916739)) (lf 2105565)) (node (node (lf 3288473613) (lf 116555749425176) (lf 3288473613) (lf 3288473613)) (node (lf 12819292319) (lf 963880278936961096) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 7453376409769309945894) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 33537319477275) (lf 9150548916650155622428) (lf 33537319477275) (lf 33537319477275)) (node (lf 127007486189767) (lf 117655261233238) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757943185572) (lf 8781560013969997512772) (lf 129757943185572) (lf 129757943185572)) (lf 3424633)) (node (node (lf 1017906985415508131) (lf 14227947604) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 130305886871749) (lf 107761266884616) (lf 130305886871749) (lf 130305886871749)) (lf 16040902830) (lf 12214919222))) (node (node (node (lf 109960357789828) (lf 1117012563415990362) (lf 109960357789828) (lf 109960357789828)) (node (lf 864788446912544912) (lf 9150548930943806783542) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574963908) (lf 90170691190816) (lf 120960574963908) (lf 120960574963908)) (lf 3449251)) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (node (lf 141300197695665) (lf 8486457149184428113996) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195735) (lf 8781559999676346351658) (lf 123710025195735) (lf 123710025195735)) (lf 3375437)) (node (node (lf 4228128799) (lf 117659287601196) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 126451354255462) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 8781695125257353756746) (lf 131407277777063) (lf 131407277777063)) (lf 3408255)) (node (node (lf 127005875298467) (lf 15033303136) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 7674521151578461880332) (lf 6376005711) (lf 6376005711)) (lf 974947) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 94567328989228) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 864785693971841068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 909828289194442764) (lf 53331750395977) (lf 53331750395977)) (lf 7986798679)) (node (node (lf 112711552868493) (lf 15033171992) (lf 112711552868493) (lf 112711552868493)) (node (lf 855785096552431766) (lf 8486457142587358347328) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765570287955624935450) (lf 8560181050895361425440) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293463)) (node (node (lf 47832447000599) (lf 7379562406379015110684) (lf 47832447000599) (lf 47832447000599)) (node (lf 8338874188302428700867) (lf 1117004865827897420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 1071961177267748926) (lf 123710025113761) (lf 123710025113761)) (lf 3539291)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044949476249731208) (lf 84671522357256) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15638257865) (lf 112159246352408))) (node (node (node (lf 4630618117) (lf 981890280943468608) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 954857686116761644) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 87970996813846) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136905775456441)) (node (node (lf 1302667) (lf 981894675969933336) (lf 1302667) (lf 1302667)) (node (lf 4362575917) (lf 8265060189303468556360) (lf 4362575917) (lf 4362575917)) (node (lf 6241869901) (lf 122056797306916) (lf 6241869901) (lf 6241869901)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 8265060165114212745244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931077) (lf 116555749605460) (lf 13758931077) (lf 13758931077)) (node (lf 15504007331) (lf 1071978769453793374) (lf 15504007331) (lf 15504007331)) (lf 3506539)) (node (node (lf 1008911880453079196) (lf 136352864600136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 42336231399437) (lf 96766150443016) (lf 42336231399437) (lf 42336231399437)) (lf 1941709) (lf 918820090991050763))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 1116987273641803820) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 8560181045397803286550) (lf 14430134419) (lf 14430134419)) (lf 7449862207)) (node (node (lf 5435957257) (lf 1117010363385823256) (lf 5435957257) (lf 5435957257)) (node (lf 35738356162593) (lf 981894677446475848) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 114360350015526) (lf 14832738461) (lf 14832738461)) (lf 3473729)) (node (node (lf 10478164998020038606860) (lf 9150566931048665137180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127008023044291) (lf 1008926170815397978) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 1315075282931302404) (lf 123159664394326) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130306155323589) (lf 8560181037701221892104) (lf 130306155323589) (lf 130306155323589)) (lf 62129856913457) (lf 12885426187))) (node (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 1507492) (lf 1035927976967716918) (lf 1507492) (lf 1507492)) (node (lf 12618104422856248672278) (lf 7674638256163890004000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761)) (node (node (lf 5570224147) (lf 117658213859356) (lf 5570224147) (lf 5570224147)) (node (lf 1153027620231119008) (lf 8043744298613848326220) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025162911) (lf 12349472816) (lf 123710025162911) (lf 123710025162911)) (lf 3244369)) (node (node (lf 6375596055) (lf 11543593004) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 10067288086) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 8560289163674697580624) (lf 127008828350631) (lf 127008828350631)) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 136354877866086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 7010456379322219577356) (lf 6375989319) (lf 6375989319)) (lf 679987) (lf 1138794)))) (node (node (node (node (lf 1597575) (lf 918834384642424843) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 8265042159511796252716) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192721) (lf 104463000387596) (lf 62128917192721) (lf 62128917192721)) (lf 16712130775)) (node (node (lf 112711552966797) (lf 16643981336) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 8265123235300205346880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733373595) (lf 8781587015776552484896) (lf 121510733373595) (lf 121510733373595)) (lf 3277083)) (node (node (lf 118209782145171) (lf 8486367050803601473564) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853827) (lf 963886876006727764) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 1044942878038360132) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408225)) (node (node (lf 53330676293649) (lf 126456722931776) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410416455883) (lf 7674566185375712411656) (lf 120410416455883) (lf 120410416455883)) (lf 13355938164705535475786) (lf 123154362794008))) (node (node (node (lf 11074084997) (lf 105562176880704) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 9150548925446248644652) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 828759098526138390) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140754200477880)) (node (node (lf 1433735) (lf 109958679560216) (lf 1433735) (lf 1433735)) (node (lf 4362592311) (lf 8043735289215570313288) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 96768163708966) (lf 6510321693) (lf 6510321693)) (lf 3391789)) (node (node (lf 120407060603027) (lf 9150503880653881835548) (lf 120407060603027) (lf 120407060603027)) (node (lf 56629748359235) (lf 981902373625217110) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906660549) (lf 8191246185913173721150) (lf 15906660549) (lf 15906660549)) (lf 3408241)) (node (node (lf 1335331) (lf 126457528238156) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 936849886690279432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856929895) (lf 981870486713761803))) (node (node (node (lf 1630343) (lf 117654858416139) (lf 1630343) (lf 1630343)) (node (lf 62126769446929) (lf 7896107283534492270646) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 122055857782806) (lf 1744981) (lf 1744981)) (lf 210014103650366)) (node (node (lf 9731940489) (lf 123152819290136) (lf 9731940489) (lf 9731940489)) (node (lf 1441187618913386528) (lf 9150593976835685220424) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338139) (lf 130853024677926) (lf 6510338139) (lf 6510338139)) (lf 3227973)) (node (node (lf 10537361549) (lf 1035913683719208988) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489772093574) (lf 9150621008329054142554) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 56631493189671) (lf 114362497499206) (lf 56631493189671) (lf 56631493189671)) (lf 3391869)) (node (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 8560226073697495678984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577312605488510992464) (lf 13691314252))) (node (node (node (lf 1155211) (lf 10469212184) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 7822320312737077985344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 855785095008075808) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 10403111059) (lf 10469851164) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 8265123241897275113548) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 108863462883376) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424597)) (node (node (lf 12819112095) (lf 109963377180726) (lf 12819112095) (lf 12819112095)) (node (lf 128107132035271) (lf 122058139672670) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394310) (lf 130857453863016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 123154362793995)) (node (node (lf 11745468587) (lf 7527091331768779194412) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 8781343810401557757964) (lf 14027448519) (lf 14027448519)) (lf 1859795) (lf 1138800))))))
set_option maxRecDepth 524288 in
private def p25967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49602d812480db01640364d95810236520a4c08102910d7602f835c86bf017c1af435980be0d626eec30d1bb907ee02e81fa834306840314ec182fa398e02d8e629d7f199c32946c18e8a1b0275ec3db1b853aee070807f014602840da8eb3036536a63328da89d73016c0be81229d6f16ec1154eb58c3e18ea759c6651b550d8602f83609d6313fc2808ded88a612b2366c71b0d99374e04081870dc91d2602c803f00d91a3e2c78e0081571a3c05540698076016403446eb807e374a373c03f1bd91b960788401019119fe33f808e80e7010403946e38dc619da34ac6e50d1b1d6c37546898106090406443a9810a0ea208dc0ab0d2a046a003c0ab0d121a343ac87490cee1b9c032800706890eb604283ac9d5f27d42e489f888430dcc2104ead816a031c1364eab881e3a92398c7310ec23aa63b786589d4f10042814ea584a21742751c27b00153a8605a82709d3f19fc0454e9d8812174274dc24d0ba13a6605880c304d93a5e19285529d2b1a240554e619cae07aa34bc0510d2d1af606280c30ba11a5e0188062823304b406982350017014408c871b0d7a07a400580051cc10466028867d0d2e0462749c0b1018609c2732c00f0156399433546df8e921b7a361c0f90d8519fe33f80aa8d171a2c05546af9d160b7a0d0c6af03413a4633c86829d1f12cc22384dd09293a163018e8481cf016401e80e69cff016473f4e8d85420a6a37cc0ed04e11b1637c86cf0d0d089603f80e3044a1b12745c74f0da918be3178e898c961d343b0875e9ceb02c405e8e748c63180c22284b50c6119ce33987029d0f10fc2854e858c1218ba741c76f0e1f1d84387474f8ea21d3a348c69101553a0638587250ee91bf63b086fc9cff03a473a4e7d835e0be273dc61309c21972728c2fb01c2394273cc4030ba139de20180c88cdb037c3364e5984a61742361c05b0312396235dc7490d751abe35786798e9219e2034c0df00d1098e36182629b6319743b5c64b1b621daa362c04501411ade0d782fa8cff1a243ac867e8cdb01fc01d80a08cd31adc35e86690cda19dc37486c49cd71a3405546c59cd6019a340c6bd0e361ba208cc06300060462130c08b04c21a043ad86c49ceb00f40344e73810a39c61fe80c89cdf1a540554e6d8b82227234ac6950e921a32735c007068d394603f81631ca11a4e3ac86929ca7014c01880d3025a018c0558e530ced1a7e39d869e9cd305cc08c4e678eb21ada371c7590dc539963ad868a83471ab40d14e6381f2048a730c11900c61a4c3ac86769cbf19b435e4e5d8ede396e3b087309cb30a1c0914e578d7a02ac33686909cab0984361c0ab0d86394e3ac86889ca3010c0504e4f92f216344ba4e4d80ba093c0e181f280df01640374e4b80ba093c0e181f49c931dcc3a1c5e10ce319c43a14e4786da1592722c6090cb6366c316406b808201aa073c0e700d1390e20983de9b3f18246cf4e41883a164c6ff4e3f865238f626a846e8397072c3004e3b8b3218ea318c4630e0618c4339c6730ea938e625f81970a15025604a83e88ceb1d2c33a876b1c6f182432e4e358c420a8c31f4e338c42198c152863e9c631c8c3398e2f8db20b6a716c64905b538ae0e3802c8e43142c30284430e421bfc2314e298da219d43b58e278c2a1972712c6d10d931db43644e23831a0b42710c5091c3f1bf43b0871e9c3b031c1684e1b8c0618c270cc4cb0ca5385e08b82808dff1d4437f470d8e1a1db43504e1581de0bea34cc6730d31384e37d8e118eda1c32337c66f0d960a02707c6fb0e0f1db43834e0d89ae02540d681689c17186c704c11708ed381e12482049c0b13542db833307bd380e330863a9c0319642ef876b0eda1cf26ffc62d1bfb142421fc74f0ea21c8221ac435016a10fa6fdc54d1bf31944237427f8c2a0afc13f4df78c0a110c2304df5802600a419d4df3838a0aca6f8c2af056637be04181c5049608126f6c05901d201a26f5c085080a0c341d64de997ba0dac5ea4de78cc2190a6f2c0b1016a13fa6f1c0b5018a06d26f0c5690ae218026efc0bb018200b20e3c1c70c011216311848500be10141ad4ddd80be10141ac4ddb8c3e0e1a6ecc0fd08b9375e2fd85ff090d375633186429ba7039c6e8c05900d1373e07c810e9b9b13441f441bd815e02f40dc41b7837a02c40db4dcb8b76194a6e4c517080210f26e3c271018606e26e2c0ed05da09c2245c48b0bfa12126e1c51d0a36194a6e0c5150a26194a6dfc401087a02c427f44fd890e121431184fb87fe017c1bc830506b50e1e27e80c509f50e061ff838080d70164075838700d50e061c0843c9b7b115422b8db904ed36ee32582d90ebe1d843694db983ce077c0164db78b7636d626b86529b6712dc1cd85ad0926192c3868db18eda1d726d7c5ad0736168a10ac2151b5b192c36087450ec936ae2dd8da989a2194a6d3c5fd0306061414d4da5896e0e6c24c4da3896612526d0c42b086603226cfc62f1b3b196c6cdc74b1b331db43b54d978c0618343184d95820605226c9c5ff0bfa16142bf825103e53646301860f0c61363e54d82b71471248e15c82bb142d244649182b7122136362278451005936266c48d8b8b5e27e26c4c1e312f1361e2d9825b0bc907ee0e4824903f5361625984dd088e124a6c1c25b0b660852316c6030c59360620c841d1615) (q (ReplayFast.packedGroup 6 0x3c3c3354fe7817602dc04280811bda14042554fe584da0be27f1c4d3035e05a27f0c66b1fbf1d3c7934fdd8736167a7edc39b09253f6622284629faf021404084c91fad385e30d8e169faf113425645678ace18027eac7470ce2177a3a1c7430e8d3f4e0f1822e9fa33c8c2d0487b8ed6196a40dc7470ce2178a40bc81b10f616cc40b481b8b5616bc40d466f8cde1dc27e7c5b10ec5089e113826c9f9b10f41f24fcb89be12526f6c085010237b27e4c67308c5008601080b702453ca6794866a9ebf3d7c230462f8c0618ba7e3c249039207d27e2c24317113f0e02380a49f8316bc2e487250ede3eea7dfc1cd0c013ef630081cd05652e260e181f481b303c421d40cf819e03645c44fbb8c22196a7dcc0ed02fe03227dbcd1d06e634b27dac3ff08713ece22284949f630adc16d4faf88aa120418886009f5b0d24016428380b60a0a7d5c4531e713ea63018e899b220adc7444fa7856e096c6dd4fa58bc23e8e338875280cb01941a245f39d061252141c05f091509f613e85f305051a1634f868501193a460b980f30269022e748808a9f431c8c3b14f9f8106092c0644f9d849e07ca08dc05302353e6e026802c9f3314d47cbc6250c0109962ec82649f2b060c07f812a9ed3102c1af4e6f880a3da208ec16d1cde04727c9c4c5057602241e28f0902ad3e462d08f8f857a07f415642738e2a1dd4389872d0b82167c2f7865884d709cc059826a9f1b0bdc0b286529f170b1415646e58dca0bea7c4c6491f0a138437d8f879b321962788c64909c23dfc39082bd1e211b9637285288e4319243904f858886118a7bfc4431efd3e0e2858f818e461dd27bfce7b08c61bfc3b84f7d8cc6194a7bdc4cf08dd3de630486309eef114c2544f758b82196a7b9c46f1ee317fc2a64f6f889a38fa7b6c24b05a13dae226846e9ed30c341ad4f679ebe119a7b2c7470ce217927b1c0e501493d8631d85fb0a9d3d7e38187629ebb19843294f5b89be3d66259850a9eaf0504159449b89ce126a2d1c5ab0b453d56313848c9ea7199428f4281857e0a027a8c6ff08c13d3e3a3872d0b493d362ff854f0a9a0134184833a9e970ccc2a94f4989b612a22d1c5c10b453d1e33281af05ed3d1615e82ae9e87133479c4f418d521d8a79fc6e10ddd3cf637e84e11e771c7c2844f39828212a279bc32f1bf53cd6299802c9e67137c24b4f318e063cbe3aa8e1a9e5b1114795c7111e531bfc2314f278c12386a1e0c41b0b620f02792c5330a6200b278ac4bf1e293c8e370875c9e43104c2844f1f889a129a785c4b51e153a2e74582da9e3b06b40d480c8842f096c10b4f1b838a081278bc07d00ee3c5a78cc74f0e653c5e20d83c09e2b01e403b82b903320552789cf0f0e213c460c782f69e1f1d3c70d4f0d8cca194a785c44509313c2637886a69e0f01fc07080c89e0b132c25646e3808e028a1a3c3470dc60142781c0cf076e00dc33f40658dc60192780c36919f93bfe2dd83e69dfb12846ca4efb816a02cc2e845278a4e193c2904ef98306048a77bc453098e13bc2534ef584da031c21c4ef382fe06ea778c18d0a013bbe188830f0c013bb6185833a9dd70ffc1ad4ee9889611ba773c2ef0ca53b9607882709dc7102c1b04ee181c609c276fc517037538960c581228d27389416c41a38d26068a76ec0c303653b6e07684389db313543294ed7848a09c276ac2c901911b96122818d0dc93b4e2258e3e9da300bc0a681a09d9f13043254ecd896e36ea765c0eb1ba13b261ff83588eb703843ad4ec7860a0cea762c6dd03453af618283609d7700fc6e84e9587fe0d82734c1891cc5398636d864a9ca716dc6da4dc781ca0f640524d838c96248e36d82da86170c2c18486009223094c168476d807a37423b4c7630e4614223b3c23504c3033c01a821304c11d9607784368ec31d44092475f825a39a23adc43d1d7a10e23acc04302c63aea3a8c62705311a06340834684c301dc130467f80ee19fa3a2c0551cc119a602b86688e7705b47294485890a121a210c0d7084104660768dc680cf05b408c405180a2019a031c05100c501960288064826b01e409a41e980aa07a2047c077011d04de03c8136868f015c1a3408b80ee022a1a2c057068907ae02a81ea823b014c08e439d80fa0e72046c07701191196302846488cf181423344638c0a118a230c60508c11cd649189108e5f0adc6c1472b8ea21caa384c7510e111b2e3a886ca8e4b1d843af46bf8ec21afa351c7610d451b763ac8e948db71b7436d46ab8dba1aaa34dc6dd0d351c8e39287228e2b1c9438a470b8e4a1c2a381c7250e051bce39286f28d531c94354472d8e8a1cd238dc7450e591bc63a286f08bf31db42fc46e18eda1cba367c6cf0dc11ad638d86b48e331cec38c46b18e761ac2007c75b001d1ace3ad86b28c971da432547638ece192a3afc75f0c951d763ae864a8e8f1d94325466b8ec6192a2fcc7470bf1003e335800e8343034c02881a09cd303cc0298e689d87187c31f4e078106381a1c0c0eb070137260778dc8874b02141d240a980fe02a2052c07f014907ce02e81f2874f02141d343ab810a0eaa0fbc05d03ed07d602e81f483f301740fc4205810608121adc05f06b5048e02d81228253016c094412b80b604aa038c05900e1028e03f80a2814301fc05040a780fe029a093c05b024d) (ReplayFast.packedGroup 6 0x16ec1ed83f3040a30843418ce8834f0dbc1b4836d1ae62e9c6a840f78bf200e420a80f700be1a2c1b18d5f06e635241a08ba681ef00e402d805f18aa17e428a8517192a04b40698d2301ee069c34b85c4834f016c02f8c550a2e32540b6812d01a6017466880bf017a19ec35881a705a63b9467f806705ae09e41688d3c8f0303040578fd88ef7372c1364683805e3e1a28ec25b0f19145602f8d64882b199420a851500be412467f45158cca02fc1b6851d0a2a4124681451d9a1235c220ac363018202bc02e805b009e035420a836d06d21a0c3bd8d311aaa35c462f82750a3a10e465b8ca1075e0f64018816d011e30ba3bdc665017e02f402d85190a2a326c62e806704f209ec1688d408d07336c28a8cd6882b017c691884d082a017c2e2c275196510562e286610cca017c20a8853038208d406a80670d061cec3c187810b263a146cd8e268b8b017c02d8c54882b1984332841517021dec41f88430b2617125c0c05f10a7359428c8c948ef7199405f80bd00be016c16b877b05a209e40338c548ef734ec28a8d3e8b8b20fc4218e850c12171442944158cc2199402f837720be0fc420a8b810a3220fc43e8c9505ae367a01cc5f900be016401c8bd50466017c02c8de920b20d8c5ee8be306ca0fb45e7834104ea2ea43bd8ba78a8a194a3bdc05d00b22ec40e0805b172602fc05e804f0cca198428c904917422edc0b680db046a1a0c5e482d104f207a435d8e6b0f061e042ec8e448d0708d40b6804f04f60b5c0f4877b1cad19fe33a8e848683007c008846d09a20cea119c059178100e602c8bc106c6030405784390bf241646e08038811f08d40e082130cfe023c1a086830d7607aa01cc275075e145c28a851306c602fc057805f00b60164027801d17aa2e4c5d08ba9179e05b401c8653179a16ec1ed8bdb04da08145c583f3176e08cc0668ba70cfd08ce02e8059046a08cc5d54dc187ae17e46e09058974f08341098ba69fb30f5c21c4f87841a19fa733c141055d30b625a8fd8979b030405783cb0871244631688539f0e1d2a3b3c0bd015e017c0da81bb0296058c16987671845213602f805d19a11a2e6af83771acd17e607b87ec8b0f1bf4233456386c640f207bc50501ed06861b38bcc81ef06841b180c1015e10f407b455f8a5e153a089c4d50225143e2ff85fb0911044e00d80111b6a043a07bc84d00b22f7207ac59d0a5e154a007c235009e1a2c3488745001e397c2b1855f01ea03dc0f485f902261d2c31687a88343161c2c58853109a0d8c6168e850eaa1c8c2878509097e09d40d0423b84763a8a0d0c0d3018202fc057805d00b610f462e8cd7196a04b40b680310382018c0d0867705a6399c48882711a05244602e8cd700b6317411a806703d609e44884c2da0a62002130c05d19ae08d402d8c5d017a02bc0968c9b036a06ec0a5816305a609846164587909a0d8c06080af00be161c21e8d5e8b0f0dbc4268363018202bc21e8d728b07161c2fd858290a721341b180c1015e214a82dcc47025a320a429c43d1a59213602f88531a4641a420b841d20b6417405e80af036a06ec0b282f10ca616dc426506d8c12196208ec27b04760472835c4a309fd41a602f885320cf01645ea50638b76027c1f44853883a414c1b5836510fa3a143a686fd20c6214c832c4bb08cd418e20e8417109a0d941b6805906662f3a800c2e303753996181839c868f1bf438f81158976142a006c61b088640042324005801a00141a34113822a044c73250618b72194a3cfd05d0f3d417e02f805917c20db46b2505d80be016c1b68c55025a32523cfc79f20b710743d350578c420a8c8214911817a017c02d8c5d1abe09ec2b08d41122235d2829d05320ad31be61c8ba9025a31ba82bd057054e016c62f9059017a02bc0dd8ca1025a1e1a684cee51a11416602c8be0a0ab016c02f9054a0af414c698505589161fa2829c0c1017a017c02d850109fe187c2298488990b04b46425051857e389c827c2d9209b1b6c3bb504b87aa194a824c0bf015e09c2823c7870fd2045c3e7504583c609da821c05d00b60a72820c5b90aa940fe2978584a07b0304057843c8e8b08d43a246698cd207aa376c1c101bf08f40f5403b8076037a36fc3eb07620e7418e86df0dd940ee6ef835aa07310341ad5037818a02d40dd5035860e0e92029c05302ee1a42819c2e3055940c622a902f862a180206fc0df00d93a2e7458e84a05b1bfc36a502b8a3e0a0c6d045259e3a1492814c72d0e251c363868154a04f182c31650258b6a0efa811c44b2043189c3004e9587263a541cb501f807a01ba292c4d30a4940760bf8f9ea03716ac26f901b0bea17c4398859ea037137c2d5827320213dfe25d8f7ea02f0aec80b50198ca205a402180a49ffb14bc7fe50178b6a022480ac7470de20f12809c6270905404625984df0925403e2df852d0b3d40362dd809f0459402e19083310059402615f8fb0a00f011c054500584aa1782801c61d0cc618f2800c6fb0e0e11da7ffc4c31f093ff62cb854c98a310642ef4bef810a020426684aa97d731445f783b117d531461d983b718a13b460b58ed09ff702ec056843c9ff33e842854ff784da0bea7fac42d0a513fce6cc865a9fe313047f44fef89ae0f927f6c7250e9a3a127f5c07f01063f4e2dc8fd29fc701fc0408fe29fd3))) (q (q (ReplayFast.packedGroup 6 0x120a78bc5c316652b8e2e085c915c52d9e2e085c916cd3c0e2e085c916692c6626f84e116313c0630f90309dfb1114808447588c211d41b285089df300b4345c4570c01069e0d3868a9c2711147098f0a9db7366473d4e139c2611825a2c4e716893a8e22b811f1ea93a7e7db8bc09cd7384438e4e5f9e62119a72bc0c3037510fe21f8e848ceb19d470d4e07868615926f4c52d0b92169a6e1c1c50aa5370673d8f810229367e3be8ae49b0b10b428f4d658b3216026acc32b0aa535562e08e449a9b10bc6a5c32d07d1351e2d185c10e5a1dcc32d4d41866e34fe0f285529a7b1d3c7424d3b8b863eea684c1990a2933fe2d185ab1e4533ae120827099d33c642d14cdb8332054a131c0dd04c5333637085a28dbf131480b41a381a6068a180c3010dbd099606e82649943184c7c4477f8b6a3e4a1a0c4130efd06861b781a0823b04741a04c5f8b82406a139c5ab04e531561228fb88937111c24d4c5389663cca61ec5b11e2d21862668860906b132441a439d87d60e7233dc1870cf530e626b9062986f05f40924c2f8b56403a067c0d5019d308e15f8e26984312ec7c24bcd899a3eaa5d5c0ff1df12e063308ec295c3061c77e43d387a6088c45dc85b11760292488c3a9074e0c4c79c48bb802a005c10280c7074d00162b0800490c30504255485b816602d4102802b074d214e20d8508909b01f442f8d8510d1210e12a82f8907f01e403e8441089a1264433483582821d12032c1c303e500268098ec0800f090c0fc4001800e000400480648f3f070c0fb46699e32386a053c0e5014d001600286688f1b12d43c64793946e16cc59b478d8986130449a478381e203b429347818c4e18941ae477f86da08ea3bec5c30b822b823bdc6250a5e15fa3b3c9b70b1a26c23afc8c10b1a22ea0d3c1a71bd11d6e07482708d172f8c0d3c1a70d15018e01780628e8b1134254473b8c020c2c358c53700591a5e30489108d070c14764439d86020ec41ce408b8392381a031c0cb0116018a0d1c173025a068c3af467b880e41aa2e7c18905a117362e680c70b9d07a60e081e903aa1acc35c4677808e02822e2c1b51e1a06ca06fc56101bd141e2838e848ac712d4290c44508c1141e3a684b5088a141a28ec6591b36386a28acfa10a21141e37e8460891b1174300443785be144439186d8882b016c62343f5857a19fa19fc25b056e0b7a11dc23b06e60dd46b0423b9a8e0ddc6a5417582ea08ea137c60d08ea1c2c797426180be01641308bcb17a60dc45eb426183422f441b28bde8467017c02e86230b0906861b581a082273a147d185de81ef09ec033408f8a5e1532030c6731d09014e02f805b0bfe17ec24640398b860afc7dd400f86d23472005c00b00360044007800b0ca20d8c01c80c1015e10dc32781128073002c01c805f00a601840478d5f192a141c3f6408f80a6018426d828300b610541b6851518b9018605e80af02ca06d2029c01b0022003e26984cf021d002e01c84db0506017402d805901ee002c119800f04de0fdc5db8bdd17262ec406e823508e61df413a80531752397c0e081e904f209ec5e480610cee147a030c0bd015e400420a400f8466003c02f884d09b6016c6af8cff18aa035c1f7823502ee09d4659803100c21d9c64a85070efe1cea030c0bd015e017c027851f0a4219940d9814b02c6308c03b82131d3d003e11984db0506017402d83f7034e0dbc1b68cd718ba2e0c681827502ee11cc06a811b196a1df403081c104c21d1428f833f0c72003a005c0f700720d8c06080af00b6013c34186970ac6002c1b4836f07ea14746208c5301aa1e0413a8dc3187210e461b8031075e0f640b8808f17e1147601c867b00150fd626d8283018202bc02e805b187a333466e847307e9002e02f805d19a2017c02d8c5501ee017c0058cfe87eb10e42e28860801700e40bb86830ac60d8c06080bf015e017c027801d046a002c0968c951b861e046a4875b179a10e477f8c231ab20fd41028f03041a33aa005c2350d06035401c81770d2e158c26d800b1d4609e41b1805f1a7a19dc291865305c61e4c06080af087216ec28e87a68cef02fc05e866505a1046e1fb804f02ee11cc3be800381aa08d436e811b0cee000c031469780be00e426d828300b6348c28a8c468d0700e402f805917aa016c5c9867b88e617e626d90548b8b104c3c0827507b208c440686530b1618e43328865106a361c7d18e848a2b11cc3f440f78072016407b8bc104660d8c06080af00be10f4691823309b60a0c1b1805b06d2311c68e84730f02370c82d879a8467017c1198d2306da34b207bc03901ee0bbc82443419a920dd46b3411d86d20dbc6ab40f789b60d8c07b852320920d8c81e82e10682047420ac4db0506016c02c8ba117ba2e4c283847310b504761fb84db0506017402d804f06da326c66b8c5d1a82034c09684730efa04721a0c363207a017c137879f1abd09be02f9066834f0db41b78d7281ef194c06080bf017a02bc17681bb0a3e3b6c2dd826e80730d8c05f85f90072105407b836d06d20d040d385151a5a3714294451586c60db41b48341082a030405f80af0ef610e21a0c3411aaa144c6a841a7807203dc2fc8415034e0da41b180c1017e02bc02e805b009e007432987811aaa314c6668f010a2e2f3406a8235191a10e46a6816d075e) (ReplayFast.packedGroup 6 0x1b84392873f228e3c0c59a8a9722e7096c2f0516f86621542896c62121924514015912d0c9a3ad2560c43504d628cc5768b2f158245bc20c8d06a2e325cc8b7c25b133945b62ca852f011e153c7a6900b06a2070c2c2516b8b9a33e27c8c73f0e7a396c6cc86590cbe17bc7c851698e7e1cf472d8d990b463e3c8725167a1d605a480c80b5056622ec75851658b82185432c4ea98e4a3aa28b1c4530c4e443a8b0c4bb0ed1457e20383a69b870acc157824b1b85457618d8df6a1df114c8774fa38b82096c7d24f93a1e63e8c7c950738a5e41ca8adc25103e519a633485a0942328448a38aa0a2b3289c8a38b00a2af071476651558a5e1542839c35120e5451e7e085c90a5a3e4284bd097228d1bc612082f8877f11141cd831b082e11841df86f10e01454e1b885089bfb37f470d5151a2a216d42d68a36a2a32bc42d78a249b4711146d1514f8736384a8a6c4451b49452e2e085de9b87370c1029149802a00ac19d5147a28e12f42598aeaa28f2bb425b8b22a28b44dc6f8854ea28714bc7cb5141956212f456050fda1fa16b42d78a269f9711147e5513fa27e16b42d78a28a27f2c242da8a4aa23314cc29891188f271e4c2d585af1471427615b909ca27b16cc317513b89ae16dc00b809b22730cdc82e50d7a1ae2cda030c06108c9014e09e81390282020429985311bbe014c88c44fd9d8213f289bc533219144d614290cea2670e7c1ef5131880e1402897c25b1ec93f3603f8085015a02ec7e64e13896a384a7d5cfab223944b6013845d221d447688e9118a257020401190c8a253311c6638bc119ee320c07b8d14a01f02bc8075127a1060b1409c8125052d403e060900f087a0f7a81ece8f09ba40f2892c52d0b7e16827f4c6031fd1448e25985091cd6125a890c64d0a99014e27f8052a23f0e6c808511d817e081288dc5c10d2d0ac60408083056144660169117827a432288ac533039d444e0dd8168a0bb41741f34ecd848208125b4ca2d16122da45258b551552096c7665111860e0e9a887c5330c0129561cd8c5e945b29542d685af0b5628b2886c41b082e2b5a885c41b082e2b92884c5930225441e29685c91f223eea882d10516c216bc52351058b5616cc52250dda1ba16bc2d58a5894af295c2d685af145d295e52b85b51629440e326863aa203165432050ff89c2417c8364e018c12170c2c68e00a1fb29142da8b02a1f70e6c850504fa09e196a81dc5330a5e40ea6d7c5c1073636bc872859f03fa0af42fa82b10266369287ccdf10aa933fe1cd84b719fe1d1c3ae81fd0e5a366415682bd21c943de2d585af149943d6273906c9f4b3e9474250f38b8616342ef50f183de43be2c2858121db10341ac50eb831a0aba874c5b71f0d431680b82bf209d429626f8c5f145a4294529501189661d7470887470e5a137c6299011026617d42f885a51b6207f486250e789ce1962872c5c10b3e17bc32d50e38dfe1d02870c5931fd919b63368390a1bf096c2f150dd96ea16cc52b50d7964e435c59950db897612cc59350d989c238e252ad0d9162616d452a50d98b6216cc51550d789be3c8a384c7090e2143560cb815299b712fc66d50d38c4a14dc30050d189ce137c5a550cf81160ab2863c5ff0bfa431a866c2b70e15432e19a83e8a1930acc157824b0409431e0f78588a18b0af415850c39d0e386a860caab097e24927f0c6031fc142fe100822ea17b188c3004e2f8d5238ba85dc2cd055942e685c893f097a257285cc4c5097e2c2a714ce2905b542de26288faa16b189439d50b389be1c443b88c53216338dc857c1331e8942b615f8dbaa157172484290a99cba3eea853c6210c01370e6e18204a14b16b485050a385a20ab2850d0851cba427a04ac4d70129370e2998dc2a13f17243088658a13b11147af509b8c120adc7f45099856e1d8a84bc4b5098212ec57f50958c3e1802152cf8b058a1884152908aa127138432c4f358aaa153c19b8f34a123413c80b470b833a145223ac7230e161c0c309844309c211d2847c625053937062708dc0a11b114c8094f5f8c0a3d7a845c08b0531422612682aca10f0af41564a35944a28d42d69086808b0114054502f862640ba843c7470e5a421629685c90b3d420e16282ae9b5b110423142199b5a08624a1c0890ec61bcc1e14933a106421449984bd1285421625f84c515d9420e26084bb098624da840c1991b0541fe15f82daa0fb0ff428f422d84aa08b283dc0e5014541e622d8147095141de1fe83a6868f13841a38c20a0eb0c6c23350738c4615fa838c30d080a0e9a491c38d00820e523bbc9230eed29a615f8a68a0df0c4c0818ddf07590026004848aa0d70ff421e5069816a0eb2833c6230b11418e30984e71b61417e7c08508a0bb0eb41fe83e8a0b7031416850598332220a82ac0f50aa940f63878f3a9e9f16ac7a750319d0a3e4c2c989e31f0e26b2813c42f0191403e00f900ea037115401646af8d5e386a80bc615057e196a807c0c10759400618a83ac9fb31bf42314fb98c46120a7d5c1cd038a153a789c60b0cd230ba77ec6091e263bf27d0c5931d0934f62c68f231a7a1dc27c9c58d204d3e262ff85fb09053e1e1958ffc9eab170c2c68e449e73060c07f81489e6703bc21e4f2f86321182796cf2d1df9023e2ca808e9e4718442e186589e2f3c5c59b4f198c3e)) (q (ReplayFast.packedGroup 6 0x287a2c3c10b212e045445b858b0b0e45443858a25146e2a645178b38944b162c50c839b15122bd45128a2f8c0621ba50cc58b18be2cec742874f2165161e45b858b0216425c08a86050b0e28645b190fd154621bc5224a1989be286c3a68e8515ce232e8bd8b148b0f22dc2c5810b212e045450c90fd0c0a0424465858715162c1c513886f856e3fb22c3c31b082e3cf44378e850b0e1d32437c605225629244378aa716860adc88c875d1ebe1b8422091470c02188c5af4a19916e042c84b81150c0a162c26f8a1922f6286c3a68e8514ae232250dc4451fb123265178a91056e3fe40ce88c89433162c50d8abb14fa286430485af056e18ba50dc39b146922de0859097022a437c09988b722a21c2c50d84df15e228dc5628a991672105c15b86030ed11c2e5958a9315d628c430182b70e15286e50d8a1d15122bd451286032135287626f839b082e448a50dca7f1562286c564839b056e180c80848b78216045486f813d021222da508cd99220d232e3028ad9143a426c54048b78c0a437c0999097145a22dc4658b6315462b545228a6916c1232e26f8fcb0e221c3c3a7871f0a12442c58a8ab91f422c4a45bd09721be04cc45b8a2d0c0a232c5088a8b160e289c5828a69856e4382508d0970c0a28b486f8133116e232c895831b082e3cf45088a6914e22d0c51d90e094e314bc31182330c0211545924a698a5e2d944358aa5148e2d045928e8908aa3e645384a11a12e28b44658417086a17345088a690b8235e42c9858f16bd29a685282b71549232e55a8a1d15022b5c88682b7119522de2228a2d0c0a137c7e587110e2a1c3c3a786ff0ec61c7c53488b708c2142420e83711d0a2c5a534ca35073629f415b8a18946b317c77e8ae8822b045451a8663054e09dc6f8854702c2194a3a1c25b0e8528d608a8109146a135c72985b70c7218cc13b853d03be15246f8815f0c0241bc1f34a35822a16542e6810b146a29a45968f03158129a651a8115145a042c84b858b0c0a29a45698a41153e2bfc5ab82b7083244ba534ca3513da045451a8605143e16545b389bd146a042c54b8133212e042408a85950b9a40f41cd831b14d20eac19d8d4e943f28b456d8a83156e287c56e82b719fd28d608a8435021609ac2ca85cd146a2b0c5498abf15d645dc5948b27082e17046834ac3945a173426f8ac3139e3c0c4dc839b082e317c5c28d8f223d2b0e5628ab121f62b0a51ac10b152e04cc84b81150b2a162c3028b87145a28d459a4b878216425c54b813315f22e1c54582b7144d2e1e08581150b16165484b8a970266181457c8b87086a042418d84171e7a28ec534833b1aa12e1e56a8a1d15020adc51a4af9888a3cac7e54a97855e37c46e1827705462a5a08ad17d022a135c89d85b71f9a403c19288c29197170412d881a918716dc7d582ad0566061409e871d04ee3cd4151801d11951c760ef911d1b71045638e917d0216425c08a913f15da28a457f8a8d22f2181422282b721be2be43ae813309ce384424a41158216425c38e917d022a45445128aeb1512137c8bc82b711860e1c0ce8b871ff1045608590970e3a45f43028115151643f45138ab5056e45e43b1847515ed04568be871d0216425c08a917921be0e1c09984df1f9635ec388870f0dfe1c7c8a98562822b181450c8a7d157216bc15b84df0e4a22cc38f819d02291c768be810b075e437c0999179070e1c748518b1b14662cb45918a9509ce111c15b8b871b65428e1d7913f0216425c81e8ad314822a7c18d82b71ecd40f630283af227e111481e831b1c263d7c1cd8aa9056e292a81ecadb15062b3450f84e7150b0adc6d9471da2fa0ebc085917921be04cc84b871d150a428c20b9103207a0e6c58e51798212042c86f8139027a44ac0298a69164a007488ed0571195440e58c9122a1472b14563c39b18be2b1a542c71d02160ebc84b88b7150a16b42da8a20950b45f408583af212e437c099871d116e18148bc90a314420adc54250a3888a0ebc84b8f2b22992c9619d8db90aa129a622a9180919744ac016911d017e428a45bc4df22f51c76085917d075e425c87e88b715262c9c55f8a311196067420b82b70a221c7c38e87271cb6366436d9107164a440c53482da916f0ebc87e810b22fa425c8bf88b6a303187c0298600916f181450e88b715020adc0ce910d0a2945fe1d790fd021645f484b831b1ece25c415b899a9e7b3cf46fb4a3b953a0adc51d4f678c0a3d9a8bec663054e190a8bdc31b082e38867108562a2f31d747088fcaa14b291c1cd90a4a23f447c594514b883a452a8bbcb2904b628c2705c44709ba382a385cabf1196105c38551758632158a8acc31b1ebd437e89b90c91be20054015833b0aa1290e2e09016942328b484b875d0dc21c9439f85cd086a45d48ac8a11221a45dc5ae8a430b82437a8bbc5c9228e35e4523858f143945d651687630e2a1c943b7901109be3f2c1cd909f15dd403e89d84d70b6e403c88c854ca20714bc853861d0216440c7a650d7850a0ab259ad0db0e4a1d8c39f876f0e2a435c7e58b6116b62a8c56a8a450b1e45d254bcf6d016205fc80c4a35945a1d8c38a8a35166a45da51aca97146a28941cd8a309edb0acc7b682aea2ef12ec7e58970a2eb096c6c385e1083a1df259ac4bb0eba1b843b18715228e3f2c4f14a978eba) (ReplayFast.packedGroup 6 0x29162738c2294831dbc51ac6fd1f0928ce08b8c409463198c1538ec2945f3e0c32e4a298b16401228ac41b0a29289661689d0943f1c7c50ec6fd1859286e26f84e11681234626f84e111a124467de90c891930a8c13b48b784b6361c38e82d890d7109c813485ba052167a029c053028237c413b885b1ca6432400e88b70c720abc172866690b7014c08581411be209dc15990c9055e133443588c90cce194c42d90eb22ce3db40dd916311b702d4280485b899a12ac48888bb10b6031488948c9855e0acc1258df104ee0a8c54b82d10b3602c40bf9019228921c62d7909890df367470d486b899a050416482e505c6194c80c80b510b63ac443048378e061d54793471d8ce21b5a2c3c4b5088a3cbc2a942a588aa36e2130c101024d082e12d8996822b0e647214053822a278408a810b13963de40294115841616dc08a8f8700a6042c13089e509be21bc59b8d3d166509862db8f87054a272488285b709760984818874d0e96396c6cc910713c50a962db8f870656135c152450788aa0d2418b42a589be21bc3c989d118be0e641ef84131c022732105c0530216082c4f2886f139d082e085909700a628b410582610b82272441b86091f2643fc084912b0fd627544f191191e622322130c10922562ca443586092232386c3a6874b0dfa396c6cc910716ba23247c28b408417042c029886f0a0d014e08a810b00a6082c5b5887116aa2cb42cd860511ba22dc1308663054a0a9c75a8a7304ee0e1c5a38df109ce045c7ca8c4884c3292c55482b716d20af415f82ad0b0e29ca105c053022a082c1958e53227616dc38e89fa8417014c1058b6309be042c59c8b1521b62dd420d8a1b1e75082e08590db022a166c1058b27148a43f4581860511b62d8420d90cd1546198c1538eb5167e138478891608417045408589cf0b3645f4105405380a62784029811504c20cac729913b0b6e27a438ec6630e390986029826113d1232631188c39b5a180240dc25b056e206a130c1150216425c4e4859b04c2198c1538eb504ee37c40ad82f7057a3dfc4ea426193ce098441bc41b1375098630289710b820424895859b21fa0efc2f1873f0e7a3e4472d87251b32138451d82b7220e3ad441b8aa10c9a446413043bf84b6266a029c11500a60efc89d89f10b6e394c195859b0cc643e42a680810a62230a1dfc05313e2042c4e581150b3645f44f783bf1379161e045862105460a621dfc605227e33fc4b982b71339014e08a810b11920efc729913b0cc6274c729866321ba16dc7c3832b09ae137c2c38c5f0b820e647c883df07ce104c03485df0b1643e42a6853100a63a522c3c4df09662dcc84f87750b0e1c8c79043bf8216287450f8a1d11920efc26f84b318be17041cd8a1b0ede459432c865f14ce181c15e8f8b0542422a1dfcb1707360efa50ec8c9022a166c8be48c9822a23241958e53227616dc333871d8b3643e42a68555010204f409c85310e3923260858a1d1192287e57a839b18be2cea464ca1d09be287c3028a1d14ae137c2598c5f0736232250fc4450c0a2abc52c8a85162d287608a810b0416141a465c61f05461902283c9b914aa274223ac4070751098630e860108ae45b2105c59b09be12cc50d871f0a16063c105813315f1082e8a2912d203202c47b641158416279408a820b021627b430484b309be21bc5628e41166d04561058507022a042c59c8ae716c62dac25d826109be232a105c1150416287c4f0810b135a289450e8475139128762c989e688eb12ec8828e850e9a1d4c3a587550dfa396c3388d9908ea441c8a585b7021244ac4358b4116ba446450e88b6944b26b487e89bb13ce105c2e09108943f082c08a89e8943b188c300844108ae11542308db9063203d250cc4550c011c2e1fe83a88417042c1058a190b6e287438589ca8e2317047d2470b935e43dc26b86091e1e1c443a089ef0b82164c72285df0c5a0af4209874d055e1bf409985630e163c2a50ec6090966137c4378a1d135128660859097143244fc3048f0f0e221ccc3b889bd1b5e27ba50cc6090216137c4378a19143b39044e84a19821621bc5638ab084170454283820b13e2042c4db89d304c312cc72985b709ae09841df839914320c642a4856304ee1bec1728e11055e04cc7e54a1989be12cc07a83df1be2104c09985091cd63f2a1dfc4b31e59082e08a810b212e295c1df8b0b149e2b7c598831b0c0a2db41cd84190b8233fc8b490250bc61bbc1058ccc877f042c1df8af515920e6c50c90df026628721dfca57077e286c38f43bf89be287c1df8509083a2c5a50fcabb14aa2ba2283c1150a0e199c72948b78b6e451409e8109225644642a6854f064a36e2437c4df0976182478787110ee242c47e5470b87320c641ef4587a13e42843b783990dfa45d41ef426189be12ec084912b228a04cc7e587110e1e1bfc38f85630a120c641b984130a9a098488c4507822a042c2c3913f0a0e2cc45198b2d16462a545768603056e33fc59745078b0e44fc0859097022a1c2c2838aa916122b6c525831b21391c2e3028a41153e426c5ac45078c0a161c89f810b212e045438588b70b16141c5858a8d10de28a2283c58b0c0a0c6c2838a4f15560adc67f8b6c916f042c08a90970b0e1c2c302913f21be04cc45b8b0b151a426c51448b787360c6c709470b8c0a)))) (q (q (ReplayFast.packedGroup 6 0x16dc2aa424d8106093473b43f98bfa0a62002c3f90009032e06580508ed716ac88c872d0b3e43942f4876aa2331dcc3a385e70cb535be1ff835e9abb17dc23c4d5b8a3e03bc2914cd58c0a130c3924cd3999e334c6ad85611add333e6ae8ccf0ab233526aec55d0ab6357288bcbc1025a311a889c27505f54446620812d176d44360fc81f5051a072a885c4cf0ca5442624781488d070de43414a5f8c1e183452f51038162031421c50ff87fa444287ec399094d1b3e34482ac8317062c094428b85220a2c17946878d9e1a1a87dc5b90a9943e63308528849314bc2ca854e83e7072412481f280cb019401f80b31ba1060e07f8182861b10141868360a1ef430c25684a90aa243be183915ea1c303e409350df831204a283ec4f120fa129a86dc4c31fd13d6626e8f58a1a3198475a46418c3e1902867c83708cd43362218a72a18717fc25484ad062a457a858c407074941fe15c907ea14b39147d28fed857a3fb2851c2cb05e5428622b8488a13f0a8413b509d809a32a27fccff91e4d426e4d889b30b7e26d284cc05b055e03fc01650918ac2156c692508b8b62270281ec5ab0b5a270a818c1ff00a539c60bd808101de39c2814c15f0291409e1f9830306891d162648744990b331c13d8d148cdf184c3378e7a989340448294bc3989232145e140df87f2070406f5025857a19d2429c4bd10a5354e1b48d52a02313843cd500f89c2208a664c4bb2185331602f805d198a11cc664500580ba016c2fd829c81ab035406982dc9ff31d347f9c6fd1bed3fc631290429fdb095417a4f6b865e1a027a5c32f1ff9336e15c8cda9b0b13446c24265847209925c3c09f170d2a862688aa0965f13345974d418b76350272bc5b71e9530f625e8c3c99cf131c673413f899a04fa61bc5b91cad1a062648f6a87c703e461b43e187c619441f040df8ac21a0406f426784d2099c0644fdf896e19aa7ecc04b1bea043a7e5c60d0c593f26260915c9f7b012c19d4e7781de39da7d5c1b105f1142e0cc84bf0a152c567d58b750b622c527d5c5ab0b5a2c5a713c4df1c4d02de040807f016d389603f808507cd047608e8bcf1c4a2f8a7d0c4891c86121a7cac11f05393e4614486009f0f14c4193854c9f0715542a7853106753dde8a084bb09822ada65bc6250b0932c66588cb71975395e29981dd0a9d2d660598e569633434458c8b589ecb00b409e82ae9433189c50c4f3d82b63b56157817f1ed9339e2778f768d17188c3454ce38102020c1594af599c62cc425e8af499c712ec2608b0a995b339c67b820d183502de05680b7222532a60428ed4980b30146718c11041e32b2602cc050412084c6064c05980a08346544cb78cae32da79dc4bb0a213cc626d8f7696d717f4877413f827e2daa797c04100dd060e0c181249e5b0a241574f2b809a1532790c2b7209d3bf67088c529dab0c1c0164e89875614c418385529d030c4c1d24e6b853a0a640c48124854b40846d182a49cc316f47224a9f81622a7a72ec24f03e9390e205835a80cf328c5f18d0b18c2019c66e4e418c063fb271dc3a107bd1d863b082969c4b0d9c5ea4b85899a2e12709cd310cae34d25c2c45b027e2e148af84ac970b13345c284a9074e04fc6ef413b827612a2704cc47178233dc66380671905381e0828db89c030a74080c1010c01371e1b583771779370e2a785310a6636ce082802c9b5f011c6e34dad818a0d6a0f4c03103d121be00587da8a3b182443740558c121472001c05500052c662708b4291a72c644694da38c4e1a2a6cec1e304612c8e04f8fee9637345467b82d71905234e58d84e71645234646888d909ce234a6c7c4e109be2752000c0570001353e0258eec9a0f134c7ae4cff81fa1802552c609154933360c08500970f135c77f47678ece26d25c2c4cd094d2da620c8b6896cb105c5b24b6b88b612a25b4c5b11ec92d9e3018ff096cb0c6c6a84b5f858e3b525aac4d31e1921867a1886108b20e9a59cc40b07292cd63308e348e130f2c329461b8c36111c1cd84b709ce2b5c384849296671224712848292470e544918dd0965f05042564b27816602c41684b2582b6148a590c30506b92c264e7863113c92b5e2738ad695f311142218b4095db110c4ea48439aaa1c4415e884295cf045c6234adb896e26e256cc6250b012b5e2238e0895ab05046f88277055e0acc125862b003a0b3c1544ac78b7e381a562c4ef17992b0e33281af09a614a2553c615057e2a9a560c15b1ed92afe09c90ea9573136c2914aa78b82096c8274aa58c26185453746f58c920afc3bb90168d1b1a3437a4aa38c3a198471d45f38c26139c22385f30cb12a863308ff4953f02d4281401da256014c0a090c91c1a0074064839f09e2218213ec4790ac209f254cc445088e2c8254bd0291b492a5615f8a4a8d63188c30085358a6a1ac2549d0d3005912562738494951b184c08b8c2315133a0423b44958e9a1d2c3878d992162125251aca350e9919d63048674950b12ec4e44a819cf63f7c3b84a4994922a02541c4551f3128766118a1d0edd2a067c582c50542022c52a8627224d29fe2e091651cba168253ece111b4529ce7e48e8494e30adc7308fb094d30aa413b4a599fe61cf252bc2bf05b11c6615f85c1212113b6055871909d9295686782989497184c22384e70be61972524c027222d) (q (ReplayFast.packedGroup 6 0x195c3b44c7798fa31dc2eb8c9e98fb17742ea8c7c8cbf170432f513f95e216ac57950598aa60dec2a74aa9a0b22aa44ac819511b93d262778e6516e9387e2888e1f20c930960998f48876b0ed41dc83bd184944662d99172a127184c8494bd186d62f4283ec5ab22313f6e25b8fda9dbf060476f4e65898e41f25c2c02717092dae2ff8b6a87e70fcc732511d8cca44fa065c5bb1c3100be01780caa1cb102474d4d858cc2361278fc4c91e3d03860b180e0a0df056c8dd503b889644721ecc0e507b122de15b88b694ff16ac53f4ff58b56439240dc5b310352e160098b8496d711645b54ad78c262b5a71dc4cb1c7535362688ff4878312f41e04ad38a6240ea252c4a520dd024e0498d4c95972b2c2708ad29c570124715519b830e03ec0b0919aa3e317f414e4bd5a3262f546a451ef899e47b6330851ea3d717ec67a51e989a216dc216832b07bd416682c8197033a248282cd059115d10fe21f8e38886f066421b5179897a45e28f3cdb700a5479608b8d76a3c7045c62e43d587aa3b9a743ce871b2d47862de877a946b183425d8a351c35477e2ec82de9d7b0e5c75e8394a007166480151ad830246b28eec5bd0d2d47460cc91d0a36b16c48da4eab8a5e40fc755857ea3b707bc0e74f298c0a3ca2372c66509a61b947a351d98a5e395a603c605180d44fe269913ea3af0aec2d9866aa3ab0ae433544fd89fa3dea8e9c4e700a94746611904d20fd357e2608ff897ab2f546af4b759ab610e428f4b738b561c425b8cb7116e617245ba4b718b82170c5b84c7f98fe2ee25e3cc89189a04b45e344f9880610f209dc4f902752b1e30f8ac70c0142d62da9146890b29642ef4307889a3f5c2778ce71dee447407d8283060e43fc24285271d82002485a8e6e89fb147c27e8522a39f14bc85e51cd891203e45994e49828243220e5c29b053a093c0e54bad98e230ec0968bac952f07cc15682b3049e06141684687854e09da2cfc39b152e167a18ec037063a1a1c04647318b821cc232fce490cbd462e2608db0a0270cac73b4fada316404c08f8fac989f2fac62751cb9dde0d628e4c015004e043a76ec0b31db9471e013802b1e6a45228e2c3e909960eb41f043a587fa0e9280dc0fd2035470e27a852723830ffc2454a939f322a4a8dfcf2503c6468a8dec0fb029141ee021907aa37703ec0bd814881c30384051c043014533d6777835c99e7116c22c8db88d0b06dc641414d976a33d41b98cf2826f00dc066814d0d0a04da8dcc03f00dd46de7928550a36b106c2ef51b3862a0eaa07fd0831f160b1407f91b19f8e0a7a8b7c52f0b2e45ba8d7c049213d3a2e0ca8e8aa2b317c46034d779d0a04bc34c875498270d4481f4c0f8b624562603c4c31e5108361a8848a841308346098c070412303a17ac64d05e9343e2168dcc9a0b343c6bb85d71a09343e2ea85d91a1d2cf659e84e116a52d5e50d8b568be7170c2f951ad9bc614028d5c0c303e92f265f08be50cae2f225ead19306e62f528d4c5bb0871469e88b8c82a34b112c8754943857616d44a14219857616d404484c5043144962d59124a34716e42a951a18bf617f479b4495888e12528cfccdd04f631828b0c27b18c544c65c79130a17f076c85f5029a2c2130c25f8b309f8716ec0294ce58c9e19341ef83e7195f03940504b238b762c8a655c5fb05310ad614b8299056a189c0c1420f81f640a2106c20d19ca083c657420d8426083465543d187a23f0a8cec1c31f350146019837300a1466e24e814883a70704018805103a619f635a867c8397072c0fa5183808237421c5c38b23054666081857d8aee15f430050c7a18e434a7cdc30b1f3501b61ac80b500d9014606b8050a1ff0f1c87f45678ad6159a8cbc597232b16e407a5193a3262f3c1b68d50a3270d941b48bdca323070c13b518f84ee012408743cd879a3b9a8c6c1212317189c243413b899a04ea362c4d707bd108e3628422886f0ae425f84369a030ae46805189856606141565185933a46128c3c4bb097e23d24cec99d033a065c477499d933a065447d5185912e222c0cc887ea30703ac0384905856e0ae44824bd186da0d945e8518186e2357a8bfc0e900e12bbe26184c515dd45ee22590bc96cf18345b34515897a14528bcc41b0a2145b62db916ca2ef180c0ca87638ec61aa40a95175865e3dc47bd516d89aa0ccc7124ee9865e3ba242dc39b0b5a216c24940b78c9e02da7e6c4c70ca53e9e2d98fa698ff31fc0968c428477162c1b7823a9a1316dc7e6832b1c492f662ae8bd89a0312fc6844cc199821574680516988a612ba79ac5b71e69459e2db854ca25f14bc89751638b5a13143924e1da2c6199c28086211c39458e30f8666a197025c2dd822f0462080407890cb005945864a584bb12b938fe71f8329089e41728aed15122a708041565151805a051c1574d3f8b720ce469f514b845e038c0515147857612fc39251458dce0bea8a0c1ff055944fe0d7852287b30f64371513b8c4a0a7a897c1f30b1144b667f802ca257080415951278b72078c2af51238b72153a88fc37319f943ae26a833308dd3a066d1802c971f061c8754ac788a63a020b9c58f158d05ae0b9816b171d37fe30684dd1bfd2a263098a890cb939ee22186131cf61384544511d899e012c2374fdb888e3f6a88cc5c10b41103e2078e589cef) (ReplayFast.packedGroup 6 0x1fec3f9839b1e251de6000866500be01643298545071d1ade00086738b6e36a21fac4db07e9182e30390430b3115ee3f6886f1002017c02c838f072a162c19787e309760c640cf87e91bee19cc7e5419f8f0e1fb43f1858b0506067c2bd84db0b32111431687550e461e1c3f58e390f5a0fd473345998c1e1f3a2bdc7ed0b1612ec53945619a46331c2b08d34837b40140de44738002006c008810f07a7199435b419f8c4e000402f805d00b60f4c244819f23e10f4e000805b00b20a848d342e58b5a3f7213fc1170af5089e00080bf015e194c11382fa84b306d417c41bd8002017402d82a123e240820ddc2bd1ccd067e171829e832700040a08b2f0566399c0b483d302370b9432940d58a8e09da005c4db00a9000608d858b0002002c06a87fb0fde067c0c98bdf057a35543f9419f9002064e2cc87da82ef1fbc2cb87da8237046c05f805f00ba160c06085d082371fbc06ac0d50016046c3ed859b1001046e06a880110de017c02c839306560e5405780c108761fec2ab80bf00b6380c86885d30c42411c2e18c6281ab1e1c824860b0ff6163431687570db61d3472d80d50f96078c2dc822b03fa44943f940d58faa016c02c825b22220cfa00fc09f0b7608c2001c4c31bed000643782590faa017c02c801f00021ea43cc86030006013c3cd860d01aa0e3c1c98681085a162c3d3879d0f2e18b42d884b70e9e4754085878481ab007c4378001065e1e62027c4cf1dd1000e00f80010f321f5402f805b0fda000c22582830a1e408408584db0f2247443c24003803e00043cc810b04b2007c3d487ed0f36365c3aa87230c1a1f543c281990006142a000c01f04b21ea400f87d500ba016c000804f057a0a5c15f8790809f117c00d8011021e05dc3cd8d970eae1b6c3a58d9902361de402e805b009e052c0c98e370a3a203427584e901aa3b1411e881c8327136c33a417780be016c141850f09b62f5c33f880b0f45046e6cb874d0eae1bf436d8e2d1f09000600f800100b6017414b82bd200a47c48108a810f35000e02f81bd1902016c61a8473003e1f5402f805d00b601640de87bb186a32046388b990572046c3574001800228d428287d5003e02f4057805f00ba016c02c877903761e4461a8c8118e22e643078d9104f633243ab83f702ee1b6c00182dc800328d43ea801f033e064c3c88d910e9a1d2c37e8d990d92007c3c884bb10de0d8c3ea80bf017a017c02c84630bee0b44611901709c60afc13f8bb9047a0004689481d998a30ea406c05f00b601645c884731779202e2c687a6882b3214623401f80b601648d3886f04b202f4057805f00b206ec0d984d3003e1054432828304ee3b7c28c838f0a96194a20ac2591986007c42b818f0faa017402d8415022e20bc14b8ff1057a21dc40587031f0a19243bb887c90171dd469d887c803f007c13c80bd015e06cc0ad80bf100f0b44157401f817a02bc0d981bb09a621bc02f8059003e0a0c76f8519071e2e9c1ca401f817a02bc0d9815b02c606ec269818f198621bc3ea805d00b6201c14b91f1208609dc15e8607003e386c3a687570dfa1b6c16d8fb10c92202c31884671f0a216418c880d095a12a4906915e9017078c405480797a2208c4108e1b08861d343ab86fd0db63e1423284c1063220749068807067e20aa661c0bd015e31fc08581b298ff016c02c91a684b3415c12c886e84e3187431f425f80360044683810e84b31f3c3ea8c7f0b3202fc05e82d10ff603042e980af04e20d8c15f805f00ba01646788d171a262ee4661825904be001263fc7d5017e02f4057805d00b601641688de70c821fb4829900f202206ec0ce8bad18fe09ec61a4d53899e147a2efc5ab0b7e177a5efc05d00b644ec1544bd780be017411990670b1647725e8c60d0c1e208a1a0c34117be354c6b0434186822f445eb52138656459a7b9c59b065e18ec326864f1ee5484631d85fb0aa131462d88c50a41f443c77c520799fe11ac71545dd8a66070c2a745d58baa1774686519d80ca46e28c0c367230146666ab8d6706ca35ca5fcc07700fa2fe26d3c0811b4e44b48de476b8b821daa740c25b11d51c2650c8e8087930f24384512d8c02316622d84590059313e69a85d919ed2fb61898f9897d70d2c8cc802c8af72fac6278c5917d9019601f8dd101662e24075919d00ca15bc2bd838c98b30eec62c4065a40e019401f8dd101662e2431280ad038615dc1a5912ca40f019401f8dd10166481c5c4520d8b76343a8cec065007e37440598b890c4a338c02c919d0a5e33fa905c2bf0572360a85bc9fd12f6096c4d24b959dca031c34a417d898e1984229861f09de05f424341818a52060428f4b8d88d637620b6c4bd216d05ae0b58b9502da2e32904c59b0c81481e2cb877aa40b02c4062843c9b3736446cd9016a37746ec6eb512d80b200f48964929898a1304494520388a6121a900c44d08b6043a813cd750bae340a34ac0f108790fce1f98695204d3d0666d84bf1e811d8e15c87628eef1ddc69d467787ca19dc1ef51ff813e16ec82e51fd8b621d728fdd1cb0b1147e687585ff1cad197630884df0cb9179620d85e4a3ef165c2af51f5966e16b457951f3883a34028c6c4f7231946ee721850e82fb148c0be90809c530afc714517388963dea840cd5b0366148a55cc18f157131f625f90808ed3))) (q (q (ReplayFast.packedGroup 6 0x30ee61d89ca995714cc0fa8caa99e714bc3128cfe99e323446984ceb861a0f82662d09f020e11ca661d1b91e5e155265bc3331ee243aa654c5fb18e132162398531054932062998bb898e30a74638829a98ff14c48dd4c718bba39720dcc0b5018a06e249cc4c1127131662708dfc98ab0f8c14b413b88a604ea627c0110539312625a84c1137530ee25d84c11379236e05888da984311343004c19808608ba60bc3231f2d0196032839091a7234c8364c07859a301a60ac145059e0aba603c2cf01912fae0c182ae85070a0c1574bdf8c1212cc26f8dfc97af0ffc8e547fb867e1fec0644bd182162742357c1950572130c3574bc389de42325dcc10d020e00b25ccc443180d2e4626385290a4613cc19f46af8d5e176c7f44b5f8b623f7a56cc2af03060a7a566cab103de32da565c7eb0f592ae607c829c956f32dc1a785d0956b0ae466a4ab18f9642f2549c4550d6124ae7c78f74925303ec087482f91e213144d3482b905e20ac4954227844e24a45584a81989e34b253ec19722f129ce2e091b49417106c36f492d8e420ab2493c1411cce02f40c68f6c922f360c55c8db089fb112c26784fc920b131c786487d9596137c2738acc90ef027c26b81688cdf045c337486f8cce36d2435c6651cf91b960d78fe30dca4472432cf39053d1c36386849890b3112c35848578ca208c2417c4b9098a2ad2415c4b7124d208e41184c5097e2ada411c92d097a249a1dbc0b5018a06ca1d9c3b710460ecc1d88c14904734641dd8c16876f306469483b71a3520867b18528903b444463c480d9b5a398a405c22b1dc208ba400c5ff23f51fee0d885288003000490347f38002369a3f7c00122591fb60008bea8fd7000462c470980021c223f4c001241d1f8e0008e2a8dcb000437247df800246da3edc00119e51f5600091be8f9f00048e347cb8002406a292c0010a4914d600085348d63000435847bb80023eb23d6c00115251ea60008e728f4f00047cd47a3800242723cec00122b91e6e00091508f33000479247978002432a3c8c0011df11b3e00086ce849b000412642678002099a3c3c0011ce11e160008f648ef300046e14763800232a239dc0011c0d0a9600082a48e4300045af471d800221aa35bc0011e691a66000873a8d130004805460b800240722fcc0010d1116660008f9e8af7000462a451b80023c1a280c0011e3913760008dd288e700046dc43d3800236f2064c00101910cfe0008da0805b000401643238002363217fc0011b250ba615c819505bd0a0e0c1829a84bf18347874233920a245c15d8a0a844f130c2608926837b0a1c86f419f9ebe17c47f441938c1e3fa20a7c4dd185a1c8437d814f14f905de2dd809f045d0226044815682e706543b141018b3a153a076c25b12d102f608480bc81bf0cfc38e9118818338c428840bf8402135c04f80bf06120c4c77f40bf800203f401640bd80023d5c7a1820118b102be0bd815b036501761918e3c80b700040848db280b303b4675401b83de2b62008c0f90249000e08081248003000c0088687000100460008003054e004400080030cc63b0c3f440118002000c33180bd015e016c02c801100ba18fc6ea91a70bfa042c00d81b480bb11c4001805d18921fb202ec00100063754331863f0bfa004400dc5491ef5004600887ed0006138482940118002006c008805d035e043a02fc52d02e5017600080030cc6089c32884cf04bd006617f80de800720043c380190fda01743e78d910e9a1d5437e869900061fa48238c21025e1f8c0cb810b0f59000e02f80190f0e200402e87cf1b221d54391860f0006000400d8011017e043c3f186310fd61334060817705d2399a0bbc22704ed0306400878700ba1f3c30780190fda36443aa8723017e1f8c31887eb0036004408784cd0e9a1bf425d84630882017c0c940bf8fda0a0c26d810b1c721eb202fc0190fda1e1c400805d0f9e36443aa86990c1e02f4057818f036a05940ad812f208e017c08587e280bf18c46648f310fd50176001800100ba016c02f82ed05ce0a5a02fc0190fda1e1c00080c1017a016c02c82a1037a14043f484e11785006600c87e3099e00043328003017e02bc830826c8033000440080030036004422f810f00320b8415087cf0c1e18c473387ea8033000400d801108be043c0d78c7f0f0d00362218f28800721bc00188010af60004006801905421f3c6c8874d0dfa1fb402f805907260c6483283d2803315ec4008003001a1fb420980bd015e017c02d80590f0e0e4c8d39117063206d408587e30976387a006c4130b160e14006860b0f0e1fb405e80af00b601648d391170c5a06d43aa810b0e463cec3f1400d8b161fb400082a10b3218b43aa8723001a1a043f584b31bfe17e4284400d8b16000415085990c5a1d3437e87ed0fc6067c61087e880072004000857b0826000c2c5886f06c610b41c287fb0fbe1e1c2d8800d0542166431687530ce243cc0bb400d8002199405f80bd00ba016c02c801905f6445c28d851708e640ac7bd87e923e247943e7400390de017c02d87fb00061fa4141850f09b608cc69e87ee8007017c02c8d970e9a1bf41c98319001a1eb400183d3865e1f8a006c47100020f4c88e82a109b61f3c823810b001a1f8a2bdc05f00b221bc1ca857b100221bc1b181770d6e1f7c3bc84c70fd6) (ReplayFast.packedGroup 6 0x288a60bc00b12fd2f0e2d585b314412e3626184c112792dbe26184bb11f52c3615d82b912cd2ad615d90da951f14d42c04a538b7229460f185548ebf1d7c45f4a17864a459a121cfc7048520de67f810e83b307642c68d8a8ef7099c7d54771a27e16c48fa46af805a1e6450c41d983b2294a33ec0350b1a40f44fc4035806a2dbc2d68b0e8cd30ccc8b34451864611ba1d9c531089e37ea1bec5c11a69097e54785b5142d07d62dc8f0c83e33bdc8388bc283b316ac2d98a50806b16ac2d88b0c8017162c0fa800b099e00d40ec859122ea0cbc7bd864d089e3a54073c0e70a5210cc3b641d983ea002c01a852f19c6162c8a1844f021a114460b847303de0ecc6d64035899e3ba422591430b21002e0f881d90c12002c2dc85b70b52180c5f68cf31b4600d40ef825f0b1a25d44ec89bf09823c3c8eb877111fa43d472489e284bf27d412f852d03fa19a20ecc00b19c600d42a082a4806b07c40058da30b9a16e42db837d213e32ec17a826b1a1a36d416b8ca501c2039c6198be5006a084c017867d03b1002e0f8800b0c1207d46e18bed0d5e1dea3ddc9dd1abe270a357c6091b4604fc357858d13c6474c4ec46af93ba474c4f3413f99e6368c0f3859103be344c0f18ce3098e1f6c78682f51c361d3472d87bb0b1a1abc47e805509b604fa3ddc9f51b16015484284db21f91dee2c88ce30b16404c2aa909f19e640f419882f50ef2386c3a68ab504df24042c688fc801707c42c886270b16002c0ef81e71a26047c13a8c70801707c42c88ce30b16153c2aa8da30bfe14cc198800b0f7507c613781f50c9a194441b8b8d2286338c312858b076607bc662854b03e2449c0f387ed1be107c60f8852f0ef6019421585d0998b14bc671858b22aa45bc18587ef1bb1097e301897913a227744e184c104be19ac15b8f8b134520de2c5852f0c4a338c6a782a51b1a368428f840b1d5509be297862503ea338c2c5855f03be079c3f78cc5171a20dc4e389c909ce111c1378055067a478241bc1f5198a162c2af81e703be2e34874862519c614bc3f7854d063220dc6cec56313aa26ec2608df6998b18942c5855f03be338c29781e70fde153418c82a51b3a164c4d489ad198a26aa6cec9e713a22774662c4b51ff12e36312858b06a22e343bd903f08563a925f6c9cd0b1a27424cecf751d5e196a373cef71cca0e9a1d9c52f0c4a40fc2c0834f1b610e5e4dc84c511e90de626088f286ab157c328864d22aa14a429183791d5507d61aa8591072e0cbc6ff827506aa16441cb832f1bfe079c6e181f51ba203ac37586e70b9a042c1d9899d191231dc75743b399c6162c66282fb0c9a3e1a1cbc1f5072e00fc6e880b303c60d5478d90871b690e5e1aa81f50b220e5c19880691ba203a46da83b30ec316e46ce43b3857a36f21cbc58b03ea338c2a885550bfe17ec29885330b72016c01e810f01f6244215ac5510aaa17fc6fc41f586aa16441cb832f1bfe09d41cb83550b220cbc6ff81e3020e07d41aa8ca905690bd63b089a283eb0e5c1aa8591065e37fc0ef8ce303ce381c0838d130216078c2c58dd3015217347e281f51cba0bd45f68edd07220c346e1899d076631dc4e14e07820e32126ffcce30b161544640c5311901374e8b38cab8bf617fc0e580f9024a030c0c48caa9b8722642c6889c872f0e5c0f180531be236e613a80fb231d1d862c6899e856b0ad43b080c31e3533ce67989f8872f0d541cb8ca9857a36d21cbc3550b220e5c1988ca91b7236f61578053125136e62c585b9186e448c68985fb01f20a7a1cbc3550b22162c80985510aaa14cc2dc8db5057a0ab41028bed072d36d628e8da39d5e1704679c58d13e532a61aa859119c6162c6548db5038607d40638cf30a861a246d18ebc9b6b0d547e390d704ed090e0fa8243045533ce1aa858b0b220e5c654c3551f8e435c1aa859119520cac5f6919103e932a61aa85910b1633cc0e181f50166031c21d85b722ce14c46548db5023e3a526dac5311b67338c2394da79b4e16344f584bb1399369e4f784bb13a1362e6c5897894a72dbc2d78a5299e7404c2a8853303ea2fb605980c7087516461be862b0ecd0df62c9859113e90d561aa858b17da0cc46798dd106fa02cc05a85d10ef533ce6798355171a14bc312858b072a0d3c6d385811b63189435e8e59000644ea6d3c6250a5e0d545f6833119c60c840f78cff00592fb667983550a5e18942c58551072e00fc6e8919d1df616025c6c52f0c4a338c2c58351207e07bc03286891d563a8a032c0650aa10d562c5912719c6369c1aa8dad03be079c191914286ab369c297862519c6162c6a781df03ce1fbc8a1835506162e321aacda70c4a14bc2c58d4f03ce338c0ef87ef2372450c67991671b1a02d405282750b1637641aa8bed034e0ecc4d34dad8a5e1894671858b22aa0ce419390f1182d369e29790230a5e338c2c582a51a9f14bc312854f22aa16dc6a74d8d8c4a472c6c64d938a5e0ce460b4d8d8ef6364c81f4cf38b1636842978ce31b1a43a421d8efb0ef60d2c1bc855119e611ca6d0c3ff08061dea06cc0d91c2a10ea6c9c1f10ba13636297862519c6162c21a85b722ce157c1928d8399fe11ca27ccefb09f1358607d82ae9a53112c8c64d198aaa012c7c14d178b16449a689cce30b161a243cc854c987730ec25d84bd1371)) (q (ReplayFast.packedGroup 6 0xc8488e85fd22be260453688cf166e2bcc58f861b165e2ca217ac05301b3053c005819f15e204fc2c5891301b219f412891c905fe43246c8874d0dfa0bd40a3810e85eb192457c8462829f067c874810319c6162c0a783170cca042c0d7825101d245541aa8319064244742fe82f522be2cba18bc053029f002c0cf8af10a5e04fc671858b1b1a183c06c867d04a247241c890c9029e051c3f58689005a0d2c18b8e1b07321d343a586fd1cb636642c188ff1fea3e3c2d1414f827e002c0cf80d90cfa472486481330722363430790e91c361d34387814f057618c44b8414f91e623fc8a688f881b304fc005819f15e2040c671858b01b247246e390c9029e051c344802d06960e4c765838c829f0e440058d8d029e36443a6874b0dfa1c1c1d1858385763ffc4b743a391f623dc70588f8872323d415d896c829f224c448889510fe053c44b40d995e243a42978ce30b160cbc7a58dff0c9a077c1918bb904ea0d2c18b8583074603641c886eb2289040e005862b0552411408142f58016182470d874d0e961bf43838d9d130622444e38ad71391040e09f891f001618ac0cf8ce30b1626245348df102121cec08281410f32040c17a82b712f1040e50b832102052626315800b033e04fc48f864919c6162c2c68a691be2042439d810502821e641908a171796040e081834b0b060c5a2eac5d5204d019619f80649303192472f494992920ae454d4515a1c22b9a17fc949057628e209fc00b027e0bfc2c6898b0b16002c0cf82ff027e16346af85150cfa43a44c189810982094465b4515801604fc17f858d1316002c09f819f21d2162c89382ff0b1a357c30189891112260428a819700a623b22c1c52f0e160ea403284090b052e362e09092832717046cd413f827e067c6d3858b065e45546718af103be0c8c5c6413f833e369c874813f1876067c17f858d1abe064a6e3cc1322b641ca6d3c2ff0b1a067c6af813f13d6183c6d38fe9097e042c1374d5f8b5627cc8748dc683b32eac6af413f83b2067c09f867d99c60cbc7bd8dff0377041c2278472827f19f430782ff033e162c0c9813f21d209446ec89c71122273c4dc861b0b8214740dd89c89bb312d426089c1137617040dd851c827f16340cf858b17da226425a84c113c626fc80985b7027d19f60cf819306f243a413784c317d90bfe33e810b05fd248e0a08f6c84a341cc1a882511df6248a17fc609033e0bfc87481d91fd2270c26089d085ff0bfc5f64da79b4e3fa217fcdc30c1e19f40cf8ce30b1607647f484c113860cac8b390130a621cea074c4d31e1a077c893854b01d1040e08182ff08e503a60d782752226016c7a3824504da03a41a580f107210bfe015830f05fd374e26885b70ca519f633e819f065e37fc0ef81e719c60c8c2c58b8d9e6e14c45dc467d83b2067c304867d04de43a45c68fe88cfb18240ec867d21b62fb233ec1d9033e43a45c68fe083b3067c2c58dd30cfa07640f190129ba743a48938a2c9b6b14d4610420b841625b265bc6030cd61d3c6cb8fe90c1e2612578c1e722dd2bbe10081ce928b16dc65b4937896624da49cc94515de24e249dcaf1128e130449d4af1898613145784b8d971a36d2128d0731826094473c4dc78b56422a6e1c00b131d36f68a080c89b6b2bcc26289489b630ab48c482d09b5b04f40164da3855e0ab409c9031019133c68d38cf0812307840488230968b0aa48224b3d874e12ba0a1c143055d284e59e84df1689251657789448cdb0c34336491f961a23bc15b88ea921b284c48682b7123d284e15c82bb142536860a390c89b1b23b415d89649b1300a400b810e9abf41c42454d4f889647320b6c16d137a12fc4794d1388d61a6212cc0b3058e09621cbc0c3040a0b241564379872e130c1bc4c138c46304a679c9c1098a23fa5b7cb6f230e272a0cfc19f0b21331619b8778982f23f426289be979725d44df898b133e16d47d4482f8b72007c11880991f0519a618d8f66833f162c89386690216067a334c58b033e2f2c334882f1796331460b860f15ca3fa2662c969057623c2511ca23057624ba60bcbcb182d30ce15d8fe09797345c5e54bd38b763b6249ecbd3127a12dc4aa4bd3898a12e45824bcb833e042c5e58a2d0b26270c5038901098a3f825e5c19f0b1619a62978668847713dc27e41a1847606845e5837117a52ad66e38bbf06de34823ddcd2306de2f02184c0fb1ed9067e2c59127033e26a40cf859313a1067e297819f156a0c243dd899315ca002c619896912fe269c2608fa89867338c2c58a170e752f0e7538522956b0c243dd805312b709d437247bb833e002c2c591550abe0c642db897f134e183c2608e5e8613002c0cf8ae512d225fc478860f1569067e005858b0b2630cc184819f03be268c4bc898f1f52130c25a90c9120205044f3419f8612162c2c98c3322aa157c18c85b72292067a39ac1091dd9067e0cf90cf098212d47248b04833f1cd45c6819e8613256c2c98bc30cca0c240ef87ba98e316dc70c47bb93f2394c86489c30266050418d914f13cd0c262c98ce30b1645542af83190b6e37d47de801706121ac43dd4bc380a6256e2c98bc3098612ec5c6867312b52f0e2c58593178630ce2d48d890abd2f0e2c98bc3140f240415d89789227281c15d89129787164c0058193131d2b965e18ae50b5e) (ReplayFast.packedGroup 6 0x17546bf8d0b0bb235ca3bec0c712a10e3633182a715fe0e3431f861d0b9a34d43be8add117e24bc567819715c6239a4a8c0b51bc63fda1c6c663054e1a1c31f8dd50bfa0e3217dcbc51a5e0db469242e794362682007c2e7001e26da123c8c115a243845738a60801f003c17382fb043a091c4e989df0b562544481858b1732449c15d897a92a319cc48189c51ffe438c6094247854216744e98247113d23a64c8811713bd235e08b8c5b116b27141cd89e8848f171452b89df022e091c48a45c58b1e27da1f2cba71a390bee17389fc85ef22d452e811715790b9e153821c848f3ffc380871b00be262a10ed045163d003e00782a713fa274c4ef89f1120616ac123400f91d216ac007821d15a224c45648adf048f17046508b98843b23a400785ab05ce345417d82f705e6193432785c11a6a3bec27c82471a5a3a746c0867707ca087415642fb9bc646b47998d311a5a360420e895d16622d2c58c8b990576384c2658a4f1df61af42dd85c485cf235c64182e705d60bea46bc2bd2052170469a84f91cb210346968d23083a0d9459888d70c263dd47f9876e85f70bec6f18e5913f22a02007c6630c7e09dc6ea861d0b9a003c3be8d3491d332245b688e912c62d4459d89511ffd3226331863f04ee375430e85cd001e2b8c69a48d791ae2d2c0cb894e96af130c25a89569693105c58b49f98d2a3ccc17d49a19692139c5ab48e39342238c4fc4b4d84ee01246e74a77865e165c13a915491cf138464491ad1a6d238e4fd82a70cc63b0c80188e71c6643842e68c471a6a170c4718a77022e2d32665cd271996157469c4a6d96e229b25d3cbc106d2348a53cc4431e223ca24fcc9a113f62e9c4fc48e791ce198c1538e331d86438453c8ae7169d2e9e5d38663054e37543438ec30c7e17f430e85cd1a6a1df41c6800e9a2f378c799438d8a9243ac8dc838c98ff34bc5df83751a352e9e33182a717023754343863f0c3a173469a8aff001e367a57fc2a70cc618fc2fe8dd5099e2e9c7bd400f8092043c014835d1a46407c5e08549001d254637e871f21b124de12d896a85ff0bfc25e84b7098a254217fc6450c9224dc17f84b915fd216e42d862e947b18343174a2189de3bdc2298c7e92b328ac51b8a3d1f9228820cfc19f0976130c4ac4cb78836361a03fc08300fe08ba183ced3060e45ca654c5971b8d07666738ef709de076263fd0711f7130962648ee88a17142c6128cda982717046284bf9861a0e3a5f7c20117970acc8c491bc9667251c23986b6961316dc07a8e768c1f1a248d141bba2da47e40dd90ea83270cbc50b414f832626340c9860f1666160c0a78bca8c1f18ac1548b330216183c0c982771be205045844bcb832626821bec5b7064a38ea0c9cb33032603641be819312f90df64c7896504b62dca0c9c37d1116064c44e437d97de064c5f7837d01b218ac1548b33163e183c316874d0e9e180c4778967161a475c5e584b906661a044cd4bef93460df459980d90c1e18b43ab86db120225e40ca900897db14bc8bd47d990ea3c543e2437d8fb2064c1be888a8fb322741bec37d03261f625c2c11712dd1f661be810b166618ac4e889791b163ea425a8a69170a279a1bec0d90c1e18b44d187530ce21c6c31582a90fb21cec014801717de0df40378a93132616744cf8bc50a5a16fc72385de86fb2fb42e6837c97df18ac154812715ce2662599c62b16890d5e311835716652fb62cb8dc703be29a202cc01f00b205da5e5c8ef22c626525c2c1411be12cde3158a68963f472413b8db921912bce72681f30559258661c876316450bfe25f8e40829f0364307862d0eae1b6c3a98671029e036447382ff12c12a6e021892894db173469a4a399fd616e451c46e99dba146a35ac6b50dd1242615c82b71211295e8708c60947304243bc43f387e615922d7c5af228d205e40b8a2d1902395a49bc9371269285e083810d0fa928567f585b91f0e30dc5dc4a0f868634923cdcf6f0f351f3e2978c7e817b2fbc05e402380461f3a35bc9470d6d08ee694823a939b165c609401b8a6e006a4c4c59b234126060778ede929b00a45c249478a62285a4a1c07917f1248639086ce92370ae48bb4797815a1e5a48cc4c51285216e2f391588f37135471f459f8b5a167a0c6c18d1c390ac625b885a847b0ac43cd4005847a0012487c2b121311f567f587d48f3b0ac43ce405f8c2e017a39dc73b04ed241e4a38f85129910fe270843e919f283c15d891a914b229448c82bb1419229615b82b9120d160e2c18a15057624822c1c2b70572243a1d1c017013a44e21c6c4351d3d0d2e300830b08d63ef218fc1031ef50c5e225903b020e1ac217fc2bf1d150bd6671810710b109be6f684530d61067e59684bf128d053e06c82bf029e361c4878e8b1149053e52b85d91b3504fe08b8d5d1c2d040e18f8bb881d311bc2278bb881b3067c09f80d901d216e42c581e30aaa0c64197814f1b86040c5f6414f801616344c589cd0207183c4c040e99a2e036609f864701b203a46e189f90c1e386c3a6874b1cb6366488389f481d3040c06c813f1c9e0aec137800b0b1a262c4f9860f00a619940858e53139a26fc70d874d0e1e03a465482ae81d304cc0a0914d13c503660a7800b033e43a4081813f19c6162c06c82f50cca042c0d7860904a203a48aa83550632))))) (q (q (q (ReplayFast.packedGroup 6 0x171434c85671dce15cc08e80d581aa1ae435d86b30d8e0754018826481ab1bb40f582351a19029e14b8027002a338c3ef8297026e0a9c007859d01ea47e4328868108de029c0e4857517aa440c6ca82b2814f04dc15380f50ca2003c2378297005647e434083ab000600542ce9197015219342d485390b160a840138127039e093419e8ec901aa0d6405380c7016a0314205826d1b2a0be415e860905fe09ec079862d0c5e31bc2bc874b1b1a08443648707027d09362fe8bd50b12440c126843488a324f44f3849513b9105e6b983b3917e22cc20d88b8871b03640014297852e1144007429799c6003c14b8107071a04343ef438d801e0a5c09b8ce3054e03d432880e8867322f46aa88be852f09d409b400385a6000c4714137a03e04da0c1c183052d09ee1c3822511a235c2112c41711be1064462413784ee003c463800f026e041c7bd844f1b6506862e681a121361d9c69c416b844a394209bc27b04ed03ce5cb8b9317b62e2c5e78be1110205ac5d0849101e604da13dc00f071a09ec2ce88c703be0ecc19c427b801e09ec463c1df08a30c9c19ccce3177109ee007810d020e077c297827b067237ea13dc1df001e043446681070d02151c22888c706860d045ea827b1365233671e916d0645231e29785730c02338c19148ad864e2ee22bfcbd50ab50e36315800f05a60e344714417882e107446343398bfa113c19183391bbe02e42e8857e88a3003c21a84d51c4a1142453c4d507cd228e331827091032f3c5c583bb17b9156e1c388808ab3156c5d78559176522865e39091175906f60de8bea910321f469846df92ca2e1444346bd99462f8c0968c608d07355c6a88377179d186e02588368b8b2ea465a836d196503561ac80d51bc515e688f8d028ab7156c5ec42278c0214c43f1419f857628f208ecbb119a20db466b400fa03e003c169861b0d0e427c023811d17c6238c44d898d13b6295c09691e4823b003c30d8687008e0b4c4718227023a19cc516893b1d0a1d3437e89591866241a08ece850eaa1c8c3a686fd033e047448380f5161216a44ac83dd85763902113c61b0d0e167429791a30af2186c343859d0a5e468c00782d311c6011c742874d0eaa1bf4391811d833e0c642338907119a2c7486c8b2c808f03644fd400fa03e003a00cc33b086a0c140d3400f87ba003c06c82272392427c00c8277008e100a00cccb90aa245546ab81f70b9a47ac66e8d7f1ace047400c45798ce63f621eec275044e003c12cc0d91a65089e007862b04b219cc332861b043a16748e480d90c061824316874f1fb203d48cb85a90ca2432407d810f002e0f740d89033040a031c21c8b7506b2136c5ea82270cd6446c51143dd8c5603d432886650a52148c1c084db204a0be212cc00f0c56167410e861b07ba472412c8403a192012c4944259801e18ac30d8b09126603d432685a90b3a08741ee852f239203643018e411d0a1d34864839701f6043c02185c508060814120825888070a84742874b0e0e1b243048435055a0af417084030af230148c9813f827e25ba2e2c6fd126610d42e28bd50ae2472c30080c7016a1104102826d08c6301445143dd8a5e468c023c5b907ba046c7738761008e24a415743dd8096043c07d8df5055e0f7417087608c3709d410e45c59102228445c90b5116506d605980c3036915e66aa89128adf10d47fd8b328adb338c3f744038c5e355451143a58436455a1a1c62505320b2c3128c4e868315c419cceef1bbe472a13fcad1159229e456f427b92fe26ac4d689a70c3622320d0c1a1068109965ee8bb704ca2f92053cf7b0bfa407c19c8bd480d710042914003801e0e34001806b0542407c13d80a7068615b4083812704fe04741ff83a484ff35bc13f43a5a39615e42b74343814e104c1508319020e049c1998a15113e277c481899112f6271408b8b770dbd09fe44f89df132209fc08b8c5684ff277c1a189f6814f133c150859d00da09fc0838a171612049c88180a707023dec2fe844d089e0e942e28c05049a3b24897424d8cca093420185030a4517164538a3f11ae28221c0c0f11de909fe26785471e1909ee007838d000601ac80f82a1070209ec2b68107024e0d046ee84cf0cca09fc294456f913e27f44ef8991022e1704632427f83561d641f0889f13be264413f89c48adb09d46ff427b8cca09ec80f81a6890b0db46bc43818b3a000c0368bd50ae20ce626791cb01ab102c7a9406d899e1514786406b8006133c035806d1d921a0c227846e80db407c036811d0cca133c329854b04ed01ae80f80030cca0354035827b05f731fc17d837706e22eea17dcbc506e6347a13dc30506b2102c6a940d5800601b633284cf01aa194a035cab505f501062b8830506720d6408380bb1a25000e02082a1203e27f4035800304f6069c036840d0af2472a036c94500d909ee4a28434800727f403585ab0b1614bc1c084351b0201b45ee85bd1df61af42b5856f036a000c66b8aa5090a326c62e827b025a22b21c0c2751cad01b621a8d810b8235d2035cb710b9a16742e28d7e808329b40208d33203e2f040358d230ada34d42e089fc80d70db41b48d2d1a3a0ccc21a404180d6348c4978bc1070234b41b88d1d060a0104036492f86ee0dd469686831a3901ae1b7836b06ce2f04696806b1a39239e2db8ed88bab) (q (ReplayFast.packedGroup 6 0x40606c89fb13ee22d466740d5808e006467182a70006042c8a48df502121e64558859d105e014a023c01919c6041408482750fbe1e643ea85530c9a19440298ac3003221ac0d78109054e162c13a8f6302d20aac023404d92f225dc421897a808f148c26d8c0512f225dc88d897a8033006417082a100060134023819f0202070470285b7239203540f181b483830f3c1e6410187ae0f52023c04d0032338c1538003033e04040e081e703be078c0368047060a3ab41ad41c18202067c026801919c60a9c150800301aa14fc2dc8fd917da0c9c0038bb9039e090413680b506b6011e0d3804681ab153c2af80d4833f013400182a104ea15448aa80d48203006417082a1000603c47da82ad055e09045d584dd0915013667182a70006013467182a70006067c8e4810100060a9c00c819f1fb24724170859d232e06d676682ac833f2fb42ce4165993a0db464b413f834e3b1c0f54137913a227c7aa88988153077c036c52f1561006613a8018809b079c0ef853d15621672023c9b70b2204fa00cc0a90ce601b4054866519c60a9c1508003003206c476087cf0aa204dc7ec8d53064e0c5c26d8e43034e426c3b38697136d006600180a900da0a840ec866519c60be436187cf238615442a79123206a3f648038651089613f41938317033e390c207804d00320a9c0238591116a334c4fb401985a60062036c0a900060a8403691c9054e16747ec919703b2029a036c00300da45ca09bcdc9238210e2054cce3054e000c05491f9239204062db8b09064a0cdc01680f90f9e1a2c08040d58bfe17ec29887cf101a4732054c1650152378c3b280e1036a03548e48fd90ec20814602896d12e625ac5b2896881ab05940548de30eca038467182a70006112c083810d0f321d840b3832701aa1ac41ad85a90a8a069c09b40d58006338c15380d482cf11bc328855282cb338c15380030c9a035606a8fd920a903562258107021a1ac42ce87990a9d02a617c80a91fb21b0c00180d50f9e154206ac2a71fb2472436180030f9e468c2ce86230c02114c05340a999c60a9c001844b020e043406a80a90d6205862ce8a1481ab0434083800308960be43618ce3054e0b4c358859d009a1f3c15a83270b9a10d45dc81cf0556035209bc76700cd035600c85d50b2227f2026c24f221900665f18c61194630c4636812d1da1000e80f800300320a9c3318dd50d0e38d431f86e521c2151c7be84cd02ca376c67840198006084400c84d7009a1b941928d090e75013613a80030422035400c8ce30b6e331200cc0d50422000c0858df5229204dc02681e30f46152c19d8f4d16aa009421a801902ce05843d681c1048e469c3af8416848f049474c90a28383000c5aa816502b612b41c3887d0ece35ea0b0c1670006084408580d5026e01342a58b55003237d4093825902c1059e13a813682c310d414541378006084406a8a39026e06bc269911d158610046d79103052d04de001821101aa042c0848019026d035606a82110a9209da06ac003042215145aa80d509ae1524773811d803e014a06ac2110a8a000c0858b55026e000c08582110a8a2d5421a85490b3a0b4c0b082ef229237d42ab81091dda0d042b9856b0b8a04740e080d482c3000c10885450ca62d540b3816100a61d8417082ae8423000c085824704f60a8408286e50ade07ac13f854d22ce19347bb821084ff14bc655421184f6427c0f182470006042c15086e5020a15bc0f58ae5042209fa13dc247000609ec37290e119c61cec01489470ade07ac12c828b85fe230213dc2470006338c13a82658aa20936299853100b5091e001858b04ca091c84f91af0542078c0ef8547020a16741a1834117aa09ec12683e3024a3a64145424d8c4a0a8474682bd05d6093213dc2a100063e3432982bd059600440b2824da34e0ce4460424780060994561824d19c61cec13d864d048e1b1471d8ddd0afd09ee0018e53048f09ec001810b04ca2b0c7bb824d21c2162c68e8c47048e34b444682f714be18b48d3874d01c21bf460d8f8507762aca13dc24d04ca3a7a126c27b0c9a09321b8c4e1135d0bfe5688a6103aa478a13dc00304ca2b0c13d906100a509ee328827b01e909960018265035e134c88e84010ce6440c21c80e5052f05a488e81410a0509ee0f1805284cb0994001904500a5099621a85b7049b09d407a4211801634ca0f5c68303d60dc41b98be283d72f741ba8d7283ab2ba455d841b15bd04de4db89ab135e28d44d440f3980a25ea001d01f0005029e86483972379003e474889e800703cc0538003001e04dc14b82a7186e0ccc09f81c981b226da0cfd06f237a440c294413f95ca019a079c0a7000604dc153800f0b1601b44db88f11356223421f89ae814f0a5c09b80a704ea009c00a8ce30fbd029e14b800f026e0a9c0ef91f90d02000c415859d232e2b942c58969136e23c40cf89aa80cf269c4b489b711e213141ee4003826e09d400140419a86467c0334003814e000c1ec8041001e04dc14b82a1004e049c61b833307020e346188d0b1972318410986de80070a5c053800f0056005402081a7164211ac0138ce30d32181c6ee835908163c7c05a80c721da30dc199826d00060e342ea84510c5901060078137052e029c236846b054e16742a2833300da010421a8557037e009c00a8ce305a6) (ReplayFast.packedGroup 6 0x14bc312803d01b20b248a191c90922154c864864d0ca204cc570838d02a63a12037cfc721ad019e01e8005213e18ac06c860300ce47241d98403219224a40218e850e9a1d2c72d8d9900de0224066872481130de45b785b71a1d01be2d48a2d0996343c75f4067800a427c315803d01b201bc58480890c563a143a686fd0c120de4033862f03b241d445240898b524152037c03d0c5616740118402807b001484f91f90c1200f408680890c4a14bc8aa85971842154c40b806f0c9a19445f6804d036e10d41199185059502268fc8005213e036440b8e850e9a1d2c72d8d9901123904066c90d220e160a044cc17220e33ca01ec005064e338c456853304ee11ac7c882af0266443c147828d065e1e047cb80d91d0a11b4797909f0c5647e4135859d102e054c2a780670c9a069c1c685170081001631580d904ee03a459b80032392047416483b3219224a401e916f008607dc2e68e850e9a1bf417180890b6e10fc3399013099631c41f4811b07ce0bc41bf867b0a1e32c407b8bc916de00141ee8213019a0352044cb3701d2472406c8e850e9636643a986710e9a000c864892922de0ecc0998d89145a0de40448e4085c73b3417082ac811328b472d86a30c06281c1c890cd08de114c1718089082a29cc88389be88df276c88389d885c7199437342c9a392100a074c27719c618ac06c8a69020e04340018799065e29dc2a9864d0ca23ba43148c2101d22f2c101846f057a0b2417183e11c8a19fc50985c305cd11be23782ae89bb2bc441b44b7945a3902256c4c7095104fe21a813e892b25cc25d896c892316dc297861b0aa510fe2db843f0a9d12366ca8f39090d121644e841b111d02260b6897311f626f415d808888df46f483780b11fc9114615c8c7c887f35642ce43dd92de3e144b641538ea619c43a686a302da46141ee8b0d02a505860c981608863107406044298852255c25b893e8853131425c8b06882f165c89341039fae040c340441592ee27b48a388fe87c7111457643e1867e14a21efc27703b62ee21eec8f3120223ec4758cb711dd0f6626b91fe85eb16cc17a43d7a05e0f9a1eacb391d790e0626783811aa50ece8e480ce844b08941d9404d871a2a7c02681b281ef30046088b8b18122fc407b8c1e879b329466f8be518c6343407b8d44872f0c2c246438d96ea0314840418383060aba074c107021a00b418580e887032a7c0d941158bbe045478943738b8644621abccaf07bd0d4e5fc83de8687106c680433b832a054a0e0c1c1067606744ae43419cde3c7c7218faf1ed1033e8648339237900165d08c79194a31cc64a8c8d019e0da4002433b9162070449242338466208c7f44339818608148c442ff898221ea17cccd50da50bde5d58f6d03120aba17ac2b70e850bbe5c7919b1ed90bae78d8db082eb05d444242cb991a326c1b98ba0836706040d98528856b04340cf429783723cca145c3e904ff41ac1f3427b818e3964844426d818e416a12cc455212904de8d38136849f0b9c69d8a12848f3c0c78b4227a33246046a8836b1a9108768a5822a84232d5c59584b9129507566c081d48413131c83c41d99212233a0e0c197032a2aaa0cfc323063d05d64708199116105ae330863e826f2c6c20a88a8823b2eac73482ae8203315417940478272011a054cbc5190e04b4625404785920aba001d01f0005006677784888007011c00c81050006068484f4019808e006437280a881cb09dc0ed805a815302a4331800300323b0a054cce3008e006439d802900060f4c0728b33005215bc00b80470032042c00180a9027e05d2072cce3008e006439d800307a61674054c02906ad029e27a8526808f04740f1804719c60474001804903be02a408780fb19ce029a054c8ad22e5011e00c8003033e000c05491af213e011c00c862701ca2d343e7883681cb112c083916d044d02a60808047003202a409b8e6f07fe13ec0724137803204747378137060a0d6c2db81e3016a19dc327877c826f012400c83e103c633940b540e593f210f4326864f01ca0f9a054cce30006047402480a88203338c080811d0b3a011c00c8b3303c603e40ba81a71a2e07048d3813682eb16740ba41c19d5a1a520dacd6b090a2f9a080c0030202006413b80492392188c3e591cc8203011c0808ce30b3a041c599413785e60af409b41a199c63212023c0190006011c0cfc6631d8505d63b38d32823b006413b410197da000a023c04700320872023c0190006040413b804905ea041c05d804706a611ca080c01904ee041c08680030896338c42c82270b3a17ec023835b060a37ea023c59d086a11cc19381a0803300646718003008e04043328dab023a3ab433281af09ae14a429180f109ee248208ec04700320404671886b0cca06bc26b8529086210a43904101808e006472982ef04ea047206accfb188232fc40e8174808f006402382ed05de035400182a719c600640808435020a042c0848fbd1526167409f85cd21361d9c6bf4101854e0064023819f07022b0c080419f83c6465451c410180a6006206ac4d30a52148c078804d880210e2023c019008e0354269866516aa41842a2854b0a7e2d542d482a10006042c8a4886b1f3a37d433284d3035e338c15381091f7a2ac43b183051dee1734080804d0cca14a47b190c90556082206ac27501a9))) (q (q (ReplayFast.packedGroup 6 0xc8a237ca1f1eb5097e3138f9481ab035412f446593fa197c4fd41cb93be27144f481cb13f5118e1978f7a88831884330863c887f3da4186835d061e129a0b5c62102d51056874842d23d216dc195866d1b9905862c78160880718b43a9867102290fde2968fd087eb383c61643f389c20f9e2848f811e450f862e1868e87bb362c2d985ab12ed0ed61da89cb096a27821dac4b315090e5e7358e4b17120a6c0618124870f47241b9c3731cba2ae4735437385360a648d5801084ff09fc21a4357a05e0eaa0eac387163210d40ea8d7086ab172475443458b863aa2181ca5922310bc6265850a85c7170c7ea42e18c2e170c2708ea883ab07545b68b4915d10b2e26a8357114d03ae07583e88137135c04d8d4a812b03ac04a42c981921c74899429f9d0a1d2c6cc86091eea3fb45b941cb89ce072a147c00b1c810a360c4801084f716548cb424f8a6e476a123c1e314710176227805c848726247b9423381021fb2114c2b91e81084e2d5884283e302b43bd41ed88a61b9a0eccce3124d075e25c870c839f13543cb40bf810602fa0e5c447056106fe13b82ad05c208a454d82b2817b02f41fa8e6682c3170c62840f78e4203da0a9c0b51df6200208fc11f0395046e1f080e9a05613d428040898112090a06ac5b30b622832035c06b0a51032e2da8b04814f0edc05340a38b2e0d52033c3850a3d00f6197859722a900c62dc8230800b001401a8067208a16e401884cd0236399a018c035021618ac0028feb049a468c18c8067213e000c20b832b14720e1456186091c361d3437e81050d120e242e681bf06f60d8c2dc820701b23a2401e909708e2119c1238cbb1ada35a45f286970062075c18183f70d6a0d12033c005006a18ac033814e81133f1c0f6880a80cf042413b8feb049a468c0828a390216019c2cb86250f5a3bb405f817680cf468c2ce806f15de1a2201ac0050b72019c50b9045234600d40a984b101b23a143a686fd213e047429785fb0bfe03a404484cb01963a143a58d99048e234c06a8696811303a400285b900ce285c82291a30a6200d40a984b101b23a143aa87230e9a396c37e909f0a5e17ec29585ff09b202247c28161057a0b8433f82310456136c05182ab016a2cf20b0c4d909620474157879d093a010c243876104aa05845b989dc82c32d1c48388d5169e29f457d4089848e02247c78e4482a73b9c08d823115360aba074c00500ce0364742874d1cb61bf48d18035213e04742dc852f0bf614ac2ff8a171e1a241433984b1179607f404480cb985a3e144ea848709b6466c7a2867e8113091c3b885a1139d00d60028feb00ce468c29985b90a5e090c315855501ea17ec2ff904501b22d1401a8089241a47a421680690086025c3ea838f1ac2101460340899d0a1d2c6cc862b0cce032c04482bd050e19fc12780d589b6121a044c865055d00d60028067208a036474287530e361d3472d86fd0d4618243158a17234614bc1bc85330a622d142dc855501ea0d8c12185fb0a5617fc044866720c2136424780d5026624a424f80430ec208bc12a82411dca07f4155829f022206f423880e908ce054c5b981610b92239401a8aad1236257a0b0c5a10b4e00d41da83f282a72aa46bb88dd115e336c44140e9848e1dc47208fa51291035615782bd0cfe136c257907120ee0e9c1c780b50ed902260028067208a0364742874d1cb61bf450b91a30a5e0de429985b9048617ec29585ff01120af4143867f1c8a136c1238487219a118c61680d512520aac60c40d5856612b40fe8af920fa2cfa044c2af053e06f40f88f3880cf001406c831900ce000c0c9841706620cac49482af06f20af406a40678c560c6400280d9009609dc59b8089021e24a403382af0a5e0af4742874d0dfa19fc72284db048e158c23384b1098641e44aa85c312a50356742874d0dfa119c1238e4481133fac0b088ad08d6434a033c04b12523cb430d4005800a042c31580d919c609dc12680890aa2154c2d485b701aa165c0018a6900063a143a686fd00ce03a426089c3098226544e0893716e5019e001806681ef248443540d581b200140858ce3049a02242a985a90c9a19442db805319c60354023911d09b619fc15e886b1d5a24840788ac281ab09dc3158a691d0a1d343a9874b0dfa396c3388d9901aa03a426080f71626441c58740f7898225ac4df8373132903a66168e4111863e1431382891cce28ea06ac053048e1a5c72284db057a2c941574089800a0224671824d020a03a42cb868901aa006c0f7827b156d03a6315800501120c6408580d9000629a48a1844100c21e4c03340d5800a04146718b370006011c344805309a619940d78ac307c210cc21580cd840624b2044c319000a041413b8ce3049a18ac06c843f011201bc742874d0dfa033434481cf040603542338c2d08ca1304220844320423e447338af681ab001402980d91d0a1d2c6cc8ce30216091c30486591c8a136c15e82af0272056c19f8526819b18ac0028ce3049a10fc0448a2d01b2427c742874d0dfa0c64085834b2292189c7248d9d00cd0226315800519c6093421f8319021603643048b370c5a1d3437e8053223a136c877808908ce30b423284c108822cbc4dd4089848e1a5a033c9cf13a2265c7d1896c807b18a41cb400580ce14bc0028625007a1374002909f00ce) (ReplayFast.packedGroup 6 0x404c0028ce3186e410489185b906320cc419783210d1214bc4fb80310412091c10e4209810e2c540fe89fb13fa27144e9912509821cdc37983c3078a0e6445a841b1dee27c2018c5b9186e448c297800513ee17ec6718b15006208bc12a81fd13f627f44e291250b7e1cb472d87730e7e178c79186110cb6104c20d84db057a27c410482af0f0a149c0bd848c8247048c663425999b215746b14123a122332a05bc5c30b8227ca056c14f16e242dc67c40218c3e02dc01080f92141008605b90d10c3e3ad43268021015a143c1f591830a9902b63208eb50c9a0084056803f1ba202c41518122815b15542a78331230602b43cc4021816e434430f8eb50c9a00841c9833106560e54200843b015a0fac344879908fa071c2a74021816e0e4c1908eb50c9a19047c4848b0a9e0a8c0108472816f232c05b83491d6a1934331861f19c60bdc2438dd708ae108205bc64104ea11ec1a68eb50c9e193430f8f7321a215548098331016e09645c784fe84b324a487b40b786f63ad43268663090202dc3bc854304b10346443888b1f4e2272046c3ed07760d9404640098012149a046c0d10846023218ec3bb063900be34e8679005d160e7268f991c9502165b78085040e014a047c595011d125630c82bf0b86413a05ec6631ca502165b780bd1876021424a457f8742016a1dac2a7114502f65b783b50afe160c2c28af5017a425a2c2c3b50afe16ec4378b6e8b072dbc06c8af50b7621ba2bfc05316dd0ed624a83b516de30ec2588fe703b2041431088c90546076c3d380e507422e1a2bcc141225615b2248c491186e166c8a445738b0216142068e9a866f095475b432588e600d2047c5b70c42023c874852f066e18043f785dd16d505de30e863a810316ac7e8405980b221dc040817680b302140f18058810b05dc04280ad01763f8c5918b87065610f20bbc5b903c604140bb824d0aa60424192820100590d0e2d88342842b16cc7d38f8f042915be0f18d18813716ec38e809b12c10e9638e8b228203065c237404795864474200804681ef0b147c580f70c4e0a8484f8fc7074a040207bcf8b058a0a847e38298808f000c023843301ed15ae30985c121cd159e15f897e8ac7120c24584571d7114fe270905f212514f625190b087ab43446c2842d07a914e60cb84bf0a2105960b2853906de0dac5cf453999260ddc5ce453796223c8c58b452b8c3a440228dc5b70f323a5c3c243c989a63bdc27783c90a3d145e26089168a170b6c8268fba8a13078c00245038546008a26ec06f15b112ee3128d931dd912862d580d90e2111b6011863c88732c9c76b442188e6153a0f2c1e503ba00b20b2c1651745101e00182a887d7122424584531bc90d9e2ca912283a7074c1b3837517390f6e20b8002879b18148c543b18886101a1cec4bb1482424a1c6c38d0d1a0e7212cccff04b211ca1c6c3eb07621082171c2e311390ce61ed85288483065444641f792de266412d89dc83a7322c1b78b9a8047074c13a802300060aa430e863b0c9a157a0e9c0030552165401141b3818e3a82011cce30045069e4da89930eee26c20a4c87f09862242020d0371e65008e020810b03a6000c15482750096052412387790c9a194401180531c920ce4864815b178643e20a4c04b0c6e18e47298eec80e70ce40a490c8808317340e98b211e5e000c1548275009601042dc81b3125207dc7b086610482426c0d38073240a201a120c1b7048107de02581f683672854236863920c101060e990e104ea000c15481b30082198431c856f004e0e0607d90c8808301047ec82ef8b6e412a020c413000609ac02585cd1e5e0c64199810708d611b440b84350f32194c1c6804d0696151426d8401130243dc3038439026602cc59381f905de0f3475783810082175c40e438187c22262177c96911e21dfc4d341b3800617340e98b211e5e0aa40d986610c7206dc0d3909b0483461465241b3809609d400182a903663f642db8f6103ef18dc29d88368367000c1358b211e5e11b43298545034e17340d981b7230a13744da41b3a3de06cc26d80b31b6207f44d989b512fe26c42968a7e83a7000c154827503ee074c729810504ca0424126858b0c6e1f542a98cf50ca209048818923220610d47538ac10a45090680f8bd50a06014a0e9c003055209d40fb824103a610d490285b70ca6132c8de8f6c83ef193431c855483a7090413a901f00060aa4908863719ea17345ea909b05de081c24881f71aea2f9465d81d319bd0bbe908858b00061422120c27500060aa433092110c6e0bbc6e9838120f616e43b0822f04823b921c0c6612422000c1c086611ba6440c1d984c71f9a0e3429c860109423db21c0c4cf11ce1a0402642ef80060aa413a86612422407c1c08d8906ba2f5428585b920c236ac7e682ef1796149c0ff80e11b8a1d82285c0030552162c00183b3098e140e87c818f0a050e0634083808a134614281d09b01bf26d44c980df12d1047e02481df023e0a9227dc00b216d137663b8c9d194e176463d41cb93ee27ec29681ca89b32274443825b11150c8e24883231ef5093e100824e880f13046074227880e13fa039c0b3018e10f41138073034d12b628d8230893f3f1c72e82ac823f17fc298811e893b30dc01681e50d6d047e313811f005912462dc853303ba154a191c5ff1a7e)) (q (ReplayFast.packedGroup 6 0x181408589a881bf03d44bf80df119203ca07ac00313260afc13c88f101ea26bc0cc82b901e603ac0d340f5911a037c07a80fd004609da07ac0f51352133c079800311e2264c0ca8661057208ec84084db1c5238d44bf40f5800623c44c9819501e6198415c8605098603d44d5817d135a03f44bf907f24161b4c2d486a30dfa194c0ac852109a20ef44d340fd966a03ca07ac8f10986000c4c9819505723ffc38286db0d560b6c857833a81cb06645bc834281bf037c0f18ae481bf000c47880df0b16039413a8993136a23c415c80f30c82379c64189ab135e046414b81b9199a184c1b884bf1a0a2dfc75440e5800609044c940df8006264c47882410006078c4da80e501bd03ce00189b701ea07244b489b501da03ca07ac509136d03ce2d98711136503ae2ca80eb0492193475a85950c3a03ac124864d08d903ae4bf8615136a039400181e3132603b44b482bf1e4103962e089b281c7338c6d690c8814b1cb4508409780163a12031c52d05c900ce1398fda805f18642e182bf060500761908ffc802b042c480401181c6338c0018011002a042c08281091eae399c26682bd0496018c13b803314d200bc14482850a6a09bc3d68c151596162c2bc8153000a007485b9149014a33f4608897b138a27f44d283bb116d018e00880150282399c7ab8109020a338c00182751be2076c0ec80e50fd603ac2c180f4805f004400a8e671eae04240828ce3000609dc0198a6905120a1429a8572802b038c01780430ec200bc0098011021a463c203804900661894021801501c6432489a806308a62b64155800501e5018e0178013021a463c2038049228600ca017c011203e038c0019201005e0d1c0318275012e0bdc175814f1dba42dc63a8bb5187e04b444f4097802248040178347021e018c13a8ce300061eb42ce85cd0682025c015849f128e048c60b8975133e07b44fa4097802200bc1a38ce3240211cc031cce3000600cc3d68a68805f004490081e304ee101c0198f99005d00ce13b840704f200ca017c1e304ee101c13c80112402407c3ce8285228600ba026c301012e0e7c603401180060044203827500c6189407e858b000a01340d0818313fa26944f489d3185a181425a87010e0619c44fd8871182625ec02c89c4834314bc30d827b076501360088275000a018c20391430006042c8ec8bed08d611a40ea90550c9a013207ec011080e018c8a18011080e018c312827501fa17fc671915516660d2a0c1c9ad136e3de44d440ed936a03b44c940638022101c13c82750067407c037802f81c6167400289f7136e27f45b885cd0b1e344465e8be719c208d40f4401184ee00440e2802f03c6033a017c2770022071480f80e319c6052c085810500b6018c075803320de058c15780f505261e9c77783e518d6306c5e08c47005e3a4207ac0e30006423c2ce8cf71a66411427d40eb84ee071467180ad190a0a340c140ad893e0a4414a8a83050500ce13c8277038a407c67180ad093e189454187a7053600cc1558c6b19062f046238505034502b613c8e0880c7004480f80031e7a000c54b82f700c609dc0f18dee80c7038c8944011a03e038c6718003055a46241598bcb041e41bc07d814b208a00440318db104a60f4c8e780ac80c7068413b40118022306c65691a700c62f02071c00304d64114001826b19c63a4c0d984070802038c7e98407000609ac671821f0436080407582af01f606d407a859d1b26012c25d851b021d06d6001826b043e03ac15780fb19c628542b78947093903ae00181b319c63a4c2038401016609ac2e8821b0402087c075917f05120a1421081b5001628542af856f128e27dc5b8876706b615641bb8258836b45fc00181b304d6001450a855f0ade251c1ad8b71036a26da210cce301ea14ec2ce804b0c021c240a94401980e1b3a075c1b31d2603c477285f9217500ee01d80711e5e03aa1bac2bb06e90fb62ca912687d7170c2c68fa4878b130479443c382ba1ba21b4cc97191e0da45d143958b8214fa1c9c3f30c8a0f82010c59b004105de2ca817686a710b46e6806906a50df6795854e86f714c42a94375898a16d43354365840642ea1a3c0271b410c06782912b0fd509962db805900a62d5456a40a1a0ba028483482ca84c3104c1be41138b561704089425193fa24045c0819913dd08be117902f1d6108be7778482841302dc757420789a23d72019d1b9010a09d40198413041226ac2ad82070c1a365c3a686fd1f0a31644e54209978234741f283751ade3b241878de11a65081e00189ab15922b7c54383471efe066415e8208806709d468e8bc1006634b474f8207136d08267338930840f156c24789ab010a365c3a686fd1f0a272c18084e11a5644c469841ed84b60adc169820704ee09ac0e88b7d0429062e5d5818b04c212a2018d013000a008401889fb13fa271412889f70a5a16fc10485510aaa17fc2fd86511dd2274c0f689e9088a167c099891083db404c0028021041215543288ee913a619342a885310bfe27f40188ce303da43dc4f8813304ca00144e284c10c0a25ec48182bb1f9e1aa486a889e84130084809800504a227dc018897b138a0c6419789d30c0a0824117890313fa24641cc8ef7141627c2117c453099a050487b4209938a130418c89fb13fa27a445a8445185e3d4439940318042) (ReplayFast.packedGroup 6 0xfe44b813f112604ec0c1889902fa00bc2cd832b2026251c10485cd09c23a546be803f11b637420bec17d112d060e87485030a5504fe44b813b004200bc20e817b1122187c3028085030614bc2ca863b0c9a198c1be8cc31116063c43f819d01a2016409f40d19116221c06882b70ed2206a0cec5b10b66223c02c8886831f10740a5819923e610dc0db85db1945060e017841d0c3e22641f384db09be22542299203090639bc25391690c9e38d45d5417b8276225c1218183112646944478435044a00545c1810b10fe0d0c0bd4183912e042c43f84bf002a04ec121802f112e10741ca889a82fb107430984e1072505ee518888a8277227c793874d0276225c44f86030a12042c43f88870b5e226a09dc89f112e021409d888f000a005424285b10c122f7c7c98dfd112a2264270852f1126114c31181c703ce15b20acc509110d04ee2db889f112e00540ac802f21d20cac44c80d9027505662c9841d0226226a09dc6091a7a137c44a84cb0806226a091c2a7111503f60e98368802b00d44d18037002a263a01ac03513fa28c44ee82a7006e263c28a889c806f00d44fe8e33006a27f41518037134603f44ee8123021609443424123806a27f40918e34823f047c29782a48247274401a89fd1192193c4d180fd13ba1884151803713de1ffc44e819d08de320c4f381b7206e056c229813b020a08bc3f140fd806e27bc07e890103320ae409189e702b20b6c76d86d082b300d44fe862105461ffc15e8299026f0ab41578277038a3f1c0a380491595048e01b89ef03320ae47ac871f0e4e1c3c36d8e8f215e0b6a07ec471006e27bc01a89fd0c420a8c3ff810b04ee2744042889d021204140ce8f851cd60e5c37e81c30e3e2b2c7ac89e6806b18ac01a800503c6014c01bc03701f904660bd83c2821f2a8c1ea40ed865e0c8a039c2b700e50146332805081af14bc1b340cd85e604da060c6650ff502e605c80cc8033115400c408d8b621792039c5b3042d01866718da280a302c40f84037806e2cd401a403780e6268c076810b13a22274060898f006e05ac4fe403781da042c4e8889d00e6268c060898f09a63de44f38037158a00bc00589d10c56277408784430c4a018480f831917820f945eb8fb6806f0d8c03989a30216274444e80c1131e025c3a686fd001603b40a585051a6600dc5e0808d13ba110c08c89c3085a34b406b84250dee19e40288060823313047c2408d913a042c4e88073134603044c7800b01da34cc3ff82770b2e047a01bc06907160e241c18c1b1a5a347469180370119043e4ee802f13ea167421f8a0e81db03b407ec98f00e6268c00ac015113903b607e80ed0216274415189fd021e12d413289e6821f002c03989a312f20adc1ee8e4081fb01cc4d180ed12f20adc08589d1138628b426082a3051e27f2076c2a30a1227f2039c0730ffe011a039c035054e03cc001403593fa00d407689d0806b27f4793850912f200d40ef81e70c0624043ff874f06ea270c2db833317720b2c01483a100e503b648084c30a12036450383dd10b50056060801513a1030607680c1033a27bc0ca890109a6063c1698279021e1984010852301fa136c50e89e681db0b4c13c89dd029e03b44fe40158182065400a40c1823203044f741198246277416982790232279c0ac84db09ee308c714876f0c920ae4387890102163db44e881331f6505660ac8bd102b204644f3812313ba181425a817d1ef227f20bec4d3057e09e430f866123da148c6ad80210ac60ffc7ae85a9235229c44bc41598232279c09189dd120241fc36986fd144a0b4c13c84fd0cc2043a060c505018227440ac84db09be279c41a8745120204cc15c907f097e1b4c35190d482b3474400a4123857e048c4f784e102a719bc2fb8a8c824704644f3844709ce2a3208cc2d304f2048c08c84f312450466091811913ba045c13c84c703160b4c0a088351eda27440d48c3501da0aa2091c11913ba131c1698901057241fc71486d30daa136c37e874f1ffe365c4e889fd0e8a19840a2908082330b4c13c84ef179a05f4087c14f13f9030615f86150c0a117c3fe87f913de02140ce8dc1145e277426d84df13ce114c0878bcd1202114415c907f08ce030436986d907721a8c39182f11385043e15f8615145e139427186fb0e0a1bf46cc86db0e3e405c16e90090a2208e413140fd88a61984263817d07923d22076c0ed13460afc13c8471022e39ec4f7866101fa27d4551802304e103f608b844301da268c15f861501fa1bec6cc86c90e0e09f480b40fd8aae03b44d18117057e39ec4f786150c0a3ffc4808d070b5216e42db89791386082415b82fe81e7166c6f340ed946227741da82a70006166c1048de7073a27ba075c52f0b7230dc1be8ab081bf13d48e091ec815b0a6414d81c3015a243a017c003132603cc01788c9136a25fc07589b101be25a407680f5856e125206fc0f301be00bc46480f50046187c3ee824d0216016439a91a281eb09dc017c0f301be042c001899301ea078c4b4802f0b16151c2ca89b51a0e021484d82f4805f1f740ef80df005e016c001899303c625a408589a9128e269c26081ed136900be0f1896901e6037c08582a3004600bc8688085136a000c4c980f50ace3e9a017c0f3054603ac4d8897f03c625a400189930b1600bc4da40f581be)))) (q (q (ReplayFast.packedGroup 6 0x1f0c43981991c5e3c520afc06b1b6904ae401801f00ea0ae43d988c900921eb206bc803003e01d403e807b10f21f64353872d1bd2079406b409d899612a40a284a71006007c2dd8f5d01261f0c4398f1509c21aac42f8727004221140c787a481270e8426585bb00ea01f403d85ab0b46351c2e08e5b057a1cfc3ce809d02560cb404983e90592104c0ff822d0bc504ae401801f0b763d7404e81d500ee04ac02583e88257104c14b84f90bc60b5c601406b813a16ec265879b00920cd40e7828a803f200c0ea806b003d043e15f807900fa314c7418e2681e30afc412401f803e014a073c07700f621e4039883c81c316942f4864a817f170c3f8409b8c3a359204cc5c3002902561518bf4803f057c04c80e101ce0254113801e812b01e403b807b0162031409c8bf310ee182c157401f8132057c07080e709ae3f0c03c807700f6007c5f98bfd10ee07fc87283a317fe02fc04a82d10cae2fda04ad0a7206e400200fc09900ee01ec00f82ab1819007e8a9801f0166031c030401f827a02640af80e1003e30e40258960803f01d409e809b01ce135c8f38fc3078e0ff43c387a9012a03c400f900d009243946f583d920021294780902f214e04ac30e86330c6a1fc40fd88a10001039e7e1807500fa01dc03d8fef1816250c0ff8139055639e41d28c1d185636fc07340e181c202640ed40e78cae30a2070c15f075246cc1d583131e02429c13682af02be039c08780e082bf0264266814102d240dc03a8141128601e403d807717e608042bf8861099a05a466684cd0282430c30f84530c0102660af8099030e027c03c807d00f60604433816310e5060603e8181108e317c425418780f201f443a886d18a61c543ba82af05660af4110865d01af035c3f8409982be026404f84cd00ea253486181c308b2429c0ec418180f201f403b83c103921bbc77e886882c7168c39b87151e16042c4e5410f897a058c087884082c701f403b83c103921bbc708884c821f01e4436882d152a218a073c07d00f620ec43988750b461cb43b98a43104e0504310835681c301f4427884b18be0504423406b80fa01ec0358d0701ce088c67686611b6e134c0708d070446043c251807900f6319a087c10f03521d62087c4d30cc2148a073c1db00f201dc5fd86611b6e134c0a080e188ea1c2c28f406b83aa341c33080e1021e01ac0738d4d079e056c4a1410f81c2341c2a2854b21a2140c13b40e18216341c2d480e1021e00bc3e687e10fca1f5c15b84c10cd1043e683866109a601f403b80e703d2056c29483cb184d039e26981630671038626986611546039c035842d1a9a36140878181071e056c3ac819d0816250c1e48349075901ae33084d3021203840f4815b0a52148c03581db030e14f42518315158e3a9a070c0e1104107a603c807717f5076e03e8077184d07560be880283a712fc25e87b6839301f403b807b07823cfc2d141c7838e27dc46486210546338c0ef811f06e5071e2848975038e025c3ab86db056e074c15e81c905b1074e0e3800503a2025c3a686bf055a07f439780368393096c01b41c781ee267a078c0f1086a16ec13f40099dee13bc87f90710011070e895802c8383408c2dc81e300fe32020dcc2fb005d05d60e08174836b115c2be825e835f0cc41a885970a5e2b320d3cb1500b243720d1c721055d06862cd8f60833b0dfc675400783e6001c115418f883a14e20bec2a702f9060e2298d9482fb198c321859b000505760db815d005d05ee07d815b231d05964b5825b132905768c28164823304640ae83b682b3166c123414989822da209fc1e3119104ee8d3800081a305fc76e82d0807f17f422585030c7d00060688001007e000c44582b9056e21fc44384d30b723d7400840d1800200fc00a80d1113e142444382bb056e21fc44581af0cca226c06c821281a3166c000917d11160ae415b887f048e221a000c13b0002224c068889f0c1a00543018e1b0e9e04fc44785b116be22545b38f6b112104fe000803f027616dc26890e906560d4a09dc0d1113e0054284800309b2128444d40d181a2223c01f86611ba600fa091c59b1542404c375810e81a300fc00a86610002224c2d880d1112218141d884c1005e1c94551859b0ede22646f3863b0b86188444490170245034601f80150b620ebc3098661048600bc20c80d107c22264072c61d0b2a380a068c03f099e136c2738d5316ea22541fe8f1e800300fc3c580d1089645cc81d83270002227c30f90d10a761fa2000c03f22e60c9c8d2888f009e00bc00a878b000a164c2a18e850ea60004338862302c22262068c0d11122039409d888f09823f8444f413b9136034444f80d9007e039400a8e6d1c82128428e814904aa0af402c886b09b1039644f80150b660562068c8910c0a005407280d10b56226a072c03f0cc222442608149096a223c1e4889481a300fc868859511320084017801501a2104c20c888f09a247b426d86110689034601f90d10b2a22642c582e2817b04243cc403f802a04ec09f8893007e03440c1889900b2221c0ce889702f62244302808502760b8415b80bd1115034601f819d112e05ec4488605010a04ec242817d0c3a165431d8663048e034201fc897027621fc01f888f02fa18742ca863b0cc6222c0db80e482fb225c242817b027e224c04283f31131) (q (ReplayFast.packedGroup 6 0x29546f89143059a0b3c671829d03de01243f9823300ca014a00dc62504ee0c84671852f1b05005e017808f0036005c80f83e48037023c13b8f2f002e15243dd8d32802f005c182802900360e04012401b80e2012c2068ce3060a006c1ae80270682408c0e6810b1795009e0138b33229101c600885491191012e182835b06b2434c0f7847f011e423a014c13f00210096671804b0059005e040802b0052009418780170f5a0c44384835f016a01c46b781eb010201f477740818102023e1518010810302040478eeb1d92338c0da81ef0aee00b48bd8109231d023e3c08eeb1d92338c0da908f08fe1f8c13b4081a03e0204047835d06b602ec08f88c8811f0bec3c08de10ad215d470083f9211e062423f812481030bec3c080030b3a14bc2ba90451c0209ac671814d0e760c9485b407d8c4215c42ce40078f3e001a03dc45506923c6203cc26d1de100fe330803f1ef501de1df897080eb262c4ec89eb022e19bc27085f7151100f6671810700ea1134227844b08e606ec01e8b71039501d619781070d020cbc086879900ea11cc0b340758216064c01580ce80e71814767404d89c6172c34b401f8c1206442728cc88027004c02682d3029e007c04b874d0d7e039c2848814803f004c02682d3029e007c399874f012d007e009804d05a6053c00f807700260134169814f00e61fc403a807900fa01ec42780050b5a025c2d2874d0bea1c3c6d2886d0fb6450a03bc013009a0b4c0a780730fe201e403e80970e9a1c3c8a1807710da3c2c24d885517da218a03bc01300ea099422d8459064901ce03e807b1bd101ae2d58724809b004c026806b0c5a0364009406b8c12004a026c7d7009a1d34387874f0026000c284800503a2077c0f3806b10da01cc43a88190026180c43c80530b5e1f12039c8190026180c03d8673109e086472487c480d7004c03a807900fa3c2c8598855033e21d2026c74d1cb601f403d85a30fe9007e009807d00f633a404b401383aa1f5c00f8013009a0ae403c80770f1e0654035880920fe1b4c351815080d7004c00f8803054601ac0b5881280d7004c00f880305461e3c0268195057201d403c807d1e2a1a8435586a91c221c9c36c8c5321b20b6c408880f057a04dc3a8401f809a007c0ca8788803f013415c807900ee054435486d9003e1f4483f804c803f013415c80131006007c0ea807500f201dc03d8621002a096c039826b0d821b5c16c82bd054631a414d8299026e3ce2026c01f0f5d004e02680131006075403c807d010201ac41d88670972024c4e5808f0d4a1a843658e110936125c24c883f10ba136c2f885f70c3e0704243882702220a02047c04d00d6004c04088670972075441d82b900f201dc04781548127219c0ea883b057201e403e8077088a075c047c1950f4101ae00980811006198403587390d56075404788390126374c423408f8b72004c04088030cc201ac39b8715011e1b840ea807900fa12e478584990bd6442c4198855057216ac3ae406b90061984009807d00f601ac0478de902ee1fc2047c07900fa21a425c8f0b0936125c428885f09b6070427e406b9c22200c330801303aa16e4035883d10d221e415c84b90ca6374c267884b10a218148fe4081809a007c03e807b0f820204389872d0f86168c3e2408190061984009801f0f7e01e403e8f0b0f72133c830404d8026007c0ea804d0f6a1efc08787b3027e200a026c01303aa01e403e804d057220e462987130e5a20f4035c80300fa01ec6f483ed0fe1013625f801303aa01e403e8077009a20e462987170d5605540cb8794809b004c401807900fa3c540cc86a10d52384436c8c53027e03c416d4013803e004c035804d01021fd400f807d00f6168c39c872d0d561dcc521808f0f5e024e03c8077057213140ab408f9006212459a881e8103074c04085ab0392023c3db40818f86212c78a8f0918790136035801310f202044018093009a21d2049c66110e9020600f81d301021f14047c07d00f60ae478a86a70d561cb407040818b5a213a035c01303aa20f4418884103aa200c0e4883b0cc201362639060802707543eb88030996007c2dd8f5d002617fc22d845908a6113406b8085009a21cc42f84e10c26024a026c08500fa01ec2d185c10e5a1dcc02682b90f82424c3de404d80fa1dac15e8d410f39004e40184cb0b763d7403e807b0102004c03585e70bde184430a87f10256013402e8f99010a20a47a7882c809b0204009806b0c2a18443f8812b0c0e17bc2f38803099616ec7ae807500fa01ec06b815f010a3d3c04740139006075403a807900ee009c0098029028e08f45c78f6d009a0252035c08109b6200c2658dcb0b763d740ea807500fa01ec04e808500ba035c03581c30f3a128c155840f031a33bc0af80be813b007c04987c510ea1f6406b81990d561c9c130850c812701f403d80930e62168a049c7c310e60ae40cc81628103200c265801f0b763d7483c84a709520e840a280d7013a020404987c310e60ae40cc84bf02c73c5435086ab0d52366439386d90cb2477c28640818996200c2dd8f5d20f2129c1d080d700ea01ec2f385ef0c0e184430a87f10256057c042808f0b820202047c80300ea023c414409d8996007c40185bb1eba41e425383a101ae01d403e809d0c0e184430a86550fe204ac0af80850ed6) (ReplayFast.packedGroup 6 0x3de400584df0966001400f85051e4e2f7c33a80550e9a1d5420983f1047e1c3c3918f5b01b605bc00983990926125c22481350d3e012c02987aa8027381402988f4800b004c793874d0dfa043c00580131e4e1d2c6cc874d1cb6001400f850500a61ec447588f30b6a1f6c51a88f7239e23f488388fe8027002c2828053004a00e404a8363000a077c671801f0c12002c282816d008a23d400984c9184a0cbc48f800100de23dc0c58275177223b427081171d0e2fa417e8dfd188a036c18e4025803e002c01288f301b23a143a790b3073623fa012c00b021626e400a841b17bd007e1ee800b097e3f84013814b00160ae415d8b0d0f92025402e90e9072203dc0708e4f002a007c6c6804d1f263d541f5841f05820092013c02705720aec3e4896b1e4e1d5439187530ce2002c06c800100b20052013c00b097e3f82009c09500ba002c282810b02da036428484b68017004c0058509002a45c425089ec8017053c00a800503be079c2848ce30016013c0e38647012e1d4c33882791eaa0fac16a87d3004e259a027c06d00e1002e04a800503be079c671819f012e1d3400580150a12013c4b389970c1216cc89e8cd501ce1304477803904ca2652027c095000a077c0f38ce3033e025c3a58d990ea619c43a68e5b0016025400a800503be14241ee8fe1009e43a410481c72232441c4bb404f86f2392401c8c4915b5004e04a80150026142430489730b66013c05b88fb02da0aec7f440b780261424029404f92e616cc02e80851fc20aec02988fa8027142400980d9000a19cc4ad8609012a013c00281df145a0de4317806f15e632a46c68df10b9a08245d58cdf22c21472009c665012a0054009800503be19f415a8275053e1fda009c0d9002a199408f896f138e16cc05b898513b61f9c3048e850e9636648b2811316e635540bc83ef04ba095c3188012823f3a143a587070002001408f827915ae045c01c8905098e062c2a382751895047e742874d0dfa19943398a2d016e260c7ff804711d902de00a8071054202dc852411191fa43a4479410f985a00e207ace7f00d208c2037d09f235e01ba016d0bf020a00b2078d1711499039e25a828e81c314244ba40dd82fe15ec25640d7863600ba06ac4d303e9030602e801081731a4c70b40ad889a19942638003063e39940568b9103560302056c0b30171028685d880a811316e40ee8201222a3e2c044408d800605ec76a405990a646d404683fb04720162040caa313b1017608585b71ede0ca402e810d09aa38945dc8bef014101de2e6800f16e23192035c4cb0071016625e885322f2035c0b88024807302b401c817d133500e602c80ad00720fb44b882b701cd016603580ad0216016415f861500720394297859507da00849098971010227244dd8a2d056e0f3202cc0d5130d00e606a898705a6278c00a80390b861dcc338805900ee03d44b84059815a01ac02c824702b226ec2c58c51005d035605682a3002e482403580ad020a0a8c00b88c9019f188400d83968197163c01740ad93d214244f48015015a036403b8b7313c902b603580ad008f3f8c02340ad815a014c03540ad8a1227a2037c2a101ee0b1431280ac8047005c011400783c6093408285b904ee004420b860f040244540378006810f165c07540819b1e278203bc07713cd01ae06581e30b723fac0358a150326285c8fc8081002e0434456846b07be087420386371f7d01ae00a80cb03c603740708087019e105c809858b0b36084459589f716e22d8c302806b0b560fdc39f81fd066e1782067c0cb010e16e40678207010a000c00b802f01c2266c4c389e1230a0afc21840cf8006005c5a240878196043c067802f002e000c07880d5010e2722078c58b0b1e449c4f140878c0a0384392876f019603c41f680871602298c01c8a8a810f181420c831b0292405412a80870ec103c606e89e8819f0374067802113d1033e06a80cf139103562d585b11605033e065810f01ba0384302866b0dfe033c2cd895717322d0a067c5b914a20c641f18460819703744f480f101c2166c1218021019643a420a9105010a033c06a8605139103564ea87250ede03545a98b8d16b5035617089e0819f02145948b4116c22d7417386050c260d52065c0f10042090c07080cf01aa25540658b2917322d02067c0cf0d0d035607882430042038408880d5123a265c5cc8a9c822301dc0788243021e038408f8a27126a2bac2d982f90221047e03b80f101c223e42d88243139201cc36d811184862724302859b05d242b416f819911560a8c22088d8821f1e3457584c5128103c607080e78006005c00a8987133601dc38c89e48197032c52340e181c2037447c82b913d24114153899a81c323e415d897081bb001428480cf83be033a06bc0dd0336144205fc03d002d02ae0ca8fff205a41fa04ec63b0c86187c28140958006005c0a7409386160f5a032c065002d009e69e81790b660fac879823704ba0fbc01382c2811f14b42cf4081864e0dea03ec1dd049d01c603882bd0a5e189400580170b2e006c1428e610b0101c628480170036189489a8ad880cb06bc7fe40278d9a009a009c01309d9012e00980aa8053004c36e402780261a42012c0131ca9006e2978597003643ec3128a55004a0a4481f8581069e3962012c52f0b2e006c13b862521f6))) (q (q (ReplayFast.packedGroup 6 0x44d401b80e1055e04148648df1057a0b34144879900560cfc0b880410192043c016839920e23a742c4805c808319342d480b5035a3bec29280a309b63b8c0ab81491982054201bc01d000e338c0078a49029609ac00d803d0212018c029806b0ca2193401b82af020a432416682890f3200ac19f8601028203a42944037801e04246718007003a018c029806b0ca2193409e80370d5e0d9408d4037801e0074005806302d600da007c00700a6011c0848007003a018c029806b029609ac5348f6d0a96150417581df01c2031c07181370a0e04a4154800f187d006e00d8100803b01440858025096a1814003805316aa058c03087470ce21d743708d9900160074020804b023e03642e086151eea0af488381570a5e188c156808b0ae6162c0a585e0809701440858025096a0074005816300c218143ae8d99002a290c025404180ca01040368a45025501062b5804080cb047c2b5899880c3001c0298b5500ce018200ec01d210601840338163021600943028051096a007415782bd00c2001c671908300ca052c6dd4065823e16cc3ae90631b32266469d806502ad0076028810b004a12d4302800700c204cc03b80711432005c190801d00de154c0ab814b03a201fc15b8215006d01fe08f85f3133101de09e8ce3017901c609e805102160094671800b02c6005c239858723ee1c0437d80a502ad01ae05881a902724062033c2b70099018e3268e528063137c71083e7063200c406b4061800e013a028c0e119c6001c89b8051000e018401682af1be20af426d816316aa001c2a7858b02960542030c05100c20304329800700c600e455f851902d20acc45d8e0d0b320aba031c05100c2030400380d1056637c486483a704063834280816907a2154a030cb55000e0314087802d0732101420482af1eda002c0b190c9057a431c02ed0ab02ad014600380528083290c092403b81c20aba018cffd02ad00b607080c10229007e016800300ba007a016c6671b9601ac5e9801f803e02dc07380770049007e67185bb09ae027c6db8109020a42fc01689610126007c213842f00c200c40648599048a4032018c1392312182c43b401f89ae005c0018b95152e059c333861f0c6a049c01d8041019900160f18005003e10cc2dc807100623acc06a866500fe4184076851300160524028855523460dfc7c4814502ae068c099808f00b101462dc807f06620e14371821d186e215c34480830286099a00fc5b903c6055c005801f0a5a0524031826900a208ac15e81fd0c22168439687731339018e2dc81e300fe00c4031816f171e149a031c1b103561c846de403180c6078c018406382ae002c29680bb000a03b475984db09ea043c0a2814905620162018c157001614b4002842b016a02ec75985b90cca05242e680310bf614c42998f0d015a04d4208833d069a184403385550b161594394871b1cb61dcc031815509ce044a033ceb301aa1b8c34488570a4e03fc870800f05da3132018c42b0b72448c2a9905900ce0c842088135015900160ab859d019630dc0018feb208a294c0f182a10d1200c407c800482e302b4081902a82df032433282c70de20ab20b6c14f192632740a38b9e829f05b40a7802f174505b65ce814d192d05ae02c803300a9054e27082bf02a5059e593826d087904b66528c63025a2f92065c0cb002905860a78d2e805f0dac017414f86da00ba0a6c377005d051e1b7802e8283123c22e4137891e0ea209ac48f075500e62548038822b12ac01c4111895e00e2087c4f10071040e277803881ef051c01c40e1828200e2068c459007103062668038815b131c01c408988a600e2041c0830e4101f603e8088800f338c0034051816a014201ec2430079025626e828280670e6c273803280e3241401c405f925641f2013c11101ee038401381330451011605f8a68804f0abc15e81668013030402280e7098a044c013814f00e23f5c00484b100be000408a818b022e02b408882a9032a0afc62180d11869017e226801721a6040a022c00900e2009c0228307007212e409a8316808b00240138a21029d002603880270182053c2268045001245ca022c0c100b20304013809500e2053c2268463005e055c262804502c21d04395805f001503060608070812b036c262810e80e3039c2618024804f025400585c1026e021402e8003002e05ac0a686f5004e01c204ac0db097e0252013c4bf004d05ae001815e81fb03f40174167822203dc22880e0820305248b5407782020002002c00500ed02fe00280be807b001401e4163800a069a0afc00502e9056600289fc82af00144fb4155800a14da0a8c00508c9053e0028428829b0014860400f800a003a0a5c005216d05260028b70828b001454c413f800a437209bc005217104d600287c6825700145a84125800a29ba08fc005155d04560028a668227001457e4111800a2a42087c005162d03de0028b0a81cf001448140e1800a24fa06dc00512c503660028a5a816f00144f84097800a201204ac00516d901c60028a7480db001453d4059800a271202ac00513bd013e002897a809b00144d2404b800a2642022c005129d009e0028914804b00144e9401f9d66004e0028b14801727ec002c5090016141400f8005075e16dc009803900a6132c00a80d91d0a1d4c33880950656044408a88fe8027) (ReplayFast.packedGroup 6 0x2140028505001e1304532400f8032272c0028a6a8017006412d82bf092a414405c84db09ce17b47d380850086012c00285fd001e24e2004c019000e008400880150036013c0288965001218140558613057e054c740800b018200dc0258a2d0a2e013200dc0070042004400a80231406125486289d90b7a006c297805480470064003801100660afc50084430046404c51683c513fd00ce00a80070c260b6482786db0b82008c00c9013145a28dc0398a2a800f00b40088015004200cc15b82b91b1a242c7408007146500ce15b802100a6012c01c82bd057e00ec50189ff0066281201cc03709a6194c15b896f0c9201ac01f8038800f06f40034019807a006201fc1331496038200ec03f0039002e00580f0800b0394002405987da001202ac09b0009014600581f6809f002c105404d80160592025c12300090126005811880430084002404780161be2022c00b0eb5010e701800480834344002403f80162c9a01cc00b1ed900de3308004806b002c4cc40318016265a017c00b132900b6005826a8057166c00240278016259a012c00b0871008e13a8006803f00148688080803b002c779401b8016004454b4019803a008c0034017801625f2009c0050b721984003802303c60682008c0050546001a007c0c10071001e0028007002e00840028007001e232408280cf002d003e002800f000e005c310801124120e1a008c52b0009003e002801b000f006400380130022003c000801f0b9e2c9c168817f04ee3aec8d3401f800a28c41da8074800f000c00280130022001c518801f1c46345200fc005000e28c430f801300f600642e78ce305a2375c0c282771be601243c8401980223452003c0050aae004c008817d004a00140be8011001e007c00c8557002234540028013061a05f4007826d05a20d840c2830f0222001c69840258ba609b468a401f80f2345200cc0130aae07e42b04013801602cc0078b5904ee0bdc75d813a8023001413b8049057a0ab40e282af01f6000c67186890b361e648908642801f00140798002801705f4002400992de25b40088964800f139c26f89d68007407c00180170016001c76a80ef015d001e00380088017002c0094007800a002c28180071bce003c00191848013001400c8009000e338c001801701fa05b41778661240a3db407d8b328017001400780090006005c30f82f7001500660028007003e434400c800f0012000c80f815c803f001400c8503003e0092009c0050a060024003802700263492013c0050a06001c0138013000a140c0048bbc804f00142818009028e05346904025801e00240038003002e0bdc80f8001036e4614054814f173e051c649401f800a001c6f34019800a001c00c85031bce10d200cc005000e434421a400f800a001c00790d1048e014a007c0050002407c00b800305ee042c281808d234d002e2458489171e002a004c0050012008c30f8eef000e000c671800f036609ac075835a801f0014003809d0c9a0024011861f0032003c777901f002e000c17b80150002207435e85d7025a157c81c4019800a001c004802321a2000c00b8ed502b606da007c275001300140038641000a09dc02480070006005c54b8ce3001218741af8b211ade02d43a481b880133bbc67a91cb21da03141848a8e800f000c00b82f7000a000c00b8a9719c6407c00380230c7218dc00e80190012003c8dd8fa1003e016c72991150922080c02984d301be140400085cd041204b200fc08919fe00740018017239200ac005861b0186468c102400f8b2a0012005c1831ed9002613a800784ee407c2a4813b000a000c00b808d021600fc0db4005806e00940048003001e0014020800b005a01545cc80e6800b002400a801f004e025c012805903c600142dc80b7083600c4003401f803e338c0f18006803f16ec0048da9003d00461fa8ad6800b0f6c0024009802a009402380e7009a011c0048011005e18147d3804e805f0af41578133008e0024005860502e60002013c05909820092005c0150b56002a009c013028e00bc5df401382c22f12003c011000e000c00583db007a055c0a491c9037e18440fe80350a5a00f42d58013224a1cb43b98f75057a0abc07b89290d12010c5298a290ec1004e39f873d1cb6366402f4011a08a0aa467181e3001616e400380170142105c00081fd02ae17340a48011057a004c85491248027036c08f82b9032a142a008c1e30b7202840ff904501ea01140038d89002e105c03e82af01f624a4344860f008617ec3b08ee5012a3a4c6e281b3002244248e2815f00260e9c5bd8c91193e2e9401381591932106c1c6404583c60112008c0010082001c00e8ce30022012c02885b903c6021c07a80a1029217340ff833f014e032402e82af1ac224a4884809102061e0a02ec05d01ba04b202ec287169901463138b8f23120484167820d2361012e000800705520bdc13b81e112523db476a8e75234d01060208047801e004201cc0e10071010600e8041009e0024012802d0c0a055c005813f02923f047c783f6808314bc34591cf011200ac04589cd0021007600e8037807a0042016c04f0576039a015d18922120aca00ec2430c3e0074225810d020e353c5698600803b02fc00dc243002d003e003801d00c6014c035800b0c9a16a46718109001e29240a5826b0036)) (q (ReplayFast.packedGroup 3 0x2415681ff000e1734008811d008e04b2006c007041100260038209002200940028009001701a43b04009800e0044004801d0b9a04740964009800a0104009400780b200160018005004e00540028011002e00642d98021006a184c0188443022e001c0068f8505761bec3828d990e0e1a6c23b8479025e04c427084e909d6015c06981a50d5a00a416085c70cb5001e00c8031010a1304025802e800b00640108011002a001c00485b304b600140058aa7092a007c04290ad0c0a2c72005c0211309001600c80150012096c2d98007005a00440058005001a260a002c019010a012c00285cd001e0264686400f8032) (ReplayFast.packedGroup 1 0x4015800280030004003800500120ab40ff80450015001e002800f00120abc008811d000e1734006812d00921d82007c00d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25967 : (runProg 6 (evenMask 217) (s25967,get4 s25967 0) p25967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h93 h94 h108 h114 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4182 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1054 93),Z5212,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),(R (R Z6942 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),Z5590,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2232,(R Z7446 u28 28),Z2232,Z2232⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),Z5727,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),Z7717,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3712⟩,⟨⟨(R u71 Z740 71),(R (R Z5091 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1851,(R (R Z6637 u44 44) u108 108),Z1851,Z1851⟩,Z2661,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4330,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R Z5254 u117 117),Z1108,Z1108⟩,⟨Z2052,(R (R Z7012 u44 44) u108 108),Z2052,Z2052⟩,(R u121 Z3048 121)⟩,⟨⟨Z294,(R Z4772 u76 76),Z294,Z294⟩,⟨(R u90 Z1421 90),Z5627,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2334,(R (R Z7483 u44 44) u108 108),Z2334,Z2334⟩,Z3451⟩,⟨⟨Z538,(R Z4987 u117 117),Z538,Z538⟩,⟨(R u114 Z1741 114),Z5759,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2502 u108 108),(R Z7749 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3760⟩,⟨⟨Z779,(R (R (R Z5123 u20 20) u84 84) u117 117),Z779,Z779⟩,⟨Z1902,(R (R Z6789 u44 44) u108 108),Z1902,Z1902⟩,(R Z2741 u61 61),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4459 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z7244 u44 44) u108 108),Z2083,Z2083⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u71 Z329 71),(R Z4847 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u63 Z1571 63),Z5665,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2365 62),Z7587,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3531⟩,⟨⟨(R u93 Z635 93),Z5013,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1771,(R Z5793 u120 120),Z1771,Z1771⟩,⟨(R u114 Z2593 114),(R (R Z7787 u44 44) u108 108),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1948,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1948,Z1948⟩,(R u63 Z2827 63),Z4095⟩⟩,⟨⟨⟨Z156,(R Z4610 u120 120),Z156,Z156⟩,⟨(R Z1203 u20 20),Z5452,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2157 u44 44),(R (R Z7288 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z362 71),(R Z4887 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1637,(R Z5698 u117 117),Z1637,Z1637⟩,⟨(R u63 Z2407 63),Z7632,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3641⟩,⟨⟨(R u74 Z685 74),(R (R Z5051 u117 117) u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1817,(R (R Z5832 u117 117) u120 120),Z1817,Z1817⟩,⟨Z2632,Z7825,Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u90 Z907 90),(R (R Z5165 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1972,(R (R Z6878 u44 44) u108 108),Z1972,Z1972⟩,(R Z2900 u64 64),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4195,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z6967 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z267,(R (R (R Z4753 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨Z1374,Z5598,Z1374,Z1374⟩,⟨(R Z2239 u108 108),(R Z7452 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3382⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4927,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u65 Z1694 65),(R Z5734 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z7727 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3719⟩,⟨⟨(R u71 Z748 71),(R (R Z5095 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1860,Z6716,Z1860,Z1860⟩,Z2665,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4355 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z5261,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,Z7024,Z2058,Z2058⟩,(R Z3069 u127 127)⟩,⟨⟨Z298,(R Z4800 u76 76),Z298,Z298⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5634 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u125 125),(R (R Z7508 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3456⟩,⟨⟨(R Z544 u76 76),Z4992,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1749,(R Z5765 u120 120),Z1749,Z1749⟩,⟨(R Z2506 u108 108),(R Z7754 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3786⟩,⟨⟨Z788,(R (R Z5128 u20 20) u84 84),Z788,Z788⟩,⟨(R Z1921 u117 117),(R (R Z6802 u44 44) u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2772,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4527,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2102 57),(R Z7254 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z333 71),(R Z4857 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1582 93),Z5670,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2380 126),(R Z7594 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨Z647,(R Z5018 u120 120),Z647,Z647⟩,⟨Z1793,(R Z5799 u120 120),Z1793,Z1793⟩,⟨(R u114 Z2602 114),(R (R Z7799 u44 44) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R (R Z5149 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,(R (R Z6852 u44 44) u108 108),Z1952,Z1952⟩,(R u63 Z2836 63),(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4635 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1222,Z5465,Z1222,Z1222⟩,⟨(R u74 Z2169 74),(R Z7343 u28 28),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3318⟩,⟨⟨(R u71 Z366 71),(R (R Z4901 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1641,(R Z5705 u120 120),Z1641,Z1641⟩,⟨(R u63 Z2418 63),(R (R Z7663 u44 44) u108 108),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3649⟩,⟨⟨(R Z702 u94 94),(R (R Z5061 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1822,(R (R Z5847 u117 117) u120 120),Z1822,Z1822⟩,⟨Z2642,(R (R Z7829 u44 44) u108 108),Z2642,Z2642⟩,Z3879⟩,⟨⟨(R Z938 u20 20),(R (R Z5170 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1976,(R Z6907 u28 28),Z1976,Z1976⟩,(R u57 Z2935 57),(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4223,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1087,Z5239,Z1087,Z1087⟩,⟨Z2024,(R (R Z6988 u44 44) u108 108),Z2024,Z2024⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z285,(R (R (R Z4758 u20 20) u76 76) u84 84),Z285,Z285⟩,⟨Z1384,Z5606,Z1384,Z1384⟩,⟨Z2310,Z7467,Z2310,Z2310⟩,Z3388⟩,⟨⟨Z493,(R Z4934 u120 120),Z493,Z493⟩,⟨(R u65 Z1701 65),Z5745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7732,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3737⟩,⟨⟨Z762,(R (R Z5100 u20 20) u84 84),Z762,Z762⟩,⟨Z1867,(R Z6754 u28 28),Z1867,Z1867⟩,Z2674,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),Z5269,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,(R (R Z7032 u44 44) u108 108),Z2071,Z2071⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4836 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5653,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2348,(R (R Z7535 u44 44) u108 108),Z2348,Z2348⟩,Z3472⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z5000,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u114 Z1754 114),Z5772,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3803⟩,⟨⟨Z804,(R (R Z5133 u20 20) u84 84),Z804,Z804⟩,⟨Z1925,(R (R Z6814 u44 44) u108 108),Z1925,Z1925⟩,(R u62 Z2786 62),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5303 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z7267,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z338 7),(R Z4868 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1604 u127 127),Z5678,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),(R (R Z7614 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3614⟩,⟨⟨(R Z673 u10 10),Z5029,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1799,(R Z5814 u120 120),Z1799,Z1799⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z7808 u44 44) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3861⟩,⟨⟨Z864,(R (R (R Z5154 u20 20) u84 84) u120 120),Z864,Z864⟩,⟨Z1957,Z6861,Z1957,Z1957⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4658 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5485 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2189,(R Z7413 u28 28),Z2189,Z2189⟩,Z3335⟩,⟨⟨(R u71 Z370 71),(R (R Z4909 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1651,(R Z5713 u117 117),Z1651,Z1651⟩,⟨Z2429,(R Z7688 u28 28),Z2429,Z2429⟩,Z3675⟩,⟨⟨(R u7 Z714 7),(R (R Z5065 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1830,(R Z5864 u117 117),Z1830,Z1830⟩,⟨Z2647,(R (R Z7843 u44 44) u108 108),Z2647,Z2647⟩,Z3883⟩,⟨⟨Z961,(R (R Z5176 u20 20) u84 84),Z961,Z961⟩,⟨(R u7 Z1987 7),(R (R Z6913 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4243 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5247,Z1101,Z1101⟩,⟨Z2042,(R Z6996 u28 28),Z2042,Z2042⟩,(R u57 Z3033 57)⟩,⟨⟨Z290,(R (R (R Z4763 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R Z1389 u89 89),(R Z5613 u117 117),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2320 u61 61),Z7478,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3437⟩,⟨⟨Z514,Z4980,Z514,Z514⟩,⟨Z1712,Z5753,Z1712,Z1712⟩,⟨Z2490,(R Z7742 u28 28),Z2490,Z2490⟩,Z3754⟩,⟨⟨Z774,(R (R Z5118 u20 20) u84 84),Z774,Z774⟩,⟨Z1871,(R Z6783 u28 28),Z1871,Z1871⟩,Z2700,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5274 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),(R (R Z7211 u44 44) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3115⟩,⟨⟨(R u71 Z325 71),(R Z4842 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1516 62),(R Z5659 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2358 62),(R (R Z7562 u44 44) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3500⟩,⟨⟨(R u93 Z628 93),Z5007,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u114 Z1758 114),(R Z5784 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2587 114),(R Z7768 u28 28),(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3809⟩,⟨⟨Z808,(R (R Z5138 u20 20) u84 84),Z808,Z808⟩,⟨Z1936,(R Z6839 u28 28),Z1936,Z1936⟩,(R u126 (R u114 Z2816 114) 126),Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4590,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1191,(R Z5310 u120 120),Z1191,Z1191⟩,⟨(R u121 Z2126 121),Z7278,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4876 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5685,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2396,Z7626,Z2396,Z2396⟩,Z3618⟩,⟨⟨(R Z678 u10 10),(R Z5038 u117 117),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1813,Z5821,Z1813,Z1813⟩,⟨Z2619,(R (R Z7819 u44 44) u108 108),Z2619,Z2619⟩,Z3866⟩,⟨⟨(R (R (R Z890 u20 20) u26 26) u50 50),(R (R Z5160 u20 20) u84 84),(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z1963,Z6868,Z1963,Z1963⟩,Z2888,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4711 u117 117) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R (R Z5503 u117 117) u120 120),Z1341,Z1341⟩,⟨(R Z2213 u44 44),(R (R Z7440 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4913 u20 20) u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1656 u94 94),Z5718,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2440,(R Z7696 u28 28),Z2440,Z2440⟩,Z3696⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,(R (R Z6333 u44 44) u108 108),Z1845,Z1845⟩,⟨Z2656,Z7848,Z2656,Z2656⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4183 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1060 93),Z5213,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),Z6945,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1366 u28 28),Z5591,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2236 u108 108),(R (R (R Z7449 u28 28) u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R (R Z4919 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z5728 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),(R (R Z7723 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R (R Z5092 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1854,(R (R Z6673 u44 44) u108 108),Z1854,Z1854⟩,Z2662,Z3967⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4334,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R Z5255 u120 120),Z1112,Z1112⟩,⟨Z2053,(R (R Z7018 u44 44) u108 108),Z2053,Z2053⟩,(R u121 Z3058 121)⟩,⟨⟨Z295,(R Z4774 u76 76),Z295,Z295⟩,⟨(R u90 Z1424 90),(R Z5628 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2336,(R (R Z7484 u44 44) u108 108),Z2336,Z2336⟩,Z3452⟩,⟨⟨(R Z540 u76 76),(R Z4988 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1743,Z5761,Z1743,Z1743⟩,⟨(R Z2503 u108 108),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3762⟩,⟨⟨Z780,(R (R (R Z5124 u20 20) u84 84) u120 120),Z780,Z780⟩,⟨Z1908,Z6791,Z1908,Z1908⟩,(R Z2743 u61 61),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4462,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1161 71),Z5287,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z7248 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u71 Z330 71),(R Z4849 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1574 u29 29),Z5667,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2367 62),(R Z7588 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3545⟩,⟨⟨(R u93 Z637 93),Z5014,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1773,Z5794,Z1773,Z1773⟩,⟨(R u114 Z2596 114),(R (R Z7792 u44 44) u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R Z6845 u28 28),Z1949,Z1949⟩,(R u63 Z2830 63),(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4611 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1205 u20 20),Z5456,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z7289 u44 44) u108 108),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4894 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1638,(R Z5699 u120 120),Z1638,Z1638⟩,⟨(R u63 Z2409 63),(R (R Z7639 u44 44) u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3642⟩,⟨⟨(R u74 Z689 74),(R Z5054 u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1818,(R Z5833 u117 117),Z1818,Z1818⟩,⟨Z2633,Z7826,Z2633,Z2633⟩,Z3876⟩,⟨⟨(R u114 (R u90 Z908 90) 114),(R (R Z5167 u20 20) u84 84),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1973,(R (R Z6879 u44 44) u108 108),Z1973,Z1973⟩,(R Z2902 u64 64),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4214,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1078,Z5235,Z1078,Z1078⟩,⟨(R u71 Z2021 71),Z6976,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z268,(R (R (R Z4755 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨Z1375,Z5600,Z1375,Z1375⟩,⟨(R Z2240 u108 108),Z7461,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3384⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4928,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u65 Z1695 65),Z5736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7728 u44 44) u108 108),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R (R Z5097 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1863,(R (R Z6727 u44 44) u108 108),Z1863,Z1863⟩,Z2666,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4358 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R Z5264 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2061,Z7026,Z2061,Z2061⟩,Z3071⟩,⟨⟨(R u7 Z317 7),(R Z4805 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1487 93),Z5636,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2345 u125 125),Z7510,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3458⟩,⟨⟨Z545,Z4994,Z545,Z545⟩,⟨(R u114 Z1750 114),Z5766,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2507,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2507,Z2507⟩,Z3787⟩,⟨⟨Z794,(R (R Z5129 u20 20) u84 84),Z794,Z794⟩,⟨(R Z1922 u117 117),Z6806,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u62 Z2774 62),(R (R Z4049 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4539 u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1169 71),(R Z5294 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z7255 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4860 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1585,Z5672,Z1585,Z1585⟩,⟨(R u126 Z2382 126),(R Z7596 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨Z1794,Z5800,Z1794,Z1794⟩,⟨(R u114 Z2605 114),Z7801,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3858⟩,⟨⟨(R u65 Z853 65),(R (R Z5150 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,Z6856,Z1953,Z1953⟩,(R u63 Z2842 63),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4638 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5468,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u74 Z2171 74),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3319⟩,⟨⟨(R u71 Z367 71),(R (R Z4904 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1642,Z5709,Z1642,Z1642⟩,⟨(R u63 Z2420 63),(R (R Z7669 u44 44) u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R (R Z5062 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,(R Z5848 u117 117),Z1824,Z1824⟩,⟨Z2644,Z7832,Z2644,Z2644⟩,Z3880⟩,⟨⟨(R Z940 u20 20),(R (R Z5173 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),Z6909,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2936 57),(R (R Z4158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z2030,Z6990,Z2030,Z2030⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z286,(R (R (R Z4759 u20 20) u76 76) u84 84),Z286,Z286⟩,⟨Z1385,Z5609,Z1385,Z1385⟩,⟨(R Z2316 u61 61),Z7469,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3422⟩,⟨⟨Z496,(R Z4963 u120 120),Z496,Z496⟩,⟨(R u65 Z1703 65),(R (R Z5747 u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R Z7734 u28 28),Z2482,Z2482⟩,Z3738⟩,⟨⟨Z768,(R (R Z5115 u20 20) u84 84),Z768,Z768⟩,⟨(R Z1868 u108 108),(R (R Z6760 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2683,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4431,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R (R Z7033 u44 44) u108 108),Z2074,Z2074⟩,Z3102⟩,⟨⟨(R u71 Z321 71),(R Z4838 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5654,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2351 62),(R (R Z7548 u44 44) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3489⟩,⟨⟨Z599,Z5002,Z599,Z599⟩,⟨(R u114 Z1755 114),(R Z5779 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3805⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1928,Z6817,Z1928,Z1928⟩,(R u62 Z2787 62),Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4578 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5304 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),(R (R Z7268 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4869 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,Z5680,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z7621,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615⟩,⟨⟨(R Z675 u10 10),Z5031,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1802,Z5818,Z1802,Z1802⟩,⟨(R (R u114 Z2611 114) u122 122),Z7810,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3862⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5155 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1960,Z6864,Z1960,Z1960⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4137 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4659 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5490 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2207,(R (R Z7419 u44 44) u108 108),Z2207,Z2207⟩,Z3337⟩,⟨⟨(R u1 Z398 1),(R (R Z4910 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1653 u94 94),(R Z5714 u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2431,(R Z7689 u28 28),Z2431,Z2431⟩,Z3677⟩,⟨⟨(R u7 Z716 7),(R (R Z5066 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z5866 u120 120),Z1831,Z1831⟩,⟨Z2648,(R (R Z7844 u44 44) u108 108),Z2648,Z2648⟩,Z3884⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2941 57),(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4244 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z5248,Z1103,Z1103⟩,⟨Z2044,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2044,Z2044⟩,(R u57 Z3034 57)⟩,⟨⟨Z291,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z291,Z291⟩,⟨(R Z1390 u89 89),(R Z5614 u120 120),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2321 u61 61),(R (R Z7479 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3439⟩,⟨⟨Z515,Z4981,Z515,Z515⟩,⟨Z1723,Z5754,Z1723,Z1723⟩,⟨Z2495,(R Z7743 u28 28),Z2495,Z2495⟩,Z3756⟩,⟨⟨Z776,(R (R Z5119 u20 20) u84 84),Z776,Z776⟩,⟨Z1879,Z6785,Z1879,Z1879⟩,(R u114 Z2706 114),(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4443,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5277,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R Z7217 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u71 Z326 71),(R Z4844 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1520 62),Z5661,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),(R (R Z7563 u44 44) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3501⟩,⟨⟨Z629,(R Z5008 u117 117),Z629,Z629⟩,⟨Z1760,(R Z5786 u120 120),Z1760,Z1760⟩,⟨(R u114 Z2589 114),Z7777,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3823⟩,⟨⟨(R Z809 u76 76),(R (R Z5140 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1937,(R Z6840 u28 28),Z1937,Z1937⟩,(R u126 Z2818 126),Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4594,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,Z5441,Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4879 u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5689 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,(R (R Z7627 u44 44) u108 108),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u74 Z679 74),(R Z5039 u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1814,(R Z5828 u117 117),Z1814,Z1814⟩,⟨Z2620,Z7821,Z2620,Z2620⟩,Z3868⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1966,(R (R Z6870 u44 44) u108 108),Z1966,Z1966⟩,Z2891,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4712 u117 117) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z5506 u120 120),Z1358,Z1358⟩,⟨Z2226,Z7442,Z2226,Z2226⟩,Z3355⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4914 u20 20) u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1658 u94 94),(R Z5721 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2448 u127 127),(R (R Z7701 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3707⟩,⟨⟨(R u71 Z733 71),(R (R Z5071 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1847,Z6345,Z1847,Z1847⟩,⟨Z2658,(R (R Z7849 u44 44) u108 108),Z2658,Z2658⟩,Z3923⟩,⟨⟨Z969,(R (R (R Z5188 u20 20) u84 84) u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R (R Z6928 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4184 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R Z5218 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z6955 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R Z5594 u117 117),Z1372,Z1372⟩,⟨(R Z2237 u108 108),(R Z7450 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3376⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4925,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u65 Z1689 65),(R Z5729 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z7724,Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u71 Z745 71),(R (R Z5093 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1856,Z6685,Z1856,Z1856⟩,Z2663,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨Z2056,Z7022,Z2056,Z2056⟩,(R u121 Z3059 121)⟩,⟨⟨Z296,(R (R Z4780 u76 76) u117 117),Z296,Z296⟩,⟨Z1427,(R Z5629 u120 120),Z1427,Z1427⟩,⟨Z2339,(R (R Z7485 u44 44) u108 108),Z2339,Z2339⟩,Z3454⟩,⟨⟨(R Z541 u76 76),Z4989,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u114 Z1744 114),Z5763,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2504,(R Z7752 u28 28),Z2504,Z2504⟩,Z3763⟩,⟨⟨Z782,(R (R Z5125 u20 20) u84 84),Z782,Z782⟩,⟨Z1919,Z6792,Z1919,Z1919⟩,(R Z2744 u61 61),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4499 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z5288 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z7249 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z331 71),(R Z4852 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1580 93),(R Z5668 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2368 62),(R Z7590 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3546⟩,⟨⟨(R u93 Z641 93),Z5016,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1787,Z5797,Z1787,Z1787⟩,⟨(R u114 Z2598 114),(R (R Z7793 u44 44) u108 108),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3830⟩,⟨⟨(R u65 Z843 65),(R (R Z5146 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1950,(R Z6846 u28 28),Z1950,Z1950⟩,(R u63 Z2833 63),(R Z4111 u120 120)⟩⟩,⟨⟨⟨Z163,Z4614,Z163,Z163⟩,⟨(R Z1207 u20 20),Z5459,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2160 u10 10) u44 44),Z7292,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4895 u76 76) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1639,(R (R Z5702 u117 117) u120 120),Z1639,Z1639⟩,⟨(R u63 Z2411 63),Z7641,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3644⟩,⟨⟨(R u74 Z691 74),(R (R Z5058 u20 20) u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1819,(R Z5835 u120 120),Z1819,Z1819⟩,⟨Z2634,(R (R Z7827 u44 44) u108 108),Z2634,Z2634⟩,Z3877⟩,⟨⟨(R u114 Z909 114),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1974,(R (R Z6880 u44 44) u108 108),Z1974,Z1974⟩,(R Z2904 u64 64),(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4218,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R Z6978 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z269,(R (R (R Z4756 u20 20) u76 76) u84 84),Z269,Z269⟩,⟨Z1376,Z5601,Z1376,Z1376⟩,⟨Z2241,(R (R Z7464 u44 44) u108 108),Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4932,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u65 Z1698 65),(R Z5743 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2478 u64 64),(R (R Z7729 u44 44) u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1865 u108 108),Z6748,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2671,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4359 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R Z5265 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2067,(R (R Z7027 u44 44) u108 108),Z2067,Z2067⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4811 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5644 u120 120),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z7518 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3469⟩,⟨⟨Z551,Z4995,Z551,Z551⟩,⟨Z1751,(R Z5770 u117 117),Z1751,Z1751⟩,⟨(R u57 Z2518 57),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨Z799,(R (R Z5130 u20 20) u84 84),Z799,Z799⟩,⟨(R Z1923 u117 117),(R Z6808 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 Z2780 62),(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4542 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z5295 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z7256 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4864 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1590 93),Z5673,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2384 126),(R (R Z7608 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨Z654,(R Z5025 u117 117),Z654,Z654⟩,⟨Z1796,(R Z5807 u117 117),Z1796,Z1796⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z7804 u44 44) u108 108),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3859⟩,⟨⟨(R u65 Z856 65),(R (R Z5152 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,Z6858,Z1955,Z1955⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4639 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5470 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u74 Z2180 74),(R (R Z7393 u44 44) u108 108),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R (R Z4906 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1649,Z5710,Z1649,Z1649⟩,⟨Z2423,(R (R Z7674 u44 44) u108 108),Z2423,Z2423⟩,Z3665⟩,⟨⟨(R u7 Z710 7),(R (R Z5063 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z5850 u120 120),Z1825,Z1825⟩,⟨Z2645,(R (R Z7839 u44 44) u108 108),Z2645,Z2645⟩,Z3881⟩,⟨⟨Z954,(R (R (R Z5174 u20 20) u84 84) u117 117),Z954,Z954⟩,⟨(R u7 Z1984 7),Z6911,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2937 57),(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4239 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,(R Z5243 u117 117),Z1098,Z1098⟩,⟨Z2036,(R Z6993 u28 28),Z2036,Z2036⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z288,(R (R (R Z4760 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨Z1387,Z5610,Z1387,Z1387⟩,⟨(R Z2318 u61 61),(R (R Z7470 u44 44) u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3425⟩,⟨⟨Z499,Z4964,Z499,Z499⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2488,Z2488⟩,Z3739⟩,⟨⟨Z770,(R (R Z5116 u20 20) u84 84),Z770,Z770⟩,⟨(R Z1869 u108 108),Z6764,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u114 Z2694 114),(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),(R Z7192 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3104⟩,⟨⟨(R u71 Z322 71),(R Z4839 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5655,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u62 Z2354 62),(R (R Z7557 u44 44) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3495⟩,⟨⟨(R Z620 u29 29),Z5004,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1756,(R Z5780 u120 120),Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1930,(R Z6829 u28 28),Z1930,Z1930⟩,(R u62 Z2792 62),Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4579 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5307 u117 117) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z340 7),(R (R Z4872 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1608,(R Z5683 u117 117),Z1608,Z1608⟩,⟨(R u126 Z2391 126),Z7622,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3616⟩,⟨⟨Z676,(R Z5033 u120 120),Z676,Z676⟩,⟨Z1803,(R Z5819 u117 117),Z1803,Z1803⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z7812 u44 44) u108 108),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3863⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R (R Z5157 u20 20) u84 84),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1961,(R (R Z6865 u44 44) u108 108),Z1961,Z1961⟩,Z2884,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4663 u120 120),Z194,Z194⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5492,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2210 u44 44),(R Z7434 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3341⟩,⟨⟨(R u1 Z401 1),(R (R Z4911 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1654 u94 94),Z5715,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2432,(R Z7692 u28 28),Z2432,Z2432⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R (R Z5068 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R (R Z5869 u117 117) u120 120),Z1834,Z1834⟩,⟨Z2649,(R (R Z7845 u44 44) u108 108),Z2649,Z2649⟩,Z3885⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6922 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5250,Z1105,Z1105⟩,⟨Z2047,Z7003,Z2047,Z2047⟩,(R u121 Z3046 121)⟩,⟨⟨Z292,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z292,Z292⟩,⟨(R Z1391 u89 89),Z5617,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2325,Z7481,Z2325,Z2325⟩,Z3445⟩,⟨⟨Z518,Z4983,Z518,Z518⟩,⟨Z1734,(R Z5757 u117 117),Z1734,Z1734⟩,⟨Z2500,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2500,Z2500⟩,Z3758⟩,⟨⟨Z777,(R (R Z5120 u20 20) u84 84),Z777,Z777⟩,⟨Z1893,Z6786,Z1893,Z1893⟩,(R (R Z2717 u84 84) u120 120),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4455 u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1148 7),(R Z5281 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),(R (R Z7223 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z327 71),(R (R Z4845 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z7566,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨(R u93 Z631 93),(R Z5009 u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1765,Z5791,Z1765,Z1765⟩,⟨(R u114 Z2590 114),(R (R Z7778 u44 44) u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3826⟩,⟨⟨(R Z810 u76 76),(R (R Z5141 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1943,(R Z6841 u28 28),Z1943,Z1943⟩,Z2825,Z4087⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4595,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1198,Z5444,Z1198,Z1198⟩,⟨Z2131,(R (R Z7283 u44 44) u108 108),Z2131,Z2131⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4885 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5690 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2402,(R (R Z7628 u44 44) u108 108),Z2402,Z2402⟩,Z3620⟩,⟨⟨Z680,Z5040,Z680,Z680⟩,⟨Z1815,(R Z5829 u120 120),Z1815,Z1815⟩,⟨Z2623,Z7822,Z2623,Z2623⟩,Z3873⟩,⟨⟨(R u114 Z897 114),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1968,(R (R Z6874 u44 44) u108 108),Z1968,Z1968⟩,Z2897,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4722 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),Z5587,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2228,Z7443,Z2228,Z2228⟩,Z3357⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4916 u20 20) u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1659,Z5723,Z1659,Z1659⟩,⟨(R Z2450 u127 127),(R (R Z7708 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3708⟩,⟨⟨(R u71 Z736 71),(R (R Z5089 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1848,(R Z6493 u28 28),Z1848,Z1848⟩,⟨Z2659,(R (R Z7850 u44 44) u108 108),Z2659,Z2659⟩,Z3939⟩,⟨⟨Z1023,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6929,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4194,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5219 u120 120),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6957,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018⟩,⟨⟨Z247,(R (R (R Z4751 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨Z1373,Z5596,Z1373,Z1373⟩,⟨(R Z2238 u108 108),(R Z7451 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3380⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4926,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z7726,Z2463,Z2463⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R (R Z5094 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1857,(R (R Z6689 u44 44) u108 108),Z1857,Z1857⟩,Z2664,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4343,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5260,Z1115,Z1115⟩,⟨Z2057,(R (R Z7023 u44 44) u108 108),Z2057,Z2057⟩,(R u121 Z3060 121)⟩,⟨⟨Z297,(R Z4782 u76 76),Z297,Z297⟩,⟨(R u90 Z1433 90),Z5630,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2342 u125 125),Z7488,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3455⟩,⟨⟨(R Z543 u76 76),Z4991,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u114 Z1746 114),(R Z5764 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2505 u108 108),(R Z7753 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3764⟩,⟨⟨Z783,(R (R Z5127 u20 20) u84 84),Z783,Z783⟩,⟨(R Z1920 u117 117),Z6794,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2745 u61 61),(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4523,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z5289 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4856 u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1581 93),(R Z5669 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2377 126),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨(R u93 Z644 93),(R Z5017 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1788,(R Z5798 u117 117),Z1788,Z1788⟩,⟨(R u114 Z2599 114),Z7798,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3833⟩,⟨⟨(R u65 Z847 65),(R (R Z5148 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R Z6847 u28 28),Z1951,Z1951⟩,(R u63 Z2834 63),Z4116⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4623,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1210,Z5462,Z1210,Z1210⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z7339 u44 44) u108 108),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1640,(R Z5703 u117 117),Z1640,Z1640⟩,⟨(R u63 Z2413 63),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3645⟩,⟨⟨(R u74 Z696 74),(R (R Z5060 u20 20) u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1821,(R Z5844 u120 120),Z1821,Z1821⟩,⟨Z2640,(R (R Z7828 u44 44) u108 108),Z2640,Z2640⟩,Z3878⟩,⟨⟨(R u114 (R u90 Z910 90) 114),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1975,Z6883,Z1975,Z1975⟩,(R u57 Z2933 57),(R (R Z4153 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4219,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z270,(R (R (R Z4757 u20 20) u76 76) u84 84),Z270,Z270⟩,⟨Z1377,(R Z5605 u120 120),Z1377,Z1377⟩,⟨Z2295,Z7466,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4933 u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u65 Z1700 65),(R Z5744 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7730,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3735⟩,⟨⟨Z758,(R (R (R Z5099 u20 20) u84 84) u120 120),Z758,Z758⟩,⟨(R Z1866 u108 108),Z6749,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2672,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),Z5266,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2069,(R (R Z7031 u44 44) u108 108),Z2069,Z2069⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4834 u76 76) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5650 u120 120),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7520,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4999 u120 120),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u114 Z1752 114),(R Z5771 u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7761 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3801⟩,⟨⟨Z800,(R (R Z5131 u20 20) u84 84),Z800,Z800⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,(R u62 Z2781 62),(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4543 u120 120),Z88,Z88⟩,⟨(R u71 Z1172 71),Z5296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z7266,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4865 u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1591 93),(R Z5677 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2386 126),Z7612,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨Z655,Z5027,Z655,Z655⟩,⟨Z1797,(R (R Z5811 u117 117) u120 120),Z1797,Z1797⟩,⟨(R (R u114 Z2608 114) u122 122),Z7807,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3860⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1956,(R (R Z6859 u44 44) u108 108),Z1956,Z1956⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4642,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1232 u120 120),Z5479,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7407 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3333⟩,⟨⟨(R u71 Z369 71),(R (R Z4908 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1650,Z5712,Z1650,Z1650⟩,⟨Z2428,Z7677,Z2428,Z2428⟩,Z3671⟩,⟨⟨(R u7 Z713 7),(R (R Z5064 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,(R (R Z5863 u117 117) u120 120),Z1828,Z1828⟩,⟨Z2646,Z7842,Z2646,Z2646⟩,Z3882⟩,⟨⟨Z958,(R (R (R Z5175 u20 20) u84 84) u120 120),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6912,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4240 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R Z5244 u120 120),Z1100,Z1100⟩,⟨Z2041,(R Z6995 u28 28),Z2041,Z2041⟩,(R u57 Z3032 57)⟩,⟨⟨Z289,(R (R (R Z4761 u20 20) u76 76) u84 84),Z289,Z289⟩,⟨(R Z1388 u89 89),Z5612,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2319 u61 61),Z7472,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3428⟩,⟨⟨Z503,Z4979,Z503,Z503⟩,⟨Z1706,(R Z5750 u120 120),Z1706,Z1706⟩,⟨Z2489,(R Z7740 u28 28),Z2489,Z2489⟩,Z3741⟩,⟨⟨Z771,(R (R Z5117 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1870 u108 108),(R (R Z6775 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u114 Z2695 114),(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4438,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5273 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R (R Z7198 u44 44) u108 108),Z2078,Z2078⟩,Z3106⟩,⟨⟨(R u71 Z324 71),(R Z4841 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1515 62),Z5656,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2356 62),(R (R Z7561 u44 44) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3498⟩,⟨⟨Z621,Z5005,Z621,Z621⟩,⟨(R u114 Z1757 114),(R (R Z5783 u117 117) u120 120),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u121 Z2548 121),(R Z7767 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3808⟩,⟨⟨(R Z807 u76 76),(R (R Z5136 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1931,(R (R Z6835 u44 44) u108 108),Z1931,Z1931⟩,(R u126 (R u114 Z2815 114) 126),Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1186,(R Z5308 u117 117),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z7276,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z341 7),(R Z4874 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1614,(R Z5684 u120 120),Z1614,Z1614⟩,⟨(R u126 Z2394 126),(R (R Z7623 u44 44) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3617⟩,⟨⟨(R Z677 u10 10),Z5034,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1805,(R Z5820 u120 120),Z1805,Z1805⟩,⟨Z2613,(R (R Z7813 u44 44) u108 108),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R (R Z889 u26 26) u50 50),(R (R Z5158 u20 20) u84 84),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨Z1962,Z6867,Z1962,Z1962⟩,Z2885,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5499 u117 117),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),Z7439,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351⟩,⟨⟨(R u1 Z402 1),(R (R Z4912 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1655 u94 94),Z5717,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2434,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2434,Z2434⟩,Z3691⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,(R (R Z6217 u44 44) u108 108),Z1837,Z1837⟩,⟨Z2655,Z7846,Z2655,Z2655⟩,Z3886⟩,⟨⟨(R Z967 u84 84),(R (R Z5185 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6923,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,Z5251,Z1106,Z1106⟩,⟨Z2050,(R (R Z7005 u44 44) u108 108),Z2050,Z2050⟩,(R u121 Z3047 121)⟩,⟨⟨Z293,(R (R (R Z4766 u20 20) u76 76) u84 84),Z293,Z293⟩,⟨(R Z1393 u89 89),Z5625,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2330,Z7482,Z2330,Z2330⟩,Z3446⟩,⟨⟨Z535,Z4986,Z535,Z535⟩,⟨Z1740,(R Z5758 u120 120),Z1740,Z1740⟩,⟨(R Z2501 u108 108),(R Z7746 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3759⟩,⟨⟨Z778,(R (R Z5122 u20 20) u84 84),Z778,Z778⟩,⟨Z1899,Z6788,Z1899,Z1899⟩,(R Z2740 u61 61),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4458 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z5283,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),(R Z7238 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u71 Z328 71),(R (R Z4846 u76 76) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1560 63),Z5664,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2364 62),(R (R Z7584 u44 44) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3528⟩,⟨⟨Z632,Z5010,Z632,Z632⟩,⟨Z1768,(R Z5792 u117 117),Z1768,Z1768⟩,⟨(R u114 Z2592 114),Z7779,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3827⟩,⟨⟨Z811,(R (R Z5143 u20 20) u84 84),Z811,Z811⟩,⟨Z1945,(R Z6843 u28 28),Z1945,Z1945⟩,Z2826,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4607 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1202,Z5445,Z1202,Z1202⟩,⟨Z2136,(R (R Z7287 u44 44) u108 108),Z2136,Z2136⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z4886 u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5691,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),(R (R Z7629 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3635⟩,⟨⟨(R u74 Z683 74),(R Z5048 u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1816,Z5830,Z1816,Z1816⟩,⟨Z2629,(R (R Z7823 u44 44) u108 108),Z2629,Z2629⟩,Z3874⟩,⟨⟨(R u114 (R u90 Z899 90) 114),(R (R Z5163 u20 20) u84 84),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1971,Z6876,Z1971,Z1971⟩,(R Z2899 u64 64),(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z5588,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,(R Z7444 u28 28),Z2230,Z2230⟩,Z3372⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5725,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),(R (R Z7714 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3710⟩,⟨⟨(R u71 Z739 71),(R (R Z5090 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1850,(R Z6557 u28 28),Z1850,Z1850⟩,⟨Z2660,(R (R Z7851 u44 44) u108 108),Z2660,Z2660⟩,Z3947⟩,⟨⟨(R u93 Z1051 93),Z5211,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),Z6931,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25967 ok25967)
