import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1490998) (lf 155653) (lf 155653)) (node (lf 33538124898341) (lf 105565330604086) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 1130531063375659082) (lf 6107619411) (lf 6107619411)) (lf 2056419)) (node (node (lf 3288604689) (lf 8486276978811053899804) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 8043744292016778559552) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 5903624713299868942348) (lf 136904298930391) (lf 136904298930391)) (lf 3293453)) (node (node (lf 10478020867438799962132) (lf 117659019165736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575917) (lf 1130493675550572552) (lf 4362575917) (lf 4362575917)) (node (lf 15772442787) (lf 8560172038198548529174) (lf 15772442787) (lf 15772442787)) (lf 3260747)) (node (node (lf 56628540153895) (lf 7822239241346715402292) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200121538) (lf 1130494776672829472) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076604459) (lf 8781623061066245931070) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 1409359877) (lf 1572928) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 123157516910646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 5682272789415183171592) (lf 119311307530437) (lf 119311307530437)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 7527109337371195686940) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9150566957436944203852) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 7010456379322219577356) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 105565935583414) (lf 1130488178260787212) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029808136231) (lf 8560172043696106668064) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)) (node (node (lf 2751782949) (lf 8633941016587685855284) (lf 2751782949) (lf 2751782949)) (node (lf 1477237858288304136) (lf 1130525563267301412) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 16175177901) (lf 1277980))) (node (node (node (lf 1122313) (lf 119861129461846) (lf 1122313) (lf 1122313)) (node (lf 26941055115281) (lf 105565599039546) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 7305658325498614562824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056315)) (node (node (lf 1252047977422446610) (lf 8634058096983858167836) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4362526773) (lf 9150593984532266614870) (lf 4362526773) (lf 4362526773)) (node (lf 52232909938767) (lf 7305793435686459179020) (lf 52232909938767) (lf 52232909938767)) (lf 3244331)) (node (node (lf 123158188531868) (lf 7527136367765052981292) (lf 123158188531868) (lf 123158188531868)) (node (lf 5033730115) (lf 1130496974890811412) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 7453340380972290916390) (lf 135805189808295) (lf 135805189808295)) (lf 3539301)) (node (node (lf 7046766601) (lf 9150539922645040398388) (lf 7046766601) (lf 7046766601)) (node (lf 128657491845314) (lf 1130514568553513002) (lf 128657491845314) (lf 128657491845314)) (lf 1974385) (lf 105564659515436))) (node (node (node (lf 112710479093893) (lf 128658296356966) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174817457) (lf 128655343566906) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061472918) (lf 7969876220142187741192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 7084369471799921393704) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638576115739) (lf 126458870415456) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321437) (lf 7969876226739257507860) (lf 15101321437) (lf 15101321437)) (lf 3326265)) (node (node (lf 3020234789) (lf 8043744281021662281772) (lf 3020234789) (lf 3020234789)) (node (lf 5704818693) (lf 1130531059885998102) (lf 5704818693) (lf 5704818693)) (node (lf 991337) (lf 7231979457584931782704) (lf 991337) (lf 991337)) (lf 3391859)) (node (node (lf 1044931881915941000) (lf 131953475846196) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130305886822541) (lf 1130522266477199422) (lf 130305886822541) (lf 130305886822541)) (lf 1007735) (lf 123157382692916)))) (node (node (node (node (lf 548883) (lf 119859250413626) (lf 548883) (lf 548883)) (node (lf 11068316686594672508964) (lf 7896161326730020814902) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916691) (lf 1130534362850115672) (lf 14295916691) (lf 14295916691)) (lf 1859763)) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 119859653066816) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570708) (lf 6493920523659648335884) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260687)) (node (node (lf 86322065875085) (lf 128654135607336) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 1130507969201946632) (lf 4094009373) (lf 4094009373)) (node (lf 195720049868836) (lf 7010483408616565243930) (lf 195720049868836) (lf 195720049868836)) (lf 3457357)) (node (node (lf 1324114369164148775) (lf 9150404814656219037748) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 7047012421) (lf 1130511269347491872) (lf 7047012421) (lf 7047012421)) (node (lf 131407546245323) (lf 8781541999571487998020) (lf 131407546245323) (lf 131407546245323)) (lf 92369446043676))) (node (node (node (lf 4630618117) (lf 126457528238156) (lf 4630618117) (lf 4630618117)) (node (lf 1450151) (lf 9150639002936354357302) (lf 1450151) (lf 1450151)) (node (lf 119311307415701) (lf 7969669054559328321544) (lf 119311307415701) (lf 119311307415701)) (lf 16577781975)) (node (node (lf 117110136283283) (lf 8855274910680699322396) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 136353133035596) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305051) (lf 7010483400919983849484) (lf 15101305051) (lf 15101305051)) (lf 3522845)) (node (node (lf 6375596055) (lf 8633895976193365557292) (lf 6375596055) (lf 6375596055)) (node (lf 4362592289) (lf 1130496974353940492) (lf 4362592289) (lf 4362592289)) (node (lf 128108608643271) (lf 8560036937906308562980) (lf 128108608643271) (lf 128108608643271)) (lf 3277151)) (node (node (lf 26940786663433) (lf 7822338320538517733428) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 1130507971215212582) (lf 58829979607107) (lf 58829979607107)) (lf 62129856929895) (lf 102265856147496))) (node (node (node (lf 11275411588) (lf 131955757547606) (lf 11275411588) (lf 11275411588)) (node (lf 62126769446953) (lf 9150539925943575281722) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881943) (lf 8560036922513145774088) (lf 122610110881943) (lf 122610110881943)) (lf 2056427)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120705079) (lf 9150639020528540401750) (lf 8120705079) (lf 8120705079)) (node (lf 123710025195735) (lf 8560262104693537964044) (lf 123710025195735) (lf 123710025195735)) (lf 3522861)) (node (node (lf 2617548835) (lf 8486367059599694495788) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1130534358286712852) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 7969876236634862157862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003)) (node (node (lf 97318121824393) (lf 9150548929844295155764) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495237412451287052) (lf 1130534359763107882) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 202317723713584) (lf 119858310889516))) (node (node (node (lf 112160656171140) (lf 136355548954736) (lf 112160656171140) (lf 112160656171140)) (node (lf 132504104607913) (lf 7896125303430559924288) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973401685) (lf 7969885227341442498568) (lf 5973401685) (lf 5973401685)) (lf 3416479)) (node (node (lf 120407060603027) (lf 8486340035802906968104) (lf 120407060603027) (lf 120407060603027)) (node (lf 94905178124558541550665754) (lf 128658296356966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305049) (lf 6125057705276382412822) (lf 15101305049) (lf 15101305049)) (lf 3277119)) (node (node (lf 99517413499043) (lf 8855419034664868462636) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 1130494776270176282) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803303) (lf 7969885249331675054128) (lf 136905372803303) (lf 136905372803303)) (lf 3375481)) (node (node (lf 1342130966025822242) (lf 7822257256844736544822) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 7449731147) (lf 1130512371275055172) (lf 7449731147) (lf 7449731147)) (lf 1007699) (lf 1474612)))) (node (node (node (node (lf 1335429) (lf 1523770) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (lf 2007253)) (node (node (lf 14161191059) (lf 7896017197248293535772) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 128655746220096) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 990879889489084564) (lf 6862999537914772619308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11732417495893935570974) (lf 1130522262853320712) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892455) (lf 8191327230915257237530) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 15503532199) (lf 7896044232040197341236) (lf 15503532199) (lf 15503532199)) (node (lf 7047012361) (lf 1130525562998865952) (lf 7047012361) (lf 7047012361)) (node (lf 9224444023324234498218) (lf 8560262136579375169606) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (node (lf 1564843) (lf 7527136375461634375738) (lf 1564843) (lf 1564843)) (node (lf 9002984002601856041108) (lf 7305604282303086018568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147497)) (node (node (lf 117110136283269) (lf 7822284264148849655836) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 119860995244116) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 7969732107153134878732) (lf 15101305045) (lf 15101305045)) (lf 3162407)) (node (node (lf 53330676293661) (lf 7822257251347178405932) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 1130514566540247052) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 8560081973902582349860) (lf 131407277777063) (lf 131407277777063)) (lf 3473761)) (node (node (lf 57727112241161) (lf 8633995059783214399540) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519692063694914) (lf 1130522264866586662) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1648379043718709326) (lf 119858042454056))) (node (node (node (lf 1155085) (lf 128657491050586) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333661736) (lf 9150566947541339553850) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976631495) (lf 7969786148149640167432) (lf 122609976631495) (lf 122609976631495)) (lf 25502367804)) (node (node (lf 14362787991) (lf 8043555127638289121320) (lf 14362787991) (lf 14362787991)) (node (lf 8120606761) (lf 8634112174264247173210) (lf 8120606761) (lf 8120606761)) (node (lf 15034212566) (lf 7969687075554907602964) (lf 15034212566) (lf 15034212566)) (lf 3309873)) (node (node (lf 6644097059) (lf 105564659515436) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 1130494776001740822) (lf 15235342531) (lf 15235342531)) (node (lf 7584161895) (lf 7969786166841337839658) (lf 7584161895) (lf 7584161895)) (lf 3309935)) (node (node (lf 128104984289445) (lf 8855419039062914973748) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480331) (lf 1130514568956166192) (lf 15906480331) (lf 15906480331)) (lf 16175194345) (lf 131952938975276))) (node (node (node (lf 253969) (lf 6641584557038233780252) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 112163071557696) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 8560199052099731406856) (lf 8120901719) (lf 8120901719)) (lf 3178761)) (node (node (lf 119859250954395) (lf 105564391079976) (lf 119859250954395) (lf 119859250954395)) (node (lf 1126004372998078618) (lf 131957099724906) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764448) (lf 7969741119849947774998) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567)) (node (node (lf 99517413499013) (lf 8855491092258906521644) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366468) (lf 1130511268944838682) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355549880550) (lf 7969876249829001691198) (lf 136355549880550) (lf 136355549880550)) (lf 3473785)) (node (node (lf 129205167038635) (lf 8633913996089433210934) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079629) (lf 1130531062973005892) (lf 16175079629) (lf 16175079629)) (lf 13651140118577370775602) (lf 116560447045686)))) (node (node (node (node (lf 1597603) (lf 119859653066816) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 117659958689846) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 7231754255613330292744) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147479)) (node (node (lf 12013756563) (lf 7084369465202851627036) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 9150539935839179931724) (lf 134152566751396) (lf 134152566751396)) (node (lf 50033349713947) (lf 8781316788803793485836) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 2214846491) (lf 8043591158634331406380) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 1103463281961631756) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808365639) (lf 7231979448788838760480) (lf 61029808365639) (lf 61029808365639)) (lf 3408215)) (node (node (lf 15503646887) (lf 102266661453876) (lf 15503646887) (lf 15503646887)) (node (lf 7047159817) (lf 1130496975964553252) (lf 7047159817) (lf 7047159817)) (lf 16175177963) (lf 119857237147676))) (node (node (node (lf 13221601413) (lf 128657088397396) (lf 13221601413) (lf 13221601413)) (node (lf 1958079) (lf 8265006138411358617658) (lf 1958079) (lf 1958079)) (node (lf 52232775721031) (lf 8560027915313891016712) (lf 52232775721031) (lf 52232775721031)) (lf 136905708437736)) (node (node (lf 954862087049461892) (lf 8633941003393546321948) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161174) (lf 131955623329876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 8560054939110678544396) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 10625756967207516225552) (lf 8633913990591875072044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624206496) (lf 1130488178797658132) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526599) (lf 8560262117887677497380) (lf 131407143526599) (lf 131407143526599)) (lf 3391845)) (node (node (lf 7046766629) (lf 8043735278220454035508) (lf 7046766629) (lf 7046766629)) (node (lf 129207314768067) (lf 1130500274902138922) (lf 129207314768067) (lf 129207314768067)) (lf 16175194347) (lf 136350717116456))) (node (node (node (lf 9887797112474236461060) (lf 126458870415456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12953460909) (lf 123157785346106) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571270) (lf 7969849198544423469064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 137455329968348)) (node (node (lf 50029725442067) (lf 7822230227550390878248) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 9150639022727563657306) (lf 1531963) (lf 1531963)) (node (lf 193520556818520) (lf 8781388850795878055956) (lf 193520556818520) (lf 193520556818520)) (lf 3178809)) (node (node (lf 15235063971) (lf 7896161321232462676012) (lf 15235063971) (lf 15235063971)) (node (lf 5704884293) (lf 1130511268676403222) (lf 5704884293) (lf 5704884293)) (node (lf 8121032807) (lf 7305793452179133595690) (lf 8121032807) (lf 8121032807)) (lf 3441009)) (node (node (lf 1044931881915957412) (lf 126455917625396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15906480325) (lf 1130534360165761072) (lf 15906480325) (lf 15906480325)) (lf 132507057856689) (lf 105565196386356))) (node (node (node (lf 2214731789) (lf 7084324429206577840156) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8634031095177303195712) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 8560289124092278980616) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 18143888236565) (lf 8043735271623384268840) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 1130484879457419272) (lf 4094124085) (lf 4094124085)) (node (lf 15772475619) (lf 7453340372176197894166) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 810740302977712260) (lf 131952938975276) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027736550504854511682) (lf 1130525562596212762) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355549880488) (lf 8560181067388035842110) (lf 136355549880488) (lf 136355549880488)) (lf 3375485)) (node (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 1966304) (lf 1130531063107223622) (lf 1966304) (lf 1966304)) (lf 2056439) (lf 126456051843126))))) (node (node (node (node (node (lf 286725) (lf 105565599039546) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 7822338321638029361206) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1130534361910591562) (lf 14430150867) (lf 14430150867)) (lf 2056403)) (node (node (lf 1204243) (lf 8633850931400998748188) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 117660629778496) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 6051198665889813790732) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 10478020865789331144716) (lf 8634058103580927934504) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1130494775062216712) (lf 4362575901) (lf 4362575901)) (node (lf 1053968771877191842) (lf 7969885235038023893014) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3293515)) (node (node (lf 56628540137507) (lf 8043600170231632674868) (lf 56628540137507) (lf 56628540137507)) (node (lf 15436792007) (lf 1130496975696117792) (lf 15436792007) (lf 15436792007)) (node (lf 58830516477995) (lf 8781695118660283990078) (lf 58830516477995) (lf 58830516477995)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 116561923440716) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 8634112154473037873206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 5903633718300100444168) (lf 119311307530389) (lf 119311307530389)) (lf 16712130791)) (node (node (lf 10182836931262867980292) (lf 7822257242551085383708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228309031) (lf 119860458373196) (lf 4228309031) (lf 4228309031)) (node (lf 9224371956933029675210) (lf 7969687071156861091852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277083)) (node (node (lf 4228112411) (lf 6863008545114027376684) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1130491476795719692) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 8560289137286418513952) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473755)) (node (node (lf 22542605918217) (lf 8855301945472603127860) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1130534359360454692) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 94569274638376))) (node (node (node (lf 1188972292932182020) (lf 123159664394326) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 62125695672361) (lf 7822338323837052616762) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 7453232278088559411208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007723)) (node (node (lf 1252047979033059346) (lf 8634112140179386712092) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 3691421737) (lf 123159664394326) (lf 3691421737) (lf 3691421737)) (node (lf 105784551419033653416149022) (lf 8560172032700990390284) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260715)) (node (node (lf 15033958561) (lf 7822284272944942678060) (lf 15033958561) (lf 15033958561)) (node (lf 5033746499) (lf 1130500273425743892) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 7969849215037097885734) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079)) (node (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 1130522265135022122) (lf 1679437) (lf 1679437)) (lf 62129856913457) (lf 112161729380396))) (node (node (node (lf 112711552835717) (lf 1884262) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 10404368998033204142098) (lf 8633895973994342301736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 8560172037099036901396) (lf 15101321433) (lf 15101321433)) (lf 3359035)) (node (node (lf 3557105701) (lf 117659287601196) (lf 3557105701) (lf 3557105701)) (node (lf 117111747289283) (lf 1130534358420930582) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032745) (lf 7969849220534656024624) (lf 8121032745) (lf 8121032745)) (lf 3424627)) (node (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130525565012131902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974947) (lf 128654940913716)))) (node (node (node (node (lf 548899) (lf 123157785346106) (lf 548899) (lf 548899)) (node (lf 11068316684945203691532) (lf 8043735279319965663286) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14698602707) (lf 1130531064717836382) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 10134659219) (lf 6862999529118679597084) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 8634112159970596012096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354006221012) (lf 7010429357724455305228) (lf 136354006221012) (lf 136354006221012)) (lf 3293455)) (node (node (lf 88521223348365) (lf 9150666016837537234984) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1130511267736879112) (lf 1564735) (lf 1564735)) (node (lf 1603338648525766692) (lf 7969714100451206758426) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3490125)) (node (node (lf 1324114369164140578) (lf 100067638165556) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 4765294601) (lf 1130512368859136032) (lf 4765294601) (lf 4765294601)) (node (lf 130307900137643) (lf 8560262135479863541828) (lf 130307900137643) (lf 130307900137643)) (lf 94568469331996))) (node (node (node (lf 2483200005) (lf 131955086458956) (lf 2483200005) (lf 2483200005)) (node (lf 1564849) (lf 128655075131446) (lf 1564849) (lf 1564849)) (node (lf 121510330671253) (lf 8191029983444245594120) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 99516339626117) (lf 9150422815860589019164) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 8043744303011894837332) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 7969714092754625363980) (lf 14832853205) (lf 14832853205)) (lf 3178785)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1130500272888872972) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 7969759141945038684196) (lf 128108608643239) (lf 128108608643239)) (lf 3318163)) (node (node (lf 57727649128487) (lf 7896125296833490157620) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500821782594) (lf 1130511269750145062) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 62129856929871) (lf 105564391079976))) (node (node (node (lf 11275411588) (lf 136353804124246) (lf 11275411588) (lf 11275411588)) (node (lf 62125695639569) (lf 116560715481146) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 8781397851398063046664) (lf 135804250415303) (lf 135804250415303)) (lf 2056411)) (node (node (lf 12215050386) (lf 9150638988642703196188) (lf 12215050386) (lf 12215050386)) (node (lf 8120623145) (lf 128657222615126) (lf 8120623145) (lf 8120623145)) (node (lf 123160269373654) (lf 8560289126291302236172) (lf 123160269373654) (lf 123160269373654)) (lf 3178801)) (node (node (lf 2885984291) (lf 8633941012189639344172) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1130488178931875862) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266164902) (lf 8560172046994641551398) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387)) (node (node (lf 128104984289447) (lf 117659824472116) (lf 128104984289447) (lf 128104984289447)) (node (lf 182524098150412) (lf 1130507971886301232) (lf 182524098150412) (lf 182524098150412)) (lf 202317723664432) (lf 123156845821996))) (node (node (node (lf 112161729912964) (lf 1966192) (lf 112161729912964) (lf 112161729912964)) (node (lf 1080969475564863656) (lf 8043699256020504772672) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526426882133) (lf 8191246156226359771144) (lf 66526426882133) (lf 66526426882133)) (lf 3482023)) (node (node (lf 120409073885339) (lf 8633913988392851816488) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178115550791936065562) (lf 9150666050922397696102) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961569) (lf 7010501420816051503126) (lf 123709890961569) (lf 123709890961569)) (lf 3309887)) (node (node (lf 99517413531813) (lf 9150566939844758159404) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163408068740) (lf 1130496975293464602) (lf 112163408068740) (lf 112163408068740)) (node (lf 132506789404841) (lf 8560262124484747264048) (lf 132506789404841) (lf 132506789404841)) (lf 3408249)) (node (node (lf 1342130966965346338) (lf 7896044233139708969014) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 6375989319) (lf 1130514570298343492) (lf 6375989319) (lf 6375989319)) (lf 1007667) (lf 102266795671606)))) (node (node (node (node (lf 1597573) (lf 112163071557696) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 116560447045686) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 5534653800828964536328) (lf 14698569875) (lf 14698569875)) (lf 2007221)) (node (node (lf 10403111059) (lf 8633886960198017777692) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 9150666030031676768320) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 7969660049559096819724) (lf 52232909905995) (lf 52232909905995)) (lf 3277077)) (node (node (lf 990879889489084556) (lf 7084360466799689891884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1432179870104240158) (lf 1130525561388253192) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 61029942616135) (lf 8560262112390119358490) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)) (node (node (lf 127005875314855) (lf 8043618184630142189620) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159877) (lf 1130531060557086752) (lf 7047159877) (lf 7047159877)) (node (lf 9224444023324234301610) (lf 8781623065464292442182) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 119860995244116) (lf 13221568645) (lf 13221568645)) (node (lf 1958059) (lf 7822284280641524072506) (lf 1958059) (lf 1958059)) (node (lf 9003002017000365523092) (lf 6125039683181291503624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693419988264484952)) (node (node (lf 810733704834072708) (lf 7896071240443822080028) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 9150593983432754987092) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 8560027917512914272268) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 10625612834976808796176) (lf 7896044227642150830124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624206496) (lf 1130525561656688652) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805324288199) (lf 7305793448880598712356) (lf 135805324288199) (lf 135805324288199)) (lf 3490145)) (node (node (lf 3288670245) (lf 9150503893848021368884) (lf 3288670245) (lf 3288670245)) (node (lf 120410282221763) (lf 1130525563401519142) (lf 120410282221763) (lf 120410282221763)) (lf 1648379043718676558) (lf 126455112319016))) (node (node (node (lf 24740152582149) (lf 131956025983066) (lf 24740152582149) (lf 24740152582149)) (node (lf 11216124826914660876304) (lf 119859250413626) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 8560081958509419560968) (lf 118211661586583) (lf 118211661586583)) (lf 2056429)) (node (node (lf 117659959222418) (lf 8486276985408123666472) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120705065) (lf 8855473103149164445786) (lf 8120705065) (lf 8120705065)) (node (lf 14967062742) (lf 7010483405318030360596) (lf 14967062742) (lf 14967062742)) (lf 3424565)) (node (node (lf 11208532131) (lf 8633995055385167888428) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1130496975025029142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032807) (lf 8560081977201117233194) (lf 8121032807) (lf 8121032807)) (lf 3342703)) (node (node (lf 128104447385737) (lf 9150566944242804670516) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980237) (lf 1130522265537675312) (lf 13758980237) (lf 13758980237)) (lf 132507192074417) (lf 136350985551916))) (node (node (node (lf 647199) (lf 6641602571436743295004) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 7896161332227578953792) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 8191327221019652587528) (lf 6510288981) (lf 6510288981)) (lf 3211529)) (node (node (lf 981886983818403986) (lf 7822338313941447966760) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998013082) (lf 136355146301546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843875) (lf 8781397859094644441110) (lf 843875) (lf 843875)) (lf 3211591)) (node (node (lf 6641602578041397330052) (lf 9150638997438796218412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1130512368456482842) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 8191237178713918963774) (lf 131957033582760) (lf 131957033582760)) (lf 3506553)) (node (node (lf 15772115115) (lf 102266795671606) (lf 15772115115) (lf 15772115115)) (node (lf 16107962572) (lf 1130534361507938372) (lf 16107962572) (lf 16107962572)) (lf 2023669) (lf 117659958689846)))) (node (node (node (node (lf 106663500726404) (lf 128655746220096) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739076749) (lf 8634058111277509328950) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 7231790284410349322248) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147447)) (node (node (lf 14161240211) (lf 8633895967397272535068) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751380) (lf 116561923440716) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696389844703002698) (lf 5903633720499123699724) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277079)) (node (node (lf 2214846487) (lf 8633886968994110799916) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 666609718919331852) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365607) (lf 7969849211738563002400) (lf 61029808365607) (lf 61029808365607)) (lf 3490135)) (node (node (lf 1035927981128999074) (lf 7527136372163099492404) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1477237858288320580) (lf 1130500274499485732) (lf 1477237858288320580) (lf 1477237858288320580)) (lf 15906726093) (lf 128653330300956))) (node (node (node (lf 11074183301) (lf 131955623329876) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731369638) (lf 8486367067296275890234) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232775720983) (lf 6272640657369000624136) (lf 52232775720983) (lf 52232775720983)) (lf 136905708437720)) (node (node (lf 954862087519248516) (lf 8855301932278463594524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107986125593821334) (lf 136353669906516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 7969786150348663422988) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 123708011454621) (lf 8855274919476792344620) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953452704) (lf 1130491477332590612) (lf 12953452704) (lf 12953452704)) (node (lf 127008828350631) (lf 7010528451209908797478) (lf 127008828350631) (lf 127008828350631)) (lf 3424613)) (node (node (lf 3288670217) (lf 8265096207105371308084) (lf 3288670217) (lf 3288670217)) (node (lf 119860459299010) (lf 1130507971483648042) (lf 119860459299010) (lf 119860459299010)) (lf 16175194343) (lf 1376296))) (node (node (node (lf 9887797121270329483268) (lf 131956428636256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 8634112156672061128762) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 8560145008904202862600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3187075)) (node (node (lf 50031738724379) (lf 8043591156435308150824) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399019) (lf 128657491050586) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457315872) (lf 7231916391796985692180) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211577)) (node (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 630853) (lf 1130512368188047382) (lf 630853) (lf 630853)) (node (lf 8121098345) (lf 7969876238833885413418) (lf 8121098345) (lf 8121098345)) (lf 3457393)) (node (node (lf 8560081976655523119240) (lf 9150639001836842729524) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758931085) (lf 1130511271360757822) (lf 13758931085) (lf 13758931085)) (lf 16175177905) (lf 116560312827956))) (node (node (node (lf 3288473613) (lf 7527046286976412385308) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8855392024062220468288) (lf 12550840499) (lf 12550840499)) (node (lf 12691900407449987498068) (lf 8781695088973470040072) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3178765)) (node (node (lf 18143888236557) (lf 8634031081983163662376) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124077) (lf 1130485978969063432) (lf 4094124077) (lf 4094124077)) (node (lf 15504007363) (lf 7969849206241004863510) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 810742502000967812) (lf 136350985551916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044291) (lf 1130531060154433562) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 7969903271426765963326) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 26941055131685) (lf 8043645207327418089526) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130534361642156102) (lf 1728595) (lf 1728595)) (lf 2023651) (lf 128655075131446))))) (node (node (node (node (node (lf 548869) (lf 116560715481146) (lf 548869) (lf 548869)) (node (lf 33538393350181) (lf 9150503894947532996662) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 1044953869060997208) (lf 14698586323) (lf 14698586323)) (lf 2056371)) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8634058116775067467840) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 6124985642184786214924) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211535)) (node (node (lf 88521223397525) (lf 119858042454056) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074925) (lf 1130496974085505032) (lf 4094074925) (lf 4094074925)) (node (lf 7046996005) (lf 8191327228716233981974) (lf 7046996005) (lf 7046996005)) (lf 3342667)) (node (node (lf 1324087979945549858) (lf 8633895980591412068404) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 126458200121538) (lf 1130500274231050272) (lf 126458200121538) (lf 126458200121538)) (node (lf 13355992209000575549482) (lf 7969885260326791331908) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 117661435084876) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 8855473083357955145782) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 6124994647185017716744) (lf 121510599237829) (lf 121510599237829)) (lf 16712130775)) (node (node (lf 99516339626131) (lf 8043618171436002656284) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 8634112166567665778764) (lf 4228309015) (lf 4228309015)) (node (lf 9224371956933029675162) (lf 6051252709085342334988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293467)) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 35738356260913) (lf 1130493675819008012) (lf 35738356260913) (lf 35738356260913)) (node (lf 108203214755541699262988326) (lf 6494001601647080685604) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490139)) (node (node (lf 57727112241189) (lf 9150449850652492824628) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 1130496976098770982) (lf 58829979623499) (lf 58829979623499)) (lf 1080994218401956012) (lf 98967321215016))) (node (node (node (lf 11275411588) (lf 126458199326806) (lf 11275411588) (lf 11275411588)) (node (lf 62126769446957) (lf 112162668904506) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 1252047979033116695) (lf 8855473069064303984668) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120623157) (lf 8634112172065223917654) (lf 8120623157) (lf 8120623157)) (node (lf 12913153249393488019486) (lf 8191246158425383026700) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309867)) (node (node (lf 123158188531868) (lf 7896071249239915102252) (lf 123158188531868) (lf 123158188531868)) (node (lf 13356277955) (lf 1130507970007253012) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 8781505954281794551846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)) (node (node (lf 92919941079177) (lf 8043744285419708792884) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 1130525563669954602) (lf 42336231399437) (lf 42336231399437)) (lf 202317723713640) (lf 116559775957036))) (node (node (node (lf 112711552966797) (lf 136355146301546) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833321) (lf 136351925076026) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 8781532959386884407304) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 100066832859176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 32439015923739) (lf 8855491124144743727206) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179297) (lf 7969885233938512265236) (lf 123710025179297) (lf 123710025179297)) (lf 3473723)) (node (node (lf 3557138469) (lf 8486484153190006341676) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 1130491477735243802) (lf 117111747289221) (lf 117111747289221)) (node (lf 860201) (lf 7305793455477668479024) (lf 860201) (lf 860201)) (lf 3506547)) (node (node (lf 58827831877675) (lf 7084387493895012302902) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1130531062570352702) (lf 5302214727) (lf 5302214727)) (lf 974931) (lf 131953475846196)))) (node (node (node (node (lf 1161964990027153412) (lf 128655343566906) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390292645) (lf 8486457137089800208438) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1130534363252768862) (lf 14430134467) (lf 14430134467)) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 7527082315773431414812) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 126456722931776) (lf 1482805) (lf 1482805)) (node (lf 136354476007638) (lf 7231790286609372577804) (lf 136354476007638) (lf 136354476007638)) (lf 3326223)) (node (node (lf 121506840682645) (lf 131952670539816) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356244535) (lf 1130512367248523272) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719646969892) (lf 7969849208440028119066) (lf 195719646969892) (lf 195719646969892)) (lf 3375445)) (node (node (lf 127004935774371) (lf 7084387492795500675124) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047159879) (lf 1130514567882424352) (lf 7047159879) (lf 7047159879)) (node (lf 131407411962059) (lf 8781623064364780814404) (lf 131407411962059) (lf 131407411962059)) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 136353133035596) (lf 9463472261) (lf 9463472261)) (node (lf 1958065) (lf 131953610063926) (lf 1958065) (lf 1958065)) (node (lf 9003002018649834406084) (lf 8559964864919107715080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871)) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 8265105231896812109908) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853197) (lf 7231862344203410636812) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 1318945) (lf 7084387488397454164012) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 1130507969470382092) (lf 4362477601) (lf 4362477601)) (node (lf 135805726957799) (lf 8560054952304818077732) (lf 135805726957799) (lf 135805726957799)) (lf 3408225)) (node (node (lf 2751782921) (lf 8265060178308352278580) (lf 2751782921) (lf 2751782921)) (node (lf 12175328513094859710530) (lf 1130512369261789222) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 61030076833871) (lf 116559507521576))) (node (node (node (lf 1376393) (lf 1753174) (lf 1376393) (lf 1376393)) (node (lf 62126769446929) (lf 117660227125306) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441649815) (lf 7231889363602151653384) (lf 119311441649815) (lf 119311441649815)) (lf 2056379)) (node (node (lf 14362534034) (lf 9150666010240467468316) (lf 14362534034) (lf 14362534034)) (node (lf 4362510377) (lf 131955757547606) (lf 4362510377) (lf 4362510377)) (node (lf 123160269373654) (lf 6124994653782087483412) (lf 123160269373654) (lf 123160269373654)) (lf 3211569)) (node (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1130491477466808342) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7969885243834116915238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244399)) (node (node (lf 128104447402121) (lf 8265123228703135580212) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980293) (lf 1130511270421233712) (lf 13758980293) (lf 13758980293)) (lf 132507192107241) (lf 126455380754476))) (node (node (node (lf 112161730035853) (lf 2031736) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466419) (lf 8633995066380284166208) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 8560181037701221892104) (lf 6510288983) (lf 6510288983)) (lf 3514795)) (node (node (lf 102265051635858) (lf 102265856147496) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015911276699) (lf 136354877866086) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304993) (lf 6272640665065582018582) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 95119098552453) (lf 119858310889516) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561454579844) (lf 1130500273828397082) (lf 116561454579844) (lf 116561454579844)) (node (lf 136904835915945) (lf 8560289146082511536176) (lf 136904835915945) (lf 136904835915945)) (lf 3424633)) (node (node (lf 12550774955) (lf 8043618185729653817398) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 1130522266879852612) (lf 7449731143) (lf 7449731143)) (lf 811091) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 8043744286519220420662) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 5682227753418909384712) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 11363464594523139899412) (lf 131954281152576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 52232909905947) (lf 8191020978444014092300) (lf 52232909905947) (lf 52232909905947)) (lf 3162391)) (node (node (lf 990878240020267148) (lf 7527082324569524437036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1432179870104207390) (lf 1130531058946473992) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 61029942616103) (lf 8560289133987883630618) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 15503515811) (lf 8633913994989921583156) (lf 15503515811) (lf 15503515811)) (node (lf 5973254153) (lf 1130534359092019232) (lf 5973254153) (lf 5973254153)) (node (lf 9224435015574619766954) (lf 8560289168072744091736) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 116558702215196))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (node (lf 1564839) (lf 7896071256936496496698) (lf 1564839) (lf 1564839)) (node (lf 9003002018649834291348) (lf 6125057697579801018376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905775456473)) (node (node (lf 954848892909928580) (lf 8043645193033766928412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 9150639019429028773972) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 7969741114352389636108) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 10625756950164884652048) (lf 8043618180232095678508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567408) (lf 1130534357749841932) (lf 12953567408) (lf 12953567408)) (node (lf 135805324288167) (lf 7969876235535350530084) (lf 135805324288167) (lf 135805324288167)) (lf 3514795)) (node (node (lf 26940786647049) (lf 112162266251316) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 1130531060959739942) (lf 129206375243971) (lf 129206375243971)) (lf 1648378493627318350) (lf 128654135607336))) (node (node (node (lf 42334217805837) (lf 136354072559706) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333628944) (lf 8486511182484352008250) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 122609976533143) (lf 7231979435594699227144) (lf 122609976533143) (lf 122609976533143)) (lf 2056413)) (node (node (lf 1269787) (lf 8633850937998068514856) (lf 1269787) (lf 1269787)) (node (lf 1405158271735988264) (lf 126458467762266) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1843297) (lf 7969714097152671875092) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 11476967587) (lf 9150503889449974857772) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1130500273559961622) (lf 1613893) (lf 1613893)) (node (lf 860263) (lf 7231979454286396899370) (lf 860263) (lf 860263)) (lf 3375473)) (node (node (lf 128104984289417) (lf 119858847760436) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 1130525564072607792) (lf 130305886871693) (lf 130305886871693)) (lf 16175194289) (lf 1409068))) (node (node (node (lf 148439304486928) (lf 6715389547731715719196) (lf 148439304486928) (lf 148439304486928)) (node (lf 3691405347) (lf 8043735284817523802176) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 8560262102494514708488) (lf 66526963769429) (lf 66526963769429)) (lf 3227913)) (node (node (lf 119859250946194) (lf 112161460944936) (lf 119859250946194) (lf 119859250946194)) (node (lf 1126002723126591642) (lf 136355548954736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876643) (lf 7010528442413815775254) (lf 876643) (lf 876643)) (lf 3227975)) (node (node (lf 810742502202319010) (lf 128654404042796) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6912860231) (lf 1130514567479771162) (lf 6912860231) (lf 6912860231)) (node (lf 136355080093864) (lf 8560172060188781084734) (lf 136355080093864) (lf 136355080093864)) (lf 3187075)) (node (node (lf 129205167022243) (lf 7527136373262611120182) (lf 129205167022243) (lf 129205167022243)) (node (lf 1835212) (lf 1130514570432561222) (lf 1835212) (lf 1835212)) (lf 2056437) (lf 119858981978166)))) (node (node (node (node (lf 1089541) (lf 131954281152576) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 8855419040162426601526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 7305577260705321746440) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 8043744298613848326220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844703002650) (lf 7305586270103599759372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293463)) (node (node (lf 4228128799) (lf 8855247897879028072492) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 1130484879725854732) (lf 12953575607) (lf 12953575607)) (node (lf 65428391780423) (lf 8191210140623480274976) (lf 65428391780423) (lf 65428391780423)) (lf 3342681)) (node (node (lf 1384489) (lf 7822284277342989189172) (lf 1384489) (lf 1384489)) (node (lf 1477237857080344584) (lf 1130507971080994852) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 15906726061) (lf 131951865233436))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 8633941019886220738618) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 6494001586253917896712) (lf 48934106488855) (lf 48934106488855)) (lf 1121531563521933528)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 8855419057754612645974) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 8560081960708442816524) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 12886220956) (lf 9150422824656682041388) (lf 12886220956) (lf 12886220956)) (node (lf 1597507) (lf 738671711003901972) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 7969786164642314584102) (lf 135805726941383) (lf 135805726941383)) (lf 3457381)) (node (node (lf 7046832169) (lf 8486457135990288580660) (lf 7046832169) (lf 7046832169)) (node (lf 128656552321218) (lf 1130511270018580522) (lf 128656552321218) (lf 128656552321218)) (lf 16040943847) (lf 98967589650476))) (node (node (node (lf 9887797121271134814221) (lf 136354475212896) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12953460905) (lf 8855473085556978401338) (lf 12953460905) (lf 12953460905)) (node (lf 9076798002144061571222) (lf 7305793433487435923464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 50031738740763) (lf 8486313014205142695976) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 131956025983066) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457315872) (lf 8781442893991406600212) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227961)) (node (node (lf 15235113123) (lf 9150539918246993887276) (lf 15235113123) (lf 15235113123)) (node (lf 696389) (lf 1130514567211335702) (lf 696389) (lf 696389)) (node (lf 925801) (lf 7969885246033140170794) (lf 925801) (lf 925801)) (lf 3482023)) (node (node (lf 1044928033423917192) (lf 128654940913716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480269) (lf 1130512370872401982) (lf 15906480269) (lf 15906480269)) (lf 16175145137) (lf 117659824472116))) (node (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 9150539929242110165056) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 5534689831825006821388) (lf 123709622509781) (lf 123709622509781)) (lf 3195149)) (node (node (lf 15944730714125) (lf 116559507521576) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 1130488177992351752) (lf 4094124061) (lf 4094124061)) (node (lf 15504007331) (lf 8781505945485701529622) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 810742502202318980) (lf 7084369478396991160372) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14362927298) (lf 1130534358689366042) (lf 14362927298) (lf 14362927298)) (node (lf 61030076801099) (lf 8191327250706466537534) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 33538393350187) (lf 8486367065097252634678) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 1130522267282505802) (lf 5839167571) (lf 5839167571)) (lf 2023635) (lf 131953610063926))))) (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1130531064315183192) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9150566950839874437184) (lf 12550824099) (lf 12550824099)) (node (lf 123159866687700) (lf 6272559594774731063308) (lf 123159866687700) (lf 123159866687700)) (lf 3244303)) (node (node (lf 88521223397517) (lf 9150620980841263448104) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074909) (lf 1130500272620437512) (lf 4094074909) (lf 4094074909)) (node (lf 195720049868868) (lf 8560262110191096102934) (lf 195720049868868) (lf 195720049868868)) (lf 3391821)) (node (node (lf 1324114368224616482) (lf 8855256909476329340980) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5973270597) (lf 1130507970812559392) (lf 5973270597) (lf 5973270597)) (node (lf 13355992207350703931434) (lf 8560181070686570725444) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 119860458373196) (lf 1409392645) (lf 1409392645)) (node (lf 1450155) (lf 126456051843126) (lf 1450155) (lf 1450155)) (node (lf 121510599237781) (lf 7305586267904576503816) (lf 121510599237781) (lf 121510599237781)) (lf 16712130743)) (node (node (lf 117108525670547) (lf 8633913981795782049820) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 128656551526476) (lf 3691307031) (lf 3691307031)) (node (lf 9224362949183415074970) (lf 6125039685380314759180) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473693)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 4362592305) (lf 1130494775330652172) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777123) (lf 7010510435711887654948) (lf 131407277777123) (lf 131407277777123)) (lf 3162463)) (node (node (lf 3288670247) (lf 105565196386356) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 1130500274633703462) (lf 58829979639883) (lf 58829979639883)) (lf 1957999) (lf 100066832859176))) (node (node (node (lf 1122436) (lf 128657222615126) (lf 1122436) (lf 1122436)) (node (lf 62125695672337) (lf 8634031091878768312378) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 8191102041038283653128) (lf 122610110881991) (lf 122610110881991)) (lf 1007675)) (node (node (lf 10256777044239291965458) (lf 9150620974244193681436) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362526761) (lf 126458199326806) (lf 4362526761) (lf 4362526761)) (node (lf 12913148743045081579550) (lf 8191327223218675843084) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326251)) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1130514567077117972) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 7305793449980110340134) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851)) (node (node (lf 128104447402149) (lf 8634040095779488186420) (lf 128104447402149) (lf 128104447402149)) (node (lf 182524098199620) (lf 1130531061228175402) (lf 182524098199620) (lf 182524098199620)) (lf 1657386792662138928) (lf 117659287601196))) (node (node (node (lf 94568470126724) (lf 1917034) (lf 94568470126724) (lf 94568470126724)) (node (lf 132504104607917) (lf 7822338327135587500096) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 7453376393276635529224) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 102814874558611) (lf 7822257249148155150376) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665770) (lf 9150639029324633423974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321377) (lf 8560262109091584475156) (lf 15101321377) (lf 15101321377)) (lf 3244351)) (node (node (lf 99517145063587) (lf 8634058105779951190060) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561924366530) (lf 1130493676758532122) (lf 116561924366530) (lf 116561924366530)) (node (lf 8121098345) (lf 7969876242132420296752) (lf 8121098345) (lf 8121098345)) (lf 3252619)) (node (node (lf 1342104577746755618) (lf 7527109351664846848054) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6375989323) (lf 1130534361105285182) (lf 6375989323) (lf 6375989323)) (lf 1007715) (lf 136351522422836)))) (node (node (node (node (lf 1204357) (lf 136351925076026) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 8634031089679745056822) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (lf 2040053)) (node (node (lf 12013707411) (lf 7822230220953321111580) (lf 12013707411) (lf 12013707411)) (node (lf 4094074917) (lf 9150639008433912496192) (lf 4094074917) (lf 4094074917)) (node (lf 136354476007636) (lf 7305577262904345001996) (lf 136354476007636) (lf 136354476007636)) (lf 3195157)) (node (node (lf 121506840682637) (lf 6715425585324827770924) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148511) (lf 1130514566271811592) (lf 34638576148511) (lf 34638576148511)) (node (lf 195720049623076) (lf 8560172040397571784730) (lf 195720049623076) (lf 195720049623076)) (lf 3391829)) (node (node (lf 12282306727) (lf 7822257255745224917044) (lf 12282306727) (lf 12282306727)) (node (lf 5973270537) (lf 1130522264463933472) (lf 5973270537) (lf 5973270537)) (node (lf 9224444023324234498250) (lf 8191327255104513048646) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 1671244) (lf 10000343173) (lf 10000343173)) (node (lf 1400999) (lf 136351656640566) (lf 1400999) (lf 1400999)) (node (lf 9003002018649834406036) (lf 5903651732698609958920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 117110136348821) (lf 7527136358968959959068) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 117661971955796) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 7305649320498383061004) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 53328528793629) (lf 7527109346167288709164) (lf 53328528793629) (lf 53328528793629)) (node (lf 11806208975238779502624) (lf 1130512367516958732) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 131407277777095) (lf 7969786163542802956324) (lf 131407277777095) (lf 131407277777095)) (lf 3440993)) (node (node (lf 7046766631) (lf 8486421107193269551156) (lf 7046766631) (lf 7046766631)) (node (lf 12175328519692063703115) (lf 1130514568285077542) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 13503521126143666995278) (lf 117659019165736))) (node (node (node (lf 11275411588) (lf 123159932829786) (lf 11275411588) (lf 11275411588)) (node (lf 11215908654132547092496) (lf 8634058113476532584506) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 135804250415255) (lf 8560054936911655288840) (lf 135804250415255) (lf 135804250415255)) (lf 1007677)) (node (node (lf 117659959222418) (lf 131951865233436) (lf 117659959222418) (lf 117659959222418)) (node (lf 8120705077) (lf 136353804124246) (lf 8120705077) (lf 8120705077)) (node (lf 15034212570) (lf 7010456383720266088468) (lf 15034212570) (lf 15034212570)) (lf 3244337)) (node (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1130493676490096662) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8560262118987189125158) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 97318121808009) (lf 8634058110177997701172) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738507) (lf 1130512369932877872) (lf 14832738507) (lf 14832738507)) (lf 16175194349) (lf 128654404042796))) (node (node (node (lf 918828892453707908) (lf 6346436651858344083484) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 9150503900445091135552) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 8781541966586139164680) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 119857237680274) (lf 8486367057400671240232) (lf 119857237680274) (lf 119857237680274)) (node (lf 1126004372998078634) (lf 9150666053121420951658) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272225) (lf 7453232285785140805654) (lf 15101272225) (lf 15101272225)) (lf 3408193)) (node (node (lf 99517145063557) (lf 126455380754476) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284410613892) (lf 1130507970409906202) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803241) (lf 7305793463174249873470) (lf 136905372803241) (lf 136905372803241)) (lf 3449251)) (node (node (lf 15772000427) (lf 8486340043499488362550) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 1130525565414785092) (lf 7449862223) (lf 7449862223)) (lf 811059) (lf 112162400469046)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 8634040096878999814198) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (lf 8121147495)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 136352327729216) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 8559955859918876213260) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 990879889489035404) (lf 7822230229749414133804) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1432179320012849182) (lf 1130534357481406472) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 57731273252903) (lf 7969786161343779700768) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 127005875298467) (lf 9150422829054728552500) (lf 127005875298467) (lf 127005875298467)) (node (lf 7046995977) (lf 1130494776941264932) (lf 7046995977) (lf 7046995977)) (lf 9224444022773874507946) (lf 117658213859356))) (node (node (node (lf 11074117765) (lf 126458065109076) (lf 11074117765) (lf 11074117765)) (node (lf 1958055) (lf 8043645209526441345082) (lf 1958055) (lf 1958055)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (lf 1121531563521933528)) (node (node (lf 954862087519248530) (lf 8486367050803601473564) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974220161190) (lf 128657088397396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 7969759128750899150860) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 87046201075363972919820304) (lf 8486340038001930223660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953567392) (lf 1130485979774369812) (lf 12953567392) (lf 12953567392)) (node (lf 128108608413863) (lf 7969885242734605287460) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)) (node (node (lf 2751766537) (lf 7896161325630509187124) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 1130534359494672422) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090855) (lf 131952670539816))) (node (node (node (lf 9887652997286160605188) (lf 1785946) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879686313) (lf 8855446063959214129210) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 7305766411889671651336) (lf 135804116066455) (lf 135804116066455)) (lf 1941725)) (node (node (lf 32437673631771) (lf 94569274638376) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405189058732654632) (lf 8855491117547673960538) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332690018337) (lf 6493992585651732906004) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 5704818755) (lf 1130507970141470742) (lf 5704818755) (lf 5704818755)) (node (lf 7584161895) (lf 7969849217236121141290) (lf 7584161895) (lf 7584161895)) (lf 3408241)) (node (node (lf 792726454291169416) (lf 123157382692916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738501) (lf 1130531061630828592) (lf 14832738501) (lf 14832738501)) (lf 16175177961) (lf 102266661453876))) (node (node (node (lf 1140957193) (lf 6862963500321660567580) (lf 1140957193) (lf 1140957193)) (node (lf 3691405331) (lf 8486457142587358347328) (lf 3691405331) (lf 3691405331)) (node (lf 8120901717) (lf 8781623031379431981064) (lf 8120901717) (lf 8120901717)) (lf 3260681)) (node (node (lf 1286173) (lf 7896161319033439420456) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 1130480481410842632) (lf 4362575931) (lf 4362575931)) (node (lf 7181492323) (lf 7231979443291280621590) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 774711505958748292) (lf 9150666019036560490540) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6912925767) (lf 1130522264061280282) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465768) (lf 7969885257028256448574) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3219847)) (node (node (lf 1053944578930204834) (lf 7822284278442500816950) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1966284) (lf 1130525565549002822) (lf 1966284) (lf 1966284)) (lf 2007219) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 136352327729216) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 119858981978166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 8781316786604770230280) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 7986798647)) (node (node (lf 1220629) (lf 7084387479601361141788) (lf 1220629) (lf 1220629)) (node (lf 134152566636692) (lf 117661435084876) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765696388194831515674) (lf 7969669056758351577100) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195163)) (node (node (lf 6375612447) (lf 9150395803058917769260) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 1130485979237498892) (lf 12819325111) (lf 12819325111)) (node (lf 65428391780391) (lf 8560145022098342395936) (lf 65428391780391) (lf 65428391780391)) (lf 3359067)) (node (node (lf 26940786663461) (lf 8043645206227906461748) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535097922191368) (lf 1130514568150859812) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 16175177933) (lf 136349911810076))) (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 8855301948771138011194) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (lf 136905574121688)) (node (node (lf 1252030385236402194) (lf 8486484144393913319452) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 7969849200743446724620) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 15033704604) (lf 102266124582956) (lf 15033704604) (lf 15033704604)) (node (lf 4765294659) (lf 1130494775867523092) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 8560081975002093977638) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 57727649128457) (lf 8634031088580233429044) (lf 57727649128457) (lf 57727649128457)) (node (lf 128657491853515) (lf 1130512369530224682) (lf 128657491853515) (lf 128657491853515)) (lf 131957436268774) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 1835104) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686377) (lf 126456320278586) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 7453367386077380771848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3219847)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 136354072559706) (lf 33539064422427) (lf 33539064422427)) (node (lf 193520556769312) (lf 7305793440084505690132) (lf 193520556769312) (lf 193520556769312)) (lf 3277113)) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 1130525562327777302) (lf 5704884293) (lf 5704884293)) (node (lf 7584161833) (lf 8560262121186212380714) (lf 7584161833) (lf 7584161833)) (lf 3359091)) (node (node (lf 1044931881915957384) (lf 9150666023434607001652) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 121509793800333) (lf 1130514569895690302) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919587504) (lf 119858847760436))) (node (node (node (lf 3288473609) (lf 7895981168451274506268) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 5682263784414951669772) (lf 136903762043093) (lf 136903762043093)) (lf 3244301)) (node (node (lf 18143888187405) (lf 8043744278822639026216) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575925) (lf 1130491476527284232) (lf 4362575925) (lf 4362575925)) (node (lf 15772442819) (lf 7305793441184017317910) (lf 15772442819) (lf 15772442819)) (lf 3244363)) (node (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 15436669122) (lf 1130493677161185312) (lf 15436669122) (lf 15436669122)) (node (lf 61030076801067) (lf 8560262132181328658494) (lf 61030076801067) (lf 61030076801067)) (lf 3441021)) (node (node (lf 26941055131661) (lf 8633941017687197483062) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1130525565817438282) (lf 6107603027) (lf 6107603027)) (lf 2023603) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p29086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378c6d88bd1179a0f8c2c083c512a53a4e32a86530c96192430085f90a8a15342b58de307ee3a461f18e8b8066011a6ffc23502fa2e9c1188bb9029a067415081850d6a19843438b2b1d1e18142fc8dff00ea01e45c28e8b05753a3e325864907d20fb4746cbd11bc62f3a745cb2b0c9636bc5ea83ef00ea01dc583831d1c2a195409e8e81022937fe3258dff1c2a2db4744c12502322f54743cdaf17093a166d78bd49d07007c03b8e0e9d0300bc0234e7f83fe01ec7094e7d9bc62fda73dc64b07de39e66d78bc49cef020c0448e0116d539d65b98de316e939ce03f81bb00ea1a0c343865b0cc219c434c80018086000405f4dbb806236ea738c031009139be02b824f1cdb19f4366c7770d9939ae3258dae9cd3398403a4e5d9cba01d2733c7670d313996040832d1c25398e1968b8a9cc31a6472fc7670d0d397634486d19bae02fa333c6670da1396e6d78e5b16f204a45a54e5b824204945af4e5996da04845aa4e5396d604845a94e0b8216382a727c29305aa02fc72386d89c971bf41d64e478eea1a52707c04300ea383c3384e45887e031a351c74f0d4538de32681e511d90ace03e804282fb39140be82b30ca608f4118821e9bbb116406643758c9a01d470986870646198419086b5054206120bec2351c9e2c5c5db817d172a377471b417d9c8e0acc10a8bd91c9e2c5c1088bc9176e0534725837503f201fc07b8e3916fa192c09e8e530646196c35e81e701ae05f47094e4b9c8e0acc10a8bd91c96069c5db4e4b9c8e0acc10a8bd90376392c58b4e55824202fa1bace550542391c159821517b2393c58b8375172a08445e481f9046a2edc0d48e170d62196c7294e57820e38e2729c1bb00fe19c4365824f064604f40858e529cab391c159821517b2393c58b807f04222f240fc864d06420c8c11a8bb70376053412786cb0d9e196c33086b10cea06141538b630196022c729cb491ca300840214e4f9c8e00dc0234e4b9c8e00dc0e2804886eb08d45db83751c962c5a1bace47056608445e48235176e053410a8bd90c9a3774190832306e9377672382b3042a2f640d482111792053404081f91bb93936196824e9c97391c15982111792053410a8bd9010204b401b81f9008a067471b8ddd865a0a841278ddd030939263ba86b09c8f0acc721c22b0e012e8e3bb869e8e03194c1188220856708c45e482b304562f643ea81ff166a07ec5d1803700ce041c5be80f70e0105f6704817c8e031f541188bc9056608ac5ec81ff166a07ec5d1803700ce01ac325870107a6300c24b817c8e032f640ff8b350e020f4c6014e3f8eee1a12380cbd903fe2cd40858b49010e1c02712c69f0cbe386634280748e030f0c3258daf07b630345f98e09024a0d0407183ab0d461d3c3804e0d865a020472042b3972a38341188bc91c6e38fc1598bb7029a0a845ca8e191c4a390c722c22b17b1390e0d3832d030a04cc35887750d55390609980751c1e1aaa712cb9500f201f47124e3f9c6e18142fc8e3d846a0aea71dc02d0091383607b8e391c1a2df271cc64d0c9603c271bc64d064238d6115833a9c67196c33880429c63022c06543758352020470c81330d561ab432d86610d061ac433a8075030e010c2888375004a2fec6d88bf29c5f0614716c69b0e9e1ada715c0bf008638a634a87750ce1389e3c3875e9c4b2cd4711cb171c4300b40234e1f87a60efa70ec6670d711d1e3be87469c371ae403a86670d153856326864b1c2905f66d78c0c82eb05d4008817c9c331934325811902362df470a8b629c2f05340c24e15812603d2709c24f1c2301d43658e0f8eea1a0a706c0f701f203ec5a48b351c1700d40334e098c9619241f583e71c0f2fec6f18c028eb717e42fa86388cd719ac3ad4e0580660122701c4710f8d3806326864b01e937fe30285f9057518ee308847f0c7519b633687729bfb184432c45598c2e1564319410181b604026fdc6331bf319a43b54df78c2637da337c66f0ef31de432844418c3a0ddc2204df784f20a6a6fac6271be1136e26d877b8e5a19a6334877b0ca118de30786369be7183c201847f015e10ba6f8c60f0c751d8e3b185f08e231dbc3884def8e1a1c7e3c3871e8c6f15a431b46d38ede1b4a6f6c015002e140a397c76d0ede1cba6f5c46907fa10621b4c00f002e0da26f4c2f104620bd2228c45508a202726f3c4b3027d37961a683ba9bc70d341e04de18c260a626efc2531bbb1ac46edc7750d950bd632682f49bb30dfc314837c9baf1d3c34d4dd586fe14ce29485330c19374e13d82989ba3143c6e7c6510e761dbc3bf415782ae0564306445b8c520dfc22d4dcd8bf6181c22e4dcb8c4618f26e4c4911b5e36d2393c7750e4d371e04580b49b8b168c32c463f8c1e18fa6e1c4e707f13706324864d14c136fe2bc85730c4618ea6dec1cf009136ee0e9804888c311842fe845a9b7313b432c4db789c219626dacb0f092e2c4a6d9c45d08b618a46d84dad868e36b26d8c34506fd36be27384ce9b5b0f341dd4dab8976196224dc645074a126c328871f1b531e1c3bc4da78ed61ce63be87389b4b12cc32c48bb8c8a0e9424f48a991760bdc18188a8917722ec17e8a3e9b470c0c184894c910b22ec18088849b43101c204801a9b3f09142e54d9d8c8a12fc200849a9b3711b46cb4d99848a08226cbc3770735) (ReplayFast.packedGroup 6 0x87c24c82e502be392e2848e278be2389c39b4b478c96192424b8ada8eff373c284424d8efe1942071ce1501ae05f4368819d046a19343258649174a2dac2908bbf1bc63a5c5a38bc1178a0fa4092849700ea1a0c34286870cb6197c33086cb0d3e1bf435a824d01c606141508321064609542d48ada81c707e4324864b0a422efc6f18bc107d2001c005814901c60eac5cc80f700aa2ca4574c03700cd09361f480750d0a197c37e86830cb61b2c1ba8253001616a41d840d79c2a05f4368819d046a192c32480d71bc63a5c1268231174a2f145b58bc107de2d1c74b8bc50c9a049457480751c261a1c191866106421ad41508188968f01fc03d8b051c422ca2574ce97178a125c0928e1503f22ba403a807f00f62c145948ea711912ba60fc86850d0e197c330869f0dfa1ad40c380070016038c1d580f7078601540368b288e9b3884380424d81ae3a5c70a817d0da2067411a874d12de160456b8b69049a2eca56bc14d12a607a435989678eee1afa126c17d046a067436880d70e9a25bc2c083e903c6194c32586490c0217e4092849715a2259c2a2856d0ad6087c0b58ad915ae273c12682cf1c2509363258649049a2a14162831d143525be74b86490c96378c70a8b75175e2ffc092814d07de0dd4462c07f00f62c3c7108b308e9b3a5c324864b1bc638540ce81f903f607fc46285c1048a091c3a68b75175e2ffc092895307de386a45fce5f0d691d360ce83e90b0225bc3258649117e1d3433086b512a62da45cb8497006e0fe45428067154b04ec19d474d8e9a16d24b7cb3317422ecc01b806b12a60f0c1ed86b317de197c1a08e4a918b3a5c70a819d118a0fa42c085af0e9a198435a896f12a62eca4b7c19d0ca6192c3248aa50bbe15ac4b78ad0954b192c3248ad712df254c24b8b68918b07fc0fd81f91d2e19243258de316622ebc5cf8bff12a600dc1f786b30d6a197c330869f0d0e1d342d781e50c92192c6f18e1516ea019c74b80f717fe0fbc092807501c202040438b8d1c162d1a06bc2350c0217e42a680d7118a25963248a5d03ca2ba2462c96501ae08d470a817d033a23145b4814d12a61acc32f86bf03d2160470f8b74918b194c06b81e312de087c0af8965046a17e4300854d1c2a05f4368819d1c3e3a8c7508aa5175e05344a986b30cbe1afc0f38ead118a3a9c6ee4ead833a192c2e18c0115aa074c06e8b0f00fe0dd2552c64d0c961924320858114b62b4457282df01b6170c6e888c306b601945524ea18ca6078c10f819d0c9217042ef81d31bba16045744ddd975e2c3c4a9807f1bbd25be11a85f90c0215344b7496581ae08d42fc86010a9a38540be86d1033a1c046ee8ea112ca2c9c5908b2312a6020408c8e1a9d430fb44b28b2e9bbb1b440be864b1bba3a841f783ed1b5e2fda6eece150c96180c2fc807f00f62bdc6d78ea7008e04fc00784ef1bb93a8638080d7046a17e4300854d0da2067470a864b1b5e22fc4b2c1ff12dd22fe5938b2116663a844a940d7846a17e4300854d1c2a05f4368864b01ae08c45df8b0507da01fc4b28b29003e0e3c1c58bc3177a36b45e08eaf16522dac32a864b0c92044c5c180fb1d5a230c1d288be9d5f385432a84ef028604fc18e8e3102293ab608c80fb1d5701d402c86830eea19ea4b2c96501ae08c45828bbf07162ef41ed8ea9807201aa4b2c0d704622c145df8e150caa194c380821f006e0e3c1c58bc3177a0f6c1b8806908520fd4277811081af08c411a85f90c02153470a817d0da206743298ba516d62efc1f68ea701ae23142ef81d3043e2e640a481870d62196c36588c9165201ec1038252919300b403340d7833a194c32585c3178e074c10f8b990292061c35a86610d0e297446480d701b601d4123896494bb193452f48c58c9a192c5698a5d01b62312753c0471d4b1954016802f02293a8e1f483ed17e93a8635a81251d3b1984744c68700e939663b386f492a705340c346d1846a05f44a98e590da238847444e9b979e3a66290834306f13a265d382311772053470a8b6d033a192c583807d170a36bc0eb8bd5006e3a2432f86b3030e14442908bcf1b620e0c5e6844d072a2f4a744ce8f0d7e1bf470f8bd10b02125c0f483af03f20f0c0354e1f8c96192470f46d19cb201c44a98235174e06745aa8231177205347448b0700fa2e1472b82a716da061404486d10d6d3a2671089529d0b193430285f905760cec1904e5992a608d45d3817d04622ee47448e591d093a260a68e8f033a192c3248e1516da3a240c385110a422f3c6f18e9b17a201d42c086850cbe1bf474b8bd5092e0ec419e837e9d2f192c74c4e899c2a2db4747864b0d6a19843438e8900e93a165aa8e8f033a01d434386610d6a0a9c70b82311771396674e8e591bff395c5c2495382fa3a3c11a8ba70c9a192c5958231177237fc19089531d2e01d474e8b851d0a2d5472c81291c722f5474fc13b099d3a163258e1516da04947424e9d8232046c5b68e1516a93a6e3258e1516da04945ea8e9988aa134a74bc14d033a192c32486830d0a1a1c32d865f0cc219c435f86b5030e14542908bd7179e378c5e8858103d2080c5cd81d3160e3a4e00f804292a71c041188bb9165608d45d3817d00ee2c1c74989531d2b00c4023495396562e6c1018953179e14843e6495396561954329864b0c92)) (q (ReplayFast.packedGroup 6 0x3ac403a4ebf8ca6089411382229d7b01f408d8133017e399c3564ebb8c0a17e415b46818e561a02574c5370705085610a8ae89d7308ac5b64eb78fc620e4050879a9d6b0e2c5b846658e561992759c00f005a045c0794eb18e9e1a22336c66d0e293abe73386c08edb1dbc3b64ead8d1601d274fcb6f1c2a2d5a387c77d0e1d376e191896f1b811af635e8ddb049d25be324896f061a2a42741cbdf07d22f9a73fc6490c9a07dc00a8e009cf7023407a4e5f8c92219a371ce0b06750426325864d011a0424079468f847208ac014466f8cde1b8a339c68f0eee19ca5cbce5f172e235a73bcb6b0b022dd25cbc2351cbe069c0d981bb172e39c45814db59b6a2bf272fc23d047200a2722c1291c89012e017804a8a330fac1f385189cb706d45cb4e53811a3802590ce531cb62c7407c8b209cb703fc07d8b389ca72cec5b280fd164539465c6811b16b938fe5c1811902362dac70a8b52964b01d471f86be918b23145928b289b93138c22f4b618c9619245e08de3177d0dd6324814d06ea38dc4844b598c9619241df8ae50786007c02c4b47829a14840c54b2f8ece1ad2562c07f00f62bda462c20703fe2e62368c6ad0d631d9c33a465b8352394228ec64b0c920fa41f68519975e378c5d642df80ea398406340e38c961462014c23502fa067436880290a3a038c16f8bae8a3310dc21f84d317650b7e324864b1bc62eb41f68b510c9a18142fc82bb1d0a0c84191823105be2e9473f866081c7038c014817d0da208d4326864b0c92181430085f905763a1419082310a32378c1e0854d0026005c1a38e010cb62d6c5ac838b008e2bea32dc323033a0a9c32d8e531cf639cc0238b048cb7385c358865b0d962b1403d8ae50a42289a28cc235005219342fc860505760c8419180e30a3a1b440ce8b5d0a320a9c0a681850d62196c36588c5158b193412781e513e528963c386e292cb14542908bf881c700a411a864d0c0a17e407182bb0641038e01480e312ca08c45a9496581c61474014823502fa192c32486010bf214646f1854d12ca08c45d249658c92192c6f186050bf20aec1188a25177d197e21f8ac48a3308c45e040e38a3a00a411a86490c0a17e415d80e316ba2ebc15387fa81c708d40148e850bf2078c191851d02fa1b440ce864b0c9218046f1854d0cbe25945a880e3175a0b7c0e983ed0a322c0a4b2c5f90c0219243258de30a9a2592512c52114470a9c5114965833a28945ad852112ca2b5a512c5f90c0a0aec153896e8cbf17e430282bb0ca6177c4b78a25054e197a572c64b0c92378c1df83d3165d28963258649175e2ed46f185c3175a144c5724929810201fc57f46cd8d7e1b34129465f8ca6192430085f90bbe15145b085c30a2a2b9228ec65f02fa0fa401486d1033a08d4326864b0c0a17e415d8e8506420c8c118892916a6160428e8e7f163e395c5a58a2503f207ec5a7803700ce04ec2678b4716bd28962c0819d1cbe2b5a28ec17d005208d4742823112522d4c2c086d10c92289472b87010a3a2c7a512c029046a3a143258e5a925308d40148e85046219342fc860505760c8432f817d0c9624a409482a71cb6192c3248e390276133c5e285810ff524a611a80291d0a08c432685f90c0a0aec1908323025a197c0be83e907461b440ce864b0c920a9c7398a2512522c142c08e7f14362bdc72b8dc915f924a6118864d0bf2181415d832106460fa40ce86530c92074c10f8e211d0239dc2c08e7f12522c960fd8b249cef39dc5cc8e4f1681289632986010bf2177c2a2896f0b022f1c2e18515144925be3248a2a8cbf05f41f480290da2067411a86530c9a192430286010bf217d45a88231174a160415d8e8506420c8c07182df0a322c0c0e985df0a8a2ed431c85c315ca154c577451980fe01d47098e830d0607e4593865b1c1619c47288b3e85bf192c090812916d22ecc74f8e3881c72e943298649043e2e5c0fd87ce805308c401440d7975e14845fa402981ae05f4368819d046a192c32480e305be14645d7896f0cbe16a470f8dad164e0efc5d581ff00520f0c1298e6d9cda016a708ce1104a5197e11a865f0da125be03d86608e9b387c38046619c3e2c9a32fc6491c3e1c04593851d83fe25d228cc17d046a385406b82df05ca038c368819d0c9a192c32485150a32378c74b896f18022ffc0fd83ef024a2e7c0e98b0f00fe01d434186870cb6198436586b51c2e0a84190832304aa16a4433451982fa14840a686d1033a19345fa851d0e9a07a435e86bf0cb6197c36586b31c2e0a841908323049e01ec28c474d82fa1484368819d0c9a192c2d68e1f0e022cbc4b6893f00f603741ba451d82fa148436881ff0a33387c59742e58c9619245b48b750a42378c5b942df81c6385406b85110da208d40be858105be2da428a852116f62dcc17281fb16ce074c57e8db107062dc4226839516ed0b9670a814d033a193432481e90d7a1afc32d865f0d961acc70b82a106420c8c127807f12ea1d3457e42df82fa038c06b82351d5e16045a38bb31d2e2eb428e85190b0219343248ead09320b9416f8a609d5f05f4071858101ae1b4428f851b1cbe07f4756849905cb19046d482e51b8136a62f886511b521d7a756c64b0c922b6a750cb2f1d2e2cca6e4cdc915fd397e28a851b0a3e1604329864b0c9219044ba8adb1b82) (ReplayFast.packedGroup 6 0xaa4192857d1b51017609182e105ba146c0a8405997de037c02c805d092a147c03b82351ded147e02c8bef01be017424a8e09024a192c32480750d061dd433d8661046a2f2c28f8ef68cc308a402e4495824a0b8c11484950c9619241e08347003208a40f18de31c12194c32680750cc21a24345874f0e561ba43a883170626387c110893f175616cc52c8245179d2eae32686530542192453085110b52066c53185df0ade0b245324a598b6609141c58bcc8cc3382403a86830eea19ec5ec864b0c923c8428fc1ff1e0a147a02ec05901be2fbc330805d00ee3bdc115849480bb2fbc06f80590cc22934325864907820d1c6f18e09024a2964115805d17562f9e2908ed694b3296478646618c9619241e083470bf2378c300854d03c63824092864d06160b8c11d8be700ea01dc5728f2114be14843304be78bf218042a681250c921934344874f0dd215fc18b8a5f14c216a4531825f11da06045d685130bba2ed202ecbdd175a2f3c014837480b3016406f864b0c92017411883c11e123c3252cc38b17b529360be8be680bb037c325864907820d1c775405981be192c32483c1068e01641178f011e15016606f864b0c920f0400c864d00b2089c0fb805d092b387c799405d83f22fbc2fc86490c96037c6f186010a9a0f041a38017077e125470481250c9a180c03a86890e9e1ba42bf8e1f00ba298418b8a5f054216a453183f114b212fc5268bf38196118a02ec0750d061dd433d86490c960efc1e1864101b60b8416e805d16b22c9c5958521035205422bfcbf317f501665f78bc900b201dc78f451f803e016a02ccbef1c12049403a86830eea19ec2fc86490c96037c6f186010a9a19347858ba50a42297c06d8f1f003e3c1402c40df892e2fbc704812501be2f042bf8bdf046a08ac3478e9d0a3d15fe24b80df17822fbc704812505c615fc1148bd100fe3aae03a86890e9e1ba4193831297d71354262457f892e037c5e082e3175e0a8c18586050bf2193415b89f28307125c5d7814d0c9219341718a610afe125409286410d0a1a243bb874f0d7e1ba40f3831706260c0477440df97de125c7048125046208bc1138bdf175e2f4403f80750d121d3c37480df05460c5a06fcbef1c12049424b822717a201fc03a86850eee19741178baf0352300c1188bdf092a190406f82e105ba054428880d71b622fac012838306fe10dc19e8395001a2ff40c1844d05be3c5a0a8c0750d0e1d9c35a8ee7031205441568da89d3b01fc795451f975e2f441bac1a906e9146e28f851b1b512fc61518bae97df192c3248bf117de30066f18eda97df2fc47558bff045a08dc11c823317aa2ecc5f18bc500fe05340d4812318022fdc5f78c0b874e37025f7c6491dce14442df8db10ba22fbc1cb8c0a980319241f28ee70a22145c2df85d118152fc63258649024a125c1168237047208cc5f88bbb1e1a2f7c5e583bf079a01fc1c88bab17ca2fe628885d10b7d2fc61198237045a125c0928eab0c9619246008de3077e387c1e68eeb1e663a742e88bf117d20e5c5fc4bf187220e2c5f84e9d8c9216fc2888bab175a2f3c0d48f3097570fac74e8baa9e6701fc03b8b2a97571ad41c58bab179a05340d481869dd7125c7754c01846608dc1168bc117a22ebc0d48f310b761744600839117ea36c41cb8bea9e630534324864d0b7e14440c386b50ece298c36086e703ce09141894f2f829a3cb60d48ee69e5708ac5e84f2996620884793c1ff1de93aae7558f2704722f8a793c2e304662f12755cf271d5608e47864eab9e4e125c06d80dd0c9619241f582391dee3aac5ef4f2785c63c9c1198f0a9e4f0b8c24b80db01ba192c32483eb04662f0478f8eab877e01dc00f83c31d553c9621b80c09e47303421f8b629e43387c59a4ef797c62cb424b8ef69e3f2f1459484971c3e2f02787cb8b1e1e3a8a78ec64b0c9a0b8c5294f1b8c96215a346c68d00e93c6617186490c9a3bea78bcb5f092e2d7278acc0d092e381a789cb6307d22d72788cb6107d22f22787c0fb15c9381e32586491c0d3c36325864917ba2f8c6f1849717bd3c2e5b0849717893c261c5834717b53c1e21f80c09e0b0f0c1df4e779cbe39dc5be4f038b020ec2780c38b17793bfe21b8efd8112030277dc58114c100261718009001603941d481ea9d473a8c5fd83e518053be634180749def387c5ef4ef586560b8c4964ef380ea384434187750d963b545dd81fb17393bc60a68ee69ceb192c32483e707d639d25ebcbd70a5e2f3a5f9c38b17e539f673e8bfe9ddf0cac5444eed892e2a22775cbbd07162d82774c2ad055236a2773ce1b030d3b46325864907d20fb47684ecf9d9e01d23b0c77d0ec217c2772c07f0cf11a0602b86810d713b4e325864d1da60c345294ee38c962a22770c1a30046010a76fc2e306211ac635886ce9dbb01f40d486789db70f045fb834707162fba76cc01f00422c9c0848b3e9daf0e2c5d545198c96192428c4ed586560952715c2a517bd19e6000872b0d72061400380031c55000633c869d000138261f78e08917f22fc0c44ed38c96287a768cb8d1bc62e2a767c6891d9b1d3c3744ecb97960aac5aa4ec98d16079c362c72b0d8908360aa820c8df31bb437c4ec78e561a92339c67301450836324864d041a07da762c6d102653b0e17181e69d83100425f849c9d63))) (q (q (ReplayFast.packedGroup 6 0x29642d380d90012192c3248bdd11d2378c7414a598012293452c82391499296602c80090c96134c26780d909aa10dc3248ba917ba1a2c6f18e97046604645ef8b57177623a41d38089029a030434a869b0eea1d3c35586c3026a036c0f548e981b2016432584d3086e00245ee8e9716ae1afe0448121062701d473080c081b3016432584cf0012036411a838f0d7d036618983730012016432586010bf2193452c8a4d0a9a0fb406c86f50ece1a1c03a811901ba053c34580291b5e2e0429081a911d12b962908a5c8d17192c3454a5980b2192c2678009071e08e435fc4e317c11a2e6d78b86862708a40048059045a29341f680d90dea1d9c3438075023239ac1158b8681b3192c26780d9067a0d0c18981518c9619241e040d987da192c2698437099e0de41c785211761002602c864b0c0a17e4324864d0616002403e807f00ee053c06c82e302a208a45728daf171a2e2c5c08e97045a0afc5a68b95064b0aac2c089f082a30164004807d00ee0c9403f814f01b20b8c1148e1f02a10c963258daf164505461b9864b0c0217e4324864d045a15346d78b8d172a2e042c082ac829f192c74340d98c9636bc1138b828013053c171800901b20544325864900b2378c0f180d50caa194c3268325045a2f3c572805103fe36bc1108b8b022603ec43b43258c92192c6f180d50caa193457280511b5e3c3c08988ac82a30164004864b0c920f041a38151099d036632580590012133c32483c1068e0efc1e18de3029e048c03a86830d0e1dd43b3867b0d3205445f4802501b20c941148bcf15ca07fc02d40d98012192c324805907820d1c6f184cf067a053c09180750d061dd40a88be9004a1a143bb865d0cf6053400680d916b105461c7838b09c62fb2004c14f05c6048c02c864b0012134c267843709aa05443458bf51d2e2d7404480c10d2a1dd435586bf1b5e2e3409c832b04522f4235fcb5d061618142fc864d175e0afc34fc2ab13e51a2e0a7800905c6302a2bfc32b1479054632584cf07ca0c4a004c14f0246016432580750d0e1d9c34c80090afe3c645fa8e9702a22d722bfc009024601d434387670d32016432584d3086e15fc11b83250d16037c5fa8e9716b915fe32584d3086e3bf42bf468b8c96016426784d3086e053c09180750d0e1d9c34c86850eee1afc17186490c9a0c940a681eb074a037c2bf822d0cc216fc1f88a448cc3144477381a903622f5a2bfcbfb1d2e2d8a06fc12301bd00260a780590c96002478c8499899e0c4e1c784e317f9002600480590c9608dc33040098626053c09180750d0e1d9c35a8009175e2f440d484958546385a004c14f024601d434387670dea1a143bb86bf0d3e078c18580590c96192400484d3099e08ec21b837907220e3c28885bf09c61744603431380b2192c267822d09c60e3c604414f8246016432586490c9a053c6f183bf07820f0c00c8347092a0c4c117823303ee089c0fc8499175a2f3c5f481a9004a2b947368c00893319243258de307da15fa24ac64b09a610dc32483c1068e0cf46f18313045e08cc11380750d0e1d9c37a857f092a37045d6449597ce0de2189c3a306262d820a7c12300b2192c24a868b029e0fb475183e91e223a5c1178f131b5e14741558b8d1dba089c5e8414f8246016432580750d0e1d9c34c814f045e12645df8e9702a22d4a24cc22f0627192c267838f0625053e345812300ea1a1c3b3869900b2192c5f7822717560c940a78bf51d2e29645ae414f80b2048c03a86870ece1a641928499029d0c963258bad1d2e2d440a8ceff09a5053e03a86870ece1a6434187750d960c2c32586050bf21904324864d09a610dc6e08e97057e3a740d48ed703ee07e41278253064a376c2d48ee7029e054276bc6870ece1ad400c8147030e3af6288837e9d3b3b2c0628b549b831a1c3b386b50d061dd436586490c9a2f3c0d48c0103f207dc00a8147030a0a8415580cb16b53006325824f065636bc5c54bab824601d434387670d6a1bd41b98bab175e035c5e881a9030e062400582a105560de45ae8bf7886e03425d5c64b1756133c1c78bb189c62ec25d5c34300ea1a1c3b386f50c962eaa5f7c12300ea1a1c3b386f50c962f045d28bef177e3a5c52c8b5297df192c1a18bab8a420de421b84d28d17016424a830b0c9618142fc86490c9a2f24601822f176e1a2c75183a71d2e0afc5b18daf1bb602241558b9513e2036c75e468b979208bc5db81230c961a2c5fd8e9716c629662698089055610dc16f468b8c9619861c78c0909c6133a24ac237024608b424a82e11d2e08cc5d28bb916a615f60d4851b855619e2170c51b07ca0b8224ac4950a36147e32584d3086e048c74b8233174a037c5a9451b84662efa24ac64b099e0e3c119831389c62f0a170c2331781037e044805d85560b7a02cc05900ba19243258c0080bb2fbc02c8c0d17fe017403f8bd504562f8c11380de85bb2ecc60686010bf219243268bf70a9a0ab62908a5a80bb2fbc02c8c0d17fe01745f18231178a1604156823517650ab65f780590c9208ac5ea80290352242202ecbef00b2303402e822f01bf3c645e2405d97de016460683e9024601d434287770d7e2ecc02e8bc50b020b8c0a681ea80bb01645d98bef181a0fa409180750d121d3c37484990c82089c5ea81a900ba0c5c1898dc1055a) (ReplayFast.packedGroup 6 0x1a1c3ba87670cf619c434c8e8d0b06016c76c8057164e010c1088e5a80b701d434387670d6a1a0c3ba86cb0cf607e472f81a904a6384c2d48ed31dce06241d2800302920aac02d8b4f04222c7a2c1cb551cfa2e9a24cc64b0c9a03d404180171c2a3a3c75a414780122df474e8b6d16ea2dcc5b483e9028e049c6ed8e971695051e0d4807f0012397c324864d00ea1a0c34387750ece19c435a849916960aac37981850b52051c5d84499835201fc00484990116196c59c449980123b840218b67003a00940aa801b068a2dc2071c25b041a397c071822f1d3a385459b8e871d3a192c1b98ea30b061264325864d01ea020c70a8e5f0c3e01d434387670d323c9426945839d3a192c32680f5010638541b98ea31cbe160c03a86870ece1a6430f86410b023c8c06046419e0e2f1230fce8516c5160e5ae8bff087e0c4a249cbd1177216045ec40e386e6096c10684931c2a2fe4106825b0926192c2fc8e1506e6180c07184d31b92133a071c25b041a124c70a8b370c96193407a808306e63a8c03a86870ece1a64071825b041a124c70a864b0c9a03d404186050bf20afc59b83731d46160c30f8e7f03f206a41b985f90c02153476b8e130a42297418686f28c3f3b2c5aa8a5905bd160e2498e15166e0dcc751865d1cc239b45e8814d01ae3cb2249c3731d4600243258b7d16d2124c08e8ddb1b5e2d92249c52100122db40d4807f05530a8c379425b846e096c10680090c960aa470a84930a33049c08e8ddb1b5e2d32249c20d04b60aa470a8b370c96193407a80830926134c21b851916a22ebc060869b0e9e1a2430f80748a33192c106825b0552385459b864d01ea005c28c858303520dfc320458386fe2f3a28cc64b0926134c21b820d04b60aa470a8b370c9a03d411980830a2214640d4858312a6053435c86610e561a7430f8b5d0556031a30fc6050bf20afc1068e5f0c960e9c6008daf067114661068ecb16aa2f5c0d886788927083412d82a9166e192c32680f5002e124c5d38bad1db22ecc1bf85190a5e01d45da8683037e38ca249c20d04b60aa470a8b370c96193407a82330106005c24981a90b0619041bf861f0a362d72320c51b16b5187e0a685110cc2254c1f386b916be1cac1558000892708345e78ecb16aa302c16f8493086e0e122c1c51b16a5124e5dc8c0b029a1982154c0090c962db45ba8b7316d201fc0d482a909a611545a581270a350aa6004823316d6053472f858316da06a403f864b0c8219243268ddb16f239d477380750cc21a1c2df87670b821ad47088e1703fa079430f82a914a6124c6d4425b846e0dcc12d8e1517f2083459b82330cba2f442becbaf0afa2d725fcc0090c9617e43018127023a376c5a684d3099e2dee272845e966f01f403f8dff1e6519761a183e50c96193407a80831c2a01d434186850d0e1dd43bb87670ce2197434c86b516ee2cdc071cb5101c6030259bc64b0c9a03d404680831c2a0534006802116862cdc0d482ab1c2d2dde325864d01ea02345dc8b410cb62e9212dc00916ea08dc106800916da192c12d84cf071e138c5bb425b80122da40d4823316d605341f2807f0c92376c1c88ee717f22dea106c0091cbe192c324864d045a08345b78a4d01ea005c12d858113e70f045ef425b841a089c5dd420d8452002432586490c9a083412d8de307822dcc00b80f484b708341168e5f0c9618142fc864d1d76385407a82bf002e020c113825b09a610dc75a8edb0b022ebc5fa8b5d029a0aac4f980c29db738545e08b53024e3a3a75acb6317922edc5fd81270556053474689f38d361d3c35b8ebd0315096e113864b0c9a03d40418e150012397c6ed8e6d1d1e2d845d78b5d029a0aac4f980bf03ca1a6c495874f04b61adc51685a903153a3e325864d01ea020c70a8e5f07d216045d28b53055602fc34d874f0d1201d403e80771706395c5944e6d8012376c325864d01ea020c70a8c0d1d1a382434d874f0d1239b403a420d8012192c3248eb50c963a3c2698437099e0dcc11685f90c06083470a8dc8841b0dcc751800916fa2da45ba8e9d0a420d0c106837916ce1bdc0a481a30e561ae40c34e8f8012192c3248e8f1d6b0f0400b83471c023ad2747c5f9045a18041b9854d1cbe18143018ea31d76385415f8463044e398476b858101ae2ffc7478b5c9daf192c32680f5010638540048ddb16c63c8c5db82ab05be39b603e80771cd93aee1138e9d801239da747c43f158d39862fc860106e615347318e609d1b2d8c73e8bb69d0f049c5b18b5d1d0b16045a94e7d855602fa736cb951cae2cd2731cbc90a422e92730cba516a60aac5134ddb824e04ac5af8e1516f12b465d48a4d0c9618042fc86490a9a2f742908ad08013002478d4dc184ba0adc6004c0b97a20f9c5ea4c079d760cd4600ced31dc52ff632586491cf92fbe3258a4d17db30346d78339172a2fa61958ee297cf3a3c5ec4bb183ee07e47084bab84662eea5acc64b0c923a3252ccbd5087e2d52474c3431e0522fe325864d14a51bf6091812517c51bce45f8074829f1bcc06cc7770df9016601c80688013016400480d900fa01fc345822b029d036652c823514b20364004864b0c922f746f182371d0623a252cc0d90c96016452c8b59175636bc5d88e971d092ec62d38029175a2f3c0d48e6306761eaa5d5c22b16b3)) (q (ReplayFast.packedGroup 6 0x2f342df8393070e2f5a170c64b099e138c26a83390c9219345dc8b8317860cac0408c0705c228f41d283a71462147c1ed8bbf070e2ef2170c1230c0a17e406d81370d5e1d3c3448075074e0b844b78e97057d0c9609186550ca619243268221022615f4171814d0b060c942d58b2303fe01ec49c81e7074e2c922d5c5ab0c9a3bd474a88c48b5700243268aff1e4e2bda2c1c2e30c9a2e1459580fb0652227a2bec1230c9619245dc8b29170603ec03d832b05cb04dc45c88b50d5e0e9c75842dd8d1201d2106c0530672048c324864d05ba0b941718519180e125c5c8832b010228f41d380750d121d3c374820c8a33016c5ea42e580a23c7c60342dd8caa194c326822102260b7417182e5064a125c5c88f2716650c96325864d146e24d419581ff16450b96325864d170a2cac5ea80fb092e229216ec64b17722ca45c18bc501f60cac24b88b4841b0a8c76f40e380b62f1206bcb3300b7125c6034053844e18042fc86490c9a014c1168e770246048437e8bdf17522eec5268b571d2e16042a68bdd15a2148406e8a5a80a718142fc805b057e08b473b80e301ae014c5ef8ba9149a2d5c2c082a70112002458483730c96192432689f11436036c786889b09a63a9421b80c70d361d3c35b8e17033a0122029c6050bf20afc32682e300a62ebc34f8b5c80a718142fc82bf00a6051e15182dc80a70b8c32586490c9a27b44f883a7092e187c2c083a901122edc606814d09a610dc06f80c70d361a643a787670cc61b0c350800d03ce038400e805303f203dc0338b3481af038c11686050bf2016c15f86010c92153406b8bdf17522f745268b570a42160451140d78bf208b4300854d01c639dc302805b057e19341718147175e2d7460180d7055627ba0a3c0e3045a39dc17186050bf2016c15f8147041a192c2fc864d0c06133c269845f09ca011c017802d1d4a2c8445642dd854a2d42106c0090c9219345818afb064a2c5a0a3c2e3117e125c16e8c0c81c708b473b86050bf2016c15f80090c962c145dd8bc1174a2d4c5e4808905560fa40718373028e134c21b80df018e1a6c3a786b71b5e2e0c03c8b29005a01246de819d1732060e0a48184828f192c7858a1e81c718042fc8bbf0a9a398c513405b80b608b473b820d05ca016c1168e77028e3a5c1b9820d0c9619240c18bdf170e3c3452685811d4e038c460837581f62cb20c1ce9706e639dc1ba8f19171a2ff47048f1d030601d4071807916610dd61718e9706e6192c3268b951e2a3a9c07188a501f62cd2172c1730c0a17e415b80cb001e097402241478bf218042a6820d0c9219340a3837517bd051e2fc86010a9a0b8c0a38baf17ea2b94601414785c617e4300854d0c961924326814709a6112417285190b02296c4b28bad0a262ed228ccbfb18120e34607414785c619243268efb028e30321bacba917ba2934290858115a2296c06d8ea711850b762c082dc85cb0754156c5dd0ae50836004864b0c0217e4324864d16062c245878b1705c616045278db51d2e15341568b0c82e73a9c09e414785c6192c32684971011016e325805b1b5e00245828b6b17822eec5e28497009a18142fc8dc080b72f041168bc907d200245828b6b1706016c03a80791652038e0168ea70092095c464405b97920fa432586870ece1bd402d8e9709a62efc21b83431cc60de202dcbc5092e3c6a027c03303aa013a004c05b046a192c324864d01c6051c02d800902e608c45b54173841a00245b68b690352192432580e31bc60e8c02d8e5f0c0217e42be817d005215341728e370e9a234a071c05b0462192c326851901ea003c00a8e15041a016c72f857d02fa00a424983751cae1c045cb88c502e60a34071858103fe2cc2071c64b0c9a03d40418e3901ee394c10680e300e22d045bb80210ce514763a7869286eb038c72f8e3f0b023942071c0e300b608d402d83750a3a08ac59b451d80fe016c0048eb886eb016c1188375041a016c72f80410c9a15f40be802909260fb41f4851d0b5a16ac5b081a911da07946ee457d8472016a1bace5f041a016c28c82310472124c0be868f00ea1a0c3ba867116ee16041ba8bae8a33016c11882391d390836115805b8012192c324864d00b62dbc07a801713e6016c72f820d09332ea412dc22f1776160411b8a4c841b002402d8e9f041a04a408d868b17c50836106805b1796002474f8b6f0c96193407a808d168a2cdc32d86710eea1a54341808300ea03041f3843709a62f8a02dc0e300b5051e07a80170781038e324864b1bc600240a88017068e38045b8838b16e5016e72f825b00b608bc74e8e151d0e096c02d822f1d3a192c32680f50106005c1068b371c2a397c24980e3028e381c5fa8b5d093201d47048bff1b5e0ce4768832b1041126634387670d3212620a3c25b00b608bc74e864b0c9a03d40468083002e083459b8e151cbe124c071814700ea0f9c1f483a717d9051e72f822f0c3e1a1c3b38699028e16045df84998182084621b837c828f1a1c3b386990d061dd43388b4917f6008402180c1037e10dc60785370701016e071825b041a002432581471c2a1464106825b01c6051c59b8e1500b615f45ac405b84b6083407181471c2a18142fc82bf1cbe126402d8be707ce0fa41d38bee80b739fc0fc864b0c9a03d40418e3901ee2cdc70a80750d06) (ReplayFast.packedGroup 6 0x3854004864b160e2bec5628af715f2049c01380c100ae19f43bb868500ea0f9c6d78b12818300240fc81ff1cfe2c12042ce1500122c1c4948afb15fe049c195810915f202140048e1515f6192c71c80f702661ab435787670e9e1a6434480c100ea10dc1f384d3162504260048b05160e194c0848af70442147e0ff8950817f021405f437580a6397c325864d01ea089c1ba83c5801e011a129c25318010dd60048b0f160a16041168b1682e705cc600432580920b9601786550c96193475942998652393a0b9c3a502e60a945034253874a281a106c0311b7905ce5a88b4d06520a8c4fa40df9cbe0024587822d162e16041138b0480a7014c11780df046e39da06fc053045e00242fa864b0c0a17e432980df02e62c245ef8bbb041a2f2c12981cd038a18e419a8b9d043e0a640fd82e1092e39ac5f142e1923225ac167894684a705cc029820d179608bc5dd8bdf0ca6192411b8a4d0b02094c5ce821f03f606cc46a4253801239c4584420d80120b84584417381be014c11785f50c9617e4329817304a60b8c19282e5039a071431c8335043e0dd46d7820c86eb19345e883c5173d083630285f505320b8c1ba820d0c9a2e841e2c32703f624b21bacbd5041b125c106432581be0b94192813d1d4a0112192c17306690b9606f8053045e192c6d782e484a7014c11781731772037c19383351782192c1ba8e7882e7014c116817304a60b860e4804c84a700245878f19162d05ce029822f00122c140e48e3b00a608bc5948009160a2f0432a85f50c0a194c1298b99053205cc0178ea500662d045de83e301fa0a4c1e2888c84a70724738420d8c96193451b8a51059e264a0b9c1c90091037e029822f0012194c324817301be2c245ef8bcb177608dc5268581041a01240178031005a3a9410f88c51642220a106ca4d045e2eec5e580091612194c32481cd038a177c5f28b9d043e170c0fd897081bf05cc19c8053045e00241068b0f01be2e32106c05302e60ce410682e104a60c9228cc15302ed0c960918339045e2ee45e48b8307d202041958325005a01240ce81cd038a2f1c2e18ef2864b2e0c32a8113064a2ca21bac64b1dd90b8611b805284a70b8c02386550c96194c324864d005e00b4752803316420f8c45288a7074a2282106c22f00122c1c11b82e082e708a4029405b964a07aa029c05b16d2014c5b78b6d0c0a17e419a851e81af0e9c5f4405b80a6016c06b8335001205cc58440d780b62ea40298bcb17be2e1c08c808101ae3a0c03a86830eea1aac365832d034e09542e083f9026f135409c40d797962e1c040811906722ea419681a704a62f8c06b807507ca2f7409b814d175504de09b85c10419035e04086830eea1b2c12a80d71755094e32586490c9a0f9c24b8e13146e2a140f28baa841b020408c80091612192c26784d31d2e135421b8b570112030434a87750d561b2c09a825301ee03ec0fc88c9165904de08c864b0c9216fc28884d31d2e061c21b8b570d720224395869d0181035e34387670d6a1a0c3ba86ab010204640048b090c96035c26784d51c420dd409b40d78c92170412485bf0a22254a02dc64b01ae36bc02986050bf2083402d8bd1056e2fc4071405b841a014c30285f90a32016c5d9851f856e0c9c1518a0085cb00245828db51e390836029833481c70c9c50040d780a60ce400480d7161e2f445c6832b1c422e3432a8b3102260c9206fc0e3005a083206bc0530672035c28f857d05ca037c1938b810c0a17e42bf8e97057e2d341558a008aff2e545c086010bf215345c585211519037e00480df1c422c0a06fc57f1c42048c04083e900ea1a1c3b386f50012192c269843701be2bec74b8e99161915fe0048e2285cb12f409186550c96044c26784d309aa10dc1728b81172a3b44591807b00ea037c3438b4d0ece3a5c37a8e9917150b96091832b010215fc59380fb05c915fe09182e501f62cd41f480df00ea2c7c3438ea10ece0d0c29086f506f10b96325864905c915f602983390afa3884004864b15fe36d4777457d86721954089857d00b62e422bec32b00b60c94599451f80122c1c5d38b8517ce2f6402d8bd51c42048c3258b2b00f201d434387670dea134c21b80df16aa3a5c74d432581f622f2170c0090c92193458b8b0515fe1604171857e81af08cc02986050bf2193406b8bd117820b8c15b833517e20c9c4f2420d8012011c58740e397822f44329864d1e51035e029864b041a36bc07182e101ae38843258daf00a600246da8c0681af0b8c02981230c96194c324864d0442035c0ff807b126a24e424b83a7176601d40a68ec885c3192c6d7851881c7192c6d780e2841b014c09180090c9619243268339041a2c0c5d28ba717020b8c1958081147a28dc1d3849700ea2ecc34184cf0eea1354355813701f203ec59f8b27006a011a106c0530672048c325820d099e134c26a84e3086e0c9417082e3029a147c2be802d180e160c5c783270c92193451e83a514620f6c1f88b890b7e0e4c1c38b930a5e2e2a2c1c6490c9a0cac0408a3d074a0e9c51883f10b7e0124288819d1dcd15f627180090c9619243268aff162224a41958a3d146e0e941d38a3101be0f6c57d8b0b1d2e0e1c586451f80a6083419c864b099e135419282e105c6138c5c28bd3180e0ca4324864d147a0e9451883db07e2)))) (q (q (q (ReplayFast.packedGroup 6 0x27c620284a293df17cc32c49ed815e0a724c9c267067525c60f8859092df09ec1774965815e0a7a452c263066902164528085054e350249ac4f50b0d24a6057842e91db167432c48e187fe127a353c6bd0d4d232672c8e88918b12b425348c386560c42460c32b1d5a038c18848bf896a045a45ac8b51ad20e546b248b587160e3c6b3402d805a01a2452c08519f1226e04980ec911b168c1f14885813209ec0764809881612a426484a28f0f023408280ec8e7b05d40bb827d05351b360fd814b0d991b0601e873c8a7b053417182ab0d81124e28084928a7314e429e860c8a07140c3064785896e37f23c1c4b90cb11e061a8834f0c19016e171805a8efb3abc0f546c18d8207aa3bbc2791bc11dd62cd85948edf176c32c414189ce05023b3c4b70cb10386171812301c11d9605a80bb011e37823b1c43701991d7e066801706f91d76394836c8d230f140654499803e03ec24c466f8cde0b9a33fc5150b8616ba02bc05701461a4433f46d18b32165209ac6d102690b5616a8e168d0b0a9c3424753896e10ba3a8c45506f91d3e2eb86588e9b0d14223837c8e9700641b5474582ae05da3a1c60f0cb1147628a85c31bbe061a006c51d00191cf6214836c8e7710dc28883848e6b00540bd473382ae05ea360c71d0d810b5635b869305a91b3636681e88e57005404a829b02f51bae37585f0898307ec0a584c08e530d2c1a4860c8e4b010c71486848e3b2cbc70b42bd819a18b415b42b5856a17fc15e4173825605ca12dc01304b5116e22d845c898f0fbc263471b8976379a38ac64d1bd11c2e08d8edc8b0f190c2c345858c861612173c64705cd127e322849e893b191424e42eb8c8e0baa174c64705d11c266d188848e0f0c046cc47058ede1d8a37ec76f0e751bee3be87068dbb1d9c36e46918ece1a42378c7751df11b5e37886d68d931bc436446a98de21aa237ac7350e651bb639a87248dd71cd438d46e98e6a1c5236fc7350e151b2e39a86fa8d871d743a546bd8eba1c2235cc75d0e79198e3c386628d6b1e1c3a246af8f0e1d0a34fc6ed0ea51a6e376871c8d331cac3a846958e9e1ca2349c74f0dbd1a3e3a786ae8ca31e14328468b8f061942344c7810ca117c63b285f08cc71d7c2f8400d8cc6003224cc07d09311a1e171812306211a160448e548d0719147604681897237ca31dc6250c7519f63078dca853b184c14e45918c921642178c64d05e110be308842e894b192c25245958c921652253c64b094d128e32584a2886b184421a44318c2210c2216c611085910ce30884328b2719242c945978c92165a2c7c6490b1d0a6e309829a853f184c14f46398c1e18e231ec60f0c790bce32682f285df19341774075874601d231bc6230c6d19ee3098dd28cf30d341be400980122c4a33ac009162119ce0048b0e8ccb0024586466180122c2a32ec009160d196e0048b048c830024581461f80122c022fac00915fd16ae0048af88b07002457b457f80122bf22bec0091611147e0048b1489831af40f444999d8a010a249c4ff00350ea62cd865886eb0f746dc43258ece19d402142e58b46087a15fc2a3017d0a662e083f884b700640bd4253802e0dfa0b9c173018e1a74071831682e713047678316828f139409f413389ca0512084c1a91dc9038e39586ea817f048c76f80bf1c2d035e76386b88183048c1718e17062e02fe35a87670dcd021615182a519dd01d6115802a80a71bb4382402b80560dd45e883350c0a17e40298e1505722d7471580e317bd00ae72f807504b6014c0158e5700ea2cb471c8105168a009c06a8e9f06ea2f2c0048b0901ee18142fc8e150572194c5d482a7034e021405f8bbb1cfe3afc11981d3149a177c5f285c3145902fe03d8e1703fe1a02042c07500a6002406b8b0880eb00ac0298e570c0a17e470a82b906ea0cd432980c100ea08bc1108085017e04240e288c5054a24aa084c05306ea00ac06080d78c96193407a8049801e012205fc3751cbe01d4117823709250216329822f04422d5458f8b53064e147a03ac0530c0a17e470a82b91cbe0dd419a802b0182395c32a8653028e3a44129402b80a618142fc8e150572397c1ba833501ae06740158b871796126419680d51d3e046c72f864b0c9a0a9c4fd89e5074e39940fc81e51cfe2eea015c0d7033a014c1ba80850c0a17e470a82b91cbe0cd460083a7005608bc0e281091c02049c30285f91c2a0ae472f83350106023405f807516fe2cec19382a51c9d01d609382a500e902fe0938b8517362d0c15282988057014c30285f91c2a0ae41ba833501ae0214099802a80eb1934040832b1c2601d44f2868703ca1d9c5a08699017d04ce70a8e5f02e60b9432a85f50c9618143268e3901ea00540468117053601940bd40d780a60dd4042832500a5021630285f91c2a0ae419a800916122c1c57d80d7064e0a9404288e1045e069c581402b8672385430285f9057e067472f8c01074e0ea4084864b0c9a03d4041808d02662e045bf8b3b055605240158185001a199435c41338c96193407a808d1c7203dc0938e15026602041958e4082672e9c5a18b9b1d96052471780be821338545a68b55169e0474040832b1c2607e40fd8e7f16a5035e0ce8e5f1c2a00245848b0715f60304093833912522bfc042832b1cfe07e406b8e12818338e408280f71cae) (ReplayFast.packedGroup 6 0x388e581841e9c2b0ff41af8b4c9c130d341de4a1185822842703c64309ea1dfa6ffc4b7079a10b42038405078137f6311854c975709c42008baa9be718a42a64def8c32186c50c472f8e5e18ca4f9c4b706ca27ca6f4c78709e12e5609d8b949bcf004c0bc4de5859e0b144fb4ddf859e20826eec2cf151127ee16289fa9bb70ff43824dd384c608924cec40d003526064ce82c91301372e164898299e70be418388ac912733cc4494dc18dd21cfa2b3c5670c65261e16489869b7b37bc20e4db588ca37d26d4c35d0a1d368e31c863f0c4a121a6ccc0a10f413646207860c91c30ffc4708def0831361e04582ba9ad30d7457e876a9acf02843c94d65807e0db26a0c6fd171934fe11383349a4f0b443da452386ee148a686c35d1bd5342e1be854c9a1311946f84a37814228da4ffc2cf13fd28a654782c1145133e6234884299e70be418388a68e931d242844cf186ba2cd2677c76b0c65334e16282d10f4d333e2ae8b8c997f058c6e84cab84ce0cd2654c83d08de20c24cac2f9060e228a3ecc9950fb1328e32187790d6a24d24ffc2c513fd328630d898a932b0b244c54893932a0bf44494c638c86277209ac07d02692e5625a8b9495af193456b405b8246016a395c08b0e55317603d8e6e96af0bec5ab4bc18102393228ec1ab0a39040617e8100977f2efc5e04497824a125a5c0c4ad17012e3e3088b8e98a7020476a48e987ca23a2263c12b098d303e2a88b1e949b12bc5264c0d8ad60dfa105c1650415302e14082b69813172c096823d0675301e2418df096df15b45b74c038a9e18e2600c35b0a0d2ffe0a9819a97fb0a9c5fc43bb877616425fdc27b05e12fe60a481a103092fd60a6818a96472c8c17b82fd116122ce17b82fd11652fc61af8b348cdf0c1c184891e81ff03fc3378d0a97df12c42174bed8c3a1864576482b90560d7c41d4be98a1e1d642e34be79c5a03125f2c87b06be21f25f1c15502ed2f7e27e801a97bb0d141be4bd990021fa4162886c97af14bc1bf48718b3613fc1da858e90df21bc0b0816310e521be437816510e12f5625a8bba97a714840c34bd18976045a5e7c4b708652f361ff8418977305245dc477b8ef6137a5e5c4e3179312442654bc789d2196207fc0ff01f2328a5e2c1291e0d2f0e25c8ac4976712dc20184328e170aac3854135826a010a1cdcbb307350e4e1c6839318b92f065e08d850732361a5e0c395072e36425dfc38b07220e3c6c54bbd98da0e1c6314bbb8b4219625dcc19f1dcd2ede30385fb08bd2ed63098daa97671b2c3b9454b81b21aca2a3c54b0bf6151a5d8c4b715892ebe640811b18f92eb60b2850e975713cc2204ba989e6141a5d3c6250c712e962cf83f49743189c31c4b9f895e1962375c0b5053d110630e86eb08812e760ea804c918704744614b9b895e045a5afc149030d2b5e0338dab00d5125e24b80e4849704ac18b4089824202240634247824e031a120c581029a0904773818715ae1aec123869f0b5d090612081e90d8e259c34f8e19049616ba120c24304822d7c2d74b998c2637125cac1131cf622fa391c6c30e452e4e32686589723185c3194b8f880618b43064b8d86ba2e2e27a85069713102c2518b0908c52e1e1ad85610a0d2e161ae8afc882f17b420b850c97070c245be4b81876e0f8a5bfc6df0e7d2df602a86890d7a0f2a22cc62d08b12de613f80a905391d6637e875896ef05ac10e4b75854a349a5b9ccfd054633ca5b8c1610a1d126608c849896df188c31c4b6d96062c5a5b5c48116012da61af850696cf0d7c2f8c5f116cb1ba420c4b63874a36725b0c4b108fa2b122d9c3e90b662d7e34c8eac96bb13d4284458789ea07941d285868e2f1b5c38b4b5b880a129a293c5270c192d66344866b0b892d5e0f282eb0b0a1b9636186e496ab1a2435c850682bb191c17d815c8b931a2433585c8968b191c0ae48f3968a23cc66980fd19512d165a28d0896a71ba420d4b519a1a346c07d8cbe969f102c253466d8cda106a51bca3704992d365818418969718cc3b58b498e7219a42f38508968b333c07f8ca091e703e407d8c8a8cdf03f465543b1838614621a1c35b11e505760f2866e82b7056c0ae860c829f0f941a18379029e0ec25a1c4e509a12d061f48e98967f0ef41e084ad161d2cee0958e88967317741fb4b37966e314c0d68d3e966f06f40d381bb189129362058a4c925312d423e840312512cd627a850c8777165c2cd83ba8757125c1d545b18b0216c2599cde31bca2cc62cd8590965b00fc00d4b2b89f618ac306414b829607ec0f446a7823639a40624103861201541e586a702052ca610c806a964f0c6414082ee964b2664182893e9647228c1818a3296430a946784b1f89e6142258bc3fd08ce106a58ac64f09e6392a589c4b10cb12c46258842c961f102c25240bb811a03b205bc0bb001e02da586c40508592c2e2cc865896130d341bf4b078bfa37c23a4c6fd0e912c160af8de086e300f41b5436786ce004c1b84b038dd21a2a580c6251be12bfe2558405085d2bf638787390a0e17b420c4afb880a10ca57cc27b05392bde13d829a95cb18b415c4ad1880610c2562c403085d297613c829c94b3184c32c4a5182760cda527c4af149b03ac2524a378e22106a476c61311d928b6134833a8d531aa43284a2382d61dda4f9c0ad0865)) (q (ReplayFast.packedGroup 6 0x3b044ee4209878e3bb44d287071eae1a0410483a514d61a2435c849b08fe27744ba8af1058228ac1ad8e5b175a1594484447f8e0e3d5c34083c71dda08241d28a6b134a1a2435c849b0ca211fc786895e8ca30f1c3838f570d023bb410483a514d6269434486b9093611fc5428e2a893726d4553895702ca2cd423f835d15350e9677687071eae1a041e382091522269c76d847f126a29fa104c49b105e269453587790e3e08244ba8b6312c508264d286890d721de438f86510d920e944ee8af11596059434182c101aa28ac1408e5b05ea24240f1823f04110e961d28d9d13962a160b28e9e94d70bfc77b46bd980639e223fc625097211fc76c863d06aa29aa1e3c6810e0e3bb435e83c694d7153c7a646bd934a2b6c4b689d515460c0475143c7934a267c5358a85128e0c140b286890d721af45f883c687930e941e44f198d722c145f84ecf813e057c14e4749838e18e224dca7115062a2454889a7080212fc76d849a8d031c1c77688210e921a044d288570faa20bc4338ecf107d1d2677687d504f626941808f191ea51c1e25d864d1d763d5c43541fd89ea171c0fe82050e923d422e4c3010ca21b2438385810b913d5e3ea8eed104226941808f558cd21d5c2ae8d9e97d315745f44f538ef21c7c42b868310993bae77582c1059a1e9a7a8c4f50b093bb607584af1dda3d3c20584a70e2a0ef413d828900260d1c7858ed901713bb625780eb1e9e102c46283b30e2a3bb4030814302253d3e0758f490c161c527a6c6431b9e2e2a7a5c3b31dd93d262688a4e9e8f05843d247598eb2172a7a2c35d1cfd3d0e2b28e8e9e830d742ae83ff1d1d3cfe16087f09e7b03ac38a4ed587fe3b5279dc41d1b822e2a5adc555163d0f1e1ad83c7166a0e8c0b28943128e12e40758b5a9e730e941e34f3787fa3a3a727ce4f049924d649a89a108e60d7475f8e7e926b3c3440948e182be19ea361c3a506be2f34470871301aa1b0c49a82f49e6b1ca41b54f3388e63a424d1c9a31371245617f89149e630d7c5e68f2d9b82143a540c64306be2fc439f86b90dd21a2420c83fd15013cae267845c9e530444089803501713c9e0758f149cf7190c73d4ecf84f60c043bc871f1e323b3a792c2cb0fd93c8e3748ed48b93091418085c89e4310343064f1f849a3c763888ed49e33035438a4ed59daa106a78bc09f1bed3c5613d87149e2711b44184f1195220c044ba4f0f95120c044b64a8195020c044b04ed5813e0a6a715c9c308e638aa50ac0b91e15282e50a82c311fd23e650582c311f137ae334875718121dea53acf0b007204524d1ced514e9261e12285c68eab1abc3aa42778c862bca13ac3591bd5028e4c389a2801b106c13b8275001a028a715c3ff1c560e944ee4f0d87fe0e942398e2a9e1701ac08a4ecf87fe22ea4d2c6431d9d253e4a789a50602247a784c9cf123639fa654cca10c652b067188db295672174239883c955b2ab42398ca8955b2ab423b8ac0955b2ab42388ab29e0f0df42a34ac188d22b02782c61b1e07185c5134f018632033415a4915922a0c044cd4eff8322152277ec27b1df702bc14d4ef993aa12fc4e54ef7934e0c04490491b92360c044d0491d923a0c044d14ef59dda0bc2779c0e70e293bbe23888429ddb0a1c144801a9dd71fb416187aa93f3186c30c89f89dcb3b941918eb11dd30b043ff4ee59d62207a771c6450c862b621f1c3c107c53b863bc871f11753b7e1a383bc9dbb19143bc871f1b3a0e944174edb85fe0c144a84c0b8632302a76cc40308fe10b276bc37d0a913b561608a0a9da70b1450f4ed1858a288275ac2811d69395e18c8b270c5a395a767c64515b519f62b6867c9d9705941828dd09cff191473f4ec98502189c75a4e618c563982763c319066d3b1630d8a2a9d2f3a5c5424ec1860a1f3a75fc2ff060a252a75dc59f0e8517ae2f582948da716845c945ef8da617bc14a4eb9860a25ea443c305110d3ad672b82ee929f0bfc182894e9d6718a424641978c0e17f40cb4eb1859e0b143f64eaf8ac211e42848ea79b4e18ca468c16511a1065e0cb854c9d4b18442cf84b717253a6e36986fd052a3a6c2864371895610141b84ea382ca0934750c6fd1d3f0d6c59a4e9d8c5218321b8c42d15fe0d1c1b84e9b86aa027c2194e99807e00ec2194e978582286a748c35d1d1f2e345b2cb650e7d3a36182868a9d0f153c6e84e8586ba2d32741c47306ba10626d5c64d1b5539fe1ff8b4c9cfb0d7c57e4e4b8632064c725492b858a24aa73cc3051cf138ae1af8e2b0e26106273dc3010d1535063218d41049939e60b28e069cef0b244a1493583c624d2719ce330e7d39d60b188d69cdf0a0459383190c4e08bc15b4e6d858a2492735c3191cd309a419a4e638c560aea22cc40b08b1398659383191cad397e130833a9cb7189c7284e57845e302a72ac24d0dfa394e2b08b8c94f3283c1608a7899471bf46018508806f00dc03746df8bfe18e21e4c35f0d16093465186df0dfa0f241018bf09ca315bc31c4e4f8dfa2fc2726c28106320bc2725c62b1815379604f8e3294fb00dc0344a119382284453e49819bca2602720c4f5170d38fe4328e3b952238de16789dc9c671ba420f4a0594de0b0450249f5858a27d24bfc99b059225fa717c2c514551b5636a86d70dd219442f4841c9c571af41e34e2986be) (ReplayFast.packedGroup 6 0x2aec0068f3d15be0ffc25a864d14b204ec1ee8bd1013e106c38986b906ba2c1459a49039e7a20f44818973151e1c1c56c49039e7a20f4481859f0c9a2ed456f894f1e891c163828bcc92073cf4481883c922b0d745f44903920625ac7a08976920709dc481830115be0ffc7424903950e3d0454948f9928e3d044a648f786ba3c2475f8b4c874b2dac00641fd83fa0e9447b8f3d15e62b7c3618aa891ef07f41d2883c91eb0c147a248db91b623ec4df82c3141d236e46d88f7136e0b0c50448db8802257c4e18a1311fa1594233c62108cd1a0647a86811206286c16189ce8d031a0450589c48d030d741fe84191d1e1c4c35c8b350d02159446d48f591f226e21d2c3a5001a12d432687430b4a04ec30788bb8ede0cea1d2c8670e2a03ac00684b50c9a1d0c2d288bb08fe0e9447a86c314d224547a248f594e626dc1608a091cb60b3447b43a588021c5406a83a50d8629c44da82c1140e396c47a835d1e8511fe23f8aab12c22a744e28165150111fe551896d156227541af83fd02ca11fa45dc71501d624ac45d8aaf0d862a7a45dc71501aa10041d286c3105d0e964af8a9b074a22ec750872092572a8c55f8ab106be0ff420c8f190e2507f600681fd07e22194482cacf15762bd43bcc3fd0b911bb618f82f0840b0ffc20c87130cd639fc10285ca83fb126c0fe449f801a04ec25a8f151e51119e27a816504de119a24dc49b001907f60fe849f156e2a443838974893f193400684b51d7607f424f86ed152a25e4383c3011e891bb67a0849e8b930d742ae8e8e893f193400684b51d762ae438a80d50c8a257c53f8aaf1cf61004376849f0b920e960af81651bc2270a0fec64d001a12d475d8707159626941d2862315b62ac40fe8abd15a60ff449541fd83fa25b21d2c9a51cde0e94428449b82760c6c19b43a58f9213d455881fd143a2af41fe877909360e944e84779853618e404f854f06ba3cea0fec1fd157e2b541fe8b6f120a05842af8e7916ba1de44ea4acb81d60c6c178470795961c1a515c3fd1d091c1e79e885109ea3cf454489a514562c5c17f870704992c5e5448b1716c70ff455f4b178f9239ec374841b013e0a6c4ea4acb863e3b22515cf3d156124ae1ae85551d1d1c8e34486b9169a2cd455a41fd8aa216a40fe4631897210ba104c723117500365158b17041200341408ed084130034318892b04120a0471742098c620824432492b801a18c4470c27b0fc518c65158b17001a0a044958e790c622382515c00d04f61fa250fc6431dc12776314860d121b13ec5ef418d89fa06342a4484186c610ca006c00d10bd158e01f836b08df00640bb400d90ce2104104800d08de395c5ec446f921a377c58b400d801a24342378b171bbe1f5418282c51cf2154c2b1855b13ba28645638e4b1201277676e8ea510d5243642087e888df24342378e5713ba3cf47698b1693bb21044ee48e189ea28aa237c00d11c22c5c2378841162e243400688e10fbe25b456d8abf02ca18644b482c50aa6287c7308ad49457059475749dd8e2a03ac3ef490d962e210479e8ddd0fbd23862028f4890833bec006446f88de21021b0ca87060225aa1abc16702de006a006cb1711c220fc4868f3d159627744d2847501ee13d45b185611cf227544c58ca907fe186c3b587691d1e198c387835706c200324eeca2b058a27725b1c92b1241243641f88e1162e3c9c4338b6308ea243433d815f12d2367630d8800921b184c23a855b0ac6215c361890d0e2a0a6c0828a2d10d5243647a88d11219238658b82091e7a269441f88e11806395471f4ca3859e27523ecceb10fb1238641f88e108ea269412687111daa215a470cf11107e3c3c1ff84750cf6057c2b088e098073b6c77b4bf1859e270a5b6c9e31dd22a5a5b1c27b15973bcc5654b2b86be38cc5f84b17841221b2578c40d16552b2e5938319045e3ad43168f00954f0c042ad8b051c0d27ee4fd82cf1b9527ee4fd899e91c32d743bccf230e7d1d1e1ff8f1c8b8f0d7c5358ecf083d0806470896883fb07f433487791c0e1d5c35a85c703f63d420fec1fd0eae1ce43a38b5d04023d42542c6210be127d60b2830513ea27fc535c6431c9d25a63198da716b9258e39c870f16ba3b3c20d48d18b3e36aa341c1650d051c166e08b3488ff2d945f843c98c860f22104c20910bd119e331873716b90e96382824c841325a44d2820908ce24d41d288d110ce13d4312824d10ae328c0b2847e91a3277454289d48d03058c46844678d020e941048e6f1e9e119c25c89a510ce13d41268acb12c61004535496392c62a9c50c4acb92da287c553c16504de328c2fe8e9a88cf39bc4d28aa715b62b2c55b84bf08cd2a9e12684f5154e1c1a233c6690e5a119c26c4aa7907e0ffc4268a6b90021c1613786210e091c1e55f8a1f156209bc3108dda8d031fa41d2827b1e2a0a6c075809f015e26943408abf16da2ac21e3c6cb0e7d0e9610483c712d21c1c1d2447f8c4a18e431d854f14d6257a1d2c935074a11fc542c6250c7618e44e1854f14d70ffc7994969841203ac18d8d3f05e524d613d8f1505360414484c33b0e3f08ac19b43c7878e1a043f48707860a1f52341ce7512411a0613d8f150536035404f80af109a1a0c3908711162e20fa328c4bb1d75126e4e8830512d111fe4b6830513a90f1e7a78856874b))) (q (q (ReplayFast.packedGroup 6 0x28c2e380a30e8e0a1a3e1c55d15e91c8e39188388e8f11946fa83fb0be318b418f8eb4850f00341f882870be23bf43ec46bd88ee1f122f8c2870146171e23b883e88cf11c423b8830879311dc238895885c311c4539428787922db40518465001a12d43268743050e342425a85fd07b210b2143c287014600345b585f112bd0a1e00684b5014611942338287001a12d4326874316d60b82143c60b050e0a244f9842d06c6006a170c5c705c21c522e3c00d096a171c79e4467801a2dac1e480a308ce1c8c23384650d7a39e42a7863e8d7b11a43ee446788ca127c35e8f3d08cd1c8e23488468793028c1e483a510d91c463148544879311941e4800d096a3c9c41343fb87f620f22f8c4690f8d0fee234884a879309ec3e1829a814700341fd813b1d8e028c1e482c58fd20b1440040a387f6193400684b50146184432c85f10b4a04ec45d45f1801a17c4376c64d001a12d4308865902760f641ee842d0226101420182e08d87032c22f45c78c1627cc075871087f7171c6ef83fa8b8f0f243f443fb87921b0c1fd85ff0502171a1fdc0a30c2200343a388d10d8612d432683fb16c2100c056842d0dda18b479a46ed8792193405186110e8e003446883fb16c202b425a86c3080610b45b686251e690fee0518611001a1d1c4688f3d0d860f244288723129e2db43768bef0e2a03541fd46ed820a1bb2391c00d0d86028c3918f3d0f86214600684b5104f134c27847c9896a19623a3c74710d90b8626982e08f87041438a47478d86127c00684b50c9a1d0c2d280a30e8e0f6476c4747801a028c25a864d0e861b0c2d2871505c203ac2694723960e2fba1fdcaf307f6215450f882c8e23182c7a584a68e0b1c443f346c3801a028c2f8c48310d9171e6f88b6c85c312d4170810509e1127e2ff8df089370d141c0447f83be10d674a81d887933bf405143618aaa2baa170c3d9086908166b4863283fb0ff447f40a3893607f4102827b05021c8c17084f50c860814140827b0bee09b40fe80a311a20d8423f82cf0c8613d423f897f06be0f2448c890f07fe186c2f843c986020f244fd447f88fe27d4736447f933e25f44cd83ff0c362d9a1b0c5f711a2127a051c2e1040a0a0413d81fd06c20b3c49082cf0e8e028a1b0c20504f607f43178361134d0b860fe820504f60a044c0420583fa081441c8e3b0f9e2a441808f3d134a11fc4284205840a07f442986c30b8e3cf41708c031e890b8631782e08d871b0c42987070d8607f410288531e7a171c65146c3840a214c79e8a890d86204c1f8800c8b8f184c46887051e7a171c3e486c30f85171e321830108fe0c0441386431606171a382cf3d0c262344382881890a708140fe885314fe2fc40fe4853902a1f14180861311a213d432186890d722e1c41147238e460b2416789848e4727fc4d047058d86204a102c1fd040a1c140fe82050e462fc471b8747059e24823a3c3010ab63502391ca9112a2156c73c89a68e0b2a5416789e0840b07f479e8205107d17261ab8de088ff0ffc78f4205840a11fc3e8820508fe2694180824d0e8e214a23fc867154e1f52102c81d15223d0454441fd83fa081423f87050b911c460b2897a8e0b0034340c13b1cbd17262fb88d1050209ec4a7849f1422172451487050d0225ea382c96b0e222a822e4c94f0b911a060b2870506be281223fc1fd040a11fa2e4c9b313b6247c1e489d288ff09ec006847f12562aec34085c912e623d456c45c9801a24ac3408adf07fe0d742e4870502ca25da340c9db13be3d044e9447f850209ec136847f157609dc482897315920c140b283fd06ba1c8a23fc9c113b6277c4e489890c8613d4493436185023b92102c00d16d6081400684b50c9a1d0c2d2827b051217dc1b0813b1e520bb43b7833886c3081400684b50c9a1d0c2d28361050217fc31c856f1dd50d86102800d096a19343a185a5050209ec144826d18c60d8409d8a2d1e5203ac34088db0fc60ffc27a88e086c309ec1028c6306c226c44e389bf123638521b0c205093e09ec631828104da13d41b0847f07fe23864da89cb13160d7c542449f84f60a24305800d096a03ac25383bd002628521b0c27b138508160068b6b001a0a2424f8205050209ec35e88e106c2269474b83ff11ed1af653c89be840b00341448205093f04ec24f82ed066d08162fb800d11a20a0413d826d122e08144a3891d0d7a255447c46bd8bfe1af24a3c9470fea0b0440c495585fe3d1248ec3ff06ba172448e8e7e928f13d432189c513a2260c493c3fd0c42389c66749178bee2344140827b06c2119c4a189170582249a291c5a90a45119e4d187db1e7e190c5398a7b13ee10042ae846686c30034102c4b50c9a1d0c2ff860b01d6293c25383d5022613946f841fd83fa0e94432894703fa08141d283610d8625541ae870502be05946f089b286c3251c10281fd074a00344958361027612d4326896104c20c6c19c49618b4a29644b58aa113a60c14388c16514d50d86006892b1dc60d8436189550e0e29ba1b0c36112d62a841268a6b0e2205942e389d2928f07f41d2883c92571324526420583fa0e9479e820512562ad44b98ad911ea276a495c2051e7a003455d83f115be0ffc1ae85c90e0a240e4bb816513bd081679e861311a2240c55a897315b22bbc2ae835d179a081479649039206) (ReplayFast.packedGroup 6 0x323c0d38bd2995305346dd8c83033e061c70b851105420dfc00b80ca981b3a540268047001e004c065844d19262b4422a8c95086e29741bf867d11ea135426282cf02560c746454beb8a420cfc1f6837896f710dc22a8c0d192a0fe41f7812b17d514b65bd84628a4f14b42934b0d88ee2c325f6cde11bee2d1601d80b4951b0bec1398b4494bf16841328bec931b328c17d83011319289e5468a5f061a289a446c801111a2082636cc6d107d115e22b860c99470bfc18282f9125923be19488ee942316dc50841b9837234a40e08c34837306dc0dc8c4898db36643f44b7d86b62df2634c09901d92a8e5098a4b061a29fa354c4031d3903fe07f8aa282031aa40804c638bfe18242a1463d8c4e18f2282cc830a0a323261dcc3b0b02312a630c40308fa117a601c5a10e852fc600b841101da23125c5cea717152fb60b5821e97d3153433c858e97bf05fc0eb4bd1832615c25cfc54d0ae12e5e2a685749703128426546b18d6209525bfc3cb16fe143a5b6c5dd0af12d9e0758e4c966f11dc3ed49c588ee27121e9c3d307ed2c5e0f88b26961b11e441a48319062217a175c27103ca0baa388c5790e212c1e2ce84f90b2107d60f881f502ed2c1625b8a1a960716a42e247838c221e0a577c2350a992bae223867895b7184415d8919171e033256cc0bb11892b5e57e8cee8e9700443a5490f921e006a3acc7590a1d148e2ab85229517252454581e514752b56090811918452b4e32b811293ef184432589f6959705441a3802a9593394c23b8ea6958f2d84258847d157b00f4216498589f22612559c08d01221292555c4b908652aa63c9879f05921e3a0c6c629031a28bc00d41d983260762553c56f0c7d2a8e6498cd101f63352550cc8d070e323a485c5650aba242a54fc6111625000e0d48002953b04b47458a9f0962184454e4a9f8c9636b406f833a953b2a5419d457f9c7215fa54ac65907b22a42549c68f02712a463b783f6950f003c5434a8f802e003c2cd836a9513322464184c1190d2a1e00b836a8a7b322c63e8c7f190a14f4643428b8032005c1458728950b0a8c6744a839a7616046a24a818b3a1bb253cc093019929ce0ba851914df09e401d829a94d7002c7734a699042217c09887a089b30fbc26c4a539c42075a527c5a1043d29361db88c49483022c067496f863634fc4b7417b807e05ea36fc6df1bc128be27d837b0a91156e2ad8a299696178c2f0877e943f02bc6fb4a1d8c1617fc22e4a1b8c92166c3a14a15863a0cd22b3c55b06ba11dc2878da70acd284627c854487370e6c3194a0f8772128a505c22f03b10ba651282e8941300fc4be4a05869a378c59984f9070927fe27183f48ecf167c3b3472580ee007c39249fb8662077a4fbc4ab0cb127d6050841e8cc709b4331466d8cda18ca4f9c5a104ce177a4b8c59d12e1277e6fb817882130a9c08444818c4a12024c2c599130917c603285f093b7166c5c0497f895225fa074c4af01d127562558b0c93a7022c06648c1823a23020c1c2a30305000e35b86770086000c0c34481890218f24e8c16b1bc1273e13f829a939b057c28749c98c8e0bf433449c782d619ea4e2c7db05a21eb249acbbf18c224d463a49c181920dfc22f490f8506243a4dfc5fd0bfe02724dcc13b145922ee45d8d63065a346a4dbc6090bf60ae24d9c13b117d26c63158548817300f405c495592aa2a5a4d3c40d06a5268e3168f20874b2fb41d241a39a7231d40d18d4e934326ec5e689cc933f3c943d5499b85ee24424bfc4c9161d197632e897f0b05262e323864314c12626322864714a526162db8590930718a46c843dd87ba354465d82031a5d0f761ee81fb040e32da1eeccb103fe34aa074c0e907b926063888f06927f0bdc49f497f84622e5c0ff865a82ab05540fb497d868e006a4bac9750fd125de17d82f9124125d616887ba92e7099c10f8231067107a62c081e882a30544015496d886625ae305829a92c3033415d495987e201aa48bc91712f52556532830d145d253e16987ba857b0af415a49478592239249ac38918d124ae3258b9e924f0bec1808a40923b0d1447c491b88f23bba48cc2bb012e183248bcaf303ca2992487c62d1b21240e052801a91f309f413f801a85070a0c47c444f889e111430648ff8d7a2aca47cc285003523de616843f18d90a1e143881e91eb171c55948e188e21fca46dc4710fb90b3e41082cf10d92346782863291770c9c1948d16911b0c34408485388e63c4a418c857104f12fc4264817903e1d1e3ff82c70f711c8616482d30f4d06f659b81c1037a06bc61e46ed896a1d0a2fbc08f012218322f8c4bb111913c625784a2893b262c16588de87bb104c25243a58c2e2b1a170c83f08d22132143c2e108d6205a030c0a3050e018423286ed0b8d018600680a308ca0a1c1f886ed00c224ac1ee89a5126a0e945778ab512e6276c2ae835d1d950f7600684b501461194143813b09e2018449583f1097a1bb42f883a50e4217dc55d8dab15be0f741ff8113117e035404f835d1b7a1272390c00d12561c5455d80d515be0ffc24e835d0e421bf46678903166917c649a828680c3003425a8465027613c426980eb1e7a044c2fb806107ba2b5a143c0a3050e1d1c2f88831104e2144167c2cf0fd121462388a8290630a1c4368db50145209e1408efa8e8f)) (q (ReplayFast.packedGroup 6 0x2c6c08c8083002e1acc597896717463a240f580e507ca15ec09240d78246326411b8c850466321c0a6822d19122c6c11c8c8b012631fc04b8095163a2c6428885390a4e323c64b81ab071a035c0c341238246322411582270452322c6438c8504a21acc1e0851105462fd21e0c2510d66048c6448229190a08ac6458227190e094c64782a3168d09460498c7f024632241158c8b044e321c1718229190a053408c8083002e259c5d181eb01ca15ec2c0812589220f046484123812e025400b8015163a2c640918c85024a323c1288183070a03240cd4251824a323c0918c85002e06441bf4125812631fc0918c85046a322c1178c8705c6046458d83ed1d55048e0078123033a06a412841239636046400b8123192a0fbc0928c1108ae323c75e8b1b05533bc464382310552322a22bcb1b0a422ee474a8c82824b04647448e591d5a38740928c8f0a422f4c379800b05422fdc1bc4125812e025400b8b1d163237543af8c97089a0e646494123802e048c1f68751191d048e58d8119012e025400b8ead1c3a048c6458119002e1d4464785210551048e58d823119d2321c64b814d19522f4c6088457191d04660498c7f012e025400b8073024a04640918c951902322c11c8001045608d464c8c11191232140d48457191e0e3c1c58d3f192632341fa8449079a23142694457963a2c6416d8455192e14cc1c243bd9a5632240d68cb718210e360918083002e05341718ef112a603941f286b3092232444b383c10af607aa14cc3c1077a12b425240c5870a031422b41a588aa0e120c1c53b0a8218320bfcdad191903162c68b3e810310fc2908d98809f031464780011902013c6498d3b09c60fe40bf8dbb0bba320c64481b3000232042ee8c890102174464c83ed1b76320c2e08183190a08bc64381fb1c21060e2ee8c890ba232646dd8299190505fe0278c9309c60fe40628c8f0002320464b817f1932144c0c18c89045208ac130825f190a151c64581af11dd060e64b817f009e324c27183f913fe167c11e85de82ff013c64984e30002320469d80c5191e08dc1198c85190e13440d2851712a610dc2248d6318f9013e0628c8f071a031464781831912013c0bf41839b76320c0628c8f0002320404085051c0a06740e68c85065a0a6464c82390ba2322c1fc811d0306135454986b685330004640832d029202045e986b7165e1a3c36786c704aa321c14c823109aa322c08e81388a0b0314550417f870e3232062c17f06fe031464285370322325c7028e710a0908361558be7031106960d281ab1906083464440c5800232041be845518fa046c21b837f0a222f0464c823919160aac06282330d3a321c606ce1d17e92f060008c8118fa046c6588d5097672f5c64b4b7b87d6323c1f783e7193232441a68bd696b317541fc4b1b810201fc640800118211b1e0fd8bc08d230fb41f783e9191e32545758c908cff0a9464544c38722323a18ac39719190b6e11882350456321c6428c89029a36f40c3807f0d761a7c33f858119a23242128c045182108461528c7c8063139c26840019d16000464b8e950a0900060008c8f042200c46454001800232140e68d4500260112000c00119322f5c0bfc013008d0006026817f1916075464482a304a2000463e42519b76320c026819d02fe322c0c186b70d2a1d7c023801316f500c63638c8500620132108c23502fe32120f3cb091921062e1cb837f068a3232000c127064e062c608807f0376000407183148317049c023801303ce1b9c0c541e79cce084409380c483170c9c18a40319b76320c0ce8183165e1b3c359896703aa32241938149006232640c58233190d062e0188dbb1906153c58d81fb03ce094416d8b5882ff05fc64780310d2105fe1188c871b76320c02681d5191205240ce817f031606143598967029615ec35b8695047232642c08c91161219e42b686371d1619e46f1840b092210dc58485111c120d346068bb318fa366463f8d09192a116c094848f09aa130a6dec5150d2308e464c418b85423214153869118f9001e09382ab1d120b7c5978007031536d60a68bb91dce320c0ce81a91ce230426d3c22904563214645814d055636660c58e2d011118de64c83ed07de0fa46478c9519220dec2238c930c6e13e44c283bb09920fe231bc4471c12378c5d884c907f218dc47a424187d209026c8c0cb18f91bde21b843f0ded354621b8d631aa2145464b8dbb17fa320a6b1c6b71bae0a9c0624d51854e0622658c19d1ce232c26a2c53706fd34fe1c784e319252cb63948b2c9a77046c08c8c7d18fe112453c4afb865a04e237bc0d318f90e361c68c968d8f00c40a3c237193100c65ce8c89008e3a2c64681470062320c0cf8c85039a01320cfc19f17d6148437b8e1d16bd0f165ce8c88828f10dc0a38c7d078a03320a3c437087a10fc6498c951d1613940a384cb090e12e457d45b18b02052c363869f0b6134be08f811b192a31f4271844909a134ae0d5819f0352325c6418dbb182134a61e68ede9a2f0f346464d098942378a674c51503563b9c0a68cd58462321a668c5c30a2a06ac1188c87029a254c28e86bb03f61a7c64185af0af638241e68c8d072e3a546084ccf8256048c64a84a118fd04260848c7c8b7716ec6e1451b8a3631f265dc047182132de1068cb18342320a654c14d1952) (ReplayFast.packedGroup 6 0x3a2c6478c89039a32340cf8c8481c3153c04b8c990186013c64a83ef018e10dc0008c8109ae2e7464480e10d561c9c26240e196362bea063c0011902047c062c04f1929030e00180cc818331f4093851a81372f046424097845a325c644809719262c6c11c8233046e322c6438c8505460c9c0d38e17165e1b3c12781fb190636ec6088395071e3234647834517ad025e2e883f919122c6c27184ef192a32045bd811f046e32140d382390466322c64382a30e3a3a22049c1091821022654a8c8c80bb0fdc25983f880a730442618c11163632241148c85036208b464c8515044e321c4a986b70d2a3b341158c8b00a6000c06680cb086e11541508c950496131c06082d909220122029cc7d163632241148c85036208b464c85150456322c038820d086e0e5c5ee8c8c809303d463f4003812631f40018c8f009231fc02983ed07d60f9464c8c95192212846d78c81046e08b411c8c851912322c027870b1821014e04b8053190a000c647809318fa022404d805d193214840038c8b045608c46448c871a56254c35d86f916822fac0bf8c908137025c0298c850006323c0498c7d010601c458d8c89024608b411380c71932321c34e85211819017604b8053190a024c63e808300b9022604b8053190a024c63e80830136022464c805d8472322c093805c8113026c0248c7f011232542508c910922025c0298c850006323c0498c7d0a42001c0a78c8b0b02335204dc097011232540498c7d010601c458d8c89024608b411380c71932321c34b80d90135025e0298c85011232540018c8f012631f421b843d1926025c58d8c8909c6048c116822709963264643852117ea152c04d40978006323c0498c7d087a324c21b8089192a025c08d8b431901025e0498c7d00a632141538093018631f2029c089192a08bc6438237193208a46448b1b012631f411a8c8b024e1a34029809b0de21aac041809719020cac1898127086e04dc265409b809231fc0018c8f092212844748c90812f08bc643822919122c6c0498c7d046a322c093868d00a608dc64c8089192a012463f8003191e025c21b843d192613945c084cb1922124447440978452322458d809318fa08d4645812701c102260448c85046a022464280c51916000c6478083012631f404d8129087e0b7a044c0971912000c64780e3193214840018c8f012631f404182270456321c64582ab01123912071c097045a3222070c0830625025e0498c7d0252000c647843f01062c6c189400b8a42002a02dc8c914d60de2005c68d0df20de4005833f1dce32340ce81a91c0a3042024c04900b602061168c988093322458d805b1932038c642809301aa26fc63e81210006323c04182390466322c64382ab05c6025c02480e507d6124464a84d3099e103c6e4405b81c632140498c7d0242000c647852107da02046448b1b08ae038460882ab00b6322a040c003191e038c6428521012631f40908083044e08ac6438c8b029a369c17182ab010210dc21e8b47192a324c3598ba317960392070c003191e0fb407040e3818a038c0498c7d045e08d41148c8719163224152804881c7000c64783ed028d03860498c7d0242030a062cb1b04523222024c003191e024c63e812101060b7c21e8c93087e325475680e31c322e8c07082e30d0e03dc460832302663202001c003012631f4024811880b708ac1188c89190e2c6c79740498092304406282530006024c63e853f0a6e08a41178c99192e322464382350b862c6c0df8c8b024e016c756830d0cce0952024c003012631f433f809318fa0004640811b018a094c0248511045606441188c89190a321c58d8db4818b000c0498c7d0cfe094c00b823104720312091c09318fa08ac64582290556321208cc2a71909030e0418e5c8007003c65d81191912005c1be840f086e0dfc0498c7d0106030c2238c950252031c6eb8b1b0a22024c63e8b1d1632000c64281830a7e026464c8c7f07de1afa061c11919122c6c00b837f0a220df464980c31bae000c64285370732325a061c09318fa020c21b80c28233024c63e8083002e08a41158227190a322c643837d06fe10dc2888247011338b45fa405b80b6322404480d78452321204dc0930421016e02d8c7f0136026400b8b1d16320224642818306fd02260498c7d024e020c00b82ab01121b9c18b40899cce2cbc063873b17e9016e0498c7d024e0c2c0f18083002e035406b80e50922048c642814d011232446f1857b0a7a016c0d58bb302310226041809318fa049c06b80e50922048c64282ab02e632540a68017024a0e1421b82df01120e9c3be41258a2209045fa8c990d6e16ec76688c31901048e0498c7d024e078c06a81231d5a1a6411b8c99024a144429d85371666325c64885c30b0216ba092c09318fa049c0418017070a10dc15282de824708dc08ccc9907de0fa464a8c91140a2ccc304845081af024c63e812703c6005c35182dd012e32141bf8237002e031631b837c812f1a9407186c50d422cbc0a682ab1d86061411f86868127020c00b8b1d1632024c04a809718fe04640918c99045a08e41198c891916321c58d82e301ae049464781a5192a0314648849707ce3892092c123193208b46448237190a069c11c8c8b0466321c24a8123193208dc642809318fe08e46458233190e0b8c0a6822d1912))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1584287400b860219a2003c3b70ee900160b880b10539000e0018d53040634c2001c20703fe34b2000c00b000a323c0118045190a000460881a91636000c04b8233190e001c77885110315001e0018005191e08e40184003800a323c0008c110046011464281a91636000c2888db1191a009400383250dfd001e0028c8f000614441bf833d0706001c6488c99009e00c41188c870b02010c64b800b163a2c641d683c307ee0fd42eb8049192a047c6dc8c80809311542738bae8007001c6488c99000a323c02780310462321c2c08045190a05340058023000230440d4800312a61acc35d896701b21a7c0f585af05b217041fb83c3075e124406e8048809f002c0118045190a000460881a916360aa40118045190a2c6c0008c110016001464781a90a2236c464680251c1d010e0038c9119320014647800b004601146428001182206a458d85c30a2a0b6c2d980319916049c095811d18fa325464084550061001e0028c8f161214440228005191e008c11e80430476322c1a6800b190a2c6c0018b1d163219e46ec8437000e31f4229815b003600740218c8b000a323c33c800b00462c6c0228c85086e001c63e8455192a04ac0008c110352383a021c005191e0d3400580011822008c0228c85163608c4643837d161214440298db5191a0e54649844d15d631f40948c94801700146478043001632641f481e680170014647804319320fa46488023008a321458d8001182206a400580c1191608c431b86788087008c0228c851636000460881a90016030411c8c8a8017001464780011822000c066844d08aa324c64a83ef19320e6404b400580060014039800a800b000c00282a11b2200140228118800b0114642805b0002304401181a90312392433886bb0df2013c58d838f1926000c02180051a5e0de46408437019a31f40948b431929013e001800b809e1d8c005405b8a4201c2005c00b07ca0fac648805d1929002e0118045190a000460881a91636016c00580718a2e020202ec00118220e2c69f8d1707e9013e0118045190a00040494045845e321c11b8c9900462c6c0008c11008a325c0df85c3009e320c366857b0b0232446948314809f011464b8153000230440018397191a00fc00d8345098501161178c87046a322c11b8c99004600046088b1d16320114647853715d20dfc584835119220fa42c0804f038e2ffc15089a3056231f40938e72809f321c58d80011822320c0da8327098101161178c87046a322c11b8c9900462c6c1f6805d008a32446948347079a36b42bd836b199e00fc7568c830d8a052a022c235191608bc64382371932008c58d823d0b0201140ce81c7064e2a22022c22f190e08dc64c858100ba013c1f682351916008c58d823d008a01c46418a890b620cac2e080be80e3054c01f89df17fd017600080c31821013e11b822f046a322c0118001182214d42958191033206540278c910186014e04d89851a51013e64c83ed190e08f40008c11074616042cb804511c60e2c646804f190608740fd88d4809f2c6c0018b1d163200fc596817902ee09ec0fc88eb064e0c3c7094045800206ec60840239912014c0228c970002304458e8b190bba089c02e83f9190e08a4642814d009e06740e88187190639240118671056632042778c93072a0222027c045192e01f41148c85009e089c643814d0bba025c64c805304d608ac0fc8c8b00e21acc35b89670d2a07a47618c9118fe19e421b8b09193214a45838b331a1212442638c9480e300040388c10809f011464b85dd07f226cc04b8c99044e321c02e8b390786014c02783d107b2324464683e90b020d041d687030d3216d2027c227190e08ac6458323000230440018b19172603b40d6804e80fb01f406b40c38716323204dc3cd07ed01f66478045192e17740008c11013601f405fcc81000230441c783f909de324a04dc045012e326464783ed192e177402980011822000c1de838f07f2324c69f84ef192a320408f86f300b60a8437b4071835a254a029c04500a632140388c8f0a42020604b8c9880e3011464b85110bba0e0c1fc8b6b0ae1014e2888045192e072c156404581ae011428a8080808b000460881c1045a32642a78001008a08a46428547044e321c029822b12a6322c597800118220e5c1cc8c8d19261d343488b3b192901160008c11098600040c58c10800301340ce809b1912073c64181c9190a011464b80c3045a326428a8b5f0d6e3b3403880011902000c1138c870456322c1518329017e0c4463f82d901da2e6c07a40c3813632240e48c85033a011464b8001190208b411582271932322c6438515023a3bc41f780c481373a540228c97013632642e18b1b047a06740008c811906030c642822f046a06441998c87043a0cb406381fb0d9a38442d689488187011464b85c31636000464085150292061c28e8b2f03f61b3c6438c530462322a04dc045047a08dc21a404f857e31fa022c3c50a9e025c64c80c318fa0004640804f192a0fbc6dd8c8302362c6c0708045039a32141538e1b17f101162a780971932030c022801306fa351404d40e19636153c04b8c99018631f40008c81009e32541f7811b191e011c21f8011006623246468beb067e32141bc81cd0a221a9c150819a8187153c06184371b76025c6418c9901c2324c2268b9d009a) (ReplayFast.packedGroup 6 0x29f411046b393e608e465546b190522cac43045398c9a14e2355c94905f628ea34bc4a90cb1051e0a3869705fa0c2449646a98032004c0bb46a794f20ad2352c40509560c3c04684a68d4726141178a108d43184432584050c191a7e15d869d84f20334045829a8d3311c43d7468781621a1a2bdc2810af60bc234bc303028d1a3e154868e8d2b2af421746918cae177a347c36b06a11a3604680f2870b19241c2445989921162343c0a9003519fe13c8df71b0e19fa341c24f12c10c961fe80a1064a106a33fc3570eed19c657b827b1bc2059c0b786130c9a048433889dd026e02a4333467182423a72336c357081b10344ee466784f637840b7871515ee197604680b48c6f192c05f41b1880606c2310c47d06a106c65b0847d036103f626480fc8be702bc2c68bee8b87167c5da41c1827607022ddc4b317310826213829a81b7036c20082088b0f0d5404f8ad0841308242c345b58e6e1ad47a845b3880627722d8c6570449117e219845f0812101c0b88169003516be01c8b288b5b03d408a428b85160daa2c9c04703b91636057896a8b0b2f440f0429d80220a722bdca790571154e2498970837306e40a580608a97121c6fa411f83ca047a2a4c5a30e85080e1af82030bc617945b285068a8b39f46774541813e297229fc60f017d14f618483ff146d14e630980be8a6b12ec50d453389ea2d5a295c16b04c60a7c74081e08a47043419d451d8b360edc11c85928a370f14507801a8a2f124c306451582ce0d5c27f83c68a230d8c0c245058156240a273c4f70a450eae1d58a8519d5135e2f085e90cd9131e2cd84c5896629620a4c3fd0291117e22f829c898702bc4f6860b155512b605789ed0c1610ba250c59f14b1127e05a829c892f04344c941ab86ba13cc0d544958c162fba248c5a9130d117e305843288bb13245c4407380ca01ca22bc0af12d62aaa22ac1a7186d11462d08a58889313cc2a88506808b1cdc3a08a250d921b5c022444786b62dfa220c657031510fe2b28555120d10de0cf8d82886b18242ff8549046e318a209c1c7173d0fee119859487df19141848dd087db08bc10f40f99a42343c07c8ce287d33be44eb43e78ac2242a0e2c1c51ce10f964d1890e878f192c30683c58826104400d43c187be01621dec2fd05f222521ddc64714c90ec647b8c7882372b54617811b18410ebe0b5829e875b0bb4634433d867a22b21d5c2a716e9091e17c887683ff091c46f816102c6248207ec40b08b9021e27f83b90b2d01ee3ce80a10fc9015e3f887ff08d61fca013c02700f607fc04380fd00ad0e9e305840708120d5c4f643a586be38cc5b443a38bfe18242a243998aaa13cc600438d88da100425f8440870b0a0c00d8501171d07ee2b081fa86f30e541c38c1c813b182430380c901390b2e16588f086cb266445680a114950cf619e88bc80ef01dc74943439b5e0d0a1b0c83301421f7a1a8c40316210d0e2018db316210cfe41e879f01421f9a19ec30d11390cae40e87b7059a1f92193c4c9064d0ca60e5822f04390c9e2058b0f1136116a192c71705290c5e224889b161d0c564bf84c91bd10c4e18382fd1321025604a80d2862318242ff822f04661512187c0ed094d026604c80f285df18443b341e78296079a175c6110d510b9e1d98bf0839312c40e440d78966035a08ec649023901f6314807c85c707e44c642df896e210216ec7010cb90b6e3248a8085b3099c52742bf8c5228ba158c62f07490ab625589f08557042c07242a988062b1a129c6490bf218042df85490c96378c11c802a84a316844b9424f850a2462125c6231a15091e14686828483003c395421188ce0fea106c7210e8d082e1a2834f0865081e05980b7007a2752101c35f08ea2b5a0fdc24d1bf61bf42f18b8683d71ce45c385e70cd107a61e38d9a83cf079c00641818aca18841bb84f3030214920f3c5a31b55073630b85531bf50726241842e835706ac68641c19c6a29420dfc05d06d506e62d18b9283632b0458841af8aaa13cc6e78c008357370428341a98c4637c20d2c235045e0bba0cfcaed15ea16a45794195876e2b6420980b5007a00d44ed418b8b2a0626119858e830f214c67c8834830b12dc216417f88be022c361417984e20be414a41739c7a0ae20adc23503ad053e24f8de0829b120c31f414b8b3636aa0a4c64704e61d82070c4930da1037607080dc828f051c43c82f710ed051e18082fb113d00460088015016904d608d8134826f02ac052890c82670d741a1412b8ada2e82093c07f05660cb4358412587ce0eaa091c24d0bce141a090c0911339047e2c286e505cd04762ce8742823316844fb410185fa0402084c08d01dd039601a806881c708b411383ba81c306bc0dc40c78ac2031a06ec1b9035a068461c40d78be617e46e240c78aba0d82011c0230ac23a9a062c01903ee08cc43840078a02001a061c015001e05da060c4b71d7502fe2cf8da48137192458540978c120a72049c365179d02265378776810309e46f08ae502e2032400d407d89f60dec2a140738b460892038c2790eee37dc19a82b700760ec202ec017002602ca001c003197a32cc0fd8cb880b729e424686270571014e27c8570809f08a419a404986aa2e2a022c271060e059417581e5041603f414a404386aa2732018c1e51abd0096131833a8047)) (q (ReplayFast.packedGroup 6 0x1840a4800d0ac208040248ac903b5012650f80af0b1a1d84555861b0091052602b80511102051c0a4846a80c3015c028888100c20814494837287930c0449f43738d7a0c0423b8814840b018402b80511102051c326827b11de1af423b8309060222c2030c05700a222042b08061028e080449481db040a057c5ae89690e7e179430d86e908363c5c3b042059102015c0308051028e24a40ed85610eee1d8430d820483b7076c4a182fb1465076e18082f71261018602886130c9a09ec0a4806102ff19ec0b7871501ce19b20a4c64d113e1dda030c88100ae0f2c028864d04f623bc2b0867b02be25a42f2861b1191015e02b816b03b60fe202bc9c700a2220402b8061029211dc17b8814829311dc402406180a2271c02b80610ac222045118149170a0dca0a4c76b0c66186c50040619102271c51182f705921faa02bca2302d618a45b0840316f202c423e817f064223ac1a84051910215840288061028e08040a4805708ca0f24261c0af0b1a18c2030c06100a20034440881b08d71dc4235428791320c244924061910215840288061028e08040a4828700ad05263158279032637dc15d80a50199015e02b86330ed21dac3b081470c9e2e2c4b484f506aa057c261861902920bec51985f31469052673b8945029224b230cc14700ae2e2c1aa896902be130c27a86330ed21dac3b0864f06020bdc73b89330be70ff43318962840308044a582fb1479080618082f712710186028888100c211941e485f30e9a2142030c0510c32018402888810ac20f2c40d877113f2080230cc81b00a2200c0518881103615841e5861910f627e42a28943061222c243dc301060621fc5f28f3710f9206e13d862b03261a7a401cefd00a2220430c888100a20f2c2b0880313f20d6c5c54803910201443b8c30106060b2443a46198c3222bc18489408c330c04181887a8a9b1d34235c8bd061225421e5c3cb12960c2445c43cb86020c0c44142878c5e11941cd85f3050e0bdc402846b100d0e6e1cd880305fa1e4a1cdc30305ee1e4202bc6190c3627e417b89ea80a3271c511805100ae018c6f788810ac20dcc2a28a7105ee0b244f3437394fe0bdc16489e880a301440b5896480a3288c6f789c7110215841b9805115922c8a028c16b03b6243c028437386e6206a0edc56b03b5014644089c700a211c4459880686e70c0c17b88a680a315845118def110218cc3b58739138e22a40b5893b13a201444508a6c80a318242ff85610c661dc4335876b0df60d6c2e2839b0796169c1b980510a9a0ca4631493b9c8229c4450c30305ee228249bc19104ae075a491cd7918b60e2c6ba490d82d60ebc131891912260d9c4868764923300d4017832903ad244e13183af02d62594058890b00d20ca2031c5a302d60ebc488876500c6095c112491184ae01ca172c16b05ca08bc485490f8b4627443028784921b2744304860b075e05ac20580ab121615ac194853707a60d4a485c16b008e075a444c8091c122222483c35d06b6208a0edc5a104ca076c71082248dcb05ac3728b76800b184c0028f3492070784188802d16ed0e9e1d382df08151b46134856b0da1015e317805691ef0d741ad8a4291df184c2018b61055202a44ee46ff89fa1bfa021c04308ad16ce13d8af7015216ca440c8ef110119fe04482790c56064c15b867f121a0dec11c8df291e32bc42e448ef8eee057c2b08e0710cd227e13c862b03260aec30980c915e20d5a440c881113e238e238884c910322044778671131615842e388e291df18a423e840316c20aa458880a911d305fc1bd88e891d72b2c309891d13b923a648e85c891c737ec2f2861b1d8a23267488a129103220431788f5113f158444f864310cd220646288c90c9a09ec17584fb09fa2202464c5611316227a462c47910bd22fe1f088be91871a1c1ab829e91830dec3d548b784fa1a1c04988f885ab357c16a8d4e804f009c6b548ad8592206a44fcd9d1bf51fbe6f78dfa80af0a1c16480568dfb093437e86690ed618cc2f1861b0fe22da43f744098c16102444ec4070b910f2631783c906020a1a445c43505351cae2d1872a911313240744873819e29042048bee8e5705ac13189d10622087a200cacd08022b721f6c72b10e60bec44541db87da076a355c6ab06020bdc49b48818d0e2bda43cc87911020c0445b487986060c244a4487784d2214e0ef8841846a0cd224fc019002e004c0bb849e90670eb440ec0bb05351f964bb8b2488171df40b781670ec503a620580e917e51eae305827f0d851df66f0829f015623e23b3c927127e25423b1c8f90a0a0a6a3b0c76106020bdc491476193ca0bec492475f85922082171cca305c6266c489474d86061d323a8c721133d1d3618088888e8f378414d873b81862d1214ec27d05391cae18482fd12211c9e1af89f4823f09cc08f472594be05ac1328a0a836313240d846b58d6a087a38ecb6100ba1a3a38bc5a30f0916ce30885b28e17251c3d5470391f21bfe343829a8d43100c25584a718d21a8237ccb610d1e0dec0bf46f78dee0bdc180893a8def253417d8a3e8de702dc0004325860e0c92378c4a9061d1b9e184830511151b9671081e08da3064423f46cd82760032364c06b15a51b1e11681de8d8b17dc05a46bf9062331c6398d050e4a344235dc64714951ade31689c08d6b) (ReplayFast.packedGroup 6 0x69c0d68c5085cf31140dd8d3c85330a64622425584aa0a9c1518cfa84ab2c846a141b58e46211c5158838834731d469c81a3036a08a46b54027804e219a0c1c5ff0e8d01e6237836c809308a442040278c2601e431785610916084401380490496060c6f0829f0c0a17fc304802f0d89060e0ce8323051a07140e9816702d6199c0fb822a8093012c013c0790c5e0844245856106460a3412a8183033a012412584c50dce0f2c0b3816b06ce0db433382e7002e07dc05a80f31abe08ac1ed8ce71a2608a40138cc8898b18bc1d2c21109160d061c189348307060c03c862f0916084433a834106ce0f64262434184aa01e4317821109160d0449a837d002e004c3754341830601e4317848b042219d41a0803f06ce0db42dd846e868301e4317848b0ac2084412a8d8b030619d449a837d0032004c0bb85bb120d060e03c862f04221584245825503060f2c49a82b315f20df416ac017002602d2159c93507e60df426582e703ab20c46ca418382be01e431782110ac2060c04481d48307057c03c8561056601cc00b836d00e6005c12a80790c5e08442458183070224d2159c62f042207566f78968830718bc108848b0cea184c6fb827900e60754048818312690a666a4838b1a99095603c862f0ae201242bc422b9a0e353c15382d480f301e4115424b840a09e42f2422b842224120eac2790c561a7a03cc0790c7e020c6d14139837606dc0d68d24823f08d412540d98e8e182414b80d880f301e4311811f1be2121c092c4ef0675047e03c86231be2121c08dc22b09de0cda06cc2350e7a004c11c824a80f301e42b940218042007c00040959876310a03cc6e500f218fc041c4ef121101e61918b6f033a0a341d2866700f237d40a78df1040a07440b781d302aa17f42ff85bf06760cd414d8787061602d41c1801701060db46e183f705320f0c04a88b500fe0e943338b6f033a0c8c14682d70dba1b3c12a811f107e11a430c409582360b5c36d86d901b2391c0928387012a30a2092cc6718d630c41a08124812b0e1c5e28c7280f31b94191866709aa067414684ef066e0cec41981d103aa072c6f0829f0eca025400e803500f20b5c36c86931c9219dc1598077194a326c5fe8ca680f31be4356807882373134632858118bd01e608d82d70db2391c360868500f204e20adc15b06691bfe16e83348df31b7416b46e7807a00fc14f46e5890e368c372814e8d0b304c60b868518291b960e886d3827e0cea368cc71189e160463d46c1984630cc3428c2e8d7b2efc5de467f9d2a011c058829e8ce310a4098c363026119b642e846d109512de25b8409030a10bc1b180a906a30d442e4404b809639c414f4663827e2422327c60906a5187630484fb0dfd18663bc884c89ef1abc386411f908a1e5c3e387f3100e13dc2d48309023d17ce1ae8e33171907960f2895c89970df417384ca8bcb378414d803b1b8d16361ae8f2d1a1914ae01e86c1002e02d227ec0510af113d65d0862704f202243bb8177038e1a7a1e5c3cb053d11c634486b906ba141c2f68b4c889338cc22443a584c60ebc0b589190ec90c0e27983a482471dac3b6873902450736442881c82630d4414d40cd819a1fec45680cd839a1d7c06684770fe103363af87ed039a11942b084f508e21e3c18187d9019a13f431040cd8f1e0c0c3fb81311e9a381c1aa815f13aa2b4433d87f5013e03343f544fd86aa3d3227ac75f11c20732238c4c30fb111ae2388824841b11c43cb4043808625920e6c1cd041a1c843f6420d839a083217bc37b0597123c36142879ace2052106c62f041a0b2a0e6c75f0ff61d7c17b84f50c8615843ec800d039a13f42358df8839b0a1c0e689fc89fb2e443fc44f58ebe0bdc3ec800d0c861584051876109e90bde3ec800d0c861d7c2b08f051402271c3f582f71bf513d67818dfa80f701ec41d44e785ee0c0449744c792820bec51844ad8c52100c23e86f888eb05ac2d08265044911ae181830110e9089610f8225045e294a020c04117bd10fe2d0816b04ca089430884b1153e1b4c1908e1f00550d4630588b6840711d410141b9897606e2172c561087d0b7e17d86e6855f19242634201897212b204ac2af0129049e20382de8203043421380b6819b191c080407384f22fb2030c1bb024d015e30e84e68093012413c862b03260aec6fb808b0cfe0332024c04900ae003444080610ce201cc35e8b0d06120bec0e08477114501ce024846500c223142048b6105520d4405482e480c3003402480571102018403981c1123501260308057040222042b0846b00921f1417d880488d71f3c17d880c8403080402b800d015e0e9c14d86050da216943c143cb807a1d92172c62911d1081652089cf019d0806440805700c201ce039830905f61e42039c78b05fa1efa030c96f0019015e006826302d6015c039890d0a55015e13183af02d6015c48c80510ec9015e13189d102d61cac4814051875e02c413182e51216244c11786e480932b242f28e90801b2204317805100ae018400684650092051c0a488ff03b60c0417d8475147105260578bc280931194586827b0c9a100c17584fb09fa1a1c57c843117622a1c1ab400d80c2015c440856102920034100804903b608143bb8df702be027c5ae89690e7e17945a942059102015c0308149001a1d8430d888100ae))) (q (q (ReplayFast.packedGroup 6 0xa7c302827d01622964381809506c616940c180690cf61ddc14f802700a2378404a8429029e198c258860514b202c413e870306c616941a281f70c1217fc1028323051a012412c80dd086a0f74172822a84b317345cb4095804e198c0348de10c16020c588406980d20254734826902de0144331806705ba009c2588613024a08763a781de824b08d4734409580a201a4331809507e2158a04ac663009201a401384b10c26025458885fd0c06181c2038df10e9e3b5c1a083dd0ede06f204ac66300d2184c265812480d301440138663012a00fc10e84b104b2059c25b870300d216941a38a5900562a7416e83310be9096610e84b10c26158c6df814d07ce147c1ec8a58843b12c4214829b0c0a19c410e4095804e198c02882591622102458884070bfa181c6f884b10c062964155831100923b5c1c0820513aa25b405883e717c616946ff85bf09a62efc1d88094862315e425b85a485572c442fe86070c0612c44b682970162184c34181531b4109660418662842b0854371421d8b4a2962109c18507e5066e2eb819a841f15bc43b419b8bba197c19d411b87060f441a94059827e0cda028c0270646184c146805100b21ddc6f0829f093e0814302827d0426066c10e8b130b7615cc36f80dd05ca0f7414e820f023608aa10ecde104fa0a7c0588703043a053c2bb8339043f0d8c1f9421d891a15cc36f4213804e016414f80b11bc2181424f8051042612c42dd821f090613f4188825906760aac10e429d86760cd4155824b8462087210fc60b029e10b42bc829c8427016424f824b04b2087c118813f06650166013805100b20eb410985a1153e1acc2fc8c070ae9084e01383ad00b201441918613051a15cc0a682e50a3e2c4c1098217066a08d40de83dd024a08ac34e887287bb1a643dc43ad80b205c40b4802700a20f742b983ad0e060d1c19c824b04650f7609f8992875b0eb436943398c7e0ce2119c48d0eb608ca1d6c02700a201642b9817102d2085c06f82330c7e0ce41d1c3f306c61c0a19cc1f506810abe2668d948467123431c8743041317fc104405984b201642d08993195604fc11883f10d69016612c8171004e014411980590b460cd41b5834500920fe415781a90af208e42a342af890610a42bc888a8497168c1f9405982d2009c30983f916260cd43028e430536092c02c429d923a10d2125c3630d0d08ce12c817102d2009c11986530cae092c0928da11621092e0b881690c26187422f8da1052e10b43068623091908ce12c80270c260fe4589833b0c0613bc58841f5923619b2061c96b086100c611882390b2d009e01880270186068e0d18a2c83770d9c1b683470b3621c427f83fa835b31041c38c3e834f06440eb411f8b3a374a061c02707f2013e15783f680970fcc5ac88708063012c018804f01861b7c108848b004e0f2c6f0829f0bfe1d94351893500260e02061c04f004e184c018809b018616e434840c3806217540188267004e1664061404f804e00c40d1811f0062009c2cc833b1bc2174c027411f823e00c401381a38b321924356411f8062009c2cc89930676174c061c73b0536013e11386090b2100c60618031009e084424583e703460f2c6c5835d0f59030e2bc804f8062009c0a786df1bc20a7c31a86090eca004c2b985bd009e047c33c8335044e165a027cdfd15de013a018c031004e09ec57b803b016a02340fa82f4806300c406182110916057c1f38c75034e06ec0d68d6b0452353a0d3c7b90f521e243db82fd0ab503663ce879f0f1e1e5430d85668187009c31f86390bfe0a6c01d8909090e02d4275811d018500c62bc86131b7e24240188335004e15cc24384eb023a0362018c027044e15e4114822d0ae613e46fe86790b2d009e018802701ff3a0414f40278062009c07f818384d2056a07fc0310cf6092c0138031053a060c36f81a704660ce4108848b07960cd411c80fe8497009c018829d03061b7c0d3823304960ce60fb8211091608a409f83f100da0f7446b8565034508ce16c823313e5069e018867b004e00c40c186df0422122c0d3424b8062060c36f80270422122c33a86130baa1dbc23780ff926a0e0c1d180fe834f0a7412881f706721b7c191828d0496037411585610f71060e018867b00620eb40a782110a260a740fb861904960a7c705818307ba0cd411a81a70f45060e3bb83310452060a1d6c3ad0c310ce61148235067100f601e836c8a2700c4013849f85b208c465540319d2a00c207fc49f06f900c607f802710ee03fc34285130c7e084401380310b3e173c2ed874706ce0cd411a83a3068100c601880ff0d0a144c31f82110cea1ab6309865e8a27009c24586390bfe21dc3a340ff8a26009c34280ff042219d401886130d3f175c32f40ff954e03fa342c5130062009c30985a10d0a084433a8a591b721c6c1fa4685804e168428980310c2637c42fc865f9b7204fa289c031075b13bc243418384aa200207fc1831be100c6289802713260cec19b8af70536085411883ad0bfe186431c848b042203fc3cf879b0f221e2c2b080308c33009c2ee833a8a27009c516829713261d1a265c3f10bb62f1c32583bf01bd0f3e1e783f487631b4461683b1054e285a04acc49188e31046258c25012a144c32f446f87ae0d9a1edc03b0e890b9e54182a516e6160467641a785ce) (ReplayFast.packedGroup 6 0x1cc16e8079026101ce12e819a800b38c463040038cc6001c00180730c5a09e42dd8173000a1882039c0030eee001c31682790cc604940d882bb02a637dc19d808914e6064c0de8073002e103c27786b6837b184c31080a90e52006a0d8c0070eee18b413c861301921794201862102ae2cb2092c0030cc6001c30981250c5a09e42f2822905750496258862106d60f6432c40038cc6184c00181b1067604942d08db8824b198c0d8833b0c26000c05f8201066a049411a81a3000e1aa42b186210e8e182c2ff86090a5a0dfc11c81bc8403198c0d88335067608d40d18003000e184c14f8de10c1617fc304827f047214b40d38621016a004c1bf81bd8d3e2602092c1b10676184c00181250d3e11fa0d8c2610007198c0038b6b000608042dd816b009215e41f38205067606f40d181b106ce04cc6a582511a01081633180030402085c38f86131b7108060018663000e080419a833b034608b414d860b0bfe182413f852d040a0124354837f16d608e43884205800e2dac1ab837b040908b633182010676068c0018007052e08b43a381b188fa06c41a1422d80760cec0d1800716d6059c09082050c520e22100c3a1053a097414d86090bfe182c0018663000e08a45b58337034608b4296871104010a761d0825d00060a5c3318007066e38c44b7878712fe1d1c23e83428007198c14f80030b760e7414e40dd88fa18841a2868e80070e4c14f8663000e2dac1ce8335067601241188e0b0af20f9c06e80030f450e761ce83a1866224221cec29f1bc2184c1c985ff0c1608a43048663000e2dac19b8e310a5a069c11686210d8a004c388837e872709740ad4389810614b21b5c4b115210d063028de1053608541a040df8c96180432481c301be07446f1851f1362031a16ec6050536378401d816b00ce09a416e8e688683098437f419b8af2066a03ac02b0ce601d416e433986ba107a0b9c5e502e50c461f282eb89fe181c249848f0d6d0b9613083f88107184c16b803b052e059c04185290a76077a16bc1e10a6e075a159cf05004508261bd8208855f27ec15b4251854e1e9a119ce3108c508ae3b2801306fd082630e82eb04fe09f446142058ae2214a100c6a906fd069e373891c834738c44e780ca83370f9c28f4183829223d433a41318cca19841c48b6d0a3d03fe1ae883a818724d45df83930d79025632484f90107260c206801a80633a5407f4007800e00c474a829e800f00c400380ab008d01460578130807308a40f04031800e07041fc8051000e00c401c86e70106121c1b3836d154a19441a380de810701dc057822b12ca19c414d856f0ac618146014039800e122c2468671015e12e409d81111372184c54380390ac638045ea4039815e26cc01c813b04a22562018c051000e00c46f885f90bfe194414d80af06cd00c60288007010602540578201006210ba04ac05104220d9c33a84a0810701440038077897212ec1b3405180a2001c22b8681090d0146028800700ee18fc22b82110cea29640e08ba480ef014400384570382061c33a86130e9d014600384b509760fd2018c603080e00fc013c2ef06d5001e013867f00a2001c0d1803080d315843e140538f3e21541f787d2809f1b9c1a38702806300c4003885304ba001a018c00700a2009c309804f00d200c414f842b0ae2069c3248a948063009c0288007009e01a401880530dce059c3818409068e01dc220842e80ef013c3738007004e014403481670e060d1c204857103a2014c3248613052e149c2cb8231066900c602986490852109452c829f151e059c0e88a0900620cd2034c04f004e01a414f8429029d01a602786e7000e009c0288b0516de126c317854f033a1054191828d02be05ac0e381d100d201bc19d8205012a0fcc26a83551b8601dc16b86e10d36143c39f86cb073a0e8423d8439087a30aa03bc2d70dc21a4c34d867700ee020c1c7847b198a10ec64e4083996a327c1538800809f013c00380270812020c25b8b1107e5020e041848c809f01440138b05009e053c04ac48307e5013e013800702de059c0e88da10676013c02ccb1107f1013e241813e800f014432480270c26001c6f0829f0bfe1824027859901362a7c02484270856053c02c8575067101662cc85b717d1013e0138007053e02c46f0827d0c122de4028804f12fa062c2cd83f6809f001c33d805100b21b7c1f38de10c16009c0278b110129013e003805100b21b7c027848c812b07d415940598af2009c14f80b11bc209f43048649029e01242418429084e1d0c2b98703012a19e429785970462016204ac6090c160d4c2c48dfc800f01440138613000e166404d809508560a6c304827f04fa28240c54095800e009c02886490b322a7c309809b0306066c2468095018616dc4c280b113e62f8a0cdc639041218fa0c1c61300a219240cd800780a2060c119803f000d08ce0138183007e014432486130b3a05a458983a2845718e431f85ff08520a6a0c1c22b004e01440c183e70466013c354848d03ea31d41be8bbe84671924309859d162608cc0fa89d5055720c4157418384560144013814d030508ae2bc80270ae606a4241866283072c141f940078ac605dc5f1859b000e14046d68594812b123419c40699bee19243098df50c4e109c2118157023a13d2028c02700a2198c25880691bc2)) (q (ReplayFast.packedGroup 6 0x18c06e8187095a26244468131013603343e9879f170620b2098c0c70ae2316c6bc838f1afd018e1b1835080a700bc25880030c26119423e848300c60a7c14d896d02be059c0b7860b04fe0d544be86710de2014c04d80db819a036a029c1310f86014a098cdef0045018e01784830962018c001802f0c26026c066879f0fa6262c0a383f116fa20b2037c3830261018e01784830006012c054806f06ae000c017848308fa108c232814702a626240d887c300c506c62b087ee80df00bc2418de100de000c025406f8162042c1fb40638fde21b2017c02f00de11d403183f280df00bc4e8847504fa0ebc343806f0c1606c20c3c3710d4903062ff88c080df00bc1d78475084e27443028b9907e500be0608667018200bc0de8187053617fc001806e830f3a040018321019a0514309888d03ea15f433e814f02de02d46f685f70c4a061c5348d1a83eb1f4c40787ff151a21920f7c77f0aba1a2441586b90a1906f6060819b07f103061fc80c115ee02a413d80ef095619fc12f864d0c2605760d2821c8183000c1fc80c1154e00bc066880f0ffe09cc07d40c180060fe401780c1053609b42ff8e5101f7033444687d3101e057443240c1837a05bc0338427085206f40b3816f0e0636841fc802f0006051474080fb03de12340608e510c4617ec1c181cd06a601e41df41ef819a18ec43640fb864215f42bf85f50b0603ec19e41bd80060fe401780cd1bc217fc728886c8363087c10941a78c463aca0a4c4f30efd01be6f8804b819a21b2017c02f02d60ebc2ce847500961d9401a81ef0445012e01789d104fa0ebc058870302d616740258224805f01bc1fc819b154e01bc1fc802f02de0fd4085829b016a02440468a4d002e17940dd8003034e1c540a441a7833605bc085829b02ce1924309809506fe2edc740808f01860f3c3a7419b890e123c3128e50821709ec47c80c50215065e2b78da283231554513418d96a22aa20bbc01709fe02d414d85ff011e0d343d540f38c921e12037c06f005e059c0b7870309fe023c1da83f4811f16642dc858e80df00bc0b3816f0e063684047806f04f6005c07981278956134428d4125917609543f640f3802e03ba037c16f0006054c00b8125024e01bc0794153802e12ac1dc830e824b0c840a28125099a22340a94149864207d4246888d02e5023e0188003005e059c0b7808f04f619242d986131b421c0c27f860d0c4a15c40d2804b03bd03be0778714811f1c0c00b808f0536049c2ff806f01e613fc1dc86a081e722340a38321028a262407987d511e61e4c7aa879c81c723cc554408f8e0613fc6d086490c260a5c04a860d0c4a031c2b88321028a22345348d1e805f000c14f8de10cf6023c30585ff0c120c840a48765079600bc07185990316394424788f502ee19e44468d71030731641c58d7682ef39443b2802f059608ac16b82271309038e0a483cb053e000c33d832101c6121c0c3888d1ae205cc0ca890682e713344188d7c81c7052414f8765005e004c33d8de10c1217fc305808f01c606541f940e38196133c23180e305ae0dfa0a4cde10c1205242cc825f0b7219fc2c8822f03ad05260018de1053e19ec13e8687024a0c840a2867f111a05242668153906229a468e41498c760a7c0588de1007217fc324861304121eac21386590b360fca01cc5710072164a06dc8650f3e212c42a880f105a036c3e94131877e0d4a092c3b90d49042e30480df11f103961dc86f081bf0ed43ba4089899a20c46658c791a46126468a407989a2129203ac1910319001e5718adf097e2b3a001c031000601d40038071863a2942003c00700ea000c50f8df700e204c45d080790bba0fe203cc6ff02160cea038c00300ea37dc03c8071092e1142038c07900ea37dc003862d04f202243bb861300e22c04728851907b6111415d407180ea001c316807900e2022413c8003143e184c3ae8df70eee123c06f80e50a320f6c15d84530185039603a80070c5a09e45168235055d037e00380750c5a01e40018df704f202243bb861301be05dc28c83db0aea056415d845304b2065c52c85d30a45037e00180750c2601e46fb80df145901e603a808904f2001c3168003143e184c072875d144637dc052812515e21e042b98ba100f1039603a80070c5a0c740384079891e01cc061407580060704003800301ca181414d80af02622e9c03a89d1024a01e42b982671326042c37f40798c9617e4301837b099e08ca03ac00700060394302829b015e04c40558de10caa192c2fc86530c920fe472880790d52397c085807507c60efa098c48f030504963be816902e21d8a086c0170c520bda072c2e507f20cd411c80e5174a177a072c3f90006039432883f481cb153c00182e507f20cec0d180070c26039414d860b0bfe04342478f2b095e1d3a086c29b0bfe182c0d1812d08ae05240d3846508c612f4021873f0dea137442f40e580060cec30980df821a1d3a039c6130af215c4002c40d0815000e003866316d6000c302829b000a037c511807281bf001400186051bc20a6c331800716d60d0410a86ff01be066a002c0030c0a378414d80070cc62dac002816b00e7066c1338cab0e020fc407240058cc6000c3028de10536085437f80070bf2192432580751bc6001400186490c96378c3028de1053600ec003866316d6) (ReplayFast.packedGroup 6 0x4340288b6f0b7d014608986e700a20db41a5804e822717c406fc40b09fe031606280de821b000c19080cb0056003c06184bb0c2604c45da80cd0b7e255409e83e1001e030c02880cb0976000c0a1840b0226005c1a480f5021a049209ec00f08ae102c00c801309f6269c1a98489155a0f140b940cb8186003c065813d0ca217e4728413d801e000c061840b076a03341a3845712aa032c2cf8321091e23d45f08bb48197003c001840b076a03341d980170b7e08dc0a0813d0ada188c065413d80060c844aa813d1769050607a83d502862b4a09ec60504a615f40e98de08187003c06183f3026b2a9c72885ff053602bc0cd412589a213c2081c60b0c120d4c20540c3801e040c1f985d10185023e27f808e8187130c1b380310185040e007810302d625942474103801e000c24780af08ae12e47548143022d03ee11b86c681f32554551835d056503be27384c681db091448a40e588ee1a2435c80e505922d6c53b40e594060e6450640e38ae2031c21b4007890a2ab426680071af903764aa8aa301b215841ae841f0e261ba435c87730c66178c28340d992aa11dc55140cb89f6378c77f40bf83c208a40ee4089877210441a94083805e35c2029c02f16b62cd4573404f8b3606243ba402f86b60d7454c402382a6230a00ec241019d00460448d23065a35b2007c031005e000c007827b0cf62bdc4e8816f0022008c553801d1be217f433d815f096210b41aa863f0a9e143c39c875710421f5401ccd9f10d5008e007827b15ee19ec0b7802f0022120c00e4011801e09ec57b867b02de00740078af7015219ec30981670c9a09ec01784b1002205bc6d0842d165a1a1c0278511013e057c4e8861506aa1c5407780d51012008c3e9882d02061e7a011c0231c0611ac081820c8023003c13d8af70cf605bc008801d816a023438a4011801e19ec0af827b13a2193401780030c2612c42a6801d017e026c0668277105a097c1ad8e870021007601784e3001e19ec57b802f015212c413d816f02ce27443268613178e03bc28d82ad07a21692008c1a503bd003e0018321005e184c01c8011001e27440b583af0c1618142ff827f0796053c16a8e31111a007410886c3126e0dfa00ecd7118b20e2c6bb890706fa168c029400f8022003c14d85ff1be2003c14f816f0072000c00e81bb00950076001800f053e0a6c0b788f904da18140088039064200bc309801d017e223404182110133241c6b8408382ee03ea00ec00302be0c8401e888d01b2020c1088d71003a071c1ae82550fe1020e2ff80c101fa287406385710132370c07c8c5b072a007201ec27f0195003e01c82d500060044017803d001e18fc0a78e31038e074409e8b6b06420b84092400f800600e416a8011064200bc309800f09da068c0a081510cb2020c1be80c30bae0fdc098804a8107184c04140639af6355c2c08d80801f000c01c82d500220c840178613001e0fc403681511c62223403184a909c21a340c68211010728746e684610b92260c1bf406387e2184c548874f01860dfc041837c803b35c462c83971afd003e0018321002200e4718888d0afa0b5401784d50c260fdc031800f003a00d42e4860b04da037410880530b3603ea06ec19d1a3633ec62c813501da2d42031c2d5028e1d9405a806702be024404680d916a20844029859b019a219441e87c31a81014e6db845a802300e400889d10c0a1194001802f0c26014c5b58b6f178e16744c5839b01b9014e1d789d10c0a11d4001802f0b76119404f80690736014c1dd84711079014e02984d7107d004601784ef0006051c2328039064200bc3098011053e0a6c0af816702de17fc13f801b00c6394431c8b6f0a9e223407180e502160d544c58dd081cb2dac44686090c0a182c0a384650642038c259811b0e85038e305803701c603940c3c5a50175038e4c4809911e611c43ca406380220a6c13f829f02ce05bc00d8039005e000c24580cb053617fc136860b053e0c8444680630132038c08580fa81c700dc0714063899220241a68462802300e42958613005e018c00884b302622dbc5b584650072000c4c5814701bb06d46e7818702be03746f0418796b633c441b41318c920ea2008c063005e2dbc5b5809f000600e430980111ca215bc2ff8de102be05bc05a801707021194190888d124613a404d80b18aaa1ac441b401180c600bc5b78003028e00e419086130022169405d80b10afa2f1a05dc64b0d2d00460318b6f0006051c23280390022262405d800f0026172406ec5ff0c72153c06dc471107d02ee4c4809f028e1d940af8dcf03de1a2c5ad85ed0dd2106c41b40b1944e064405d80b0802300e4008802f0952138c559851b039a004c252860b0b9102ee4c48dce816313cc283839906ba23dc501830d14cd018e0018039013e1194190802f0c26018c05880cd12aa15f4432883d017e1f0c2f940b1805e184c324859b178d018e01c848b08ca00bc001809f028e018c05d897e80c72624029883d1c5220b2029c5610df900e6029816b00c6053c001802f00a610fc1d780b102d624dc01c406380a600bc00184830096274430284b111d9014e017805300c6125414d4063805e12c402980a9026210b403181870006184c06e83f701362a9c06d41318c16227206ec0a900a600bc25880030642184c5b5862106aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3542d3880f10ca14cc3e94005800e004c1f88003000e2dac00b800f096a184c009809b019a2554494816b02aa05bc0af832101ee0d9c0178d55019600ac14d809f014a001401e8315111225fc2648e31089604146b98cf71ade346412f812907d638346b0403d805e014c39f86e9083a0ffc42a400597b6184c002402b82de05ac25a85ff04fe0a5c060806b0b5900761b3848b0422020a00bc00f000e12d40098de10c2618143a7803c80270074009827b0cf6003c001800702be274477e864d0c26005c066802b0dda06e42d2402b833e026200bc013001e184c0a583f68027003c2058013003a001c007861300562dac00b841101760e0c02183af053616942ff83b31be213c402884e5117d010e00e800700562dac00b84110c2602ec0098043007a18e40b585fb00e61692021c01d0056001c5b5800f015e0e0c02189d102d6030c1b3803100a2095c0eb83d30651010e001801d002600ac0038613002e02ec2088019064207dc5b585a50b7e010c6f081d1038e08ea021c60900e5005e003802b16d6005c009801d001e12d402183af053616b430286ed0b4a0f541f0838300a1010e003802b16d6004c0018321003a003c740804313a222342be86ed0b4a01bc31c85fd0bf601ce1ec811a80df003c003802b0086000c1908b6b1d02007400989d1111a15f437685a5003207dc1e88017019e20046f081c7010a16fc43382e7054e33d42c08cfc8087001c007802b16d6007430286ed00860f64304860b0235010e003802b001e18243058b6b015e004c00e836700dd00ae00e80130b7e000c066832112aa038a009c00f0816003c009829b015e001c01586490dda166c1b38b6b003a13fc1c1808900060c840078013053602bc003802b1bc21924376859b16d600744e8838302de029402180e90c7d010e27f859b06ce07440e3804306a617f40748df0808716242c5823a8057003c009829b015e000c00e802b0ae201f2015c00f0816001c00784b5002637840b3816f053602940438649000602bc0af89d10642007403980c7008601d44388367005635d2043c4c90a3500ae017898900560dcc072407581b203e2009c0dd001e007420580130c16001c25a809502d60a5c03a810b0772021c0e4838306ce040a043c00f003a102c00384b50026025403a85710086021c0238227045e077a04ac0dd001e0074205801304fe19240038965012a0b6c376814f02160e0c1b3810307720b6c00980e981ea13bc36440dd801e102c00985ff000e12d40608075000e2dac04ac01d0ae200f203ac29702d609fc2d6810b00d500f601880be803b003c01e8b6f003a09ec77e89d100ea084405140758006003c00e827b1dfa2dbc01e89d10816018c03a8094813321a441e87d301da207a04ac211107a1f4c40f870710a901d601e8def001e007433d815f1dfa21ac2b3883e803b000c5b7800f00ea007414d80af007a01f200ec00f00ea0a6c057803d13a2378400e800306422dbc0e38211091609543ff80cd081616f404a4075801e102c01e8075000e2dbc00784b50006026406e820b00f9037603a8434813301d400780af007a000c5b7807d8422122c190888d00d235fa03ac00f081615b413f8003064200f400780cf00ea0d1429b852f08ae08442458255012a01f203ac27f007a033c2b686090bfe000c1908007001e01d41d7829f038e104c2de80cd013203741d38211091609543ff40dd8c26061a04cc00f075e09fc0098605000e12d430980f50b5a04441ba8f0a80eb000c2b680750096025643883f680eb15b401e800f015e122c108827f019e000c190853104aa01d403ec0cd0ffd01d6007856d007a001c00180af013e12d430981310642122c108836701ba026201ec00f0c2600f4326827b02fd00f6007803d1bc20a6c0b780a500fa102c1bd807480fb003c01e829b014a37840b78167000e2dac00181d30642184c04a8073019a25542be403d801e102c01e807d046e0afa060c8090992102c1a680e8807b003c205803d000e2dac304860b0c520dec0608413053e138c119403d800e14bc13f860b0c521b0c01e84e308c5018e07584af08220ee42534043806203ea003c007001e184c0f383f4800f003c205804307f21c94001800f07f204d40038043022603344aa898b00320c840fb80ef06aa0d1c1a2834b00c62bb42798555027a2d52031c07d0a86069c336806310c903be00c81f7000603341908457032e2554077807d15760d7457685551ae903be55684851ae204946ab404387f2001c001854f0ade15ac23a8113019a262c021835515da2ea409e8dce80870fe4021800f0976000c0038113019a03bc2b783210c26115c55d835d17b61d3a092c35d0195010e00c800f07f211d40018007022607dc06680ef0ade153c092836700ee02bc14d8a7504da035453280430e6e0ba409ec92712f50496066832108ae00bc48b8d54822721c41fa40ef800615bc2b5854f12aa289c066859909fe163c1a3845701b22a8c6b4855881972ad40f28a48818705ac48840518c16193a015c9890ac23c144688dfb0ed6076c73e80ee800f000c190800f00a2030c01583f508160d1422b81130b86000c066834f064216fc1bd8b6f12aa049400340c3869a102a028c0030642003c06180cb0056170c028410d8d12388c5a686b9082d014606580c3001e) (ReplayFast.packedGroup 6 0x25e04b80030131028e36a85eb1ba1027600982c48133334c24e4097800a0b1204ac42f0d2a06fc21640918c8a14f2017c02f0e65023e322838c811315740d54087936a0e644ec4085972a08643e440838f1a0bf43eb407d8f4227244084075935e0d7c4de40538c5a12a4029831708b101ce20f8bcd06c21e62037cd270fc501ae3f182f914c1010e1408319164e08bc021406787da0b7c183824680c3100c562869500c1018e5b082a9080611f4030c05d0d6e02ca029c4a908b9014623c87e08053098c014404f937626b41ac89a080970c4c448403d88ee26f201bc037060e0c143c540378f7a0c243c64035800a253c41040138006004a018c6490a2d0076394801c805f001430987448057003c3e940238ea2205a00fc5b516b900760ab850280372c7c52d401380260b4c7924013800a1c2a008c3ff03f9003e23c87ca801715742384005801600143128b6b001b39441fc40058016003400282791bee1ddc052801a801b0014027800f001a0042007c00b0c4e003a006c00b000a37d4241800c8023002c31384870026004431e401b8c4e18e40e389608017002c4364013800a09e42f282ba801b00343bb400f84f202a44b087490055003631382790bca1d2415d400b8016288c002400b8006002c007856b001a001431581931421003e002800f04f22bdc38a808d063e012a008c1c70eed003e0018767001e00ac0af898b0ac200ba007c00f003a002c00780110a7200ac0b781670c92001413c862f0c260c44317800b001e004429c802b000a15841588489155a18cc3b5801b0006007c00982aa803f30142a68668803709e40e3831f00850046007802b00161924002862f00220bbc06f816f02ce37dc01880b48023003c015816f02ce0014008801b015237da008c00f005605bc00580050ac209e4317821109160fc46fb80df032a19742f284cd03aa0a840ce81d300ce00d2007c02b02de059c00585990c920014150862f033a003c00f8011143e00dc0118af7153e02a4093891b091a3a0401e40438d4e0bc201ec9d3021200d2011c02b02ce05bc0088da1000a287c007801f0016166432485610006051c6fb80a9153e008c48d803c80230014015800f0022007e0b781670c9209e4309862d07ca0aec27f80c906ad0046005802b02ce05bc021800f0c5e004423f800b000a00ac007804f0b321924309801f0f9202941ab85d10225007e2cc82790bca0ad415d82310bf617442c8401183a2073c1d2400f805605bc0b3800b0b321924002856104f2170400181c3038e07140288a1f006e003c57b8a9f0e0602a40a284ff171e049c2668831199635b46918c79003e0182007c02b02ce05bc02880050c92158413c800b0c26003c1f284ff0d0e37da007c22f143e00dc0e281c7038605bc0b385990c9237dc54f8003143e05140ce80a9001e1a34266883100210146309802b02de001413c864902ce01441f2800b0c5e124c018cdf70c2609e432483e509fe16640188bc705d50146005802b02ce05bc02181c5038e1312027cdf70009010e1b4836f1412023a01ac4cd0d7d006e24980c50035003e00d83b901c1002e015816f02ce002c002800f1bee11946d086870a220fda007c00504f2000c309800f0c56064c006864909f2093c4788682801f00140018561001e09e46f0815f10c6208458f873910ce1f544358757092100be703877f09e62182007c00b08ca001413c86130c92003c33d8af702ce05bc23383e5024213fc35b84928027018c205400f8c92002c00282790c26119c015816702de0f9427f840b001e184c002800b08ce09e4324802b02ce05bc1f284ff08ca03c424980310139003e015816f000a002c233862d001e37dc0528042801f184c00285610016119c13c86490056059c0b783e509fe1194017800f002500c604886b68017001413c8003001600c43158193001a192427c8ada806300d4005867b02be001450f8561000600c2025c279031e0af2015c7770009002e00282790006378400581931cc6003434e8649113d002e0028279005637840b3815f1bee02ac04f80a50006184c01a80a30c9a158424983e5056218cc3b587390a122c7c2f385ed0e1e106c00540358006001413c8de102be158401a404384f2184c28a4035806a178c2f086170d561dfa01ac63316961dac39c86f7181e1aaa015c00504f200ac0c985e51cc500be1db804f0c0e293444d802f136d00ae0018561005619ec0af80318062178430b8879006900ae0018561028e00ac01ec989006b00d46fd402b800a000c0a3802b006b185c43140318c661dac39c8b4b0e12303c43c402b8ac218cc3b586690062191c525802b0a8a2912018c5610e7219a42f386470c861424523815f0a82135a017c2310a3900ae31983b71696048c0af835513b6019c01a8097009d00762cd80f2802f0edc0c54013905e20fc101885e8017256c0058a76801f12a41934007801e001c0c1400f9ade31541c78d70800f0e541c38c56800b003c0038013000a12d4309827b04be1934018815c800b001c00983f1000e003c25a86130026026c00b800502be000c190801d009615bc5538e51029a17fc14d888d0706027c1b384651d0202c4491401d802e05ac003800f0026001425a8613013605bc0b38003064203342b58b6f12aa0074057870304160a6c7858c6304da)) (q (ReplayFast.packedGroup 6 0x1bc03b87d1107603fc180806280ef157c12487590b960d743ab87c506022d22037c07714f61594037835d0a1e1cfc6f28df680ef157c3e0881504860d743ac4039804200f4035800f0f76287c410874d0aca1f545a48757007101d63e082cd0f7901be239881480d70084030c01f009f208416687e8807b057c3bb803c8097012c11a8d8712c1012e4e982b8808724042c688fc80831f8c0b288d4807b003c0ff40298f4a1eb43c487b5014217ca010cba107f2177450a401f801e1eea00dc01b0272115461a401b836606840db8c3c801f003c00280410036007c72d8060803f396c0028e6b13c60be4532401b8036007c00287e8803f010417f882080370104002800f0036007c0108263114a2a9418c8078803f003c020801b003e00145d08df516d6153c2418043015a224c0168cf300fa012a00fc005003e00841318b17154a01e2010c66f00de0c6452888871129007e0028df5015a39bc033802509d6047200dc041000a003c061803d00361f9c02080c3007a006c00782f9003e0c64532401f860e0a4417c828f0036098c0fc8323033a003c1998a6505022c9c7268e4b03c6067c2df801f01ce041408382bd19ba336400081c518ba008460f401b800a2dbc5d08df5114a16fc012854f08ca0c64014812d0036275c26f80870e59006e14782f900361cfc37a804f09be295a027c01b0e721d5c39f86f5009e137c52a404f960601aa00dcb5d003500f6002803d001e1f9c01e804105f2030c58b800f101d00f6061859d162e192402080050c1e2dbc5d08df5023a00942a78465025a040403b803d0a6a1e0c495810f023e057c03a804f0e7d01d658f80750a1d013e37486f509be013a01ecb17007901de012811d0b3a192413181f90646067417c8291060e33cc29a8783021e01dc08f81d311ee000460d8cdb00423172061c0410186001400789e3001e3ae2061c0051cde1f92014c8a50052168c3a1871b00490106020831d01860102063c9890efd0316007886c8187097419a40ad84ba2a9204bc84d10d6015e41f808910c5004e53c80128083025c72d80ad16d60014095863b10c620fc02b85510fd2010442f4057907e216c2aa80ff00ad02b604b8e5b015a04ac431886b01122132056c0970c4e02b4060cdf1090620fa056c0971cb60fe2053c35b03d20e6204bc005059d01160b2804480fb0ff42348e90803f0a3c18388cb118e23342a8801e805b26540164079877a265c18388aa80df01bc48f82fb132d01be18282f9127901061ae804080c711cc028406193c60bfc54b4035806a2c0a02bc04113c1014608685e70bd22d94286404188e601045d485e901821cfa020ce230526043201ac75500ad004e2558012805709c403e4013880a01e2007c0410006004c04b89c5012e004c59b800f00820704009802b006a00dc2b087d518da215c0b28645013100ae00980970082003c2328467038218b44bf80fd1136063c60540138082003c01a856100a207040ba801300c212c430880370056381c098806e80a3010400780970382018c471402b82ca3d1a007c0410006003c5868096801f025c0288097014e00ac01a8037001e15840b284651236215c3228ecb0b0e0262053c097014e00d400740a7812e00ac02884b90ac20c140b284651236215c5628645018500ae015897480c31ef416887a280571014255809708ca1a5457f802b00ba081c141808b123601840c98e628057025c01a862f0056025c01a804116ce11944ea835515fe158448d87e5014e3d344c58ecb0fc5025e01a85610faa025c3f440a7814e02b4255838504ba0ee45a781050675030e04f809880c718b41548b6101660a1406482bb0326018a04bc305012d03063748e82816b09e42f281991cc5020631682791bc205a46fb82d50bca38f40404035816a000c01a80b5816a25d205dc3190af502d605a831d1149021e39c8086816b001431782ce8163191c1b28b3c815f269458b89888153039c17a4099849a17bc3bf40178b36005a048c5f913dd006600c8de680fb13cc0474045808a2d7201dc03b0e6a02ca029c74b02f5004e00980418c5e00d4167402d911e0bf44c74013805a004c3bb8974802700b40098098807b0014041402d805a23142b0803d00820c1c3d04041807a001401689d7112e0bf418489991242098c19a833b063204b4650872f09bd00f62b0804104c607e4016849f000a067442f82c510d61e8401e812d025e0ccc048831900f90106029804112ae025e0b28a2881231cb43ab85cb0b8a13647324053800a26d4020c1fb0bc218cc0f5876a807b1dec26f85e10e5d00b604b877712ea00f404b862f005a00f404b87770082014c01b886b0faa0594471855a80a7025c3bb87e88083025c3bb8037012e1ddc0578561120e31b42e3883f09ae388a01ec0970eee25d404b80530ac21ddc13480b1007a01b402087d50f4220bc431884d06ee05941ad8055195a126c657404191b60ac44da89cb010e27641ad83770e6e1cfc27986af0d961494020839e80a70c74655403d812e1ddc05480b11cd602bc05a856100a6262401e85c70faa1e8441f809110ad00f601e8c6d138626d418189d8807b00f423b81af1351014e4048b0900a500b613188a5005a16140eb402d84c600b412540b59cd6019a058c2690ad60762057c47d0e3902a616c82311149) (ReplayFast.packedGroup 6 0x37c42fd85fd04de014c02a8753106a004655c801109e62adc0478017156101560298051154e0fca029c09f1be217f45f781c10bfe0a6c63640518f76027c6f8804b0bfe0a6c16187e8809f013c025863f00a215bc16187ba80a310540d48b01012d013e0258df10bfe027c14d8b01139601443f0804f11be0ff40c084f71d05013e580804f139501466f885ff013e0a6c20a81c118d9013e553808913c1013614d87e8809737d440040438aaa029a019c089106900ae000885e8053002c40040018016200402187a10002008c240814d0c72188c0148829104a208c2aa81aa8053008c31c85f90966152401186390bf218fc232814d090200a43f4826f005614fc3e8883b10920594192402b8046053431c86230902015c4264029800a0132000c0010047008c005800317b1000600083c3005218e435985f90c7e010c274845100a20994015847e805318e4311814d0902025a000c02900021f4c240814d0c72188c3e387c50f9a09d438986b9073100061e1802900860154026800500da0004011804b009e21a402d826900aa0f0c1ad8053008e3a540198cac80a700140f0805304b618846618c1907220df4660405b800a00a4382404f809a001401480010e0a170402a8069088d000602183c3009a01b40028055029a02dc6368000809b1eec16382c30fd2000c410404b867e1bca021c1c10083002c4108801058e0b0401cc7e9000a1eea011c023059d00d60f6831b05e500c602f8220804f009c6b24023800a008a016c429017100ae11785a10d69008e00580228053002c04e40218a5e0e0a00fc83b08d22122009c86306ee2132008c5570069003e3228abe80170314313801316d600ac0308627002618e400580110c9637c42418b6b0c1e20fc010800f0c9612a45dd854f08ca18dc0ff89070a1e1cfc2c686e90fba209439387968017003c02880130c4e37c431c801f002212a4325854f090611945b58e6f006204742a48071005a262c00587dd00fa1f8a005c16319e600a4005402d805a262c3ed8907197d00c600986271be218e4737854f09062dac038883f00ce02dc007817508ca00c443780b10017002c3ce4031907e003c03380b702ea07fc05880790053028404c401f801e189c0098b6b1be2120c31c801f0ad2153c23287ad0f660d745d4873f0d96365c3d740218f921764552401f8022189c00986391be2120c5b5860f001e15cc00f8279004237dc02d80ab0eee04dc0b483c6803f003c028801f0026189c6f88639001e0044254864b0a9e120c232860f1cde196408e8549026600c4014813b154a086408b809f007100c646c88e711f60be47a6401f8026003c3138df10c72153c2418b6b03fe010a008c627002618e46f8848316d6183c007801f00560044018804100ea153c2328e91009e16841338993154a01342758659013602dc75b85aa80832dac00786271be218e42b4802b0a9e119403a835d08321c4c35c8b7103fe142c27987cc805709e40258df68023004c007801f0056014431386391be20044277899280232dac00885690a9e120c232860f02ea3a4403184b5154a2e742ec809b0e86010430f406386ba01cc38986b9175223745d688d28057189c6f8848300c5007e31380130c72153c6f8848308ca007c6fb809f0eee057c41f806b0671007e0308013003e00ac01886271be2120c31c860f1cde01bc5528b95010a2e74032836706ba198203ac3ff16c501be01580af0c4e18e42a78df108ca11c473786270c72153c6f8848308ca0d7403987130d72143c0b180828063004c31380c08057189c6f8800f09062dac015802184f20082015c6270c72153c6f8848308ca2dac307800f00de01c403a803102c2191403b8f31005606e4040402b805616344d5408185c611c203bc7db059a2052037c00f02ea189c31c854f1be2120c5b580b700de01d4195826b02c2090c66b80770fb601e62c687dc80ef0b34143406f8c4e37c431c854f09061194737898900ce036a035c7130d7236a2031c00f11f9016e3138df1090602d2010c0210e8d00c63d887df059a2062015c2cd1025004e009802b00d637dc3bb816902e209e4313860f0a9604845d08df10a9e020423280a5006220fc04f85f310cd00e62f987b4805700ac6fb82790c4e18ec025402b802600e400780510c4e18e42b4854f1be2119431d800f023202ec02680af0056016c4eb402b899a00ac4ec89cb07d2029c0048717136900ae431884d102200ac42b405b90b2202c42188311756213a01cc00f0072014602787ba807321ac5d0854f1bea1194313863b0176217c01c87e8807b1d5c60484de8073204432382f91bd5008613c87771bee02ac052851912c1004e010803d00d600e45d085690a9e003c009805b0c4e37c4243846504f2189c30787470eee37dc35480ab0a0a14640ac82bb089e19341e4805106ba1aec0a4883680b7189c6f88487174215a413c874704f2189c30787771bee1aa473880ab0a0a2f8c28c8159056e0aec226844f0c9a192411c865b0c8219940be85211515004e010803d00d600e400f86271be22e842b4854f143e18ec031874d0faa08fc534827916921c643778465065e0c2c15c805b017a004c2f185ed09e620c4221884480b709e415c805b00262fec063406380422082028c0510d76374201cc06b007a008401c801f10be))) (q (q (ReplayFast.packedGroup 5 0x15b400c401f803e0a2a00ec01f003900be00f8130805b007c0f34029803e3a6401740279ca2006200bc017007100860028018803f183c011401b96de00663dd8017802e000c01482c71041005e3f482c300510056241800680230f845698117011a00b2007c63b0045001e00187e9002a00446f885fd00b2001c00a8b01003e001c00a8011051a003c00c81c1016e005a00cc01507f1005e07f8ce0802b00546fa82c31001005600a863e8023001c0088df50ffa00441468df10bf218fc6fa856f1c0a005c6558267046a008400d803f0032009a010c56f11c9005e31f8df50ade3814008828d02ea012400b801b11c9005e2ee863e802318fc1618011002b15bc3dd401184de005c2798355000e003c31f854f1be218542fe8b01002a142c3a086d7052a05e418380111629005600382c30f6e057c0b289791be217e400a85490b460f7c6e9401584c637c42fe836702b63a04318842f078216c2008c8cf14c610040e08f48800f004442f8b0103521704003849b0022005c6f885fd109a0ddc23683f3079a13441eb84a31062363a009c3d907e500460088b010352001c24d804b001e37d40198a410026340c15282a71aee08d46a640118382001c1468df10bfa2c04008803f05c212c40e480950166035c00a817a802337c42fd85fd0c7e1704307828d1b7e070458082e10962072434a809501ae070414680b3011a01742a78e81002208bc11a82371dea2cc43d088110faa0114433401184ba075a003c0171be217f45808df5000e28640088a211622022450940118086281c04481851425001e6f885fd000e09bc00b85fb03522c0442685c106ee11b426a838307e636140c2835d0021001e14682c3000e005c0078df10bfa06a4580804d0042070405b838305c200ce0098ce4804300cc56140078b82005c00781a90c7e2c046fa8021009e16a41c1804f000e014c028852101a6022c66f837919c9014e191822f0ae6014c00989d31839014e0e581c700a622d41c7838b00fe356c2608d3480a7071c0e588b500fe014c1ca8d59098234ca029cd5d098234da003c05300a2004c02b8055000e340a02bc007184d01561ca838f19fe001e1528235000d014e15385211a06309c1ca8cfe80a30a640d68395071e351a010c00f1be217f431f8b011bea008411c823707f2001c0e08b11054a0a8c05b80d11999013e1c1804f1b2636341c58c76809f013c6c4838f18c9013e1c3839518dd01367408430801f003c00bc1a910c5003e5808017009e37c42ff809f053618fc2a785fd155e2bfc218800f06aa272c14882931ba1005e04f80171be217fc026401780a22a9c027804b013e) (ReplayFast.packedGroup 4 0x8a001c0230006005400c856f07f1000e007833b0046006431c85fd002a09a400180471d02024c1f940038046006413486390bfa00540018bcf07e5000e00c800d0012000c01d80be801f008c0048015027d00360118009002a002e09f80248013008c25c8009002a002c75d83f48017008c005800f000e12e431c80910006005423283f3005e00b41e884d11316242401b812d00561fa4408803905f2136a005c01900460054003863500190026011800b0972005400786031e3610cc5e48e810011002e01184b9002a003c00587431e362f24745800980720022005c0230016005400c8e8b10ee004a005c023000e18d401380230066003c00384b90852000c2b9800b1d1603443f4801d02b6098c0e580110662012c1d588008023045c00885ae803b008c0038653097210a400580330c6a1084001802902da086c08e8717114a007c08a82ed003900e6413885e806f00fc01c403186b211cc5e6400583e2010c2ce85c50b96169c11e80310aa5000601181c1000a1fa400a80010a9e0114027804d006e20fc1ae80a2809b0134003404f800a1fa4003804b009b13bc012404b82ca1f52022c019038201140028c6c808b00540114039808a00e2024c0eb10ad0116255885680870a24054403f880a215a017c4bb005d00e625188568067)) (q (ReplayFast.packedGroup 3 0x1f42004c023001a000c003800508ca0084636800f00110036001883e80130064000800d15c21574004400f86ba1122002c9090276217c0118909002204ec0018007002619146d1854f001e00b4096801708ca137c39687310dea1bec387866b1d1a005454d895f000a2adc1ad8f38802b00c4417401380260054366400f801e21aa00ac0490069004e024831b03e60bca008c0110a9e000c484813b001e20fc435800910bd00460118909025a005c00384650056204432382f90ef5003e00c80230006001c000819a8013008c003846506ba2bf4396803c8007008c0018e8b002a006400483f8801b006c0114009841e) (ReplayFast.packedGroup 1 0x82008c0018019000e00040cd80091076008c0108003000a006400380010336002403d8da30a9e005c232835d083e1c4c35c8bad0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29086 : (runProg 6 (evenMask 217) (s29086,get4 s29086 0) p29086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h87 h94 h100 h104 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s29086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1081,(R (R Z5442 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u57 Z2095 57),Z6668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z342 7),Z4932,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5617,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6886,Z2274,Z2274⟩,Z3378⟩,⟨⟨(R Z675 u46 46),(R (R Z5164 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1515 62),Z5976,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2551 121),Z7270,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3666⟩,⟨⟨Z926,Z5317,Z926,Z926⟩,⟨(R (R Z1815 u67 67) u100 100),Z6300,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2735,Z7793,Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,Z6748,Z2164,Z2164⟩,(R u57 Z3034 57)⟩,⟨⟨Z459,Z4968,Z459,Z459⟩,⟨Z1341,Z5730,Z1341,Z1341⟩,⟨Z2336,Z6923,Z2336,Z2336⟩,Z3445⟩,⟨⟨(R u7 Z716 7),(R (R Z5207 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6040,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2632,Z7466,Z2632,Z2632⟩,Z3737⟩,⟨⟨(R u28 Z972 28),Z5348,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R u36 Z1844 36) u40 40),Z6392,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,(R u126 Z2813 126),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4868 u12 12) u76 76),Z141,Z141⟩,⟨Z1194,(R (R Z5520 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2210,Z6811,Z2210,Z2210⟩,Z3124⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5032,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u28 Z1395 28),Z5800,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2412,Z7009,Z2412,Z2412⟩,Z3521⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5236,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u1 Z1666 1),Z6124,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z7599,Z2659,Z2659⟩,Z3783⟩,⟨⟨(R u28 Z990 28),Z5380,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6472,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2878,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z4894 u12 12) u76 76),Z291,Z291⟩,⟨(R u87 Z1217 87),(R (R Z5583 u63 63) u127 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2240,Z6859,Z2240,Z2240⟩,Z3322⟩,⟨⟨(R Z620 u5 5),Z5089,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1459,(R (R Z5846 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u104 Z2482 104),Z7148,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3587⟩,⟨⟨(R u50 Z877 50),Z5277,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u50 Z1732 50),Z6228,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u50 (R u36 Z2680 36) 50),Z7697,(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩,Z3835⟩,⟨⟨(R Z1022 u92 92),(R (R Z5416 u63 63) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1969,Z6588,Z1969,Z1969⟩,(R u57 Z2938 57),(R (R Z4792 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4818 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1098 u54 54),Z5464,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2119 121),Z6700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4936 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u76 76),Z6890,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3386⟩,⟨⟨Z683,(R (R Z5189 u63 63) u127 127),Z683,Z683⟩,⟨(R u62 Z1520 62),Z5996,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7298,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5325,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u36 Z1821 36),Z6320,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2748,Z7802,Z2748,Z2748⟩,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4854 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5504,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2177,Z6760,Z2177,Z2177⟩,(R u121 Z3058 121)⟩,⟨⟨Z476,Z4976,Z476,Z476⟩,⟨Z1352,(R (R Z5752 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u126 Z2377 126),Z6937,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),Z5218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1612 28),Z6056,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2642,Z7499,Z2642,Z2642⟩,Z3754⟩,⟨⟨Z976,Z5363,Z976,Z976⟩,⟨Z1888,Z6416,Z1888,Z1888⟩,Z2826,(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4873 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1200,Z5549,Z1200,Z1200⟩,⟨Z2222,Z6816,Z2222,Z2222⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z535,(R (R Z5050 u63 63) u127 127),Z535,Z535⟩,⟨(R u28 Z1401 28),Z5812,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2428,Z7032,Z2428,Z2428⟩,Z3534⟩,⟨⟨(R u1 Z814 1),Z5242,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6168,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,Z7608,Z2663,Z2663⟩,Z3805⟩,⟨⟨Z1002,Z5388,Z1002,Z1002⟩,⟨(R (R Z1949 u46 46) u54 54),Z6492,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4901 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1226,Z5599,Z1226,Z1226⟩,⟨(R u36 Z2244 36),Z6865,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3331⟩,⟨⟨Z632,Z5110,Z632,Z632⟩,⟨Z1470,(R (R Z5865 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u104 Z2491 104),Z7202,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3610⟩,⟨⟨Z895,Z5289,Z895,Z895⟩,⟨(R Z1760 u100 100),Z6244,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2697,Z7714,Z2697,Z2697⟩,Z3858⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5421,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u7 Z1993 7),Z6604,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2943 57),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4943,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),(R (R Z5649 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R Z701 u94 94),Z5194,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1574 u23 23),Z6016,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2613,Z7392,Z2613,Z2613⟩,Z3710⟩,⟨⟨(R u87 Z950 87),Z5331,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u36 Z1828 36),Z6340,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2767,Z7828,Z2767,Z2767⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4859 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5510,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2186,Z6772,Z2186,Z2186⟩,(R u28 Z3080 28)⟩,⟨⟨Z486,Z4981,Z486,Z486⟩,⟨Z1381,(R (R Z5767 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u126 Z2386 126),Z6955,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498⟩,⟨⟨Z774,Z5225,Z774,Z774⟩,⟨Z1640,Z6080,Z1640,Z1640⟩,⟨Z2646,Z7520,Z2646,Z2646⟩,Z3761⟩,⟨⟨Z980,Z5369,Z980,Z980⟩,⟨(R Z1897 u5 5),Z6436,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R Z2849 u23 23) u63 63),(R (R Z4760 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4879 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1204 u23 23),Z5564,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2226,Z6835,Z2226,Z2226⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5065,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1409 28),Z5828,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7064,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3550⟩,⟨⟨(R u1 Z827 1),(R (R Z5246 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z6184,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u50 Z2667 50),Z7639,(R u50 Z2667 50),(R u50 Z2667 50)⟩,Z3824⟩,⟨⟨Z1009,Z5394,Z1009,Z1009⟩,⟨(R u104 Z1953 104),Z6512,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u104 Z2910 104),(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4905,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2250 36),Z6872,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3351⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5126 u63 63) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1496 u94 94),(R (R Z5870 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2503 u128 128),Z7223,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3620⟩,⟨⟨Z907,Z5307,Z907,Z907⟩,⟨(R (R Z1764 u100 100) u114 114),Z6264,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7772,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3862⟩,⟨⟨Z1058,Z5427,Z1058,Z1058⟩,⟨(R u104 Z2070 104),Z6624,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4830 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R Z5480 u63 63) u127 127),Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),Z6723,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),Z4953,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5715,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2313,Z6900,Z2313,Z2313⟩,Z3425⟩,⟨⟨(R u7 Z707 7),Z5200,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,Z6030,Z1580,Z1580⟩,⟨Z2625,Z7453,Z2625,Z2625⟩,Z3718⟩,⟨⟨(R u87 Z961 87),(R (R Z5339 u63 63) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u36 Z1838 36),Z6356,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u126 Z2800 126),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4864 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5514,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2194,Z6804,Z2194,Z2194⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R Z490 u76 76),Z4987,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1390 u92 92),(R (R Z5787 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2393 126),Z6980,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩,⟨⟨(R Z783 u12 12),Z5231,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6108,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2651,Z7562,Z2651,Z2651⟩,Z3776⟩,⟨⟨(R u28 Z985 28),Z5374,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1914,Z6452,Z1914,Z1914⟩,(R u87 Z2855 87),(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4884 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u87 Z1210 87),(R (R Z5571 u63 63) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2236,Z6852,Z2236,Z2236⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨Z606,Z5078,Z606,Z606⟩,⟨Z1447,Z5833,Z1447,Z1447⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7094,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3581⟩,⟨⟨(R u65 Z847 65),Z5268,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1723 36),Z6204,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2674 36),Z7660,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3828⟩,⟨⟨(R Z1018 u92 92),(R (R Z5411 u63 63) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u104 Z1962 104),Z6532,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2917,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4924,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5613,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2259 36),Z6881,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3357⟩,⟨⟨Z653,Z5149,Z653,Z653⟩,⟨(R u62 Z1507 62),Z5960,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2544 121),Z7259,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨(R Z914 u114 114),(R (R Z5311 u63 63) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1791 u3 3),Z6284,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7780,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3873⟩,⟨⟨Z1076,Z5434,Z1076,Z1076⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z6648,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z2954 121),(R (R Z4808 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4813 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z5454,Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6672,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2959 121)⟩,⟨⟨Z387,Z4933,Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5624 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6887,Z2280,Z2280⟩,Z3382⟩,⟨⟨(R Z677 u46 46),Z5168,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1516 62),Z5980,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2556 u114 114),Z7274,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3668⟩,⟨⟨Z932,Z5319,Z932,Z932⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6304,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2738,Z7796,Z2738,Z2738⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4849 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5499,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,Z6749,Z2166,Z2166⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u12 12),Z4969,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1346 28),(R (R Z5731 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2342,Z6928,Z2342,Z2342⟩,Z3446⟩,⟨⟨(R u7 Z719 7),Z5208,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z6044,Z1606,Z1606⟩,⟨Z2634,Z7486,Z2634,Z2634⟩,Z3738⟩,⟨⟨Z973,Z5349,Z973,Z973⟩,⟨Z1871,Z6400,Z1871,Z1871⟩,(R u126 Z2818 126),(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4869 u12 12) u76 76),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1195,Z5532,Z1195,Z1195⟩,⟨Z2212,Z6812,Z2212,Z2212⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5047,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u28 Z1396 28),(R (R Z5801 u63 63) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2423,Z7014,Z2423,Z2423⟩,Z3522⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5237,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u1 Z1672 1),Z6128,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,Z7601,Z2660,Z2660⟩,Z3784⟩,⟨⟨Z997,(R (R Z5381 u63 63) u127 127),Z997,Z997⟩,⟨Z1924,Z6480,Z1924,Z1924⟩,Z2885,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),Z292,Z292⟩,⟨Z1219,(R (R Z5585 u63 63) u127 127),Z1219,Z1219⟩,⟨Z2241,Z6861,Z2241,Z2241⟩,Z3323⟩,⟨⟨(R Z621 u5 5),Z5098,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1461,(R (R Z5852 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u104 Z2485 104),Z7150,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3589⟩,⟨⟨(R u50 Z879 50),(R (R Z5284 u63 63) u127 127),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1743,Z6232,Z1743,Z1743⟩,⟨(R u50 Z2681 50),Z7701,(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3837⟩,⟨⟨Z1023,(R (R Z5417 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,(R u57 Z2939 57),(R (R Z4795 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4819 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1101 u54 54),Z5465,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2121 121),Z6704,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z415 65),Z4938,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,Z5643,Z1282,Z1282⟩,⟨(R (R Z2292 u76 76) u100 100),Z6892,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3388⟩,⟨⟨Z689,Z5190,Z689,Z689⟩,⟨Z1553,Z6000,Z1553,Z1553⟩,⟨(R (R u50 Z2584 50) u58 58),Z7303,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3677⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5326 u63 63) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u36 Z1822 36),Z6324,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,Z7813,Z2755,Z2755⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4856 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5505 u63 63) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2180,Z6761,Z2180,Z2180⟩,(R u121 Z3059 121)⟩,⟨⟨Z483,Z4977,Z483,Z483⟩,⟨Z1358,Z5753,Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z6942,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R (R Z5221 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z6060,Z1614,Z1614⟩,⟨Z2643,Z7508,Z2643,Z2643⟩,Z3756⟩,⟨⟨Z977,Z5364,Z977,Z977⟩,⟨(R Z1893 u5 5),Z6420,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2828,(R (R Z4755 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4874 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1201,(R (R Z5550 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2223,Z6817,Z2223,Z2223⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5052,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1403 28),(R (R Z5813 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7034,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),Z5243,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z6172,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2664,Z7610,Z2664,Z2664⟩,Z3806⟩,⟨⟨Z1003,(R (R Z5389 u63 63) u127 127),Z1003,Z1003⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6500,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1234 u72 72),Z5600,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2245,Z6866,Z2245,Z2245⟩,Z3335⟩,⟨⟨Z635,Z5111,Z635,Z635⟩,⟨Z1472,Z5866,Z1472,Z1472⟩,⟨Z2493,Z7206,Z2493,Z2493⟩,Z3611⟩,⟨⟨Z901,Z5290,Z901,Z901⟩,⟨(R (R Z1761 u100 100) u114 114),Z6248,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2699,Z7728,Z2699,Z2699⟩,Z3859⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5422,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u7 Z1995 7),Z6608,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2944 57),(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4827 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,(R (R Z5472 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u121 Z2128 121),Z6714,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z424 65),Z4948,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),Z5650,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2306,Z6897,Z2306,Z2306⟩,Z3417⟩,⟨⟨(R Z702 u94 94),Z5195,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1577 u23 23) u63 63),Z6020,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2619,Z7393,Z2619,Z2619⟩,Z3712⟩,⟨⟨Z952,Z5332,Z952,Z952⟩,⟨(R u36 Z1832 36),Z6344,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2769,Z7829,Z2769,Z2769⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4860 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5511,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2187,Z6780,Z2187,Z2187⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z487 u76 76),Z4982,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1384,Z5772,Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z6957,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3500⟩,⟨⟨(R Z779 u12 12),Z5226,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6092,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2647,Z7539,Z2647,Z2647⟩,Z3762⟩,⟨⟨(R u28 Z981 28),Z5371,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1902,Z6440,Z1902,Z1902⟩,(R (R Z2850 u23 23) u63 63),(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨Z259,(R (R Z4880 u12 12) u76 76),Z259,Z259⟩,⟨(R Z1205 u23 23),(R (R Z5565 u63 63) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2230,Z6837,Z2230,Z2230⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5068,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1412 28),Z5829,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z7073,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3566⟩,⟨⟨(R u65 Z840 65),Z5264,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z6188,Z1706,Z1706⟩,⟨(R u50 Z2668 50),Z7641,(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3825⟩,⟨⟨Z1012,Z5395,Z1012,Z1012⟩,⟨(R u104 Z1954 104),Z6520,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2911,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4921,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5608,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2253 36),Z6878,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3352⟩,⟨⟨(R Z650 u69 69),Z5138,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1497 u94 94),(R (R Z5871 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7226,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3644⟩,⟨⟨Z911,Z5308,Z911,Z911⟩,⟨Z1765,Z6268,Z1765,Z1765⟩,⟨(R (R Z2715 u100 100) u114 114),Z7773,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3863⟩,⟨⟨(R u87 Z1064 87),(R (R Z5430 u63 63) u127 127),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6628,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R u121 Z2949 121),(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4834 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1121,Z5484,Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),Z6740,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z4962,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5716 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2316 u46 46),Z6902,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3427⟩,⟨⟨(R u7 Z710 7),Z5204,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u87 Z1581 87),Z6031,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2626,Z7457,Z2626,Z2626⟩,Z3722⟩,⟨⟨(R Z967 u67 67),Z5341,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6360,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,(R u126 Z2806 126),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4865 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),Z5516,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2196,Z6806,Z2196,Z2196⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R Z492 u76 76),Z4988,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1391 u92 92),(R (R Z5788 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2394 126),Z6988,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3506⟩,⟨⟨Z800,Z5232,Z800,Z800⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6112,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2655,Z7569,Z2655,Z2655⟩,Z3778⟩,⟨⟨(R u28 Z987 28),Z5375,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6460,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u87 Z2858 87),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4886 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u87 Z1212 87),Z5577,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2237,Z6854,Z2237,Z2237⟩,Z3318⟩,⟨⟨Z609,Z5080,Z609,Z609⟩,⟨Z1449,(R (R Z5834 u63 63) u127 127),Z1449,Z1449⟩,⟨(R (R Z2477 u46 46) u64 64),Z7120,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3582⟩,⟨⟨(R u65 Z854 65),Z5272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6208,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R u50 Z2677 50),Z7663,(R u50 Z2677 50),(R u50 Z2677 50)⟩,Z3829⟩,⟨⟨Z1019,Z5413,Z1019,Z1019⟩,⟨(R u104 Z1963 104),Z6572,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2920 104),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4926,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5614,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2265 u12 12),Z6883,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3372⟩,⟨⟨Z654,Z5153,Z654,Z654⟩,⟨(R u62 Z1509 62),Z5964,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2547 121),Z7261,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R Z915 u114 114),(R (R Z5312 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1805,Z6288,Z1805,Z1805⟩,⟨Z2719,Z7783,Z2719,Z2719⟩,Z3874⟩,⟨⟨Z1077,Z5435,Z1077,Z1077⟩,⟨Z2083,Z6652,Z2083,Z2083⟩,(R u121 Z2955 121),(R (R Z4809 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4816 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1087,Z5462,Z1087,Z1087⟩,⟨(R u121 Z2115 121),Z6695,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u1 Z389 1),Z4934,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5628,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u100 100),Z6888,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3384⟩,⟨⟨Z679,(R (R Z5171 u63 63) u127 127),Z679,Z679⟩,⟨(R u62 Z1518 62),Z5984,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u50 Z2576 50),Z7287,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3670⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5323,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6308,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2741 u54 54),Z7799,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4850 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),Z5500,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z6751,Z2173,Z2173⟩,(R u121 Z3047 121)⟩,⟨⟨Z472,Z4971,Z472,Z472⟩,⟨(R u28 Z1347 28),Z5743,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2344,Z6932,Z2344,Z2344⟩,Z3447⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1608,Z6048,Z1608,Z1608⟩,⟨Z2637,Z7490,Z2637,Z2637⟩,Z3739⟩,⟨⟨Z974,Z5350,Z974,Z974⟩,⟨Z1879,Z6404,Z1879,Z1879⟩,(R Z2821 u114 114),(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z4871 u12 12) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1197,(R (R Z5541 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2219,Z6814,Z2219,Z2219⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5048,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 Z1398 28),Z5807,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2426 u63 63),Z7019,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3524⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5238,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u65 Z1689 65),Z6136,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z7604,Z2661,Z2661⟩,Z3801⟩,⟨⟨Z999,Z5382,Z999,Z999⟩,⟨Z1931,Z6484,Z1931,Z1931⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z4899 u12 12) u76 76),Z293,Z293⟩,⟨Z1221,(R (R Z5586 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2242,Z6862,Z2242,Z2242⟩,Z3325⟩,⟨⟨(R Z625 u5 5),(R (R Z5101 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1464,Z5863,Z1464,Z1464⟩,⟨Z2487,Z7154,Z2487,Z2487⟩,Z3594⟩,⟨⟨(R u50 Z882 50),Z5287,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1756,Z6236,Z1756,Z1756⟩,⟨(R u50 (R u36 Z2682 36) 50),Z7705,(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩,Z3840⟩,⟨⟨Z1032,Z5418,Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6596,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57),(R (R Z4796 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4822 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1103,Z5468,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z418 65),Z4941,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R Z5646 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2293 u76 76) u100 100),Z6893,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3390⟩,⟨⟨Z691,(R (R Z5191 u63 63) u127 127),Z691,Z691⟩,⟨Z1554,Z6004,Z1554,Z1554⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7366,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3707⟩,⟨⟨Z947,Z5327,Z947,Z947⟩,⟨(R u36 Z1826 36),Z6328,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2757,Z7814,Z2757,Z2757⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4857 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5507 u63 63) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2183,Z6762,Z2183,Z2183⟩,(R u121 Z3060 121)⟩,⟨⟨Z484,(R (R Z4978 u63 63) u127 127),Z484,Z484⟩,⟨Z1359,Z5754,Z1359,Z1359⟩,⟨(R u126 Z2382 126),Z6951,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩,⟨⟨Z758,Z5222,Z758,Z758⟩,⟨(R u28 Z1623 28),Z6068,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2644,Z7510,Z2644,Z2644⟩,Z3759⟩,⟨⟨(R u28 Z978 28),Z5366,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1894 u5 5),Z6424,(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2837,(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1202,(R (R Z5558 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2224,Z6821,Z2224,Z2224⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5054,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1405 28),(R (R Z5815 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7040,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3546⟩,⟨⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z6176,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7614,Z2665,Z2665⟩,Z3821⟩,⟨⟨Z1006,Z5390,Z1006,Z1006⟩,⟨(R u104 Z1951 104),Z6504,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2905,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1235,Z5604,Z1235,Z1235⟩,⟨(R u36 Z2247 36),Z6867,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3337⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5114 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1485,(R (R Z5868 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u104 Z2495 104),Z7215,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3613⟩,⟨⟨Z902,(R (R Z5291 u63 63) u127 127),Z902,Z902⟩,⟨(R (R Z1762 u100 100) u114 114),Z6252,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2701,Z7730,Z2701,Z2701⟩,Z3860⟩,⟨⟨(R u87 Z1051 87),Z5423,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1996 7),Z6616,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2945 57),(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4828 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5473,Z1114,Z1114⟩,⟨Z2136,Z6715,Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1313 u58 58),(R (R Z5651 u63 63) u127 127),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2308,Z6898,Z2308,Z2308⟩,Z3422⟩,⟨⟨(R Z703 u94 94),Z5197,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1578 u23 23) u63 63),Z6024,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2620,Z7395,Z2620,Z2620⟩,Z3713⟩,⟨⟨(R u87 Z956 87),Z5336,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u36 Z1833 36),Z6348,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2770,Z7849,Z2770,Z2770⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4861 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5512,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2188,Z6793,Z2188,Z2188⟩,Z3105⟩,⟨⟨(R Z488 u76 76),Z4983,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1388 u92 92),Z5784,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2390 126),Z6967,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3501⟩,⟨⟨(R Z780 u12 12),Z5227,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6100,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2648,Z7542,Z2648,Z2648⟩,Z3763⟩,⟨⟨Z982,(R (R Z5372 u63 63) u127 127),Z982,Z982⟩,⟨Z1903,Z6444,Z1903,Z1903⟩,(R (R Z2851 u23 23) u63 63),(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4881 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1207 u23 23),Z5567,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2233,Z6848,Z2233,Z2233⟩,(R u126 Z3198 126)⟩,⟨⟨Z599,Z5069,Z599,Z599⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5831 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2454,Z7078,Z2454,Z2454⟩,Z3569⟩,⟨⟨(R u65 Z843 65),Z5266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u50 (R u36 Z2669 36) 50),Z7652,(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩,Z3826⟩,⟨⟨Z1015,(R (R Z5396 u63 63) u127 127),Z1015,Z1015⟩,⟨Z1960,Z6524,Z1960,Z1960⟩,(R u104 Z2914 104),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z4922,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u57 Z1250 57),Z5609,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,Z6879,Z2254,Z2254⟩,Z3353⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5147 u63 63) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1498 u94 94),(R (R Z5872 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7229,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3645⟩,⟨⟨(R Z912 u114 114),(R (R Z5309 u63 63) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1771 36),Z6272,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7774,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3866⟩,⟨⟨Z1067,Z5432,Z1067,Z1067⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z6632,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z2950 121),(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4835 u12 12) u76 76),Z35,Z35⟩,⟨(R Z1123 u94 94),Z5485,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6741,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3032 57)⟩,⟨⟨Z436,(R (R Z4965 u63 63) u127 127),Z436,Z436⟩,⟨(R Z1339 u94 94),Z5717,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2318 u46 46),Z6910,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3428⟩,⟨⟨(R u7 Z713 7),Z5205,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u87 Z1584 87),Z6032,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2630,Z7458,Z2630,Z2630⟩,Z3732⟩,⟨⟨Z970,Z5342,Z970,Z970⟩,⟨(R (R u36 Z1841 36) u40 40),Z6368,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,(R u126 Z2807 126),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4866 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z5517,Z1182,Z1182⟩,⟨Z2198,Z6807,Z2198,Z2198⟩,(R Z3121 u92 92)⟩,⟨⟨Z493,(R (R Z4990 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1392 u92 92),Z5793,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,Z6990,Z2401,Z2401⟩,Z3517⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5233,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1659,Z6115,Z1659,Z1659⟩,⟨Z2656,Z7584,Z2656,Z2656⟩,Z3780⟩,⟨⟨(R u28 Z988 28),Z5377,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6464,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u87 Z2864 87),(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4887 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u87 Z1213 87),Z5578,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2238,Z6856,Z2238,Z2238⟩,Z3319⟩,⟨⟨Z615,Z5083,Z615,Z615⟩,⟨Z1450,(R (R Z5836 u63 63) u127 127),Z1450,Z1450⟩,⟨(R (R Z2479 u40 40) u64 64),Z7127,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3583⟩,⟨⟨(R u65 Z856 65),Z5275,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6212,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u50 (R u36 Z2678 36) 50),Z7669,(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩,Z3830⟩,⟨⟨(R Z1020 u92 92),(R (R Z5414 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u104 Z1966 104),Z6576,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2923 104),(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5615,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,Z6884,Z2269,Z2269⟩,Z3373⟩,⟨⟨Z657,(R (R Z5156 u63 63) u127 127),Z657,Z657⟩,⟨(R u62 Z1510 62),Z5968,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2548 121),Z7264,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R Z916 u114 114),Z5314,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6292,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2731,Z7791,Z2731,Z2731⟩,Z3875⟩,⟨⟨Z1078,Z5438,Z1078,Z1078⟩,⟨(R u57 Z2086 57),Z6660,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2956 121),(R (R Z4810 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4817 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R (R Z5463 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6696,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5630,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6889,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3385⟩,⟨⟨Z680,Z5185,Z680,Z680⟩,⟨(R u62 Z1519 62),Z5988,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7288,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3672⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5324,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u36 Z1820 36),Z6316,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2744 u54 54),Z7801,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4851 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5502 u63 63) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,(R u121 Z3048 121)⟩,⟨⟨Z473,Z4975,Z473,Z473⟩,⟨(R u28 Z1349 28),(R (R Z5749 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2346,Z6933,Z2346,Z2346⟩,Z3455⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1611 28),Z6052,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2640,Z7492,Z2640,Z2640⟩,Z3750⟩,⟨⟨(R u28 Z975 28),(R (R Z5351 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1885,Z6408,Z1885,Z1885⟩,Z2825,(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z4872 u12 12) u76 76),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1198,Z5547,Z1198,Z1198⟩,⟨Z2220,Z6815,Z2220,Z2220⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z519 u3 3),Z5049,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1399 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2427 u63 63),Z7031,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3525⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨(R u65 Z1692 65),Z6148,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z7605,Z2662,Z2662⟩,Z3803⟩,⟨⟨Z1000,Z5386,Z1000,Z1000⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6488,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1223,Z5598,Z1223,Z1223⟩,⟨Z2243,Z6863,Z2243,Z2243⟩,Z3326⟩,⟨⟨Z631,Z5105,Z631,Z631⟩,⟨Z1469,Z5864,Z1469,Z1469⟩,⟨(R u104 Z2489 104),Z7168,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3609⟩,⟨⟨Z892,Z5288,Z892,Z892⟩,⟨(R (R Z1759 u100 100) u114 114),Z6240,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u36 Z2683 36),Z7708,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3854⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5420,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u7 Z1992 7),Z6600,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2942 57),(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4824 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z5469,Z1106,Z1106⟩,⟨(R u121 Z2125 121),Z6712,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z421 65),Z4942,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1299 28),Z5648,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6894,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3413⟩,⟨⟨Z693,Z5193,Z693,Z693⟩,⟨Z1565,Z6008,Z1565,Z1565⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7375,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R u87 Z948 87),Z5330,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u36 Z1827 36),Z6336,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2766,Z7827,Z2766,Z2766⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5508 u63 63) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2185,Z6764,Z2185,Z2185⟩,Z3071⟩,⟨⟨Z485,Z4980,Z485,Z485⟩,⟨Z1379,(R (R Z5760 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2384 126),Z6952,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨Z762,Z5224,Z762,Z762⟩,⟨(R Z1630 u64 64),Z6076,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2645,Z7518,Z2645,Z2645⟩,Z3760⟩,⟨⟨(R u28 Z979 28),Z5368,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1895 u5 5),Z6428,(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R Z2848 u23 23),(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4876 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1203 u23 23),Z5562,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2225,Z6827,Z2225,Z2225⟩,(R u62 Z3183 62)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5055 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1407 28),(R (R Z5816 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7059,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3547⟩,⟨⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z6180,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7628,Z2666,Z2666⟩,Z3823⟩,⟨⟨Z1008,Z5393,Z1008,Z1008⟩,⟨(R u104 Z1952 104),Z6508,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u104 Z2907 104),(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4904,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1239 57),Z5606,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6868,Z2248,Z2248⟩,Z3341⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5122,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1495 u94 94),Z5869,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2498 104),Z7221,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3615⟩,⟨⟨Z904,(R (R Z5306 u63 63) u127 127),Z904,Z904⟩,⟨(R Z1763 u114 114),Z6260,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2710,Z7769,Z2710,Z2710⟩,Z3861⟩,⟨⟨(R u87 Z1053 87),Z5426,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u7 Z1997 7),Z6620,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2946 57),(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4829 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5477,Z1115,Z1115⟩,⟨Z2145,Z6718,Z2145,Z2145⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4951 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5652 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2310,Z6899,Z2310,Z2310⟩,Z3424⟩,⟨⟨(R Z704 u94 94),Z5198,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1579 u23 23) u63 63),Z6028,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2623,Z7440,Z2623,Z2623⟩,Z3715⟩,⟨⟨Z958,Z5338,Z958,Z958⟩,⟨(R u36 Z1834 36),Z6352,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2771,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4863 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5513,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,(R Z3118 u128 128)⟩,⟨⟨(R Z489 u76 76),Z4986,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1389 u92 92),(R (R Z5785 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2391 126),Z6978,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3503⟩,⟨⟨Z782,Z5230,Z782,Z782⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6104,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2649,Z7548,Z2649,Z2649⟩,Z3775⟩,⟨⟨(R u28 Z984 28),Z5373,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1905,Z6448,Z1905,Z1905⟩,Z2852,(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u87 Z1209 87),Z5569,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2235,Z6849,Z2235,Z2235⟩,(R u126 Z3207 126)⟩,⟨⟨Z602,(R (R Z5072 u63 63) u127 127),Z602,Z602⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5832,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2461,Z7084,Z2461,Z2461⟩,Z3570⟩,⟨⟨(R u65 Z845 65),(R (R Z5267 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u50 Z1720 50),Z6200,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u36 Z2672 36),Z7656,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3827⟩,⟨⟨(R Z1017 u92 92),(R (R Z5402 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z1961 104),Z6528,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u104 Z2916 104),(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4923,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),Z5612,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z2256 36),Z6880,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3355⟩,⟨⟨Z652,Z5148,Z652,Z652⟩,⟨(R u62 Z1504 62),Z5956,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2518 57),Z7257,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R Z913 u114 114),Z5310,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1773 36),Z6280,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2717 u100 100),Z7778,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3868⟩,⟨⟨(R Z1074 u69 69),Z5433,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z6644,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,(R u121 Z2953 121),(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4836 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R (R Z5487 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6747,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,Z4966,Z440,Z440⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5724 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2320 u46 46),Z6913,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3443⟩,⟨⟨(R u7 Z714 7),Z5206,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u87 Z1590 87),Z6036,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2631,Z7459,Z2631,Z2631⟩,Z3733⟩,⟨⟨Z971,Z5344,Z971,Z971⟩,⟨(R u36 Z1842 36),Z6380,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u126 Z2812 126),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5518,Z1193,Z1193⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5031,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1393,(R (R Z5795 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2402,Z7005,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5234 u63 63) u127 127),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u1 Z1663 1),Z6120,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z7586,Z2658,Z2658⟩,Z3782⟩,⟨⟨Z989,Z5378,Z989,Z989⟩,⟨(R (R Z1921 u69 69) u103 103),Z6468,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),Z290,Z290⟩,⟨(R u87 Z1215 87),(R (R Z5580 u63 63) u127 127),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2239,Z6857,Z2239,Z2239⟩,Z3320⟩,⟨⟨Z618,(R (R Z5087 u63 63) u127 127),Z618,Z618⟩,⟨Z1455,(R (R Z5837 u63 63) u127 127),Z1455,Z1455⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7145,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3585⟩,⟨⟨Z864,(R (R Z5276 u63 63) u127 127),Z864,Z864⟩,⟨(R u50 Z1729 50),Z6224,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u50 Z2679 50),Z7683,(R u50 Z2679 50),(R u50 Z2679 50)⟩,Z3833⟩,⟨⟨(R Z1021 u92 92),Z5415,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1968,Z6580,Z1968,Z1968⟩,(R Z2926 u128 128),(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4928,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z6885,Z2271,Z2271⟩,Z3375⟩,⟨⟨Z663,Z5157,Z663,Z663⟩,⟨(R u62 Z1513 62),Z5972,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 Z2550 121),Z7265,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩,⟨⟨Z917,Z5316,Z917,Z917⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6296,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2732,Z7792,Z2732,Z2732⟩,Z3876⟩,⟨⟨Z1079,Z5439,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2957 121),(R (R Z4811 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29086 ok29086)
