import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s29956 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483526696) (lf 90117) (lf 90117)) (node (lf 129204361715875) (lf 9150611993433217990732) (lf 129204361715875) (lf 129204361715875)) (node (lf 122610245001371) (lf 999910174930747466) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 918828891648401540) (lf 102266795638824) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512784544503480342) (lf 9371981942711529554020) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 135805726941351) (lf 3375461)) (node (node (lf 100615582834835) (lf 1035945573582946390) (lf 100615582834835) (lf 100615582834835)) (node (lf 14295867587) (lf 5682272791614206427148) (lf 14295867587) (lf 14295867587)) (lf 62129856913489) (lf 123154362794024)) (node (node (lf 88521156264080) (lf 126458467762266) (lf 88521156264080) (lf 88521156264080)) (node (lf 12396716465226540220432) (lf 101165405372442) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17114587327) (lf 1080983764853276683))) (node (node (node (lf 1335431) (lf 14631010394) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 8486511196778003169364) (lf 1433647) (lf 1433647)) (lf 123710025195727) (lf 3309887)) (node (node (lf 1187857) (lf 981901273039798312) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 81370839941128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642281) (lf 3309935)) (node (node (lf 101715094462613) (lf 119858981978166) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821735768159698950) (lf 8191120057635816423436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1666396739890462770) (lf 15033491552)) (node (node (lf 15235113123) (lf 128658296356966) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 828759099465662500) (lf 14698569923) (lf 14698569923)) (lf 3293443) (lf 1008892088639291416))) (node (node (node (lf 1351813) (lf 981901277469032532) (lf 1351813) (lf 1351813)) (node (lf 12819226795) (lf 9150566962934502342742) (lf 12819226795) (lf 12819226795)) (lf 1843423) (lf 3391821)) (node (node (lf 1543675923) (lf 1035953265466703912) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454634) (lf 792723697592205320) (lf 104466155454634) (lf 104466155454634)) (lf 62129856929895) (lf 3506553)) (node (node (lf 120409073885339) (lf 16107651184) (lf 120409073885339) (lf 120409073885339)) (node (lf 129207314768067) (lf 828744804740546580) (lf 129207314768067) (lf 129207314768067)) (lf 7986798679) (lf 1008906381149601846)) (node (node (lf 88859811084653856798556166) (lf 8486457137089800208438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134423) (lf 999890383050162214) (lf 14430134423) (lf 14430134423)) (lf 3260685) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 117659287601192) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 8855446081551400173658) (lf 131953275011216) (lf 131953275011216)) (lf 15772442787) (lf 3490135)) (node (node (lf 86321931657363) (lf 15302230116) (lf 86321931657363) (lf 86321931657363)) (node (lf 1144019321196298414) (lf 104460584468488) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 140203907735783) (lf 954846692946640920)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (node (lf 5436465223) (lf 7010483406417541988374) (lf 5436465223) (lf 5436465223)) (lf 206716307161192) (lf 1144026463994478603)) (node (node (lf 57727649128487) (lf 1080989267377651812) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101239449) (lf 104465953325118) (lf 15101239449) (lf 15101239449)) (lf 3522841) (lf 8486421091800106762264)))) (node (node (node (node (lf 155659) (lf 125354795368488) (lf 155659) (lf 155659)) (node (lf 1053937981860438178) (lf 9371981929517390020684) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 122060489179290) (lf 3162411)) (node (node (lf 385035) (lf 1008906378532012072) (lf 385035) (lf 385035)) (node (lf 135802505339063) (lf 9371999958209550696550) (lf 135802505339063) (lf 135802505339063)) (lf 135255434215590) (lf 3506533)) (node (node (lf 963853893275631750) (lf 1053962171115716698) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1679493) (lf 7010456379322219577356) (lf 1679493) (lf 1679493)) (lf 1657386792662138960) (lf 100067101294603)) (node (node (lf 1335331) (lf 139652607492186) (lf 1335331) (lf 1335331)) (node (lf 6107603027) (lf 6494001599448057430048) (lf 6107603027) (lf 6107603027)) (lf 140203773386943) (lf 1080987063388209163))) (node (node (node (lf 1597603) (lf 15704752234) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 8634112170965712289876) (lf 7449485359) (lf 7449485359)) (lf 140202699612367) (lf 3522881)) (node (node (lf 5435957261) (lf 1144030862041055272) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 792716001010696200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545429098538) (lf 3441009)) (node (node (lf 12416393367) (lf 128655075131446) (lf 12416393367) (lf 12416393367)) (node (lf 99739700883462732043010058) (lf 101164465651724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859795) (lf 15435874315)) (node (node (lf 125905692565667) (lf 131957099724906) (lf 125905692565667) (lf 125905692565667)) (node (lf 22817710162) (lf 828755801064947750) (lf 22817710162) (lf 22817710162)) (lf 3482023) (lf 1144000077460652056))) (node (node (node (lf 581639) (lf 1026943870812586080) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 9150593984532266614870) (lf 16040583343) (lf 16040583343)) (lf 1859683) (lf 3211601)) (node (node (lf 10134659219) (lf 1080990361923141672) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 101166210138120) (lf 855786745484361882) (lf 855786745484361882)) (lf 69826572574767) (lf 3416479)) (node (node (lf 119859250954395) (lf 117661435084876) (lf 119859250954395) (lf 119859250954395)) (node (lf 1053962173263995074) (lf 828750302298767380) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16712130791) (lf 1080963975187660854)) (node (node (lf 100617059360931) (lf 9371909859828724056118) (lf 100617059360931) (lf 100617059360931)) (node (lf 122609976631447) (lf 101166479114282) (lf 122609976631447) (lf 122609976631447)) (lf 3211535) (lf 117657945423896))) (node (node (node (lf 1207006482650996746) (lf 1523752) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12282388643) (lf 9371972930014716657754) (lf 12282388643) (lf 12282388643)) (lf 195719848542244) (lf 3473755)) (node (node (lf 117108525670533) (lf 16644407416) (lf 117108525670533) (lf 117108525670533)) (node (lf 401441) (lf 6051198665889813790732) (lf 401441) (lf 401441)) (lf 131407411994831) (lf 1035911486239457304)) (node (node (lf 4228112411) (lf 136353669906516) (lf 4228112411) (lf 4228112411)) (node (lf 6375989323) (lf 8781370837496880168982) (lf 6375989323) (lf 6375989323)) (lf 16712130745) (lf 1035944471588290644)) (node (node (lf 57727112224777) (lf 8412670172889455689804) (lf 57727112224777) (lf 57727112224777)) (node (lf 2040033) (lf 122058139484230) (lf 2040033) (lf 2040033)) (lf 3277083) (lf 8855401009271242670104)))) (node (node (node (node (lf 548883) (lf 139648446742568) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 9372062994310682837068) (lf 97318390292645) (lf 97318390292645)) (lf 53332690034775) (lf 3326251)) (node (node (lf 81605370723245044590002182) (lf 116560715481128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 666609712007053320) (lf 105015642841255) (lf 105015642841255)) (lf 66527500755045) (lf 3359083)) (node (node (lf 1253401) (lf 1053968768185483366) (lf 1253401) (lf 1253401)) (node (lf 15369674957) (lf 8781343810401557757964) (lf 15369674957) (lf 15369674957)) (lf 16175194289) (lf 1523723)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (node (lf 6107586579) (lf 855785095008075808) (lf 6107586579) (lf 6107586579)) (lf 2089185) (lf 1144039658134208523))) (node (node (node (lf 1409359877) (lf 1026920781068402742) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 8855491114249139077204) (lf 4228243495) (lf 4228243495)) (lf 1144037465621446862) (lf 3227975)) (node (node (lf 3288604689) (lf 1080981565829988392) (lf 3288604689) (lf 3288604689)) (node (lf 136351858475160) (lf 747685501624123400) (lf 136351858475160) (lf 136351858475160)) (lf 131407411962027) (lf 3391859)) (node (node (lf 12416458905) (lf 13691732044) (lf 12416458905) (lf 12416458905)) (node (lf 120410416455883) (lf 909804095509413900) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 16643981319)) (node (node (lf 1026915284114751620) (lf 139654083887216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 22817710100) (lf 855785095410728998) (lf 22817710100) (lf 22817710100)) (lf 3211529) (lf 954846689523728408))) (node (node (node (lf 79790579942186610048679940) (lf 1035953269090599012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583703081) (lf 9150621006130030886998) (lf 7583703081) (lf 7583703081)) (lf 15504023779) (lf 3375445)) (node (node (lf 10403111059) (lf 1144050653250650152) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309487) (lf 855780690384781320) (lf 105015911309487) (lf 105015911309487)) (lf 110621361578709332567834702) (lf 3441023)) (node (node (lf 86322065875085) (lf 126457528238156) (lf 86322065875085) (lf 86322065875085)) (node (lf 182524299550794) (lf 828759098391920660) (lf 182524299550794) (lf 182524299550794)) (lf 17114783959) (lf 119859250413579)) (node (node (lf 1035923583015338118) (lf 9371972910223507357750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761493) (lf 855785096081817648) (lf 1761493) (lf 1761493)) (lf 3326223) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 14630469672) (lf 112710479126669) (lf 112710479126669)) (node (lf 837769598262853778) (lf 9372063002007264231514) (lf 837769598262853778) (lf 837769598262853778)) (lf 1892455) (lf 3277151)) (node (node (lf 1237015) (lf 1053942379906416694) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 828743704692031500) (lf 1663171) (lf 1663171)) (lf 140203773452495) (lf 1278087)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (node (lf 14966972619) (lf 855785094336987158) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640414) (lf 1026938369496236043)) (node (node (lf 1342097980609806346) (lf 8634040108973627719756) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1794139) (lf 111063023288394) (lf 1794139) (lf 1794139)) (lf 3244321) (lf 9371927857734559154200)))) (node (node (node (node (lf 1204357) (lf 1523868) (lf 1204357) (lf 1204357)) (node (lf 96768634470564) (lf 8634040113371674230868) (lf 96768634470564) (lf 96768634470564)) (lf 105784551419033653416149022) (lf 3326257)) (node (node (lf 1433735) (lf 131953878499368) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 792714901499052040) (lf 135802505322663) (lf 135802505322663)) (lf 66527500754985) (lf 3506539)) (node (node (lf 18143619751945) (lf 12483739702) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276964814980) (lf 8191102043237306908684) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 974899) (lf 14362402902)) (node (node (lf 11476983971) (lf 128658162139236) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 1071957877122252832) (lf 14295916691) (lf 14295916691)) (lf 139654621692128) (lf 85772107841560))) (node (node (node (lf 11074117765) (lf 136351925371000) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 9372062998708729348180) (lf 11879702695) (lf 11879702695)) (lf 193520556818512) (lf 3162443)) (node (node (lf 11879456909) (lf 1144034160575987752) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276715) (lf 87965628104712) (lf 105015911276715) (lf 105015911276715)) (lf 130857656139946) (lf 3408249)) (node (node (lf 1270064574955216906) (lf 15033909344) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 129207314784459) (lf 909804097522712588) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447) (lf 17046683659)) (node (node (lf 30239321546787) (lf 1026922981836488758) (lf 30239321546787) (lf 30239321546787)) (node (lf 1761367) (lf 999900283486847014) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 1026904284635398168))) (node (node (node (lf 106507) (lf 1144040759659315302) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 9372026971011221946454) (lf 97318457409680) (lf 97318457409680)) (lf 15772475619) (lf 3490133)) (node (node (lf 14161240211) (lf 14228488276) (lf 14161240211) (lf 14161240211)) (node (lf 105015844192430) (lf 12348686344) (lf 105015844192430) (lf 105015844192430)) (lf 132507192090855) (lf 83571943735320)) (node (node (lf 87971467575436) (lf 139651667968076) (lf 87971467575436) (lf 87971467575436)) (node (lf 13758980237) (lf 999900282278887444) (lf 13758980237) (lf 13758980237)) (lf 16577650871) (lf 981896874993221643)) (node (node (lf 26940786663461) (lf 1144030866067931220) (lf 26940786663461) (lf 26940786663461)) (node (lf 2040023) (lf 855780693203468336) (lf 2040023) (lf 2040023)) (lf 3277079) (lf 139648178307096))) (node (node (node (lf 112711552835717) (lf 15704342568) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437260579116744491030) (lf 9372026976508780085344) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 61029808136231) (lf 3408225)) (node (node (lf 47832447049751) (lf 963886880033259604) (lf 47832447049751) (lf 47832447049751)) (node (lf 15235375299) (lf 666609716033650700) (lf 15235375299) (lf 15235375299)) (lf 9372026984762365821102) (lf 100059182333963)) (node (node (lf 88521223381137) (lf 136353804124246) (lf 88521223381137) (lf 88521223381137)) (node (lf 62127843434573) (lf 1071957876451164182) (lf 62127843434573) (lf 62127843434573)) (lf 17114783983) (lf 1144031961552699403)) (node (node (lf 129204361732267) (lf 8855446073854818779212) (lf 129204361732267) (lf 129204361732267)) (node (lf 1558297154224209946) (lf 1071978769453793374) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407) (lf 9371999915328597213208))))) (node (node (node (node (node (lf 155653) (lf 116558702215208) (lf 155653) (lf 155653)) (node (lf 129205167055019) (lf 9371972922318135263308) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410684874907) (lf 1071978764487688286) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 253969) (lf 954863182198259752) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 8855491123045232099428) (lf 101717107957927) (lf 101717107957927)) (lf 135255904018658) (lf 3391845)) (node (node (lf 118209782161559) (lf 1080981569856733270) (lf 118209782161559) (lf 118209782161559)) (node (lf 15369609411) (lf 7453160222693544607756) (lf 15369609411) (lf 15369609411)) (lf 62129856913457) (lf 126452897726504)) (node (node (lf 123156108116120) (lf 128657491050586) (lf 123156108116120) (lf 123156108116120)) (node (lf 12396716473473078771728) (lf 909811792493494298) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140204310388959) (lf 1144034160575987723))) (node (node (node (lf 1597575) (lf 15033663584) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 8634103163766457532500) (lf 3288719403) (lf 3288719403)) (lf 140202833862871) (lf 3350935)) (node (node (lf 1140957193) (lf 1008922871206674472) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 720658405899026440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925227) (lf 3342703)) (node (node (lf 10268893333) (lf 123157516910646) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 8781415867995595816972) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 15301927012)) (node (node (lf 8338730055520019054755) (lf 131956831289446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569875) (lf 792723701350400036) (lf 14698569875) (lf 14698569875)) (lf 3318163) (lf 1026906487148806168))) (node (node (node (lf 73735) (lf 981902376980660310) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 8412724221582542372950) (lf 16040452267) (lf 16040452267)) (lf 15101321377) (lf 3457357)) (node (node (lf 1812111379) (lf 1080989262411497512) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454618) (lf 101166075904008) (lf 104466155454618) (lf 104466155454618)) (lf 69826572574827) (lf 3539321)) (node (node (lf 120409073868947) (lf 16644522104) (lf 120409073868947) (lf 120409073868947)) (node (lf 981897982156300482) (lf 8191029990041315360788) (lf 981897982156300482) (lf 981897982156300482)) (lf 7986798647) (lf 1008906378532012043)) (node (node (lf 88859811120682653817520134) (lf 9371900852629469298742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16577716439) (lf 999890383721447462) (lf 16577716439) (lf 16577716439)) (lf 3293453) (lf 12483493912))) (node (node (node (lf 1206973497100812292) (lf 119858310889512) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 9150593986731289870426) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 3359067)) (node (node (lf 117108525670547) (lf 15436447846) (lf 117108525670547) (lf 117108525670547)) (node (lf 516145) (lf 5534689831825006821388) (lf 516145) (lf 516145)) (lf 132507192058063) (lf 963853892201398296)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (node (lf 6376005711) (lf 720658408449245206) (lf 6376005711) (lf 6376005711)) (lf 25233924214) (lf 963886877550231636)) (node (node (lf 57727112241161) (lf 1144039662160953444) (lf 57727112241161) (lf 57727112241161)) (node (lf 2040021) (lf 999903583229689918) (lf 2040021) (lf 2040021)) (lf 3162395) (lf 8043744270026546003992)))) (node (node (node (node (lf 286731) (lf 126454307012648) (lf 286731) (lf 286731)) (node (lf 1053944579064430763) (lf 9371999943915899535436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410617757850) (lf 3195179)) (node (node (lf 385031) (lf 1026920777309929512) (lf 385031) (lf 385031)) (node (lf 101717107859607) (lf 9150666050922397696102) (lf 101717107859607) (lf 101717107859607)) (lf 135255904018598) (lf 3359079)) (node (node (lf 7896026202252887867526) (lf 1080983768879988826) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1876181) (lf 693631313126834188) (lf 1876181) (lf 1876181)) (lf 1657386792662138928) (lf 12214919222)) (node (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (node (lf 5704933443) (lf 828753601639006240) (lf 5704933443) (lf 5704933443)) (lf 1148553160883421374) (lf 1144037459110920203))) (node (node (node (lf 873787397950718084) (lf 16107405424) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154468903) (lf 8855473099850629562452) (lf 3154468903) (lf 3154468903)) (lf 1008928926708973774) (lf 3547567)) (node (node (lf 2214731785) (lf 981902372551442472) (lf 2214731785) (lf 2214731785)) (node (lf 136901614297241) (lf 101165136265224) (lf 136901614297241) (lf 136901614297241)) (lf 1630363545428901930) (lf 3457393)) (node (node (lf 101715631349909) (lf 131953610063926) (lf 101715631349909) (lf 101715631349909)) (node (lf 99740291179273090748661770) (lf 999900281742016524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763) (lf 15704342535)) (node (node (lf 125905692565637) (lf 136355146301546) (lf 125905692565637) (lf 125905692565637)) (node (lf 186922681647124) (lf 828759099599880230) (lf 186922681647124) (lf 186922681647124)) (lf 3514795) (lf 10200875032))) (node (node (node (lf 1237127) (lf 1035951070067343456) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 8486529212276024311894) (lf 1450033) (lf 1450033)) (lf 6913040483) (lf 3244369)) (node (node (lf 10403094675) (lf 1117019159478976552) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 855775192826560520) (lf 1564735) (lf 1564735)) (lf 69826438324327) (lf 3359103)) (node (node (lf 119859250946194) (lf 119860458373196) (lf 119859250946194) (lf 119859250946194)) (node (lf 1053962173398212802) (lf 8191075026037589147668) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130775) (lf 1080963973643681803)) (node (node (lf 127005875298467) (lf 8412697182392592056374) (lf 127005875298467) (lf 127005875298467)) (node (lf 135804653068439) (lf 8191264189316566958122) (lf 135804653068439) (lf 135804653068439)) (lf 3244303) (lf 119856968712216))) (node (node (node (lf 95117487743109) (lf 13690830888) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 9371981937213971415130) (lf 12282388627) (lf 12282388627)) (lf 195720049893412) (lf 3490139)) (node (node (lf 954848893111279762) (lf 17047060606) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 175926021586976) (lf 6124985642184786214924) (lf 175926021586976) (lf 175926021586976)) (lf 131407411994799) (lf 1053925884748972056)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (node (lf 6375989319) (lf 828753600967917590) (lf 6375989319) (lf 6375989319)) (lf 2039993) (lf 1144030862041055243)) (node (node (lf 57727649128457) (lf 9150539935839179931724) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843353) (lf 12348883014) (lf 1843353) (lf 1843353)) (lf 3293467) (lf 9371909843336049639448)))) (node (node (node (node (lf 548899) (lf 1409180) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 8043744303011894837332) (lf 97318390292621) (lf 97318390292621)) (lf 69825498701915) (lf 3178801)) (node (node (lf 1187975) (lf 117660227125288) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 909804095508938760) (lf 105015642841239) (lf 105015642841239)) (lf 57731273498665) (lf 3391851)) (node (node (lf 18143619768341) (lf 1080992564973011050) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295867525) (lf 7453205258689818394636) (lf 14295867525) (lf 14295867525)) (lf 16175186096) (lf 13690830859)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (node (lf 14430150867) (lf 101165807829024) (lf 14430150867) (lf 14430150867)) (lf 2040049) (lf 1080992560946429963))) (node (node (node (lf 2483101701) (lf 119859250954330) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 9150639019429028773972) (lf 7449468967) (lf 7449468967)) (lf 1144036915530088654) (lf 3260743)) (node (node (lf 5436088337) (lf 1144031961552699432) (lf 5436088337) (lf 5436088337)) (node (lf 136351858475160) (lf 792721498568917000) (lf 136351858475160) (lf 136351858475160)) (lf 131407411765419) (lf 3424627)) (node (node (lf 828750302635278484) (lf 14228602964) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 129206509478091) (lf 999876089399001100) (lf 129206509478091) (lf 129206509478091)) (lf 8523817079) (lf 16644104312)) (node (node (lf 125355399856260) (lf 139654620758136) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916693) (lf 101166210400294) (lf 14295916693) (lf 14295916693)) (lf 3227913) (lf 963853888912687128))) (node (node (node (lf 9739988966106397196292) (lf 1144039660147687524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795094032) (lf 9371981935014948159574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15772459235) (lf 3391829)) (node (node (lf 12013723795) (lf 12215222326) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866551) (lf 96764002959368) (lf 140200551866551) (lf 140200551866551)) (lf 110620845065368920025317422) (lf 3473791)) (node (node (lf 88521223348365) (lf 128656551526476) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104460) (lf 792714905257377812) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17114783927) (lf 125356808634379)) (node (node (lf 1035927981061849222) (lf 9371981917422762115126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16711868629) (lf 101166881488944) (lf 16711868629) (lf 16711868629)) (lf 3195157) (lf 128653061865496))) (node (node (node (lf 112711552868493) (lf 15033172008) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 8486529217773582450784) (lf 1499191) (lf 1499191)) (lf 61029942616135) (lf 3318163)) (node (node (lf 30238650343447) (lf 119859251085402) (lf 30238650343447) (lf 30238650343447)) (node (lf 1728707) (lf 7010429357724455305228) (lf 1728707) (lf 1728707)) (lf 9372026984762366017742) (lf 1277963)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (node (lf 16040714443) (lf 101165136740374) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640382) (lf 1035945571099918422)) (node (node (lf 10994736874783047434250) (lf 8855401037858544992332) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232909840411) (lf 122058139484240) (lf 52232909840411) (lf 52232909840411)) (lf 3277089) (lf 8486511163792654336024)))) (node (node (node (node (lf 1335429) (lf 13691486284) (lf 1335429) (lf 1335429)) (node (lf 96768634470540) (lf 8855401042256591503444) (lf 96768634470540) (lf 96768634470540)) (lf 105785658228184424664121374) (lf 3309875)) (node (node (lf 1695879) (lf 139650460008488) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 101165002031112) (lf 135802505322647) (lf 135802505322647)) (lf 66528037642341) (lf 3162479)) (node (node (lf 1261025489527685140) (lf 112162400469046) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12027664488512300269574) (lf 828755799320117260) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 811091) (lf 14362001419)) (node (node (lf 12013854883) (lf 131956697071716) (lf 12013854883) (lf 12013854883)) (node (lf 14698602707) (lf 6494001601647080685604) (lf 14698602707) (lf 14698602707)) (lf 3187075) (lf 10470227992))) (node (node (node (lf 1155205) (lf 1053954473460580428) (lf 1155205) (lf 1155205)) (node (lf 12819243183) (lf 8412697199984778100822) (lf 12819243183) (lf 12819243183)) (lf 193520556818464) (lf 3195211)) (node (node (lf 11879587985) (lf 1026943867054456872) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276699) (lf 999887084514967560) (lf 105015911276699) (lf 105015911276699)) (lf 130857655943338) (lf 3424633)) (node (node (lf 10404368998033136959498) (lf 15302344804) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 120410416439491) (lf 8781559983183671934988) (lf 120410416439491) (lf 120410416439491)) (lf 8523800679) (lf 918834384642424843)) (node (node (lf 56628540153895) (lf 1035930181091246134) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641372183) (lf 101166210678822) (lf 52232641372183) (lf 52232641372183)) (lf 3178765) (lf 1035911484024356888))) (node (node (node (lf 221195) (lf 1144050655263965304) (lf 221195) (lf 221195)) (node (lf 131953275027628) (lf 9372062999808240975958) (lf 131953275027628) (lf 131953275027628)) (lf 15504007363) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 14362706006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796044470) (lf 122058139484168) (lf 139650796044470) (lf 139650796044470)) (lf 140203907735787) (lf 10201653272)) (node (node (lf 86321998758028) (lf 117661971955796) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758972044) (lf 101165002719252) (lf 13758972044) (lf 13758972044)) (lf 9372063017957162926262) (lf 1008918473160097803)) (node (node (lf 22542605918217) (lf 1026938375267713110) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761433) (lf 999895881279586352) (lf 1761433) (lf 1761433)) (lf 3293463) (lf 837769596450029592))) (node (node (node (lf 112711552966797) (lf 16107044904) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 9372063005305799114848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 108203214782563847118798918) (lf 3440993)) (node (node (lf 84022336846697872777953286) (lf 1080980470345105492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1679555) (lf 8191020978444014092300) (lf 1679555) (lf 1679555)) (lf 9372026984762097385646) (lf 116553870016519)) (node (node (lf 123705863938201) (lf 139652339056726) (lf 123705863938201) (lf 123705863938201)) (node (lf 62128917192781) (lf 828753601236353050) (lf 62128917192781) (lf 62128917192781)) (lf 17114783935) (lf 1008926169741606923)) (node (node (lf 102815948431523) (lf 9150593979034708475980) (lf 102815948431523) (lf 102815948431523)) (node (lf 1558295504352788506) (lf 130854232637544) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559) (lf 11544002600))))) (node (node (node (node (node (lf 286725) (lf 117658213859368) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 8855473095452583051340) (lf 129205167022243) (lf 129205167022243)) (lf 122060489244874) (lf 3408169)) (node (node (lf 385041) (lf 963870381587218472) (lf 385041) (lf 385041)) (node (lf 105015777091751) (lf 9150666049822886068324) (lf 105015777091751) (lf 105015777091751)) (lf 1108016365720846502) (lf 3424613)) (node (node (lf 118209782145171) (lf 1144031964640034902) (lf 118209782145171) (lf 118209782145171)) (node (lf 1745101) (lf 6272586616372495335436) (lf 1745101) (lf 1745101)) (lf 62129856716849) (lf 1409159)) (node (node (lf 123156108116112) (lf 131956025983066) (lf 123156108116112) (lf 123156108116112)) (node (lf 1728595) (lf 84669375315994) (lf 1728595) (lf 1728595)) (lf 140204310388927) (lf 1035951068658057312))) (node (node (node (lf 1335443) (lf 15302099044) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 8855464092651374805076) (lf 3288719399) (lf 3288719399)) (lf 122610245099727) (lf 3408193)) (node (node (lf 2214731789) (lf 1035944469373550632) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 738672804676943880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61030076604459) (lf 3375473)) (node (node (lf 101715631349911) (lf 125356540198966) (lf 101715631349911) (lf 101715631349911)) (node (lf 58829979623499) (lf 855785093665898508) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 15301640203)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (node (lf 8043744303020015894674) (lf 855785095276511268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3350935) (lf 1035913686403563544))) (node (node (node (lf 188423) (lf 1008923974744932438) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 8486511197877514797142) (lf 12819226791) (lf 12819226791)) (lf 15101321377) (lf 3490125)) (node (node (lf 1812127763) (lf 1117018059967332392) (lf 1812127763) (lf 1812127763)) (node (lf 104466155389082) (lf 90166933094408) (lf 104466155389082) (lf 104466155389082)) (lf 69826572574823) (lf 3187075)) (node (node (lf 102265051635858) (lf 17047175294) (lf 102265051635858) (lf 102265051635858)) (node (lf 1053955576194228418) (lf 675621314945531924) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7986667575) (lf 1035927978913873974)) (node (node (lf 88859811120685952419553286) (lf 8855401025763917086774) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14967038103) (lf 8781650069469870669862) (lf 14967038103) (lf 14967038103)) (lf 3326221) (lf 112160387203096))) (node (node (node (lf 9887797105876965343236) (lf 136350985551912) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1378131176212152338) (lf 8486529214475047567450) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 195720049893474) (lf 3391835)) (node (node (lf 86321931657349) (lf 15704883306) (lf 86321931657349) (lf 86321931657349)) (node (lf 516129) (lf 5682263784414951669772) (lf 516129) (lf 516129)) (lf 132507192058031) (lf 981868290710913048)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (node (lf 7449747535) (lf 8191075027137100775446) (lf 7449747535) (lf 7449747535)) (lf 25233924200) (lf 1008922873824018516)) (node (node (lf 26940786647049) (lf 1144040761672581222) (lf 26940786647049) (lf 26940786647049)) (node (lf 1745049) (lf 104465953521726) (lf 1745049) (lf 1745049)) (lf 3195163) (lf 8265105198911463276568)))) (node (node (node (node (lf 548875) (lf 131951865233448) (lf 548875) (lf 548875)) (node (lf 1053944578930204834) (lf 9150666036628746534988) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 999919527894007962) (lf 3244331)) (node (node (lf 385055) (lf 1035927976698888232) (lf 385055) (lf 385055)) (node (lf 135802102669479) (lf 9372063008604333998182) (lf 135802102669479) (lf 135802102669479)) (lf 1108016365720846502) (lf 3424615)) (node (node (lf 963870386017198214) (lf 1026943871886327904) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1745029) (lf 7453178237092054122508) (lf 1745029) (lf 1745029)) (lf 1657386792661942320) (lf 12214255627)) (node (node (lf 2885984291) (lf 126458870415456) (lf 2885984291) (lf 2885984291)) (node (lf 5704933395) (lf 747685506053357600) (lf 5704933395) (lf 5704933395)) (lf 2089209) (lf 1053967664244621323))) (node (node (node (lf 1089541) (lf 16644276344) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 9150621005030519259220) (lf 4228243499) (lf 4228243499)) (lf 1144037465621479638) (lf 3162439)) (node (node (lf 3288473609) (lf 1026938369496236072) (lf 3288473609) (lf 3288473609)) (node (lf 12416630936) (lf 999881586956746760) (lf 12416630936) (lf 12416630936)) (lf 1630361895557480490) (lf 3482023)) (node (node (lf 10805780629) (lf 136351656640566) (lf 10805780629) (lf 10805780629)) (node (lf 99740291233317385788735498) (lf 101164465848332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691) (lf 15704342539)) (node (node (lf 94569074278532) (lf 139653681234026) (lf 94569074278532) (lf 94569074278532)) (node (lf 186922681647124) (lf 7010555472807673069606) (lf 186922681647124) (lf 186922681647124)) (lf 3383707) (lf 819738698689347608))) (node (node (node (lf 1368199) (lf 1080987066341130336) (lf 1368199) (lf 1368199)) (node (lf 62125695688745) (lf 8634103164865969160278) (lf 62125695688745) (lf 62125695688745)) (lf 7181475939) (lf 3260753)) (node (node (lf 12013707411) (lf 1144040757645852712) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 91266444738568) (lf 8523341879) (lf 8523341879)) (lf 61030076833839) (lf 3383707)) (node (node (lf 88521223397525) (lf 123158993305676) (lf 88521223397525) (lf 88521223397525)) (node (lf 1679437) (lf 720657311219318804) (lf 1679437) (lf 1679437)) (lf 16712130743) (lf 1144014369366392843)) (node (node (lf 127005875364007) (lf 8412724203990356328502) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108007568553951382) (lf 909820590197129258) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260687) (lf 123155503644696))) (node (node (node (lf 112709673787525) (lf 14227767336) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824099) (lf 9150666044325327929434) (lf 12550824099) (lf 12550824099)) (lf 15369789605) (lf 3162463)) (node (node (lf 954846693886673028) (lf 102266796605494) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 140203773485263) (lf 1143997877296545816)) (node (node (lf 4228112407) (lf 119861129461846) (lf 4228112407) (lf 4228112407)) (node (lf 7449731143) (lf 828759098526138390) (lf 7449731143) (lf 7449731143)) (lf 2089087) (lf 1008923973335646294)) (node (node (lf 10920940892388331929636) (lf 8265105227498765598796) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 2039961) (lf 130854232637510) (lf 2039961) (lf 2039961)) (lf 3326235) (lf 8265123213309972791320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952939335792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8265105231896812109908) (lf 95119232770189) (lf 95119232770189)) (lf 69825498701911) (lf 3244337)) (node (node (lf 1433745) (lf 119859250413608) (lf 1433745) (lf 1433745)) (node (lf 100617327796375) (lf 720657306387382280) (lf 100617327796375) (lf 100617327796375)) (lf 66528037642343) (lf 3441003)) (node (node (lf 13745439023113) (lf 1117021361992040554) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369609349) (lf 828753600296828940) (lf 15369609349) (lf 15369609349)) (lf 974947) (lf 14228185172)) (node (node (lf 12013838499) (lf 139653010145376) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 999900283084193824) (lf 14698586323) (lf 14698586323)) (lf 2040033) (lf 1144042956669141003))) (node (node (node (lf 2483200005) (lf 125356809093220) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 9371999948313946046548) (lf 7449600047) (lf 7449600047)) (lf 1843297) (lf 3293511)) (node (node (lf 5436219409) (lf 1026940568519524392) (lf 5436219409) (lf 5436219409)) (node (lf 136351858475160) (lf 101165807435784) (lf 136351858475160) (lf 136351858475160)) (lf 129207851638955) (lf 3252619)) (node (node (lf 1269787) (lf 14362820694) (lf 1269787) (lf 1269787)) (node (lf 120410282221763) (lf 909804095912099852) (lf 120410282221763) (lf 120410282221763)) (lf 8121147495) (lf 16643981323)) (node (node (lf 125355869642884) (lf 954865387798429750) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916693) (lf 909828290939273254) (lf 14295916693) (lf 14295916693)) (lf 3260681) (lf 981868287690604568))) (node (node (node (lf 9740061023700435124228) (lf 1080990364876013670) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132503030849709) (lf 9150639020528540401750) (lf 132503030849709) (lf 132503030849709)) (lf 15369789635) (lf 3424597)) (node (node (lf 14161207443) (lf 1523884) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866543) (lf 104465953177608) (lf 140200551866543) (lf 140200551866543)) (lf 110621361578709332299202606) (lf 3506559)) (node (node (lf 720662262378037388) (lf 131955086458956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495239061920104460) (lf 855785094202769428) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16577781975) (lf 128655343566859)) (node (node (lf 1035927981531652230) (lf 9372062982216054931510) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430150809) (lf 999900284157935664) (lf 14430150809) (lf 14430150809)) (lf 3162391) (lf 131951596797976))) (node (node (node (lf 95118293049477) (lf 15301640232) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 9371972933313251541088) (lf 34638307581975) (lf 34638307581975)) (lf 61029942616103) (lf 3342687)) (node (node (lf 47830836387863) (lf 131953878990960) (lf 47830836387863) (lf 47830836387863)) (node (lf 1859779) (lf 666609715362562060) (lf 1859779) (lf 1859779)) (lf 9372026984762366017710) (lf 1105960)) (node (node (lf 6509830169) (lf 128657222615126) (lf 6509830169) (lf 6509830169)) (node (lf 16040845519) (lf 999900282413105174) (lf 16040845519) (lf 16040845519)) (lf 1720444884563509310) (lf 1053959967663112203)) (node (node (lf 10994736874783047434250) (lf 9150548943038434689100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1558297154224275530) (lf 12348883024) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326241) (lf 9371954879332323426328)))) (node (node (node (node (lf 1597573) (lf 14228357204) (lf 1597573) (lf 1597573)) (node (lf 95119165653132) (lf 8265123246295321624660) (lf 95119165653132) (lf 95119165653132)) (lf 105785658228184424395685918) (lf 3359031)) (node (node (lf 1695919) (lf 1053954470104891432) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 81368558239752) (lf 135801968320663) (lf 135801968320663)) (lf 62129454227497) (lf 3244399)) (node (node (lf 1261025489527668744) (lf 116560447045686) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12027736546106338197510) (lf 7010528436916257636364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 811059) (lf 14630838362)) (node (node (lf 15235080355) (lf 136354743648356) (lf 15235080355) (lf 15235080355)) (node (lf 14430134467) (lf 828753601907441700) (lf 14430134467) (lf 14430134467)) (lf 3227907) (lf 954848893110747160))) (node (node (node (lf 11074183301) (lf 1080976071224852556) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 8486484176279750525014) (lf 16040468655) (lf 16040468655)) (lf 1585320401457250336) (lf 3342667)) (node (node (lf 96767761850508) (lf 1035951066443415592) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015911211163) (lf 87967909806088) (lf 105015911211163) (lf 105015911211163)) (lf 129207784521898) (lf 3449251)) (node (node (lf 102814874558611) (lf 15436562534) (lf 102814874558611) (lf 102814874558611)) (node (lf 129206509461699) (lf 8781650055176219508748) (lf 129206509461699) (lf 129206509461699)) (lf 8523800663) (lf 963870384875814966)) (node (node (lf 56628540203047) (lf 1116994974384062518) (lf 56628540203047) (lf 56628540203047)) (node (lf 12618104422856248672278) (lf 1071957877524906022) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195149) (lf 1143997876691861528))) (node (node (node (lf 352267) (lf 1409064) (lf 352267) (lf 352267)) (node (lf 1080961229026328720) (lf 8412724223781565628506) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15504007331) (lf 3359063)) (node (node (lf 1220629) (lf 14631141466) (lf 1220629) (lf 1220629)) (node (lf 139650796044462) (lf 12348882952) (lf 139650796044462) (lf 139650796044462)) (lf 132507192090831) (lf 819738704125280280)) (node (node (lf 87971467526284) (lf 119860995244116) (lf 87971467526284) (lf 87971467526284)) (node (lf 1695823) (lf 6125039690877872898070) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 1053954470104891403)) (node (node (lf 57727112241189) (lf 1144031965579558998) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711868569) (lf 104465953243198) (lf 16711868569) (lf 16711868569)) (lf 3326231) (lf 1035930179077980184))) (node (node (node (lf 774704907479523460) (lf 16643981352) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11437512784544503578646) (lf 8855473108646722584676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 108203214782563847118798886) (lf 3490145)) (node (node (lf 84023517438318590189256710) (lf 1144030865128407124) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1745091) (lf 666609717644263436) (lf 1745091) (lf 1745091)) (lf 9372022478413690945710) (lf 116557292929064)) (node (node (lf 123705863938193) (lf 123159932829786) (lf 123705863938193) (lf 123705863938193)) (node (lf 62127843418129) (lf 765696604417376282) (lf 62127843418129) (lf 62127843418129)) (lf 17114718431) (lf 1026940568519524363)) (node (node (lf 129204227498147) (lf 8486529206778466173004) (lf 129204227498147) (lf 129204227498147)) (node (lf 12765570287405265141786) (lf 122052770775110) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943) (lf 1277992))))) (node (node (node (node (node (lf 548869) (lf 123155772080168) (lf 548869) (lf 548869)) (node (lf 837765199746654370) (lf 9150621000632472748108) (lf 837765199746654370) (lf 837765199746654370)) (lf 122060489244826) (lf 3457321)) (node (node (lf 253963) (lf 981884780365135912) (lf 253963) (lf 253963)) (node (lf 105015777091735) (lf 9372026978707803340900) (lf 105015777091735) (lf 105015777091735)) (lf 130857387704486) (lf 3457381)) (node (node (lf 819738705199775878) (lf 1026940573351444570) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1876173) (lf 828747003226963980) (lf 1876173) (lf 1876173)) (lf 62129454063665) (lf 1409035)) (node (node (lf 123156108083344) (lf 136354072559706) (lf 123156108083344) (lf 123156108083344)) (node (lf 5839167571) (lf 1071941381092147226) (lf 5839167571) (lf 5839167571)) (lf 140204310257855) (lf 1053965465221333003))) (node (node (node (lf 1597587) (lf 15436316774) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 9371972926716181774420) (lf 4228259887) (lf 4228259887)) (lf 140202699612375) (lf 3440961)) (node (node (lf 3288473613) (lf 1053958868151468072) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 747680004065902600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630363545429098570) (lf 3408241)) (node (node (lf 10805780631) (lf 126456051843126) (lf 10805780631) (lf 10805780631)) (node (lf 58829979639883) (lf 909828289194442764) (lf 58829979639883) (lf 58829979639883)) (lf 2023603) (lf 15436144742)) (node (node (lf 10773348921001831055364) (lf 139653412798566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1744981) (lf 101166076461092) (lf 1744981) (lf 1744981)) (lf 3449251) (lf 1080949682677350424))) (node (node (node (lf 319495) (lf 1026938373254447190) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 8855446079352376918102) (lf 16040452263) (lf 16040452263)) (lf 1843361) (lf 3178833)) (node (node (lf 3422773267) (lf 1144039658134208552) (lf 3422773267) (lf 3422773267)) (node (lf 102816283967642) (lf 792724797103849480) (lf 102816283967642) (lf 102816283967642)) (lf 62129856897071) (lf 3219847)) (node (node (lf 119857237680274) (lf 116561923440716) (lf 119857237680274) (lf 119857237680274)) (node (lf 1053962173398221003) (lf 6125039689778361270292) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 17114800375) (lf 1053942375476805643)) (node (node (lf 88859811120685952352403462) (lf 9150548930943806783542) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16577650839) (lf 855785095679164458) (lf 16577650839) (lf 16577650839)) (lf 3162383) (lf 116558433779736))) (node (node (node (lf 9887797105876965343236) (lf 12214255656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550856883) (lf 8855464095949909688410) (lf 12550856883) (lf 12550856883)) (lf 1603338648727339044) (lf 3440987)) (node (node (lf 117108525703317) (lf 16107536496) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259873) (lf 5903624713299868942348) (lf 4228259873) (lf 4228259873)) (lf 140203773485287) (lf 1008889888475185176)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (node (lf 5302214727) (lf 720658410730946582) (lf 5302214727) (lf 5302214727)) (lf 2040055) (lf 1026937269984591883)) (node (node (lf 57727649128485) (lf 1144050657277231224) (lf 57727649128485) (lf 57727649128485)) (node (lf 16711852185) (lf 1071961177267748926) (lf 16711852185) (lf 16711852185)) (lf 3244315) (lf 8634040080386325397528)))) (node (node (node (node (lf 286739) (lf 136349911810088) (lf 286739) (lf 286739)) (node (lf 1053944579064422562) (lf 9372026965513663807564) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1826911) (lf 3309867)) (node (node (lf 647215) (lf 1144014369366392872) (lf 647215) (lf 647215)) (node (lf 135802102669463) (lf 9372063014101892137072) (lf 135802102669463) (lf 135802102669463)) (lf 62129454243941) (lf 3457383)) (node (node (lf 963870385950048390) (lf 1144039661221429348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1876101) (lf 8191048000041778364428) (lf 1876101) (lf 1876101)) (lf 1657386792259289136) (lf 1523847)) (node (node (lf 2886000675) (lf 128657893703776) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 792721502327144480) (lf 6107619411) (lf 6107619411)) (lf 2089201) (lf 1080989262411497483))) (node (node (node (lf 872488965) (lf 17046929534) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 9371981933915436531796) (lf 7449468971) (lf 7449468971)) (lf 1144037465621479630) (lf 3211591)) (node (node (lf 5435957257) (lf 1035945568885194792) (lf 5435957257) (lf 5435957257)) (node (lf 16644513974) (lf 82470351585288) (lf 16644513974) (lf 16644513974)) (lf 131407411962059) (lf 3506545)) (node (node (lf 12416393365) (lf 139650191573046) (lf 12416393365) (lf 12416393365)) (node (lf 113813212455107) (lf 7453340366678639755276) (lf 113813212455107) (lf 113813212455107)) (lf 135255098540210) (lf 16107044875)) (node (node (lf 125355869642914) (lf 136355548954736) (lf 125355869642914) (lf 125355869642914)) (node (lf 186922681647124) (lf 792724800862027814) (lf 186922681647124) (lf 186922681647124)) (lf 3178761) (lf 918817891967893528))) (node (node (node (lf 22541666230281) (lf 1144037461124431968) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703087) (lf 9371972927815693402198) (lf 7583703087) (lf 7583703087)) (lf 7181492323) (lf 3342673)) (node (node (lf 14161191059) (lf 1117024657037197352) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070564040734) (lf 101166881308680) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69826438291503) (lf 3408255)) (node (node (lf 88521223397517) (lf 125358016593996) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388921869) (lf 828753600833699860) (lf 44535388921869) (lf 44535388921869)) (lf 17114783975) (lf 112162668904459)) (node (node (lf 819750800901554310) (lf 8855464076158700388406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101255893) (lf 999892582744703018) (lf 15101255893) (lf 15101255893)) (lf 3293455) (lf 125354526933016))) (node (node (node (lf 95118293082253) (lf 14362001448) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824083) (lf 9372026973210245202010) (lf 12550824083) (lf 12550824083)) (lf 15369781412) (lf 3244383)) (node (node (lf 954848893111279748) (lf 954863188104085558) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 5033746499) (lf 6493920523659648335884) (lf 5033746499) (lf 5033746499)) (lf 140203773485231) (lf 10469310471)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (node (lf 7449862223) (lf 792716004769005590) (lf 7449862223) (lf 7449862223)) (lf 69826438225983) (lf 1008923970718318603)) (node (node (lf 1400875) (lf 8412679180088710447180) (lf 1400875) (lf 1400875)) (node (lf 1117015867253227672) (lf 999910180299456586) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3178785) (lf 8634058094784834912280)))) (node (node (node (node (lf 1106053) (lf 12215091254) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 8486466160781729382484) (lf 97318390243469) (lf 97318390243469)) (lf 69825364451415) (lf 3309873)) (node (node (lf 1695889) (lf 125356808634408) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 747678904554258440) (lf 105015642742935) (lf 105015642742935)) (lf 62129454243881) (lf 3457387)) (node (node (lf 18143619768329) (lf 1117024660526923888) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369674885) (lf 7453232280287582666764) (lf 15369674885) (lf 15369674885)) (lf 974931) (lf 14227767307)) (node (node (lf 15235063971) (lf 126459138850916) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 101165808025632) (lf 14295916739) (lf 14295916739)) (lf 1974497) (lf 1144046255204073483))) (node (node (node (lf 10000375941) (lf 126456320720998) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 9372026969911710318676) (lf 11879702699) (lf 11879702699)) (lf 53332689952801) (lf 3342663)) (node (node (lf 10805715085) (lf 1035947767908483112) (lf 10805715085) (lf 10805715085)) (node (lf 16644513944) (lf 855771894291628040) (lf 16644513944) (lf 16644513944)) (lf 130857656139978) (lf 3375481)) (node (node (lf 1270031589404983306) (lf 14631256154) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 129206375243971) (lf 8191264172823892541452) (lf 129206375243971) (lf 129206375243971)) (lf 8121147479) (lf 17046757502)) (node (node (lf 1368103) (lf 963872587053187126) (lf 1368103) (lf 1368103)) (node (lf 1745045) (lf 101166210482214) (lf 1745045) (lf 1745045)) (lf 3293449) (lf 1008889885857480728))) (node (node (node (lf 9740061028098951421958) (lf 1117019161895043174) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 132503030833297) (lf 9150666042126304673878) (lf 132503030833297) (lf 132503030833297)) (lf 15369789603) (lf 3473749)) (node (node (lf 12013756563) (lf 13691617356) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833775) (lf 12348604424) (lf 140200551833775) (lf 140200551833775)) (lf 110621361574202983892762670) (lf 85772108619800)) (node (node (lf 87971467575444) (lf 136353133035596) (lf 87971467575444) (lf 87971467575444)) (node (lf 182524098199564) (lf 101165002522644) (lf 182524098199564) (lf 182524098199564)) (lf 16577781943) (lf 131953878499339)) (node (node (lf 8486322024707295297670) (lf 981901279482298452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843415) (lf 101166881767472) (lf 1843415) (lf 1843415)) (lf 3227927) (lf 136349643374616))) (node (node (node (lf 112710479093893) (lf 15435874344) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 9371981940512506298464) (lf 65424633159703) (lf 65424633159703)) (lf 57731273252903) (lf 3375457)) (node (node (lf 47832447000599) (lf 139650460385406) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (lf 8855513644349823500462) (lf 100064618266664)) (node (node (lf 10625756950164884619280) (lf 131955757547606) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 130856783569098) (lf 101165136936982) (lf 130856783569098) (lf 130856783569098)) (lf 1720444884026638398) (lf 1080981565829988363)) (node (node (lf 102816082665643) (lf 8634085144969901506636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1558297154224275482) (lf 122058139566174) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309861) (lf 8486529178191163850776)))) (node (node (node (node (lf 1204359) (lf 14362574934) (lf 1204359) (lf 1204359)) (node (lf 96768634421388) (lf 8634058127770183745620) (lf 96768634421388) (lf 96768634421388)) (lf 123710025195735) (lf 3424567)) (node (node (lf 113261375783046) (lf 963886874261880872) (lf 113261375783046) (lf 113261375783046)) (node (lf 7010591510958326464662) (lf 999880487445102600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500738601) (lf 3285391)) (node (node (lf 88520954929301) (lf 117659958689846) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027736550504854511622) (lf 7453250294686092181516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 679987) (lf 14630469643)) (node (node (lf 12013887651) (lf 139653278580836) (lf 12013887651) (lf 12013887651)) (node (lf 14430134419) (lf 747687705076613156) (lf 14430134419) (lf 14430134419)) (lf 3252619) (lf 963856092365504536))) (node (node (node (lf 1220741) (lf 963886878959517780) (lf 1220741) (lf 1220741)) (node (lf 11745452199) (lf 8855419057754612645974) (lf 11745452199) (lf 11745452199)) (lf 193520556703776) (lf 3375437)) (node (node (lf 1204243) (lf 1144037459110920232) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 747687700647411720) (lf 102816351084699) (lf 102816351084699)) (lf 1957999) (lf 3473785)) (node (node (lf 120407060603027) (lf 15704997994) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314800843) (lf 6124994653782087483412) (lf 129207314800843) (lf 129207314800843)) (lf 8523800631) (lf 963870381587218443)) (node (node (lf 88858040197222780681601030) (lf 8412670160794827784246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14967038163) (lf 855775195645329446) (lf 14967038163) (lf 14967038163)) (lf 3244301) (lf 11543969816))) (node (node (node (lf 614411) (lf 12483657768) (lf 614411) (lf 614411)) (node (lf 131953275027600) (lf 8486511200076538052698) (lf 131953275027600) (lf 131953275027600)) (lf 15772442819) (lf 3424599)) (node (node (lf 10182981044251920580612) (lf 15033794656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650796011694) (lf 130854232637448) (lf 139650796011694) (lf 139650796011694)) (lf 132507192090799) (lf 102264783036440)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (node (lf 5436465227) (lf 828750302432985110) (lf 5436465227) (lf 5436465227)) (lf 206716307161192) (lf 1080976068271767563)) (node (node (lf 26940786663433) (lf 1035953271103864932) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843413) (lf 909831590682116158) (lf 1843413) (lf 1843413)) (lf 3490073) (lf 1144016570135068696))) (node (node (node (lf 918820095555379332) (lf 17046683688) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11437512780695877238806) (lf 9150621013826612281444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 131407143526567) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 981902378054402134) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1876163) (lf 8781316788803793485836) (lf 1876163) (lf 1876163)) (lf 1974385) (lf 117656804573224)) (node (node (lf 123705863905425) (lf 125358956118106) (lf 123705863905425) (lf 123705863905425)) (node (lf 12396644407632502292496) (lf 792718202181648410) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114718399) (lf 1053962166686400523)) (node (node (lf 129205167038635) (lf 8855464088253328293964) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610245066955) (lf 1071978764487606342) (lf 122610245066955) (lf 122610245066955)) (lf 3260711) (lf 100066027552808))))))
set_option maxRecDepth 524288 in
private def p29956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de02d8136837f011c0df413b80b604ea18ec0490639018e02c80628657017c195431b80920c6a190c04906410c7e024831e8273016c09c41c3808e070a0e3c047038d070602381c0838b011c0e240ff808a03fa07ec04501f903ee02280fa8653017c194406580b20192034c05900d11a461bd835083eb01740fa432d80be0cb2346c6bd0d651a1635e868c8cbf1af432f461f8d7a187a33fc6bd0d0919063648640802b1ad400a45c78d8a171a31cc6c50d3518ae36286388c5318ac31445e18c56178233ec67f0cf919ae33f866a8cb319fc32c46458cfe1912347c6ad0d2d1a2e356868e8c871ab432146878d5a1a1a33ac6cd0d2119ce366868a8c47188c35146718c4619d2327c6230c9d099633982648c3719cc35045f78ce617da2f9c69f0ce1167634f85f284cb186c13240158b3a0052363c0470d8d324e0628045192532d60268cb4839f01340e741d7809a075a0e9c04d03a5074602681d083ab01340ea41078096041a086c04b0219043e025810e8217012c085410980960422605c04d1815341e0258125020d17fe025811f0bfd341622f802a9a0710bc2188d018736102a310c6730c4133fe20a88fe8c7b188c31e46018b76178e36285e28b4300542d0860099fb030408980fa99b7009c18c45d78202036a2e6c24309f902462e680908b97010c04880430b961ad42eb8cdb01f533ee282838099f301746554cf78c5a16ba2d1c04300be168c6724cdd8bca18ba63ec2ef19b917e62fc80908d8f08ac63e463b8d8e18ea67ac237013d33ce12b809e993f024464f80fc99e30a5c1704cef817233b60268239013d33ae21a838299d309d42ed4ce7812e097a033c02f00cd33961af804305de0c72671c0430639338604885cb0b6601522e8c5d10121337e021811701f93376252832c99b709cc0e74c2d886e30b266cc5b30c95167e021859e8b8f171c04846b1836a0702290c6c90d62148266bc04303b600cc0284cd58b661852669c1170156077c11285da994710dc1c14c8789fe097a2edc0430bb619cc30081bf001e001464345db808616dc2ed8ca28bf317e40e2460f8ce6183a668c23d09f1333e02583c5021133360d98193043518de3118636999700e410a8cc9832606b22e4c5c90121322e0488c8b026d30b60488383185a171a64ac1911929331e02180a300c6014c662c5b30b7d330e1c7841107ed33062088a7498ef013463b4cbf84760b7265ec389075107c602e81f0997707b430386be9973193c31185c48b87183c33985c2996f02e410b825880fb02e410b807c8b4319cc2d04cb58472073a303c6ad0c0d31c61c48c708b5716ac32c4c77847231da659cc3f087532c62998560995f1b3c332c6c90cc932b621d8c3f0ac51aee35e86ba8b9f173c04846618cc219fc36a46538d92194a644c53d082a15d2365c4911849182e36686cb18d507ce0f980911912182a304c6c50c1117f635a85fc8b671ad42d94cab808a024464f80fe8b7b1b1c2de4ca7982e1a0203ec03900f9327602e8047031e329c0f985fb19331b1c30545f9993a17f22d2c047194d168e31b80910b4a17422cdc5f90c02166c2d185af0c6a3262318c5cb0121167e04885c70b96166c2cf85af0c62326664c805499531ad43184ca7831e0702652c2ef07760c82651c051000603ea64dcc9b0121328635a85d6993f175c64ec6b50b95326e2e68c3701f5185e2d186169933001c18e45d58d8a175264bc045006602ac08b8c7b80a2024463d85ae992b09140268285039d17a634f85e89907320c2fc4c9382ce03ea648c2450549323e36285f88bcb1b1c2f24c8d8326083a316c6c50c59322e2f28c898d8e17222f7c5ef02ed17fe06481068bb3176434f85fe990f03ec0288c858baa320e36285ae8ba71b1c2e94c818b46180263fc6cf0d271b2434941b58c0202442d185ce835f06bc00d81b498fb063c0df4c7b8d8a171a63cc04d048a31de0c881ce8d571b4c28585a98b521aaa63acc190abd31ce00e8029035930762998c1c8337066c0ce852e98e30eac637c6590ac616ae2d586c08b5b16b43654c6d82060a92635c5330ae916b62d686b70ac531a604e843098cf14cc2b1467b88760e1c33d86550755319629f85748c3b1b3430e4c638872318632986c90cf1317e0b980e702ad31761c783f698b70e241d5427d81ee09f2359c6b30a41195635e86548bbf16ac2ef4c598ca2198e366866298af198c36686b698ab02ec12c45a78b4e187c13e4c538ca21976366865c98a30b0c162826d0411313e038817d02b131362a28c4b81ee0ef2624c241040d311e11f8208988b15c428486cb0d9a1a92621c55f188310e461fc6bb0d7a19ea61ec53f059a09ea506c3870751281e0ca8193058d281616182c703262806120820893fb27f4500848f0936281a500ca0d092228124feca0113fe12544fe4c3b84a617e43628612987318cc61bc69f0bb130d604d802a986706540cb852e98630dc41a54c2f86ea027a336c6c50cd930b63628646985708f427d4c298332081a613c325095530962b0846718471ae4341c6c90d05308619283fa983f033c06c8156983b158460dc57318331adc60bc6cd0d95305629b8562982703640a34c118a5214942448483048e073a607c5390ac530361cb83990055302e0cc823f03ad30262088c07871e0fd2602c1bb03d9) (ReplayFast.packedGroup 6 0x77c0ed8ba09d6f013475ac45109113ace2da86330636001c0294eb1896612d42414eaf844a1ac2756c59b03813aae06b80cd02ad3aa61078ea784ce0b0a752c18b1d4708cc0e04d0986fe34243254b8d971e077c5c64ea1812e049c0c34e9f89d211642414cf1848a33c274ec3591d370bc41a14e998452029c31845c38336073a2e0c5c1026e000c00785c28b8317ac2f4860f0b8207c400280629d2f0fcc09d45c38446170a74ac167018a03fa749c04502de173a748c39d1d1f0be42974e8d81260bc401f802a823f047c0844e8b8456071a744c03f076e0c62077c15101dd3a1e0b680fe9d0b0cc46a94e8382b20574065814a9d030dcc25782f9068939fe34786689cfb1ae434184649cf714d42af4e79872639de2ac852e9ce711342324517882639cc28d85171ceb129c63f85709ce7104c6ef8e669ce3146c2344e6f8c8a1a22736c45303f212e2735c33306b539a62618dbd889a36f42534e6788260fd2732c4c1089e129a731c07b0435398617f830f0055336e00c8cda9cbf092c2854e5d8cfe1aa272dc1bb17753966328865d0779395e32c83a89cab0c946044e538aa210aa728c4bf0ae5393e24f8c249c9b11342334e4b89421582724c32507e909f62a2827c9c8f0c942564e45872a102a6aec3671ab9169e2d386d09c8719643608c0e9c83104c1fb4cc5805e331271fc68d0da138f611f819903a138ee11c8e309c7300ec0404e37833e06842974e358a5e06841634e3380ba088c2e74e3183220742717c443086138b623c831e9c57031464f4e2980be0da42e34e2783d62eea712c23102e218c2711c0b904260202710c2bd0289387e29d85729c3b02ec04f4e1b846e084470cc193040d385e30586b69c2b0e241fb4e1398461582708c39b1b2d383e226846899ef33dc15a4e0d8a16382e2d486be9c13195434a4d559aaa0c6a703ccaf07ed33de2ca81868a3302dc57c428186c233dc18f427984f214641404e05805e0d3c03246118c461842701c03d01d9170e03185c303e138060b380c5026d336666c83809bff04ac0ad4dfd8482027a6fdc0c1018a2b926fcc0d70295327e0228c9e8c0318040314df7808200aa6fac45b1be7155c2974df1812e02542c484f89bdf01cc10d4ded844606340fa4deb86da11cc18e4de981a2043a6f3c2bd04820b626f2c2bd1891378e2548de1859607bc1604ddf8cd61b54334868f0986129c28a857084c302e4040425b84c2025412d4ddd84ce0b026edc07b02b937666ec8ddb10fa12744ce4ddb8942126c43a4dd9935e21ec24f899a9baf01fc10d4dd59b9e10543288dd3982e15c26e8c44b08cd373e1c383aa9b930e1c6e44dcd882a32246e5c43b0cfa1b526e4cc89075619543684dc7893e157a638c53318e137161cd840681df032c0a240eb81de00640754dc3898615ca6e0c24105bd36fe1ba84fa9b7b11946ddc67f0d2936e632183569b6f104c21d4db58ca61a0c232851b07510ff620b83fc9b670e1c6d8c653075136be03d8dad8282056a6d5c559079936a62ac82a29b37366c6d04da7882a10ea6d2c40f18d5368e0ff82c69b43130c2554d9f88a612da6cec3390809366e33a863e9b3319e421c4d978282101a6cac41307f1364e12082dc9b231ae42b14d8f82ea10fa6c6c45708aa00aa6c5c3950809362602f805d095533ce12a8cf29b0f05f404f4d8583fe12e26c1c45308dd36060ff82c09aff190c3344d7d832608226bdc05f00b20d526bcc05f00ba35b26bbc4ad1aeb157c6b9c6bb0d290d561bd83549ae3330c6b7c6670d76158a6b6c44d095935ae1c483fa9ad3011c31a8ca9190218c400581c09acf02dc04f4d65803206b26b1c03b00fd358601e81b29abf07ac6aec2ef1ab70c7467bccf700a9356602283bb0d6630e407f4d5788b212da6aaccf700a52cc659d84791661354e212839b0809354606881449a9f140423984d29a9b05b413a80fa9a9705140a480d9080934162308d049a9318dc18d4d4780ba08b464541f380ba08b40f94d45993207d26a1c68d0cce0fd26a0c23d196d31f663e81f49a7f281c0d94d3d8316335c641cc83037d34ee1b185c69a7308ec12c4cc580a633140324d138476344a69bc04b013d34d62cb825e9a6708bc3184d3187e204ea697c22d0bc61824696800f03e934b60b481369a570b74694c2df04ce0b1a693c4dd013d3496009831c9a430dd46904c2f849230ba691c453097934862c48d16994b00bc0518ca49a3f102c2194d1d8b8e17442d7863700aa346e003831a987730ec0e04d19877603fa2f7c5c70bdd345e12484fa9a2b281c0d64d13850e0b62688c27305b1343e1e2810c9a1b16242194d0b99061b1a684c5b300a931f663e860c99fb03240834ce3889630922bfc2490afe0b7266fc5fd0c95334e323837e998f162412482de994b018c2e181f485eb0bd4179852e994705ac2e34c9380a232146494c9d849215fc16f4c978cfa10e2153c2a7021131f62fe86c68d9b045c64942a78ab20a8214fc29f0a4e0a9a2e5c04d0b951ac602386b08bf3011c2fc46c9816a33ea2d1c3670b45166e024859a8d8b058464b46bd86c6328a35ac05f18f91ace1b48ca48d5b016466346a382c233f2350c16119bd1a7e0b08cd28d370d84671406780b2019a34bc22b19390156021805480a3010c02840538086014a02bc04300ad)) (q (ReplayFast.packedGroup 6 0x207c34786d319113c5e6d084c30d1e1b4c2b94f158646163416988290de200ac18a8825105a205c759c44d1d66303a789c40703f607dc1d18331066a3c3c378809e9e231aec658427b8a7e0b3413d4f0f812601cc785802a9e1b131470f4f0b84ae3c26020821e9e0f35cc73d4dbb9b76119a782c5670a5d3bf677e88189e0708dc12f4f018d72157a6c8cd910ca61a4c1d4851b09593bfe6b98da09dfb07ec0a1833506121bc40154efb82ea1e6a77cc199047e083a13dc1bb04f53bde4d184cb13613bd612184f89de720ac6d0882e9d6735cc2564d09815e34222e0c2270b81357e1b38d5e9a8f05a46a341f382d207ca5b3c49116cd11ee29d847a971b02bc7594b4d969a2e3274cc0591d31396e24c8e5a9c4b011c7124dd58a7a3752140c0af050135660b78d589a9f0db46a745a3815e168a28bc4c30a2d3a5e0b58e969c5b0db47164ef1847638721fec38f07f93bbe11681f08d7b02cc35e46b586ce1ad2359c0490d651ab601786ac9ba3123c6e84eed859a3192351c0450d45019e0518066985308fc6144ed79dae3b9c0404eeb85e20d12774c347068a00a417b8d9704193b9e00d801d1dcb082404e83449dc7113c2564ee188f239f276fc51b07f53b760a084089db7050476cc4070a5a0b1a76bc095012e082401483449dab0dd4121809e9da70dec21c477580be1dd4604877e8b5716ac60a4ed1828233a2767c191039d3b3613382a09d97305c31f46af8c8a1aba764c23903a93b1e012801903653b160c881d28e8335cc2b141c38e82070a761c557054a3af629584889d73143c70585649d5b02b473e4ea38a5a0a92745c373048612cc27b4e7d8e823ab272cc3750b1210ba719c18f1d1515062a085370a7a2a32715c5571ba711442414d5b858e08445024d3d88d639742854d35832606c2674c395080d31d629782f518c311740154c538a6631d42b84c47858e0b825ffc199188d2ff61b88401085d2f0e22f8337096d13d605d8d35030d13ce279809d09e914760ff821884f713142b986d10c3e1a1413d851d08f92da611c81d096cf14d42258e7d0ac12d9623c8ea296c7053c03f4b618b5a15c25aec44108612d2e706855e968b13642434b3f8802051a566c1f10c1e38ca55dc2731bcd2ae62c782de956f149429682a8956705bc1dd80fc95631564154469f84ea1a7a557c55507992aa60c581be88f7131423d4aa7898a0b3470f4aa58a5a149c1e64aa3831e1ac22d2c22b0b492a860ed8d3c953f09cc16f4a9d9c2e32c254cc1411d4d1d962a98764952f18cc6548c370c62002407e4a9588a211ba3c2cebd1599122e1188ce8890f122c29184868edb16ac50647638baa03ea3a4c5330ae11c0619c84b68dff153c62946fd8262061a37bc2ef06511b9e0b38e2a8dc319f421d459b812604440c38744875b163c218427787b20f8c1d68b4b0b3609dc08a8117012604440c3801f002e1b8433d80ed152a1bf2370c111003e005c0768a950e01166e13b8b4b075a045408b876d07c61d8c21d8c6107610eb613b8093169604440c386e70dee166c08c83e30dc23ae42a283871cb20eb22cdc0af013601340258b6516ce2d8c5ae843103c60d8423b859b0e821bfc0e04741802600146ad46f78dce09dc0578093169604440c3809b009a012c37b8b6516ce2d8c5ae843103c60d8423b859b038a1bfe119823116d216245b046f782220134025801f002e04641f180ed168a2cfc0f18bc284ef024c5a58111030e0264026804b003e005c13b8aaf154e2a8c1f180ed178607840ee86f115522a9465b815c84ef024c5a58111030e013437b827301ee1db475c83e317fe2af45588ab917fa11dc13a82770dfe374c55b46f781262d2c088818701361d0455d8bfd08622af455c804d156211dc08880990126012c39384890916314c295858904be0aa455987490ded1d060498b4b02220264026801f002e044c3a083e30a9a03b45508a97153a2a7c23b8bc303c22a6412f8c530f092d2e2b5858d1d86026416f809b07b20fb421886ed0dba0b345f1477382e604ca3b4c44b08c91d160258b4a8dff1d143b48773070e03dc37f41bd99ae16bc0de85c68e9309443a44cd599aa094a6e9ccc709152ff604d854b17f92ffe049811102ea061c55d4bfd8a8e10c25a5cb4116962a6c0258bc582262aaa5a5c04b156a2d065a5811702322d025a5cb49022a2d7a3c2c1750f092d0e0e385d901fd2ab608b8b94953f026c2188111003e005c076804b16862ab40898a9e9687012c5a5811916852f0e0ba870096b32b6c5ba811516b11b9e2c6809b07b210c437383e30222024c025801f002e2f0c556818716ca04640768b429787163404d83d908621b9c1f18b4b013610c40888093003e005c0c38abb022603b454f4b4b8222024c00f8017022a045c0c380ed16952f065fe8bc3178211cc5e24bfd9ba62ff423a8bfe9ba711dc23c8c028dcf0fb43734c979ba619da373c58d0ad63b0c36e86e70b1a1bb41668c9718c93b0e04c804d00960a7c2a682a51d83099c16e4ebf8ae2325e64b86d49d7b07645694ebb8282055a3a0c1750e813ae60ba876c98a70134270848a97132ac40f08ab2969b078c0f58b88968f084412c4a95809a2d345a381e315291d96026804b05a6099c15446e18dc205d43b246ff877a314c1d446f78db21bfc07b86f69743) (ReplayFast.packedGroup 6 0x640a34c578d2a19fc7394bdb99ea315c03d8bdb1e8e052c0ad8159025a3d527b3c55d0b313d5670180ed043e006c7a9c237041d3d1e0128027041e02741a54d998cca36627a1c027003a03b2798c59513553bce7b485649b8f39ec4d34bdb98ae33d45ed402380463dc26bbc3890826399c33386650caa19e421d83ab02e603746ed4bdb860e07dc0f783231b8e35dc5ed8ef31e8e3d4c798896112ce25ac7a189689ea712b4226899f1b42266a7a3c97f130e26144c48f43893639a279dc6750d493bce19185951e863bcc79884ad089a262c7a9899a9e630e2403d83231ee53bce4bf8985131225f4734849d1e7531c629f82cd0ae52f6e03d83231332260c4b289a9135a2f6c4d58533093631c409a8ef298e3056c06e8c7097b7260c4d689a91eaa0c8c2ca8f47131e104c79f82f9069621e404b849d04a2097c5ed4d779b8e07bc191858d1eee3cc47af8f7b1ece25844b389691aee24727b3cf7907123d9c7b689249ef30e2403d8f7913393dee4bf8987130a24846bbc44d093614e46bb4f779b8e16344cc898312ca26a44d5838909363cc47af89290a723da42b04f3186e63c726e3c1fb03ee07bc19185930b1e3cc46e3896112ba25ac4b4844d095a1a64347866b0da63ddc2cb895e9eef104c6ca8c6b1dda04d41658ea91239371e2cb807b0646371c1c48f771e5e262c7bcc44d095a3dce34a86990caa19ac7b94f77933e3d9e22684ad1ece1a526e3c593064625fc4c38989089a14cc25686950d76371c4384f319e6225927bac17901d93dce1d58d6b01ba04d40ad4f6b80f6165c1818f6b1ee3026c1a54f6f85f20d2a7b6cf69181d3d7e1698f5e9ed70c0c18a834b0056025c09e815b02b203840c34f699b621ae27b3c65507513cc619185971e61315e62b88189ebf154c2c54f4f8cb21a2279cce7f07f53c3e2a7848c834306840c9846e98af33d40f783231e1e3ce47a78c571ebe20727a1c95d1e8625927afcf5f10553d9629a87411cc93d8e2998f619ade3cda7afc829105e368434a8655197a20827aec4951e233d1478886d09eb7125473d4f5981a2051a745c2cd125131666048c591b9d315e414882d0b2207ec0fb8323105620844118e8b0aa2154c40f88171812315c6074e8b83de0c8c745858b05a6205c60786b90d2639942568f59104d3a2e0f78323097e0dcc74584ab0696114434a82f70d7614bc6078267102d3d66224854f091a162c16981ce9e9f3ce47878cf503de0c8c7a78829105620bc6d084c30d1e1a4c36986a7105a14cc2b982e3104a3d5e24d850a9eab0dcc27c4f439e8625aa7a9c97f0a2e267a7a7c1ef1e9d3d4634a86bb0ac93d3e19188291e9e20ac4168825089a126c25686950d76157c6078531102e0b4c2c54e099c120eaa7a7c323097e0dcc2bc84ab06961a5417b82f90d7614bc133882d181e205a79ccf0f19ea3ce27a6c2cb026a0b0a79cc5950b1a0c8c79c88289e971a4c7a4c6a70a113d1e4c789a9135a25944c189a108263cdc6578f458a7613142b84f4392ce145c4af4f419ba2142c0ec847c9e7b3cf45184f3990463ce44174f3f8a92120a79ec4c514513cee43d851710e13ce64108517105528ae26184cb1455284e209841514253a4617b80270a960f347488267020d3c8e26184cb13453c3e67a8f0f1e453cde1c48e669e6b00ac1378f2b873e14ba787c32f0136163c2cb83231e1e3caa796c3891e5a35aa799cc1719113c3e2c983071e660b2c411882f104220b44128f0f0ff93cce40e826f058604d47854f319306263c4d68f2f8712399c796cc5907513cae0fd83090055291620b8a449b570e7c0828daa9e5336d435c4f2788262a7277dcefb10453c2e4178821105a20943fe8d6b0a663c2a792c04103653c8e67a8f1d85e20d2a78ccc171dd93c3e209849f15393c2e62b8dc69e1300740d94ef39ad6315c2b04dbb8cc635aa67acef3066a0cc403d8f0b19ea04fc6dd8f090326010478c4f099e1e01ec10f8237041e361c00d8ddb07d603b267ac15b02b2101c1d18cf5043e064c01e8f1899eb3c3c05d8cf49b773c247858331066a04fc2018dbb1e3a09046f3820f0aa638da6ddc07b127e3c8c6dd821e9e473c8c2cc4dbb83de0c8c0d281931e3206ac4a28941127621a46d0844d093a36ea791c237041e159c71b4f1d80f624fc791821f1e3a24ca791c58d1df2064c10782430b16154c2a782af128624f44348e5b12313c762c68f0f19ea02ec6ed80dd07620c1c32b8dd90d0e39cc49d4f0f804202641074f0b80f60cc419a81f7028207ec6d78e1102b2101c06e80cf023e149429682c31e16005c02680ed02560a9416f858d0e2a1ccc38c870b1c86373a785c02b1de200f410f4f0986620cd47848f0f00f6056c0ac8407019e165c78e8f0b1e4303940c34f1d9e3a3c62784c33506623c3c03d813f1e3a083c78c82371e113c7e21f8c3f0ac93c76010819319e6087a787c07b03ee05040fd8daf1c22056420380cf023e14942968f0f0586163c2cb8dfd030e013478dc2df02560a9277ec4c1145d385e70b85629de73bf477988189e33083c04c802a9e2b305c7864f13898630722d6c5330b5a3222779c4070a5a0b0c16581fb0746371419a81ef06463c4c78a8ef30b2a20a4417882b1b42130c34786d30ae614cc29e89789de70cd478a82cb064620a441788231de6))) (q (q (ReplayFast.packedGroup 6 0x314416280951dae061c0ac4fbb82ae056c05b81869f7308dc1044fb78a5a149416982a29f6b0c9428b4fb3882236646044ebf8a7a3afa6f1c44f0996378c70f4fb18a66104c620cc410ac51abe35785089f5f105c3a44e0d9c1a32c27d6c4c5092a14227d5c38f082e377c1fa4fa9882e15c27b6c38f1ed93e762a6826705820b0c5ff813d1f393e9e06e8fa582e6055a7d1c1351f43099c16982c29e67099c16982c09dcb3b6c7998ee49adb199c32f8c4c804735b40118f869f3f041c1e6402380463b4441487238b261c8a7a3c4131e8d3e761548ecd055604227cdc2cd19113e662098eec9f1b155c22e852e9493105c2098a488e471c8c6b68f8785e20d227b8c175195930fe61f8c669ed72ffc1604f218a5214947904f4d9402149c2468e9117fe09141624a01858e28041614e7984ce39e2790c1cb0919290e20b8a429dcf3b1c6944eb38a560b023a0c49f10211c8e0118ed1105a35b439180231da2204c0118ed11f0a0c8c759858f104e20bc29a87411dcd3ace54a81a91f0d35d62aa852e8e471c8c0118ed110251c8e3918d6d860a008a5edc26705a20b02391c0231da220b40118ed10b1e20bc6b6858f064620942268bdb102e209c6ba8f8d1e420b04293852b04da1c8c7484d75864607bc7594d6d80463b442c7882f04ce14cc01183951f0a3b4419188250de22f6c41385571efe14bc1a2845d012e00ac6b18041043a07bc3fe8d6d093e35d2783c4130cce1b446ca83af9e9a31aa011c02312ca164c1d74e5784ce15342974e4f85be0b02709c267059137be7098e72875f165c1d74bdb9dce124478343af8b1e0ebc011895d12be0c8c4b5841317b60bc41a583731dd231fc4b14bdb8046257c1d7895d12d6104c4b48533064625842268c7f12c6395c46c80231bde2f6c03d821d10da06947274e57875e008c4ae896b08260d1c1a4809d05ee3dfc4b5891d05be0b341578be298ff3b9c63f8d768047163c01146899ce6395c3444f2f9ee2157a748c1cf0919008e2c9802298470f7474840238b2e0ebc0118323135a260c4d58f63131d008e2c98597075e308c01182f106960dcc77488eb06463cba7b0c1ef058d37761658ddc9e5f237446f8f3708263d8c33589a50daa35de265853b0ae1008e6118d77075e008a6bbcd771bdd008e01183490052009c7304d77875e3dac5ed807b03520872611cc23075e0c8c47588dd11be3d8c4744c239f360ebc1918c231bde3cbc4c38d7713253cbe29983af064637bc5ed807b043a06947cc8f2f13163d844394f9992fe21c47b0c44d1c9d308e1918c23133a255c7cc89869847308c4c5894d1f3225f2611c5331f3a11347b08c23093e21c27cec5331ec225fa7ccc3891f313e6e1d7899f131226cc1c4887f093e3bca7ccc3a90cae1a1c321868f1c1e0d5c6b681a500c207bc10e4f978cc63cda7cac54b0a5d3e4e13182c69a53051c69482c49f2307bc6b64f8f882a15c21d7c58f075d3df633986b68d97112c29a86ca9b2314d44934723897e129c63f8c70875f36441d7872310263cce7c2833102823b6c203852d0586090418a82091eea00846fe4f1b84ce313e2ab82a4922b100c29747238b2e1c8c6c88c4f0b262452627c7231b220c8c62788130282384476d8593080e07bc2968d6d05861a3c16586d3132625e464489b2989f164c4ce47239b2223941d783311b220c8c391859711d6204c4698f1b11be384416686b71e66236a391c72304ce1c1447588130282384476d82c311b607bc12082cb1ada027c3478c4f0da6322446f472384ce3e14412872302823b6c16182410412027c00d8f7580e205647ba815a9e37303c4694e6f86ae39bc23443af9b220ebc76d88129d1f0bdc7474ee9952a121c2898e2b18ed3b9e22784cb094d3b967728ee71dae2ffc77481411c22056404e833b186a101c0ad8c51033e1494076811f1e350ebe1d78d911dca3b9c76b881d028205640ad812d01d90ebe6c88ee51efa3b5c0f7832311ca23844098d6d0282056c34a840701ba19541c283ae9f1305042468525080d3b9601280271dc93df677382f1068a068461a4f79807201fa6c8c5931b213c867c682de9b23163c6c84e7b892239ea6c8cd911ef23c842cb88229b233de479088291b223de47908f891ef93e3604a809d04aa0d1410d801d00fd3e26416882f0a66158c35b8c171f12205c1668c71191212fc265881f104e3e2e2288f809f13099c16382c108060b2c6448573103e12fc2658f89104d3df67bc8f2110523de4790882d1ef23c84412882f089a3df4611c465184632c27c4c557079a0a5c2434f8788a211bc0d582f1186a0d127c2c3a30286101a738ce71075136462c78d909f07105433d4d918b260c8c7bc8f2103de20744168829105e14cc6c84f818aaa120a7bfc2671be93a2e74589ac9efb127c3fe4f7b8a5a0b0a790c141080e3b641d182f703f60d142cb8097186a01d40ad8f2102b13de65ed8edb1bdf0c1c6f74f0b85e200aa694c1471a5137be5ed8def1e160b14163826d04ce163c16f809d04aa0d2c78482189e17164c6f781350b1e20741918f0a9eef051c1634f73855e04ca6f7cbdb066a0cc476c81430de233cc6f78f730432065416082490a253dce679802b00f2086a6f7ccf31bde027a7b8c6b90cca30227b6c41707e93d5621d8c3f0abd3d1e20a8a3a99eb) (ReplayFast.packedGroup 6 0x236413282cb058604d46b742658a66385a063c58711fe38d40638fa1026a35c446d40c784e611341f88fc711d614cc46d8f75071e372c64481350d9e1b4450085210cbe062406383bd04ca17ac7004e358b0e23fc6268e349eeb0b2c1618c5f826a35c2626c8db11a610441c78c0f1ae21adc36081350cba19f4626843b18be1efa71ac58707e223fc5ffcff311b1161e80c858717fe0e4c2ac8e35028223725ffc587203223745ff8141073638441618a0108161094168801b004200a41a28f75013d161e2c3901711ba15b40a082c30596236c46c8dcd1f4e40b280cd0190ada23740a08dc0a033405c46e81411fba370280bc3ab0b0f161c46e4b5f82ea03dc5af458782820b0c1ca8ed12066161c71a5011864a3c1a1d5c3ab11d537d608882b4995f0b7c1248245090d23c6030835680ef05041d5852d04ce09bc8198d97081610946288099012a23c403b8345003a3f8c040812d02b131961ce8df4959b104c7208caf18c90eae81083ab1fba236447f90110aa223744728389202e234c7d08f33026a07bc56686b90aca126c2c788e6a02f113429c8c0f0d72148413182c3058204d40f78acca0230b4c7f9c8dd1fd2234a7ebc6b91f83194c65e4d6f9ade38527d2c49f1105315e62b9038959b199434983f7207222f620784bf0b1519561118acc8767124424f88bc8757237c46c88ff1f820ecc32a83ab1f42163c09a8dd90aca1ae433288db198623721d5cfc91f82237446988db181e10441d586b90d820374332867d19863e9421d4fc182823e8446988db0eda303a47fc3b311d10eae2b186b90ca6373c1d5838911fd383e80c8e0e9f3b05041ca902708160c4c81745f3812217cc20c4f6b84ce3dac7664dcb8a7a0e3c20b8e070ae92ffe0128fc093db105c4f6407782820cd403b8fbc91e3061c80243b38766237a333cdcb0ae90ece1d990108aef3224172843a87670ecc2c690170cce23921d9c65511c24044472903b202e104c1d9854b089a130c812838911e23fcc2bb86650d263904254813503de2ffc16388d304c614fc29045778d4e1b3c28582e30aed23c6261844d08263f5c3df88d302ea099c21d88f10cf204d47ce502587a623625ffc54b04ce0aac6368bff058d405e81888dc9c1309447044ff3893a21727ebc389074e104c29f8ff30d9e19942908e4104c604d47eb4f9d8cca3852704c49d0a1523c67dd82c71c6a03740f783851c1240e21d9c3b3026a164c818903b11ce33fc46e88db0a7a330c33586d51dda32242b882cb09863e744784f938a7a130c64bcc9708750f9e2098415147d0ece810858d20620ecc1f3903a99ff104c67f43e79f26099c2a683e7202d3e4e7e3859311ca113446e88d311ce236c29f8eed09860e3c36786930a423e4c81c43b3876609bc81247e3882610543f1503b8b1a23aa812c3e320490ece1d985671c690ece8188fbb140200a401283b3074940e622684a8a06f3c8c81ac4c1134d38d671a8a00a06316341ec90330a5a0e541f69030a06705046cb8fd39fa6102a818c1411fad40be19a8fbc80ef039403b815aa05b23ac6e488daa057113c2a184c1205306ec23e5027a04e280416382c30036008401282411c6e027c1ca8f74a04f10a41988408a04b3eec18480ec9faf3f5c50050239cfe129a810c65511c139160a08e44a03f0c941a8501d82823eea80dc0dd076135b61c78d6ca02f28041638025202d35b62088d6d198540663318680a02f00a41d28e369b7336e4334500582ae056401b80ec9ffb091c2e14fd9808206b2772c3bb0501281604b84308cab0c1c7ec86550b1a05041858ee5140a3ff260dcc1b0ac535c629b8d708cab401432a50158942094475c465591ca195446e50138b262612803c50b0d4e401c352465591be0c1c32a86672023164c473500f86e20d1a806c39d0a5d402e2618e0ca01304d47f050078d26305c6f14c6398c632f2802c58d1fb1218e1288862a0070e3c2088c4c940b05041338a04a003130c6384fff850a0b027fecdc10a5a102c7fdc3711dd53fe61928e649b830b1c6e082c29faf006c0128fd68ce719cc3524ff7832212227facdb30cf13fce261853f0ae1314616f8c509fe30dc41a24fd98caa05041838a05061e0bfc296826d04de30d41a2840a9dcb050477284089f6b3f8c7cbc03b02b53d962078e108cab237447483071f2e237c18588e511b2235c32a83250b1e0e246b58c0907ea04d42078fd91f42239c7b288e30a9e236c24483db17fe0b1c296826f1f3d3e9609a8fa49f2f0c1c18588df11ca23644758cbd11ae19441928f968ccf23ac7da88d68cab199c32a8cbc9fdf3e047f6c247039d3ee60c98fb89f2707bc7c94feb8c86195a7f4c5391fcf31bc65e4fe5864a3cda7f1c15702b602dc0404ab182062ac27f0c38918413f7e1bd84c30a1128167ec8a0508dd37ce2288df29ec70c947b14e41871239027eec4271c213f6e13682c09fb314ac22b8a009faf03b47dd4fd58932238a7e9c37108613f467de82c093a714cc29c853513a53f3e084829e9b33330c2088d989f9b0dec28782e9087d3f2e22784c109513f2629c8537123d3f1e7e38989082225ea7e3c415082625b27d5c3251f55097611b80b904b93f1625084991345371e6588dc69f873ef41614fc1827a28027dfc09708553ef6136826f00552a861188aa09daf)) (q (ReplayFast.packedGroup 6 0x87a6aac2431c6e3aa25c6c3611719047e064811e837b011c0de4c9b808a326a54bc045152d1a8608b8b8d186e1a8400880031aa9425611e8e1ca12704141525091977e413a847c2890a5d42362718f80a117149429380da8b83029c2e050898a56148c15150878bca16c27a6c5331e994216240852ea107155c24450579f7a303482b802aa103115c0d4846e83430684107507f89b213941074a63812a061a524c15d02b2032c7014a139492284c531503b88ae11ba806c02b027a3f0a5e2c5592019175e07085d68a83150481d4b4192be32f44be4ab5843a087c12a820e883f107c6e24a9b96822ad45e28a9aa0fb136425c4f2b8aaa3caa83dd04d030d41e68238512a0ef2efc73b503d827e40f273bc39b1ced41c604e9070a0eb08dc11e84b8a097114c2378041209541ce8268d38a0e3025c12c4d65832a3f6252ac0d1020d29060128d6493eb29044fa8a54a0df198c6ca506d818203f2835c241041d41a617b8342a0cf0424152427b88a609ea7a6c5411e99419615081290551418e0818a1d1b52418612281d0a0bf092427e46e787761b9a153c2a7053d41761d1813f20b63fc4205505b880a101c1a2813f186941662938eb71f79415e071813d01b6055c0938fbaa0ab155c5df852ea08300c40294881859a22025d0d04115862e845ce5053854a414606a852e917332f445c504d812a0b721dfc3bf2099413e2ac8f2aa09b0f0c619504b88a612f4664846e977f09a45df43c7878e0f042975047812a025c27e5041a08e410213dc27b09712efe135802a95c32f6457081df177d412612381d0983714cc60d4b618a662d82509c41514811f9650987e4972b04fc205469f96ea2ee45ea8adb17c61a7c5ca504783ca0764564504595ba2f5c0ef8bbaa08715641cf826b0a5d22264438413111131b60a5815a943b15646364a1580f60d6a4dbc52d05411fc616689b68fdb094443947e5942a105c50e47e38fc61fb420b87e48fd71fc420887eaa0832eac5d08acea07f00fc07649bd859a26f2755c54d1d5540c606680cf0a5d40be06b8f04938f14cc4e3502d812e061a765c0d902b53aae13582a08d5f033c0ad469782f2027a21ec6971756078c567427b9db2114c25e837304f6137c288821b0e1e01bc04f4353837630f213dc45308de06a402084bd05e20d4c1b9902d1d96166413d84530a9213ac75b852f0056033475580d71ace056a13dc35308a612f42378041035240b42cc82f11d960ce41b98323097e3b6427d8c2b0132086c0158061027e101c20784310a9614bc1358eab02e624e413d86af128240bc21e837b10d6125c4a8502f8cf219dc3208c1706aa31c448d46af934e21fc24b89b084f740bc4a086af123621ac13d8950a05f256435789b0a05b0bc41b983431d3a398c11e825f012602ec0158ddb01960562357c37b0d5e0d520f9c18f03e50d4e22984bd06e63b642cb902d035206ac817835305e20d0c818855709d63adc81f50318b2e0bc41b983431d9613ec04c802b027e40c281fcd870056027c09f806f02b140f61d184069f9f0adc7e7503b8a6a294a818c441080d40be03d8e63067208f412f817d1d0540b610e821900de08f412f43539db20b6c2cb859508a612f41b984a3035206ac15782f106863b2c816835309d6073c817894112861284434502f97762f245f28bd7031e08c410b8b2d194b329456e4ecb86e614941d1802b01323adc27d43538496086c0308453097a0dcc76c8595035206ac17883430b2e0c8c25f84a3205a11c427581cf06a51a5e0f081eb15910d4e15790210d2e2504250850710ce21ac43f83531d9631c234bcbbb179225041288696a05b165c1b984fb013200ac09f8407083e11142ad8eab0a5d40660dd89189db3114c0ff84b92032050476c82c5049216246955019a032114c0ff84b9097a409e1b98e9aa04b0b345665021935e094443e501988a607fc25e84b900f60c547318337043a08f428881a904be024c05d802b027a05621fdc38f07f5405e64e82c09fe701bc10d4e178b0a14ba703cd971dba0e841a240e780ee165c0734c759c2e370a073c8e518ea239c0738e069f4f0b2c6e14f9d89360b3460e4f998922126c4d14f758282102a707ce0f18413d3629d8a509e93025416f4f13856e0a9276bc44d094d27d619289f49897105c6254a3f87120e1c51f4e7b84760b7a71ac59700ed385e6f090389c0f126c4758f1305c6402a625c38f1895372e0f78c569adf1a0c7a44c7597fe23a2630c53d077a15c24e3c53d0a7e271a626c5bd00d12ffe2ca807691ff14f420b838f1c0e15c245fc0970865039e2c88076818f0b346e54077a04201dc46f4081982e3e6203bc0e707a2031c0738077117e23fa03bc08100ed039e063826711fe039c5ff8c4d11b92ffe07388ff018e22fe1338bfe81cf031c2969033018e01dc29681411b2e10a420588bf01ce103c47f826704da14ac29387051f3a3b5c2c48f4d11c639ec360867d087605d43df4c51894e39fc1fc408187aa099c137826d0a5a05042058fdd1f7631440748099012a00ac0c383350102056245fc15b06b23baa330c55518e9197e22d8c608bd705041614587882e0eaa063c0c711bd148624f88be87ef14f407b8eed077b19841de43af87120eae35c86b70cca305c1d783f6818f239406383d10b0e23fc1d585330826) (ReplayFast.packedGroup 6 0x2a4230cc2e715e5184e30986158452141405a82528c2711cc1148505016a0d8430a86130c3232a431c864f1bd60c7c6a784d50d920e0c17682ef082a128c1a68af71fe22bea687cd0f19ef04a45784423a1f62b9c683812501a20434572816b02d22bec5798cf71e92108c7dd8182a1f7057c572812914a943e66638afe93cf01bc0ae49b9859a26e24ddc2cd137526f64de89e6a1ef0f6c15b50f5977e36a2811c38f204543c61138744a08b00a40ce846f0631346602e90f0998b006c03f4c4781463312528c02306ed22be528849f115d2e6e65c838097130adc6d44b4d89b23462563cc9f152e2b0e008831a957b07745d38bbb03b62b720eecabd03c607745614abd973a07a4564443d887a4112403cb4d17122af23ccc8070f312b0629584b1188d2afe0d2851c900f05d4403478581ae05120f3c78503ce2e6c55f878503ce2e6c56041e78f0a079c0f481dd158d2afe0f08abea1e70e4c6ba443f86f610fa811c32520460fd2878c22d193543be293852b09053af65c8811716e12e6e0f181eb03d22e6a66ec5271d791ace3598cdd1d2d43b6014802704e143ae01383a1028a102a874c23b013d39a61ad83231cd1439e87281fb1fa1439601581431f85438e229802703fe09bc6c28d23058e0dcc0a18342a1c307fc28e821d017201fa86fc3731a2d4376200842a9e730d646b14c5182da41b23fac19318bd1fae083802503ad1f8e3f187eb0fe9309e6288325184e146c79c4c51864a3142814c459097106c60ff82050361150e2a19028a1b72eec5bb827517c9436622c84e709711a1e12586869e0336d478050d58a5e12340cd90d4a1af07ec16350d5848a0a440e75091a12200aa84ac3752129434e19c8edc973f153c2738484958b0e6c8344785973e1e145624b9f973e077c0ed8ba2973f2e7c0f28baea1a30f7c18c50cf88261d22621c5370822310a1dec53d077a15d2866c3870a7a322420a83bc9c930e3c7244915922a0b1a83ec5391c953b8622c907c988b123c262853b1889382e26c8d5695172f7423b8bb0950b08c40e249b78a4a26da53fc36d1dc129f605180549197058c05985d09193090c10748c5918229fc46288cf091e232a461ce0b0a1d230653e88c91186125446048c98922126c4644a7d8932127c2508a7c94ff2a2c542849714fd2a2e249849d1515432e0f58056a19300cc02940fd83aa0744146819a818b031407e50c7818a04ea862ce37040d430e1b884011d3543061f890bf86e23a6a85ec1e308ee39f285dc2ef06ce0c7285cc02f00a542de06a810e9097017402d8b048f4b212c0ba87a4a16b1f343e484150fb142ce0cc823f039d42ae06881088d63003400986b0a153131478684970d57094435550a7882a05d43cf484f909e05d43d4509b847a339c6154feb86de0d9421c427f808a011c13f4fcf8672102a085c0c902153dee12381d499c714d46714cd5815a335402a4f73882210ea2d5c5ab14193dc629a84cb0ae13d2e294840708160be47f84e3f9c7e15d2756c371068539762848e5d08c9346622c848499c30d042024687889a1a1c347909b08cd129e7a584a698bf01047854b758d223fac5064b5f80963f0c068802a967f11e423a8bea955b08947564203840607dc03b47458086338239ec13b210e014a390c36705de0c6a38ec0d1167d1c2e0b78d188ddb12cc77a46eb88a612e2374c4db097115a62b487188dcb163404d46e38b1a0aca2b4c09b0b1a15a436d46d7815a01522b4c56904e61c84049818716bd15a604d870b04ef1d94387409b8ad21c84026804b04ee1c6460a86b7182e1cdc64482cb01361c2c15482670e1d026e390809b086209dc38c87370dca305435b8c170dc61b5a372cc150d72194c1f28a0d0e291b8e13b82730aba0aca36bc04d082a1b5c64446df88b2361213bc7190e421ccc39b841504ed169e29e85a719111b760a08f7a8daf42ac5dc45698dae15a413b87328ad31b5c399854b0a8e1c84049801f002e0f8c2b483ed01da061c3a290a68daf1b5c20787210aba149436e86df0e6e154438c84110e3a1bc46cb870e8dbf1c2c3908099012615b420a82cd05be1c641ed81870db60ac40ba8b908dbb15642a990a90e311b5e390809b0dbe0ee436b85530862154c29385250e6e1bc413282cb0e1e365c1618c5f0e391b5e39085310ac61b0433e86df0d72194c36b86dd07ca1c5236ec55d0096373c21d80dd0db91b7e36b83db0e311b760b98f728daf1574026801f0dda099416586d70ab23f3a36bc6dd0dda1b5c1328093030e157400f801705621d1407683d1059a1cf236ec6d70dda15b404981870aba026c02583b908621b741588b75155a2b6a36ec3b90dda1574026801f04ca0b2c7e746d78dda15b439085250136099416686dd0dbe155c2ac86d70dd21b8c21886eb1b2e1b92376cf710dda154438c46ed8a621bb43904f719ee2154c39b4f718e42024c0c386db0aba2d7e158804b16be1c2a376cf710dd91bae29885230ac62d8435c84bf099619943758c0921630c8c25b50af89660d12856c4bf16c142ae025827516e942a620a8736a14f1bb420a86e2a14b104c1d750a3834a3742850c49b1eae382e7058560a13f0eec350509d84ce360284dd039034a07bc10c476d8eda319a7a0c44b0d9e1b4436986830d0a16a47a050999b0a07fc75950978a22)))) (q (q (q (ReplayFast.packedGroup 6 0x21600a808515fe08d489840ff89ee03fa042c015044202fc012808506ea0dcc57a8afb15ee08bc0eb8273053a2b8c1dd870b09ef30e4390429d804a0054110822f03ae034406a829d052e2bcc6aa9138845f021457a837315ee0bbc1ba8afb002a023c05f80270032007c238831d0c5e17941178fbd1d2e022406c8ae4845f0214278847106e62bdc1ba8afb15ea005411080bf004a083c576822d15e60b846788273011735645714085802a088400f8025013e02141078aed045a2bcc0e8822f22350216110801f002a009c00c80251f7a02140e8808988fe4212042c027003e00647de8015044202fc01280d5074603641cf8ae306962b9457b808508e22bd416186b31a1a2bea042c1d709fa0b4c7548e12802b021411080bf004e006400f802515d608cc118822504562bfc5798aef15da2be400a8ef1013e2b9c54880891f7a0af4572808b0412356c6798ae91be213e427b803303b62bec2c284370bda03541d18ae30696045c57b8cd7210e3a5a2f6c471011e02142978af51aba342457b834d1d01022e575822b15da08c45798089057a009c00f80191f7a00541198aff004a12c40458afb0bda0e7c79a83cb01b517b62c48d1f074610ca045caeb04562bb41198aff09662bdc251823115e6022415e8ae5011e02fc1f98e970bda18f419682ef15e90226575822515de088400a8a9104622bcc00f8ef115ce2be41158aed04662bfc0478085004a083c16c8d9304d616248a08afb01aa2b8c84f8af4802b2bac1188af30442450c16e823315fe0dcc57b8af505de0dd457d801f04562bb41128aef04622bcc047808b011202fc01380191f7a0af457283f31d2e179c2f6863d065a128c6ad8ae9031600528a1c23315fe0dcc57b8af505de0dd457d822b15da0894577823115e6022c0448221017e00942768209041e084415e8ae915ca062c74b85e7002b00540198a90a2831614258852e8dc70a1c11086e305bd30b60b28c2ca27f12945764f2184d23c847c65139845a2bb2008c16d0b66011489a911515da16bc31680090022171c1188aeb152244e471e46c982da011489a8117227644f42d785b30c5a175407d801115ea0d8434d911508e21b2289ed13500a544ee0b68007000600cc07d8ae90bba38ec31b913988e21a6c57a46d783be1b5a89bc111030d2a5e54b831aa26b02bc5484e379c6e083a899c0ad152144c68808af2a25f0dac895512d8bba18dc895c3bb063d44a60068aed0642448e2388e3ca17f42cc02e8aec9a9b09cc0e74d19815e1d12675c22315de08bc6754a8584e601241b080af1a3216bc2d9862d191e2a140948ae303862bac1428e3d15e6448c57641c383c611dc0e14d19815e0444865805721922bbc0f18ae915d6064463b828b1a322b8a542c11106c22a44057847100921a6c672831f001a001c0088af700a616bc2dc85d50bc6323c3278a8502522b8c1dd912515f603e42e38d4d07020d3485f83f1080204ec5724d4d8a022bfc6638af31a9a08b45759127a1662bb2542c273224a2b8c145828715d62bcc0f18a84a24b044407d816102622b9a68cc0af04720134088836104e60a14146828303a22bcc238816d1a322ba486485af0c5a175434d801101f534660b68df7008206b405f82111a322bb2891c16d2229414688381e915d22bc41458c769a6f02ec69b4b4388e22d0c57c4dfb863e2bd25a1c23f15da017411c8aef048e2bfc0228221013a02d41b285050ba2172431185e509a61354252856d0ade2bdc57d843307e210045728dfb0275003e0b6804504ea1b143188cab0bfa003c0e346c58012002c5a1428195c60a5c579422f95222bf4050803303d201542d785b7045e185c577822304a6141c57c422f95f2448c05d8ae715f202842ea862d006611c402e8af505021a6c1dc80110d8a0234116822f15e62bfc23f848120a22b8c08b83bb01f62bec1398cc6a0a30a5c0878de981a64142362c0430d8a171c571815f02c62b9457982971bd134868918af899d72be48918af501762b9c548811702c201740218af90142025c35083bb21920ee457d85af0b7216cc2e3864f222a08bc5798aff1a42162427f8ceb0861448e1b08af4a243041c571511f844607c2886c3b90776443230ac16515ce1854548511d8c5a44046058af508e20c7a616c3631859347e2c484b31a3d446e5788c9515d1446623b8afca22f058c11385c6a22b01741168630a2272bc41458aea9bef0bd46fb50f195e21fae1458ae28c2b012457780b503ca00cc02a85af0c5a323c30a8aeb044a062c87d81bf15fe09cc1ba837315f62bdc714872102de05ac1dc8ae31bd22b9230acaef016a079401980550b6e185c2d7862d06ba444c238861515fe0dd41b98afb15ee017c39083b907762b8c09387eb21560a5c5728af302d243c230acaef03ca1852889cce515ee0dcc6a78afea223146454881e5221f00cc883510d821e2b8a885cde715d9442611d84f4a20f02bc02a5105816a141c1c1510385162bc2308c22f03ea18442695101850a2bc2551c05d154543fe5768de715c943f60f08afca1f702d411981df14fd35162c48e2e8e3b015c548417d869a3514579816902da2b94571871d02fa15f45fe4d4586e2020c04685891a42417c27f84a309660e045768d450c9137ae2118af09a9f184c57e46c99c7a2bb2309c61303d6) (ReplayFast.packedGroup 6 0x540ef91190961083e1b984b3041e050c1a544b19ad21ac419041298b3e135c57f812915d6013c571816700b62bd400a80bf003e08f40d885cf013e02ec5488ae715f2045c1b086e719362bec13984b08b9f135c57f804f15c6059c02d8af5008a00541ae837306ea174457b8afb0c6e0bbc1dd831a8b3f2bbc8998d210bf1135e0948aeb009e2b8c0b38af5002a11e41b684d70b9e2bbc89986b3152209d42cf8af28b9f135c0948aeb009e2b8c11d8af304ea06c435944d783622bd41b6812915d611e40278ae302ce016c02280150b9e174464086370d66135c57790fd16ca2a440098005064203dc63d44d7809e2b8c0948aeb0d6609d45798af506da059c00a805b008a174431b85cf0c3617242f2862108f202fc01382df0ada135426b813b09fe128c1f88a9104be025c57c834b19ca2bda359caf506da013c5718167002a016c02285d10c6e173c640812915d611e40e3462195ea0db40948aeb08f2013c571816700b6011400a827303620b3e2e785d1190218dc0e3cd25038d04a60128129059e44cc5b48aee859f34843108245059e2bca310c5ed0253009409482450bf744040e745f9809e2b8c02d8167017e00540228c8a859f013c571805b02ce02fc00a80450b921794696412995e62bd4317804f026a17e412381b108fe2b8c0b3805b15ea011400a80bf004e006400f80250b9e02443108c3702521c2c74a8afb07720dd4167856d08660e8c82a81ce8bf3422c87784830a52036a2ecc5af00ad167e11d824115de2bb489981df154512c613a8cc715e50dbe15e8aec86d3045c573428f83be1b5c00281be83e717647194129804a3532042ccab04e6074a027caf50252013c57f824715d608f45778015008e44cc0f980d115ca016c042862f0b910216094804f15fe09241218af315da091c575818f19323bba027c129010a2bbc11b823915da2bac14785fb009e11c419685a48593078c57e404f851e17ec094808515de08e4575804701a22b9411d823715da063c06982c903e6016c00a859f0b922bd423c8b6515e22a44055804f15ce04943ee428f81a22b94094808515de08dc576823915d6063c0f9809d002a02fc0138c990bca07d409d84a3094a0fc41a58af6810b2bd41478aeb22662a441b48af101a22b9406980d5002a0094145808503a50da60f58afc851f43f4899828f15f60dbc54881f3008e0344572805b002a18c465485cf19022bd423c8b650bf2004c0028273064231ec1dc811102190a3e2cf9133051d0a761738ae6851f07cc0688ae500b6005457a8479051d07ce094809d012a03445728015003e020c0b5815f02d22bec5738af3185e3bc41228aff15222bbc57581df14fe2bd2094c12915fe1acc00f81f3013e0a74575801515ea0284117ca7f152104a6359812915e60a7457580d101aa034c00a822f06d2128c61c852f09622b045768273031e31f261cc22f02522bcc14d82de86d308bc359801f03e6027c050812915e60a7457580d501a20054013905f09f211c427f8af506d22bdc61c8345069a331c57c827306c20e0466f81c486d31acc00f81f3013e028414e8aeb002a0d9c73e8a90851f17e41398d0e845f007c0f9809f014204a4579829d15d6011c0688ae500b603540698015017e009c2c285890a5e2bec0b5822f15ee0da414746b3853a108e575832d865a2bf2117c4af187107ce0948af3053a2bac06880d3036207cc11790fd15de2bc41638d12845f2bd414e8aeb036207cc576835d008e0344572805b002a02fc1178aff06ea0dcc57d8af702d60a3e04885e91d2d08be0c7835d01a22b9400a8b6508f2180c551863702d60a3c57d82ef06e22bda0f9c12915e607cc5788287084507ce1ae8097053a2bac02380d115ca016c00a80910b9e18c42f48c810c3632a40f98aff045e0dc457a8479051e004c5b290fd15de1acc2518c8709a51ace012820f0046097a147c35d063908be0688ae500b600541ae829d15d6011c04885e903e62bfc3188ca915ee2bd423c82ef063907ce05f822e8253034457280bf02520a3c2f481f3045f0dd41b9822f15f50cb60f18a9083e70a3c2f48129036203445728169053a2bac05f80271a4233c40f98af70d6634c461841f3825233c457a81b101a22b9402d801502d20a74575804701a6035469085d10c7a0b2c05f802505de07cc27b8d4715d907ce02384a3065a0fc4684852f096207ca684c583079610ca678c12903620344572829d15d6009c06a8d21051e17a405f8afb045e2b943598c39880e0d2a359c047094612cc0f9c1f315d918be1b08af8851f06c40688ae502d20a74575804700b600546908090825304a40d8d13515f104a657f80d115ca05a414e8aeb008e016c00a859f0c6232a409483b91c5a2bd2094c59f15ea2bc40d88129021906c614e8aeb08f2011c0688ae500b600540b485cf19020b2c06a80d300320094139828f1c66071c2fc852f15da062c87e8ea915d22bbc22981b11c35167e1b68af489ef0b0c107429da2060a72042c08915fe0db4238805b1bd6167a00ac221004a00540e784f715fe2bd40428015011e02fc139826b0c5e11c423f84e709d2022482780d507462b8c2198afb225a1c2a317c015044217b601281d089ef00541108025039e08d4579910100290a7601281ce810b00541108025010a073a117ce9715ed)) (q (ReplayFast.packedGroup 6 0xa0c6fb408b811607c424381f1011633b457a90ef15f2003c89a822f15d231dc0c885571bed08fe31b85b9220d07c654881f115d605f471d8ae9036208bc57a423d83360742117ca9100660d740078d5d00aa2bdc2d783710c5a2bec18f912b21e244320f8c08b15fe2a4411981b115ea0db473e408b952208f457c809f226a0d741b9837515ea2bdc57d8ce500be18d46548c810116083c6ae803315d238ec5758e250b4a07c45798aed09da386c15e82b91ab5083e54881e303d22bac71d8ae881172be4548837315ee2bd467286370b7218d46408ca900be0dd457d835d226a08f427881f115d61204045905100a62b8c08881f389ea0da2045ca91001e000c0198ae918ee06446fb8273052a022a0f8ca911c4a070c54f8af2838f08a431841c5878a2bea0dcc24b15fe0dd457d8189009244d41ae819103322ba45768655013a18520dac16f02e20a020becced02533b2405d8ae715f203e6578827305160a1457186c915e502160938108809f08e42fd4045843e379200ac1651c51003e57a862f15f2003c0dc8ae6801f071400781b515fe083c0f98afb036203e40428aeb15ea013c5718045002a007c84a8a9115de347409486350c6e32042dc828f01e6015a094caf5010a2bac00f81b515fe07cc57d909515de07145488aad08e2013c5718015008a03e400781b1041e34741ba809f02522b94013872106362bdc009840102fa0d0a0e2c1b515fe021457581f315f6007c0dc8ae7212a2a440ef8aee837306c407c8af5009e06e457141b5836203e457a804f15c62be40da8ae703731a8454841b58372003c0f98afb003e06d457780f9010a2bac00a8af508f2387405d8a9106e241c412f8e2d03b62bdc27f863515d2186c108913f09a506e657a808515d606c400a822e836b2bd40428aeb152243ec57c400f81f202145758af5009e2b8c00a81b1036a2bfc23c800f15e608ec5778d4f15f106d607c808515d6013c5718015017e09241218af315da05b413a8cf881f306c457a804f15c60ee40428aeb03e62bec0948ae5017e007c0da816102da03e45738af30886167c548832115fe2bdc23c82ef03722be487d869b15de18cc70e8c37205a449457841b98886025404e842b027e06120dac08515d62bd40e38af3036a08ec120824915de2bb457f805d031e11e487e8eae836b0ee40da820f038a2bfa0dac04f15c6021457581b504e6071c5798af503e62bec0948ae5008a00542e48c99047e0a740dc8de703e22bb214ec08515d604a457280151546442a11fc27308f243e20dacaf5077202140da8aea838f2bd40278ae3077202145758275036b06d411f8aff041e44640278ae3002a011431885fd1952021457581c715e908fe0da808515d62bd40278ae3008a005423c82cf038b2bd40428aeb08f212fc0f98afb02522b94013801f00ba017c3948aed15ee0dc4200834b013e22fc25a8f0e836b021457581f315f604a45728af5004e02740da805d00be2bb457b824308020d2c57f8433096a11e47878728836b06d4577808515d6013c5718045002a18c42fe81c515fe090c57690fd0d8d071657a801508f243f40e241b5810a2bac57a804f15c6011400a823d046e2bfc576847900ba06d4719408583e62bec0278ae3008a005416c809d047e091411c824715da2bcc5778aff00ba05b489985d10c7a12c414e8ae7010a0ee4221842a810b0214238804f15c6011416c823915de44cc00a823f15da01741228af302da18c46548dfa853b0b6411c8aef048a1862042c2d904722bbc1228af3010a0a72258c12915ca2bd41f884010d6a2bda042c2d9047e2bb402e801504722bbc899804f15c601141228af302da174431e824715fe02740f98afb02522b9457a80850772110c190842b15ee0fc435a408585b208e45779133009e2b8c1228af302da08fc576805d002a02fc012808485b30b6457a804f15c602fc01285ed08e20c7c3198c37039e09cc743913085b32be40f98afb02522b9457a804f15c6005401283b905b203d4548811715ce110c1908af70962168a16cca91009e2b8c1dc8af90362005405f802505b2172c0b68af3004a17ea2cfc3751a890c861b890dc85b307cc57d812915ca009c02f800115ee014c1b88401068616e4215834d0c9e10d41bf41f3804a07cc57582d9048a35340f98aeb05b209140278ae302de2bd41dd812915ca036406b8015017e009438585dd0c6e06c4655805d00be00345768af706420af42388ef903ae12d414c852e896311c40e842d995e62bd405f804f15c60b6438585dd0c6e32840f98aeb02de0eec0228015036232ac88a912885b307cc5758273009e2b8c0b7840f02522b9406c802503a6073c5578b4283e7013c57182d904ea07cc57942d995ea0b6457f8479009e2b8c0b783bb002a02fc0d886c5195507ce2588aef15ea0b6457f847903e604a4572804f15c6005405f827315e2379c16f8aed0b1a01740d8816f077637d464f41f395ea013c57180bf046e08ec5768af304ea07cc38542d989622bbc0278ae302de2bd41dd812915ca005405f823d0362083c64f8cab0b3e0444139827515ce2bcc05d82d9027a0602107c12915ca009c012805d00be2bb41078af68b3f06c40278ae302de2bd41dd8015017e327c08b8a90896312c454844d789662322258d133009e2b8c0b78af50776) (ReplayFast.packedGroup 6 0x279c6f2400b800608c4579823315fe2bf464e801315c62a440028ae7022e022c050800b15d2335c2d78c8f0006023c13981c315e9002e001823115e60894577822b15da08cc57f808b0012004c5718a91000a2b9c08b80a1012a386c1088193057a096c1048ae509b60b7c1398057190a1b32004c423000a2b9c001808f15220024579822715de2be407c81c4800b000c04580bb15de089c579822315da08a457f822515d6023c0098ae315ea00142d7911d07720eec2cf8afa800b022c05d8aef0006089c579822515d6444488d40039a4204a40028aeb000600268808a9118f22ba40f48afc8007001457581290006044457882850559000e0098ae3000606d4001823f0b6e185c2d7860900262b8c0b78afb02ce2b94094800515d600240d38aef01161464005829105320154574808715da06640224087811602846f681f1094613fc2828df115fd01560458093001e06e2005c003047e16bc304801315c6059c5728129000a2bac00481a715de379c576911b031a447a001c129000a2bac004801315c6022c0508a91008631ec001803319362ba4139820e8013004c571808b01420254548805d00b6021c000800915da2b9402882bd0b5e175468880fa800b2a440028ae90316022c0508129065a01542d78c8f037e09cc0058609045e2bbc88f8aed0382004c57182371bce06f40b38ae480170014574818b065a01542d78c8f037e04a404580a11522010c079800b0b8d01560028ae9152200cc1968054800b0cb40458093001e066c12985af000a180c2fe863701ea017402f8aed0fea2bda07aca910116004c571811715ce146405080430c6203d457a8d1b220d0016196808b00262b8c548819b022e2b9c28c82530b5e00140df80f301ee07cc57a400595220014883425382522a440098ae303360cb404580a10086323c00585c701e6059c0b786c715ca2bec57682bd0b024132005c05d00b6002c5768ae5157606fa0cdc22f15de0cb4094801315c6022c04a8a91046e066c0b3816f02c22b9457d8ae70a3208fc2d78c8f15ea43ec57f8cc70b1209cc16e86c706dd08fe04580a10e39066e196819b011508de0098ae301160284548805d00b6021c5768ae51576176a117c32d0252004c571808b01422a4405d8ae702c2176c13981a700ba016c87f41a780262b8c04580bb15ce05840cdc0a11522010c2e385d88253004c571808b01422a44579816d034e2bbc05d8ae7022e04a40cd8aea8253069c577812915e607165488c7715d200cc045801315c602ec573811715f205b4050804321662bb488a85b32279069e04580a11522010c0098ae315e605b40d386310bfa171c2d781c515d609d414741c582522a440e2803315d2083e0c8808b012a073a0e2c12900262b8c579816d1522010c04580a1034e171c2d780951d9e083c57441a78116024c007805d00be2bb457b81a70fea2ba20d3c12900262b8c5798a9103ca069c57582750df1069e85f812995e604a457581c515f2003c02e8aed0332017c57b808b0126317c574805b15ca0024000827300262b8c0d38aef017a083c2d785d51d0e0ee457a870b15f6110c190420f9522079402ac08b014201520e2caf900262b8c0b68a9101160284049800f034e2bbc5788283051a06e4574803303ca1d120dcc1911bed069e0458a910176069a094c01315c62bcc0b6808b01422a44094819b8592122a094c27300262b8c579816d01160284548811715ce02ec57781df15ea06e4000800b19061b5a07fc4370839004e009820f15d5004e57a80130c5a2be407f83b906c2446418f40138116004c07f8a91038a2bac09485550782066c65a9113038b16bc54882c90116004c05d8ae715f203fc1dc80a115220f1457a8afb06c2059402b81f3022208c457886e315e5004e57a80ff077207142d7862d15de083c57582251522022c0ef8c8f001e2be405e83610636004c0df82731a0e2bc20e2c00f038a33dc08341c595de083c57580ff077209cc0e282251522077c045836b03e605945738519220e0a3c0038d490c0507ce04580a11522010c0f98af8841f003c67b9103020d07ce68e8001220d03fe00780fe8117022c57a41b582c22b9a07fccf7021103ce139800f022203cc89040f58222003c1dc80f50369022e57c808b01fe2bac1128a9103be44cc1b091191cf906e602185c70c621d1468e85af0bfa001402b80f7037d06d60848ae281ff03fc1238aff01162be46a78af481ff2be4026808b15222bf40f5809f03e62bd43098aff03720dd41b981d715f62bdc13981b521e20eec07f8721000608fa0f9cafd15ea11c41ae8a910116141c899861315fe0dd41b98afb15ee339465486370c9616e488286bd219610d489b8ae683e3088c129408b95de022c57e41db846e2d1a0d8d0b318ee08720d3c0f915cd05f60ed818b0066441c0d385f70b6d022e548800f011611c410781f115d605f471d81b115d200cc57a847315fe01541b983750b5e2bdc57d862d0e422bc41dd87eb221907c6045847715e9022e548808b009a2bac0f187031522022c0268aeb03c607c4117804b15c6026454881f30db108be2ab804d19ba012c1528af515222a1457c41f1811607c404c82df0b1e097a0f8ca91009a2bac0f18af503622bcc118862f1cf9022e548800f0116078c0f48aeb15d22bc463b8191051a))) (q (q (ReplayFast.packedGroup 6 0x12642b047418e82214a3fac37306851fae12887fc8fbf07e425d47dd8a5614a43edc10501b51f4e8408e608c2f06f412286168ec72efc2ac8c9121e9091e295852083af302c0eb82470dd51cb61e28d511b891cae4dc89e28e47149c2968e368e3b034c087470b8a7214cc4e44545938e15144ea4703953a0b947aa46f7942629c2052c15f01491bb629e8f8e8d670cd487540ad815a432a2e0c0250d6505a60b485c083bf077c71346e786ce1bda12ec21304b91b8e22c8b9e8dc3028c85c46d9805e29f236bc3730dd91b362b68f4c8a8315742a046c9829a0b22363c05910951b161b8842e8d6b09ac82946b380324172358c53d18951a860568d5e8a8314cc2a0465584d23e3231ec4a30e4518d605b8d628c4302dc5b140a5814a05da062c167018918662008c308c2f149475145fb89c63ba22fbc0e901c6197a2eec24503a9066e2fb89a90b1e18644d585dd131e26b40cd8621135a17ec2ee898f0876186461f89aa8bf717744c781750fa617ec1f289648bf717ec30c86171355180e1c283a88bf717744c7817507b61f4a174c2e91e3d17de30c89ab0bf617744c786030c3226ac2fb896506f6254c18389990c5f3ca42b246038c32180a2fbc619135617dc31783d112e918be30c89ab0bba263c29b855f0d7e1b042d4867d060a3f344a94627889628342478f4f08c918661f1861912c9188e6598c148c4310542098975130620a4708893e8c3318641f687d28c373ad454a82471d9d186630c83d912e918662ee898f0c3217744c78ff50c29186620a858d1359185e2d5897489a701bc05e419b881e26b429986170bba066c1dc842d0bba0ee430c839509a620a230cc9ad12ca17744c787d302ea3e0c06e893f203a20a230bc19b135a0fb44d583e50eda2592269d033127d066e0cd85931356185c3e9819b09fe25d42ee898f135a1cac3968c6716c20994360823505963a2c33e893f087610e47f5826711962ac431182c12246134a30bc19b0b2617744c78175195a26aa2fcce3d0581066e4ba85f913320f644d589a9135a185c4d0819b1e21185e2aa84f988a23ad427c84828c2b05d421d44f9848e13e22fcc9a90bf2127443c45f992ea17e41e889648c27072c0d145f9935a0f644d58f29196117b62628f411e8917762ee8f308bcb3d6416145dd8bba16444d645dd8b2e26a42fb85dc89f30dd427c45dd927e17942078a9d059632c42b68e8b1052099c2f2840f058605044c1818d075625d41c485dc8bcb165c4d485e51052185c2c889ad0b2a26ac29985970bda0bac31386bb0bf215822f6c1730c2e165c4d48591135a16544d58533127e184c13185270a56099c49485ed0d6e305c30e85731e1a30f425f89a1036e1232309c61311ca24fc30c89830b2a26ac49f85910c2a26b230ccf851dba3b6c0a08d971c0e07ec01b82f71869185e4148591135a24fc1658e8b04ce0b0c2ca89ab0282260c30acc670d7206343298975079e32f44b246138b2e26a443c82510b2a16444d689ab0a66392c49f86151252099c25086b90cca383430982cb0ade0b0c09a88e5105228540a0832307f2260a309c597135221e41288595135616444d685331c961b0c31486b90ca6184a30ac597135221e41288595135616444d685331c961b0c31486b90ca60b34309c2eb105223940b98ddb076e2594223901b1bb51826524821e8c0717dc4d545fba02a21e22fcc9a90bef128443c45ed935241f443c45e584a221e22eec3cf12c9176e75e8ad48bb32e645bc811715bd0a9e15381068b9f139c6ab45cb898635bc73945b7897a12dc2d2c24309f5168e26281a68b3f11446ba45878176061a2bdc4972055148615182a5048a08f228ccb8b16d6045c56444f19e2a1a0226dc25117ad12c60d286ca8917112428a8e510971120666681ae8847341425e441d86c21a821b7c16102ed0da613582691cc10d2e2619038806f056401b8156865b00f401c815a85b307fc8718ed91eed0b3e2e6905f05810b260658146853b104c64b42998fb224bc4ca897b1ada2622147c4bd043a0a361b98e9c8513284c53d428188c2023213ac49b1839044e29e8f8f18c2375436a81130dc1094e0ff821c847f0dec284423785f20d22118ce0b1d623b82117c4a11c96094465d420f89b21b7a104c4df1a4d07ce2c88533131107c678e835a838f0dc404f41c596e62d5c08a8ad88387104452c41c1947a105452f41bf94c20f9c53741bd8a4a14b415141b9a09212e20dac3251bbe0fe20d3c48f089639720cdc9a1092a26a20ccc04d037106361c785868253081473040f9a052086425f8e5e81eb148453a40f383fe12f2047c2890af60b7a046c3390979022e5098570810f14ac29182a080ab0d8c0b885c680a3092404f404f822203ac54d40338162071a016c7db059a1f7a009c0b31a75004601d8f0a801f13cc27d83730979002e055909e80130ccc6ab400586b238e2001c00904e6002c575801315c6000c045800518ee2ba46759126800b001405e808a8013001404580bd00162bac001801315c6022c0088af300122bb46758ae90322013a004c01115e6002c575800900262b8c548800515ce045c04580a1001e06640228ae5192600b40198ae9042206b2008c08b15f2002c575800900262b8c548800515ce045c001808f011a028489d80510b5e00443b140459c42) (ReplayFast.packedGroup 6 0x5c0084c4d802e37da625c01718bd014600b8050987f005c8744c39802e439a617c01720a9306600b90e49823005c6c64c0d802e3f425dfc01720191a5e00b8696973f005c82b4b79802e3c2a5b2c01720ed2d8e00b8bbe9687005c7de4b3f802e3f0a586c0171cc12bfe00b8e1c95fb005c6fe4afb802e3bc257cc01719e52bde00b8d6695eb005c6c34af3802e30ba04fc017013d00ae00b802a95e3005c6064aef802e3042576c1411f412bae85582a295d31bd46c24ae78822188a572c175087d1d960f7824b1cc51cde24d862e8e6701ec10e46878b521a1c2854727864a36f2036c0171f9e050c6ce8339057a108c25d8c2f00da0d6a38cc1ff1d6603ca36ec6dd1ee91c562968f748e1f0dd46814705802e1a14670802a8dff14bc37ac0171a091bc627386de8d5f07ec03d82f3002e403401582bd0d5d1b9600b8edb1b2e07ec3424277803201d410e814b0659026e15e8148813302ec78140938192042200fcde90211005e00f80170dca0ada026c2cb0bd5008624a86f0802f1bd400b82770e29005e2cb8021002e026c0d980990126013412f81e68de314d438c409b8dea1c5404d801f05561cca04dc09b0e2a1c9c42586b90d6e1a4c60b87050de21c3c76c876504ce066c6f1873681371c542ab8eb7009a0264049809b04be008400b81b303ce1bd204dc6ff07d6026a38cc4c116951c5600f82af0b1a165404d46db897e27222cdc07b043d026e1ed809a8107020c02945699c860ec200fc01f0db60f9438a86e50ad21cca13bc3db04ee026a2b4c5ab003e1c641ed86da809705940bb401f803e005c0888569074e03b42cd804b002e044400f83a701da111c54d45698e2a04441e883df0ad12b8e1db903e8dcb16541ec86e495bf0f9415b4ac78e0214a46ce4ac18aba0fba55fc3d921ed2aee225848f08c92ae62968685040a0b1a557c03f1f2d2ab60ff8da3058a14ac1338c9d1b092a8e29782bf218910a62148ce8953f14ac293852d09123ff48774a9784821c8a548c32318112a1671e8ecc8ce715ec339850a9507115c0c8846e94cf0d3c033400b97ee2fac1b58beb172e2fd45bb800b15b9279e7e389e712f9290e563800d152d289602c805f16190ffe1ff837120d11ba625b86e88a0b10dc52144db8942136a1b6c36d063d13561b282290a0a13524ffca8314ce28947f089fe922f094448b470b8a6e1c2a3f5c35f069e0dfc65c806489bf2f14848442b89be10aa374cef904351aa6297868587460e84015461f989a192226fc591086512c63b689b084eb0d94282838280d701ac13a84590d0a163c415427580d6204c40c81ff1b0a1ba427387ea80d7206440984b11b0a137c41786a9102e14fc16684bf0ae61b4430f8a7d01e607fc37882df013e0b04162826304de09b40a3834121ca1ff4035825314e20d4c0d58511104e209413a882a89bf13ac26f87eb8d0a20aa258c6a9102620640ff852b08b20b0434282df1056092425846a9902620640ff86f104ce0b0416886a90a3a094c05c809f14fa1164342882b04121fac25d4a7d81e60dcc6c246a99032204c0ff826705820b2c41786a91b0a29f425f882d0a6615cc36886bb150a20ac72587fc950b204c40c820f104e212c3fe46a99032204c0ff86f108c2114c22c868510561aa425d84dd19e629c453fc03903651aa622c8685105612bc258c593104e20b4342882b102620640ff86f109761bac6c288250a560b0435488171e660b4425887eb83fe14746798333067e438400c8d288d5312441398ce3034a147412a8ab88d0b209c409881903fe1bc427f8a7f0fd614ac2298da305822094342882d0d5212fc26284bb105e0b5467181a50a3a094c05c809f06660cfc67a90e08d5320b440988190a6a2d2c671824b157d1a1640c881303fe13fc4138a7f0fd614ac16082cb08921ff41288a850a161aa43528685182e150c70f88171e6620ba542c4c50b1a20ba53fc4970ff91fae40c881301e636141b984bf104e20ac3788a91104a1fac28586a70d0637440d2851d04a641d405c809e8fd7206440980f30de2092c538851d00720694365882d14fe2a141a08fbc84eb206440986df09ce20bc25f827504ce205c63886d30b521fac24e87fc8fd71fac28542759032204c36f84e7105e12fc22c81ff058229fc165827510592a46409881903fe20ac2298975097e1ff4128850b0d4a2a4460b84e7105e31c440b82670aae368c6f9891518252a46415881310322a7c3fe825112ea0dcc25f84530de2209c5488341150a20b429a8b4a953f147412980b91e712a464ba845303fe06ac0d48fbd1fa200ac6d18d1701b2385a542c813103229f46c284bf01e616344108817064620bc63886cf0cca16544118f37181220741e9881e94ff29f46c281ff202d29f607981ff1cae153413389151826368a0bfc17f017929ee23081fd097129c60ff821a94df0dcc8574a618286297e1d180da94b3016c6514a4386be02cc00a8cd28f0b0aec3c249e7932a105c4b749d5948629d24e4cc0f183231c24dccf5b1ae63f2a42bc857101e124440548578926127c42b49ab81ee207a4d4cbfb167e2eea4d0c33f0841266616d8fbd1b81263e5df908e88431084204498380ba088c318497583fe1baa4b2c5270a5612124a9c1fd034524fe19c8d56919714ec209857490f30dec287484b8a6a)) (q (ReplayFast.packedGroup 6 0x79c28981dd0b2e120c294858f0596103c1328cbf085a22cc07a9033109e188a0f3cc930aba0adc03883d10aae163c0f3809d1d3e3244877802305ba0a8c8558ce9060a21120f3c55d192601c41e8858f056e155c0ee81e7039a165c24184591926163c2898cb905b9079e2ab8b4d090a259422e82a52156144c5008cbe83bb1574649807107a20adc2ab859721de120c15190ab15d620642fb8fba80e301c464981dd07b6163c0f384e30759079e64981dd07b6163c14a80710aae079c04b83710b2e3a7c2898483085a41c4294840b0e5a0f3466985630d7220143298276900b201424f8846879b14a4205813f142a0f3403a865e8e5b14a40e58185029e40cc09f8ab50082197a0f3c1dd00e2324c1ed81e6879b116c0ae85c101ca197a14acc9300e207741ed8294875b165c21842959956079e2cb83ac80e3079c03888191926136422c8d85102501c664981e71032008c6488c930b1e079c038882f0596306c25f8cc70a25079e6498557046201c40f381cd1926163c14a8cad19210a5664981dd0b1e165c0f38071039a32cc16e41f19b661b3a038cc9303ce072c0e685570e5a01c474f8ee109b2081c097caf90a2501c639688190e5a079c77c80710aae324c81e812f09c6144c24190710cbe01d4020821c825f0774038903d0e5a079c6498597039a0f6c2c785570d2e134c09784bf13b6052647b8c8711bd04be2898cef02ba039432f848280e3324c2ab82310e5a079c0e581dd0aae324c1e6807103e2138c648814921de120c1978529052a30d408080db025e0a8a0f8cc9303ba0f3439681e7039a0f6c0f8809e84ef283440e41f18b1e334c2cb85630d72194c0f884bf13b6338466641f18a2602e40f84071879a1cb40f38ef90aae324c03884e30a2641c43998ec704ed01c61e681e7039a027c03881f0879b1cb46498557108a0f3440c484589c6324411b8482879b324c2c781dd0b2e0f340f381cd09a509de24182770cbd1cb664981dd07b6155c3968a990462163c66985630d72194c0118405070a0ea440e472d84ce324c0ee83db0aae336c118858f19a6165c2b186b90ca60b0c528872d199a22ca396c1350e5a1db440e472d8d721994422872d1c8220fa396c72d1475336e13382c31926155c11881dd03ce07340118c910b2e32cc66d81469967134c03b4c9189c60dda269c697013e2be42694a518046285403b472d893e22aa0f3cc930b1e155c2cb8a5103ce0b2c6598c910e5932ce0ee83db19c91cb6396851299230b2c2c7823b128a32446594ce5859625144f3826483cf324c0f38ce50a222592672c1dd0aae41920f3cc930aae2d34528851309ca328432a8e3703cd33864f38b6094a3324c2c78ce114a1338e60d882e99672d342c784850a5232ca670c1dd05960f6c6698487097e158c60d86b91166194c666ca0d1152127c5134cbb8262049c1524cb995f233344094a518aae099c83281dc8e5b12fc66b41e794fe06bc0f3885c884b1f943a443cd91d6239446b88df11ba3d8c46c41dd8aae324c2ae8cb903ba0f3427185131e42120c22d858f07de0f14212809d20e240b41b8840f0aba0adc84482cb05ba09943968c3519b62854417472d8e5a00dc417472d80320af40a38075149208721e6ccb90aba0fbc0ee840f19260f3413390ef0b1e12fc5b08944879b0f340ee8cb90aae1cb42418a510aae157415b82a31cb20e6c0444a5187920222396c1dd079a0734649847f0a260f1422c840f1972155c2ae82b705460b2c132858f05ba333441743cd83ba32e464983ad0aae157466e83c51e250f060398e8883bb32e42ae81dd07dd0a5e168809e83bb324c65c85571b560a5c0ee908d09c63a7c81683770a26117422d8cbb0cbe41c414a872d00ea292455a429586120d220eec55703ba0f04296829507990f060ee8c9319720a5c528855d056e07342c7808907820b746d44cd798362512528c1dd039a324c6d585571f0232ec2898d3719de2be481f815d102507766498dab0b1e33740ee42978aae0a5c2718e9f14a10a5e1338dab0b1e155c2ae82b703ba072c66b84bf09b211fc67082cb052e306c26f803b0332338c0c1804f0f51338e03b8ccd043d33861338cdf9b520f040444cd78aae3e0422c8cbb052e144c57c8f6a83bb157415b8557090e420c15084bf0cbe0b2c60d804103ba21fa669c53319a5280657c8a0093b7224c24f89da99a714dc459ca4f093e22ca5b9cb73022e2b62575c26715d529fe10c8a7f0435333657c8076998f2be44094cbb8a520f3265cc597192532ce2028cad80460b72655c4e3090d328e1918d8a8bcb17941544ca18a52420a575caeb0585327e1338fa105a642ac1544c9b8396420a64bc13f14bd324e2ae8dd8992312fc60d4c8f83261a12645c6b520cd321e20a8b608cc30e743304c8580f605622d3c0f70b4d320e27484eb013d2dc610d8c3314fd2d565b88ad517c62f845aa8bdd00623b92640c095030910a60a08e4508522ab4775450f85d2143a2e7c3390b9d31f610c821d18f702e412f4c61a1563eea55cca551f75005e00b8ab898bf005c76a46a9802e1aa2342c0170d09137e00b84de931f005c4c74763802e1d8a4ccc01713311f4e00b87d28bef005c2fb4423802e108a094c01702510da600b8368838f005c0e3465f802e197a330c0170cc1082600b82088023) (q (ReplayFast.packedGroup 6 0xc62463c0711f4a26fa45ac13d177e056c163815701b601bc2238ea115f9202640482189167103c65148ad93ce1d22455cc0d0436095416f48a38a6615ca422ccbd1309204644085728c6b38f431a409b80e60d6a038c09b00e2211416988a280e301c442287e883330354151407190220104038845105fe30bc5b1884503321f4c06c82c3114721a425089408333026c408804100e20bfc5b185531482066475a485980ee216243bc039007a0572408c84510221fa242fc02b18222f1242cc85f094223d23f4cfc50fd1213e3fe84a1105521162c7809a8f6704040708c968ccf1a14202460b84ce378a04dc66707be026a27cccbd141a22aa04dc09b0c163f1404d860b00e212844b389b109f21db44bb460b8136182c3f4472d9562410c0cc460b8aba211415b8557102201c402082ff16c61144422872d0d522c3430584470ccd182e03882ff16c601c42288557013630bc419903101aa0a8c54d82cb0f7a1ec43da87b3197a105c3058650908b0fac333483388a2155c26f81cb1d69033e067903e8fd321dc24a887a8f7711d43dd46358c6a07423d9c7e909421eca27cc5571d6a072c58681b909f236aa408ca9500e11cb62ab8a831d69199e04d8f66877b204424c88588137165c04d41b988a6410a07ece3d0371026e038830b013615741f7855d00e20ef404d83690ab20adc33381050fa60ec204dc0fd01360ef403883070e5a114c18788331db2412c0d68cc9140e12e40a0883789ba3a6a419c3b104f6386c0fc851309ba134a396c3db01fa026c1de8071060e0da41d887d3004e1704070872d027a0b1c3f2cccb02b51cb64a285410ac61adc60b819b13ce35dc49e43b19faa217207ec3bd0aba01c4185872d07de01c41de809b076211bc22b85230a520da408080e101b604f407e809d03a20b7415440fd8fca144c57c80fc8fcb41242bf82a88e5b0ec4237810521ee1fda04dc0710616026c2ae83ef077a026c2ae807106d2156415b8667020a1f4c40943b1a0762c3204dc3e5013503f68398b690551026e03883bd06d2026c07e83db0a820ec42b186b90d6e194c60b830f05fe11b440987d302021cb44578a7d1166037453087e50a2612fc212896a8fcb08446ad82c101b2263a396c541100a20dc24c889087630ef4038809b07b6150404b818510261f4c08083b1026503f604d809d00e20ef41b4846f20760c3c2918c1103a2040415482dd07b615042b186b90ca622bc40e409b80e20c1c1de836910261f4c080809b07b603f423688b50e5a29848718833070a03643f28d5b097e144a419c0270032263c1608af90b9a144a396c07101fa11b41de83db0a821cb440288ad1146276464384bf0972386c28948058ac61ae43298a0d12691cb60388307077a204c07e872d06d21f4c1ed85410ac61adc60b810111660374419908b14be0aa440282cb115a228c644896a9067009c1a284311a9520162b186b90ca632f4419472d9c6238f471d884481fb01c41b483bd10261f4c04d810108de360c294852301fa0aa482f812e81fb03f471e8635847208621d8c5630d72194c06e83b0813701c440987d30202420418383bd06d21cb433385410a4a213c45980dd01b604cc4028a610c6a0a7c04d8af90435213e0389081109e22d606e88b4917707448248e6c916b1504459484f82662014640884e9167158c35c865307630ec440e48af997a0ec450680dd14c225b2451ca210932228a456ca170932227a427c2dd053d0ef64278071152a0c2c1b4855d077a0fba42bc55709ca0734242484f80e20c2c1ed830f08a2155c1b48eb51c56072c25f86a91be60e143f2c7e512d616ac4bd47e598ce2d8435c8db10fc9211e7f88022908b0254404cf79043520160e88c8102651fde29587f68ee714ac3b947f78a46199a3b9cd6508dd199e152866705451cb68318a831439199e54190608bf3025c0c243bd88a2155c6f9904303323282078c387082a0ef46e4866701ba03c43b945df881e104c708897e881b1a1420640719926165c03843cd84ce17e2038cc930b1e01c43fb8805052a0f34396827718ce05d436086c30bbe19f43148db71012126453288511532407416580dd05d607ac08e480980e20f3413b87f70e5a05d414a8c670d8219f46db8805116a202454c82cb0b5a09947b285f6879b01c414a87f7100a1574248849f07661eec0ba8c670d6e1b0460b867d1b6e22dc42b8a99059609947b283cc8fef324c2c7880504ce01c414a87f704ee211424c884707b6292c2d68c1505962a640c68a648bf317e4558484780e21fdc422849910a1211643a87f780e21fda402c0710fee225c24c89de8fef12443dcc49f10ed0eb61d68277082a17da1d6c3b3082a0a4214ac295075909de13b88ba8e5b1ee424c87f68bef22b424c8a4a89c3275452e43cd87660a546448290875b231c24c8a80852b124424f88cc8523157424888ae84ef126453941e9812e10ba0f3cad503d22e920a4c7b5053a1eda07ac3950a5d01c603883e500e203d42ab814903ce072c23f82910a5e0c3457841e7992601c42ae83d101ea13942cb81490596138425f82b721063b0c22e845b02120b7400c8b9f19c505262ae8c9300e20f4407a84e10aae0adc0f38aeb097e276c2718597039641fc0a48af914fd079e2ae82b703bb155c66e82a081eb324c03883d10aae) (ReplayFast.packedGroup 6 0x6c64944e19ec212b2241caef0a5d0e6e360867d02ea258421d840f07363da41c4897e878301dc49d43bd89861bb21d8c4c313910eb60cd9001134d0d763c98d790f1d0bf677b819a84c3085c13042c98036213a119c233092a1284405429183f6068a13bc32512b908ce406849910a9079e51f83a883b714dc29c89c48363121c65790b305810686840813388a23fbc2aa401b8b1e006c1858133052a006c2cb83d104ee0a441d685ad05ca188a099c3b100360c2c2c7847100e2157415781b109ca068439582db026506860d8801b07620c2c0d080710a220c3464e8481036608547ed41b1834201c447b41a18036076c1d8855d00e20abc185858f08e2068439582db03621394099c511026506c624380710762163c00d81db03420b6c2ae82af06161cac5f08be706ca144c12a83d108e213fc85981cf03621ccc5e380250052062422e8611094a043c2418bdf0a4a0d247f8840701de079c5aa41a18342138c27285cd212d06862c7851304aa08cc85981cf05be3f6a099cbe109fe2f441de81a1016a2ec40c482250265076e0ed8818846732ac57c41db80360c141d8807103b6095c4288af883b70ec400d830b0b1e076c1828ec700e201040348481005207ec7bc8f491819076e03883b10a2613941de84e30036165c185858f043e08640fd81db00e6027a0edc55d00e20abc186807f00d23d2405b802707ca30e41e08b5f07a222fc54d87e30d3d04ce0f08c3a80d30bf4015401b803604cc1d8830905f60c1c50a807b069a01c42c781db00e2163c16d872b09fe15741578be1164a02a403485c50c9e0e041b08bdc83b72d0c01186191b8105267a384e0803704cc1d884ff00e21574157801b02921f4c8408019004e074c2e0834903b602741ae858f05be2efc16485f7196e08cc5f08bdf164a0d3c054861f070117de038809d05be118c03889d30ac61ae432985f90bee222c4ec8499117117e65f08bb1174a05f456a42c98762006c0a481330fa6009c03881db013a163c16f908100322efc4e981d30aba0b220edc58f0762006c0a48af90762157403889d302661f4c0ed908103a60b261578513097e0b2403882db0932222c5d881e117a1076e09e826f0b1e37020a4c01b0aba01c41d882af0292092c12a858f05be274c14a859700e209dc2b186c30c52076c1668867093e24920edcbe105d610dc13241498762144c2c784bf1112052200dc3b100361f4c2fd8027068a2be41d887d3210217ec2c780710266144c27281db0dd21736037809e83b7009c00c8bbf1e92076a27ec03d02a9006e27e8511003513f600d84e509c60ec4099809f00de087c212c04109010ef685981cf0767064410c401b876201c42898255076632ac47b81cf003641121d9c51315f20ec2164c5630d6e305c4088944846717dc4a241db804e0064402813d133105262e6905f02923f6c53f41a1919229fa0a4c72b19ad04ce03883b10266095c2cb8097012a163c28984fd097e0b7c0a487d32102073c2aa882f18ce1ae435b8653182e200401380192102416461c8b5f115e10920a4c1330762163c12b8513097e1ffc3a0413382660c1c2c7814900e21ee20a4c071076602742c782df09c632ac87790b305822062099c59700e20ec41d98149118e1f4c00c807f004e420404e885103aa163c16f84ff0bf204cc0d0855d00e20abc4558c3916be076c0278abd0f621eb47f487b4826701c41d8858f0aba17e415787d3004e006404e81d505be13fc0998211181a0686417855d00e20abc2fb8c1b04ca2e445928bb117c202cc02c8047046630b2099c7d3004e00648408ab518722cfc5af82c9026505261d888c70fa6006403f8027210201c41d9809d10a207542c789d305be15742cb8513043617e425f8375055e06847c28b5f115a0f6c1de843d009e1e640a448ad877a01c44e985630d6e305c45648c787620ecc2c7807110a21ee2444c0710b1e274c14a85630d6e305c35c86650b2e144c13b84bf06e6321c4e48291118e354c4444851813a138c6558513039e33140d843b38b1e0eca3ffcc1b059a1ffa402c0270032201460645f780e2222c24c888087670ecc1d887d3060e006403f80710bee200457c821b100b07dc04f46e988a2201427286e9090d20160d0821a90031c2c402881c876701c42fb870b07660ec457c809f09ca144a3ddc023081117de2c783b100e215742fb87d32102006442889d303a6165c1ed82b3030620041378af91b8210f452a81430f32013c1de81490f762e2a400c0710aba0acc3e9801910a242040e98af9087a2002445c9bb13c921468408555060e42cc65a8dd68bef0ec403887b900e217da3dcc9d307670a5403885630d6e305c3dc849909220ecc44547b98f7221422fbcaf9013e13947c0848708ba42cc53f4291852217da418c5391b2107060e0841314890ece63884cb03350ec641883b084ef0ecc13b48f580ee23521cdc39b207a3e7a418c5970b1e23d403b807110622a5418781ad1506121c25f88ed1392251247bc51318ee121a418c85d093e2382395c83100e2220424f872a9063226c24f89e28fff01c43ff849f1061223e7fb8aee911301c4444849f13a2272c4e687491e6e0fcc7204889911e22243a448f591ea0c2c2c78a95061e06b40c8855511d623643b688da8aab155475a48f591c2127c3fd48cd85ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a23f3c7e7107e0e3c42047ef86723f3c20485290afa1c023f3c389070e210a215c68f1dad081e1038c49013a13bc215858a8fc312e425d845f06851ef610484b8884700ac1a084228b6f0dd42db47b989b21ede22c8f8081eb1bd407a47b5897e39d23d7ca5502ad10ce1ba84328f5b1a14203476582820e841a0840a8e57027416f439d873a3e52381ca33145a132c51c46f7a05a38ba2efc5df14563cf2374c095012e13ea36dc7f113b9177e51b8efd146917162ef85c4848712f412184b68d67330453446b1866e12f2330c371097518467e984068bef2b745cb811716ed177e0e08a6b0822294a2e2c1c114ed0a2650982890dee104452d457b866e348a2a1cf2b0cc200aa287cd190e8a028c59444758a1e11d423b8bec8a1f2ecc2398bbc801f003c25c42438486081a252c6f5097110a63f387ef082e1fe2210c2111f71000e018802f00050f9e2948525111d0f566018bcf094a30020e1ca5714da105c54741bf8386291c53c8417037d070e1f381c3037d09e683082a483633df42b041a182823dd4210868515ea00da0bec2670d662d8a085c17d125209e40d08307021506860be81a0821705f44918817003605f42b286c10cfa1ae432985450362042c1ea8919123a171465e892087ab151406e891d18b609dc490410b82fa205c0be801b02162494317891c821705f4085801b07aa234c2a1850f123e248c48d892b123210a41bd8c431241150e08583d502fa006c2c7850f8e16247c491892f082a1c0a258c1411e9505f60be819a85ab113c265854282fb05f41ed810a84ef17043e9417d82160fac0be8307096105f60be81b10a72006c2b086b90ca609dc506896f12920b544bb427792be251c16a896682fb151425882770036157484082af02fa143c2c7882f0db623da287c55d055e074c3fe8e5b104d05f62318a95174e074c0be427789620c1c25881b10a1e14e400d85610d72194c2ae82af04ee17dc4a342778a72006c2b086b90ca63e1c5f885f704ed143e2e087d30a890b561bd82d489631d940d8897112c2006c1c38ef28763006c6f742d585d2230a13cc3eb021506c61f2810b8336042c3e081b10216234a0d8c1b10216205a0d8c1b10216006c13c82d507621574258892b12361ba4308892689631594360867d12462b9449542d584f2006c08582d507631644433892b125e0bf6128900a85ab006c2b286c10cfa248c4958175087e0c1448d42798362042c3d689188363042c0d0c01b124a1cac2b2410b8342204c00d85df021606840d882d5061614e42af86bf0d1615743fe857b0c22209a0d8c5df10560686085801b034206c43df83b10a72157c35f868b0aba09e42bd901505fa0eb62c887d885fb0c2c18386110fe60dec3f04279876214e42af86bf0b521ef42c887b70a1e0dec18387ae836306842ef87d4834306841d884b1003614e42af86bf0b521a2c2c8887f04a215ec28584bf003614e42af86b7182e0eb44a28a9f036106862ef88e70962042c2ef8591003614e42af86b70cba187460b82fd1362114477689c9081e12fc13c81a112ed09e616680f70d62250413c8985036e3e223a0c07b1492166a258c4b10036177c08587410a72157c360867d0d7e16a434587b504a215ec80a850b097e2b041838f8b131a0dec4a847b590e605d421f830710d51d0629c855f0d8219f44b389910c2a103c4a08ac11c223fa44c245518b36026439944b18616042a16ac59105a90b262e081412009042e2ef810b0eca1644164439b843a3d4c10f410b8036042c3a088248217042c29c801b1bde1f3a085c55d0bbe006c29c855f056a042c5608def13160b242a8839a821714e42af86c10cfa0f44085830509622dda3d8cc310045177e2cb85df0036157415a81831df62e5a2efc5970a8a15742ef87b500360ad43d8830b056a163c3e982db07de068476290db01922ae23dac7ad0bbd1ec654a903b03a6118c5d3817d97762b740be8bf48f5b163c3e9813d04de37023d1cb7914291c8e04a82570e4608622efc765104a1d9400d85390abe1adc60b87a30b1e165c4cf898b1dda177c49d47a38eca006c29c855f0d6e305c4b8858f0b2e267c7cd898a8ecb006c3a0c5391bdd1cae35c86831ce51c7607b8b7685fb0bf463889b08dd326e43b280208d3f05d4426454591ea204a13ac0b504e9139629b8544883b14ec27240ff86c603fa1dac0ab0839033e1da80ce8b83009c2e0461980b628922fcc2b9152d17b6149871c851f0a3c25c44f986ea347a272c49d0bd902c605891168027059400940ff82ca03fa258c0f7096225da085c10b157112c64a48ae512dd120e3d1817510910b5641583b1105d0b264cf89250762266a0f3c2cd17c9076e16a809e8037139400d80710962186484083e505921fa418381a10fa60bfc2e083eb0906259c0ed81e689071fa418384a110d601c4439837b09061c2c4f38c40890711442a78a9f090512c6272801b00e217e430c908105921fa41ef830703420bfc58685910b8213e44b384b112ed13e6038870b0942158c35c86b70ca6197427c88830f62227c45486b11141186600d88e7094221722fcc01b0bf21fa20f3cc6f03cd17e627280710aba17e4185861183420fba2fcc01b10b2205425087fa8bef32f4506896c8b9b226424f89e08b8b3aec6d6817300ea10ec20786e489cb) (ReplayFast.packedGroup 6 0x29c4c140fd9c7a072407e489b857637e21b5c5d50c5a0eec1b58ac315651ace0a486b29103220444d4a25944a2182516c09d19cd28ae7478342944b09444814a218086012456b4a1d9ab632fa509c071183928060fd86128c2f0c3c17f86171619026610e8099043d279657b821e8ec738f483082c0852315645b182910055185e08289c30ec6074218bc31715e10cce30b8332938715644e14199833214ba3d7c26b0f5d278e22989dd1b052786229800e93bf114c38049dd832203f24edc54d004a03f435a49d9881e40f44f349d582ea1f3a4e6c46f0082137a468c8d109262a3245ac141058e22d468049cb8aae3b846148b4c938b024c63049c384d6424a4dfce8f069113c62788aba93770c4c5cf4849872a21220f8c1f10dd926666538aba9253099c1698d80900b0a5c4024917872a1842180c30100ed22fe85a87cd1da61f12123c553048d216664184b88fdf3c8c0cd4051894a12f41b980508fb707f438247af873e1f6a326c1fb1fb516de03a8858884b40a425e84e920d10cce16e81bc856316dc158806b0216118c2128a1506662be2212c07b084a166a180c313060222fa2dbc06b02160ac42c788d506120bec45f8f491a7216dc26c85128b6f01ac08588bf08c606bc2ae82af1e92177469c87ae856301ac085864d04be0ac42db844700f60f7c524464d8562111c493855d0b6e0ad412d82b100d60d3421a864c8f5f2e8442e464d97ae2e5c5fa8441016a2fdc1b1816506fe19342ce81770f5e17da2dbc3eb056115462db84b6856315742318dd905610cde19b802a8563042c035846312520ac44c7825f1d8e01ec1828a491c0631b42c38a7084bf01ec2a887330b36376c0ac81f903fa032c12f8e8d06b50ac62ae89290562096c48b470f8fde1c3a4c7c339142924a62ae806b125201ec1578111069a2cb46238adc92a7159435c8db511b124a612d855d055e245e5eb885d04a2239a387c9170a521c3a3f7c1410fdd1c1681e8704924f15742318dd89237032c81f47af99fa1eba48bc3391ee91c3e19c870121a6050438748f78192401247ac0291e1123960d282cb0916119a01bc1411b2e00dc00b48bf917e2efa0edc1ff04a601e4039845f181a076c3f98333097521060ff851d04a6117c03c8c0d0e562102464c813097e131436f88268fbf0ce4742835b00e6027c10487de918f07fc72748bf840a303245cc40f158d22d61918f90915f1164456c4e721b242cc78748ab897e1b7a441d0cf1106399a036c33901e61c64294806c913f07fc36f84eb1c9d225e3178a2e80d701ac085488f8942225a40fc81f010e209240fc88f00e201ac414889f103e14dc6f748a9882e408a450c5371e01227e44780710c5e0f4440e489988b230ba447c10b1026206428e81ff04962d9c41390d92052083c41784bf105614cc850488b8b5221e2358c62f12d5184e22e861289cb0ee4272445f88be1ac2078c53d01e122260598c2c90d7154c64f484995da40ca420c0b9187d1da67398769151120460798a7d0685202e29c89c28ccf43b47474635867e008a1e6c2671f6e37ca123c2d315d5021e54a8086820316442a240db96f2199a043c30b0aba021c424830f01b611bc1238c1081b70c3c17f884910d618d442083cd1016021c2b280db10222d8c2a9881508de115c608810105520b5c835821d043201bc12f4811861e0bfc2a9845316c614bc40a89530d0a2042435c3cd1082212406d82d3109e3cca428c2b710c918d62c780db810e0f346c188410fa640ec23788490aba2144291852b0c6a036c12348518aba11bc29585290fa604f42eb82478a46091c08283ee9083021c6c185448523041429040878b22021a06dc1011081021e14880db0aba165c6c1884907d611bc15b881510a221ac0434815902a18d2148c8d501b7111c2cb83cd1b0621244058889052204f406d83d70aba055c04982b70fed036e0bd80db0523099c1878b0d1822205414840db84ce04f40708101183e036a3f5c0a90fd5222613388eb0aca1adc60b86b90d2623946f188e2910712fc85843cd86160f32123c2b7048d20de22984bd106e1baa432c55305a62a1479943cd903a0f3440585650d72194c506881e908322241544723953a20ba1e6c84910160f3442088291032209c2b286b90d6e1a4c60b88651e6607bc4dc882a879b163c1e6903b1026210431a855d056e21242ac872304ce0a9408287d28e472ad444587231105222e31a8087111341ac435ccbf04310f36424880b108221ac40c82d30799220e01d84de8e471c8c6b1486b8aca1ae435b8693182e2196414882f1032182c413458b896e0ffc2c542478a52091a42cc01901d231b242ac40b1ff6101a309c2690c25214677c846f210241ac04347f78fee11ba0e4c1c9001d213e0fd884d861e0bfc5df484596862bc401583b71169210e1028b9e90231ae43298b411086204442248499b06042a422c84512cd204635f85a90d72190440844e1864a04d42704843928e32f44a5428f83fe0a3a420c813103220fe870803b04a52046348823f0646204240ace3d039231f2408c4bf1b3d04be167812e901b38f47ff480b9b06006a400c4d91dc242cc24347ff922e2192106cc110d51068e0d1852e840f081c10641a383462bc23fcc32d1fc51fce27784ed013d098601c8260894f0c9425347f1a166)) (q (ReplayFast.packedGroup 6 0x22c431188ce84eb0f0c1e2852f16d612bc0b38e991779077e5db8bb306c2004a09ccb15159200bc5db8361014205cc13a824f03be16fc2f385f10c9604e41bf80a5069a0d3c0facb7b21862ed209ccbb7086a3efc1f881f5069e2ed42008b7b02be04e20fac0a100c902b600680b9016e2b245d581df03ea02b45dd41f5976e00345d98ac9016e2e2c12780b917560d8405080970b5e16e431c864f03ea0e0c21a8bbb05ce2ec4218856d0b122ef423a84d4849f0ee41e283b516d507d605c8bab059e2eda0efcb8b15862b220c4c36514d10036006816f80ce2eca053cbb701422eec568850719b1019e04a8097176e2ee421b8b8b15ee2c54564802f01762eac0b78bb500ce0dec0538bbd0452077c66a4067812a025c5db843717162bdc58a8ac901762eac03382ed0b7d05be5db84371716025404b8af7162a2b241b182ef069e299c2df85bb195218ac3908411065100365dc8bb3001a2c540318b8b002a1fac5da4015959200545db83630142029c1bf86490b7a019a053c0bb17562b2402c8049176e0d8c0508097069a0a6c7408ba905e23a6c11183450946029c3068c990c1e16cc2e48e930dc2093c0b58b6b022201045bd80d10f39029e111804903ea37b40c48b9d18960bb4053816b02de2dec0688b6a85db16cc568406380c62b2214dc34d05e229ba031c0a1005e09d42df806284eb05cc2d986e101ff044428c8119169e01560648ae2802b01245db836301422ef400a8bab01762e2c5648055176a0bbc1a7837f0a0a192c32482750c76133202acbbd002a2eac56480bb171601245db805505361af432586470b6609d433686e1099e03fc088851902320ee4560429b802a2eac05d8b8b02ca2b245db83630142025c26384c904ea192c337837f08360d341f88e9a84eb32a42d9836d225e1b841dc8b6b02220464560405597162ef402c8bb7111214045dd401580b201245db83630142025c125822904ea192c32486470b6616f42e3805514b2093c0b78bb116f62b243f58b6b005e1b845da80d100ca04441a6810721560a6c5628c33189500365d98bb9001a2ee45da805f016e2e2c05c8bab00922edc00a8ba904462224167c5071775005601d8bb5016e2e2c05c8bab176e025400a824f042a35f48258d34849f2b245d0910f173900560248bb706c602842d785b9002a193c1278382801b02e45d58bb706c60034009d1051775003605b8b8b159201245db83630142192c3238ca9059e004c5658a59001a044428c8b7b06360ee485542cf81722eac5648bb7012e089c114822317622ef45d484b306b20d1401482ed1d1e135c34d858508e20b3a568c1df0db12b2e021864b0c8e16cc009800100a51fae564802f0fd62eda563c2e71761024e09180929587044428c8119078a2b060498b4e95772e2c5648519023233f45a74a8395063fb255cc07b1cd12ad62798bfa955305045564a978d0a2e540154a8f80e22a72387c70f00ed1f6e0d481ab04191e9e10f821900ea1f6a34fc69f0f4d2a3618187a88af73b642bd4a89a0ea202241bc307106d2a16763851100822ba2540c1f704351e8e18487a28847050c2114a798a7a130c7d44a77860e3baa539c4151d7d29b62008eac94d7017469944cd899a0caa534c501070129961f8842c946f28dc23745518aa21012530c8770359297e18583ee94bb006c60e4a57953e150a52ac323097e367c0cd4a538b220b4c799831514a608140fd807694a70c0c5df4a51a1661baa2bdc453062a01b40ff8d8501e615ec6068b4321be368c44f8c131131293e47a8342851f114c76c81ff051e023441f4a4b91ea2042523c01b201529160d58c3887372ff4011422583fe34a20a2c2f1028a0d241a18d83013a025c1b98837168e144a0a2c2f1028a144c1b98e81068a11bc26c89dd0b1e051428982f114de164c740846f008230341cd82af044a10f4440422597a22ec45f08be5044a02d45ee8ad506c242f21cdc39b028a144c740846f00820bc41b985930b2e163c5238b65148a0adc4db4a4788de01041788b6516c629142929064948b10c4203439b828a144c178858f1d0211bc2cb8bfd14de0104606839b207a20621cdc46f04b31ea446a4145873609642cb858f17fa0bc40a2903d0282386c3d49071068a114c28884b88f5306ac0d4802a828b0e6c1788145035630e440c4145873609643d48a4102891ea61cd82590b2e163c5fe8f8500460104094851109490ab6156854d056d0e6e23782f11b060d1422b82590806165c2c78bfd1b06025c187905b1832358c1cd907084b31ea412c846e8f53114c7a547a195aa2ec40f18be484b3144412c479d82122d94083425985e21e7404e809706e2101c1d187d304b11e761a284530972010459f8e1a83e32a6c3d0879f0f5207c43ce4a3f808238e47bc81a90e0907ae2978c3301ae312a055c0ab00ad078657081e103d6078c5d641e195a2078456546318092017c1b3863083b308940ec8aa88f4b04443d248018462006c0388800846308c451dc5650d721a0c51cce730335082e03b820a8d670c4c44c42318462155c40041498d6605245274a3783263f62517c9991e89231e6d1852b01e5172e24e85ca822710541c38112879701b4229897503fe0c5422f8c0d168609246d188c71826385a1e4c3c9079630ca0e4c6b90d6e199460b8882814f) (ReplayFast.packedGroup 6 0xd340198bb5000e2e2c1a78b15007618845bd804900af02bc564404980022d3c0098ac90062014c02b85ae800f2ecc0248bb7086e02cc0b28013000e17c40bb4049977200cc5da8bb305de0d9c0248001169e004c0068bb715922eec059803100a6001c2d7862d063a11d45798bb102c6445462f8ba880870fc4260842d0afa2ef200ac001169e02fc0608014806700cc0218b1480970344042403385e200045a7801300660d6401d8ac900622edc05780530b62174c0258319074e0f9406f80c101862dac8558b7a809700341ac8e39210200440258063176e00cc5d98ac9015e001c34e8361177600ec006835900fe0dc41b98bb9207a2ef423a84871f0e14040e084a309a1012e00683591c724204008801300022d3c5648031176e02bc02985af007601fc1788e9d068a40f409f8ed90095018e5db8bb3159202bc003864b06c22eec01d800d06b201fc71c82f1086a165c8688383220a14045d58591177a388c13d837319a1012e25183ff06e22dec000800d02ae071c22281f9175234bc5d88af30b0212e425287e10c221f7416d404596860b1a021c013032900ce5d9803b06b200346b18e3905e20ee40008b4f00260f445648bb717760c6401880af06c242040298007002216bc32580bf0c5a010c0198b6b078a40f2021c013171a30dc1b08001169e00340628c5115662dec5d88bb9038e29b4579823b069a2ef467d8baa8003000402183eb0089010e0218b1502a62e2c0a88b7b02be016c000843500262edc05981770be217d42d9864f176601241b085ef159202ac864804b070609345ce82611755012e1a68359014e0dfa021c001086a2b240318b8b176e028c00986e1008616d45dc859d0095018e000814d16f6018c5b583d7023d018e02b8ac9002616bc37040578bc63802021c0b3002600bc37085b10b6a16f42ce80651c0a02941a681f480032ecc0008ac9025a2e2c0918b6b02c22edc05983db076a0eec5dc803f00862dec00385e71c01001e5dd8ac9002632a42d986e100a6015c58a8007087a2af434d8d4108e9010e5dd8ac90086004c1908bb500c616cc3708057162a10f455e815100f9018e1b0800d0c9618c4110809f06ea2ef40c48a6b04520d341a78ba91756388c58a4001976e018c5c5800100aa2daa000cbb306c2288456480b3076e004c0b083b507720eec1f78bb90b1a019c2da86e100a6015c58a8001087a2af40488221196d019e21683f102c20edc2f490c712362dea031c00d03022edc56480af1766004c0a9814d162a2dec01786e10b5e16c42f185bd00ca38141a68bb515c6015405f8b6b02ce0dac09d90c1177101161ef80ea8027004c5c58111001a061c0098447171500ce5d98721063e2ed41468474803f02a45cd8064802b02145b54013959205cc07f400d808a2c5405c8bab003e2ee400a8b8b176e10dc1b1800d0bea193c009400d808a2c5401980b91756007c5dc8015171605945db8437001a02840bb82e702222ec41498aba808b007c5dc801517162edc21b83630142011430f837e808b01145db8097069a0d3c74d8bb4802b00542df8095012e2bdc58a8ac9005e01145db80a114ce01945da834d1d3500560318b4f012a025c57b8b151592007c5dc800d195216cc370811516d6034c04283b91766019c390801480c702ec022801f17721b245bd816b087a003404a809715ee2c5402c8ac9005e02ec5d58bb7003e2ee41b186d90a1e16c41138229044616f45d88bbd175217e42598a67176901161f8801f02de018c5c58045162a007c5dc87eb1766005600a8bb480c701140318b14808b2edc00f8bb906c6003405080b9016e2eac5c5843700662b1c06981650bda0a4c1dc81070832044433885f502ed00ce5db801f177202dc5c5843701422dac28c836f0be216cc0b6401f9592077c5c5810f16d6058400f8043001a2edc0508bb306c204e405c8bab02da16cc4c18ba9033e00cc02f805b176a2dec06b8010806700340ef8b8b176604e405c8bab0086043c5b58161176e0d84050801f02da16cc4c18ba9033e02b429680b1176200cc5de85f9057213e406b80ef008902c60ef8b8b176604e405c8bab176e0d8400f8043016216bc0b6410f803e010c0ef8b8b015a00345db80a10bda034c0878bb104d2093c5a7803100a62ecc2d78361027202e40088bab176a017c058424f801a02b406981230211007e0ef80ad001a14ac2938111003e14620efc0ad001a14ac29380971592077c088801f16d604547178443169e0edc2c683ee83bf025c04a8af7162a06563568ac8815b2edc0568361176505b656486e101562c5405c843c815b0ee40068bb702da0f145d98b6b032a2b240568b8d171630dc22180c516f61e1415d889b02f2109c83d4195822200345648115169e0334571416d9762025c04a824f17162bfc5d5822703be2c54564802f008601641dc800d01420f145d98b6b02da290c2e88745022a18dc5d08b4f0e4206540668c4b1769093e56480ad176d077e5db80b715922e2c056c24f1765029e1af8bb4801b02b458a8bb717660d840068097012a2b2409c8b8b15fe2eac0538097001a02545d980ad02722e2c57f8bab15922c54176834d001a02b458a8bb7069e2ed41788a6d16f63fec1ff8097012a2ecc09c8b8b15fe2eac1b08049081e192c0ef837b04ea38bc2c7843d0b1a))) (q (q (ReplayFast.packedGroup 6 0x1f643eb853300ca1f542af81530f5601fc17e819a80ff1afc2d487d700ca1f543ec810f00fd054e083815301421f620a9c3d9020f0d343eb807d020e1f3a050c595014101960a980650fb1054e2c9813b8fae01f418587ce80cb165c050858f0fb204ec2c987d700fa1f3c2cb87cd0a66054c2b1806508a602ac35c86b70fa203fc17f87cb0ca618741d48b650a3e1f041a987aa82a71f5c03e87cf0216054615b803281431f1c05085930fae1db43e440a18faa05443e4856d216a1f340a9807d0fae1eac20e87d101421b3c37683bd097e066c22c8f3e814310743e8849d0cca057c0cd8161097e24fc0508d5682c31aac376415f893a130c1de87bf0d0e1b4a0a9c3070f9d05463e387c90ada3fd445f412780fa020e2c687d680fb15740a887bf024e1f5403e855d0105049e0a987d9024e1efc49487c2824f157408582b1024e1f120a9c55d02a5049e09387d902a71efc041c0830f85049e3eb849b02a61f442c88535024d054e3eb81530f961f0c3cd87bf02823e84554810a82a716443e6837b0fae126c0a9814d0f861b7c3df4153897e139c0cd844d094d05463eb814d803628ea041c7d701062d9c3e8408383fe1f5c10790290faa12fc24d808282770f443e3407f8fae01fc60e4139a0ea31ea096c1af103d04a64948f331b96066a093c7cd0abe1afc031888a821f1f1408787cd00c621e2087c10f0759048e724819a821f12fc26287d11f160f7c3e4876d0f8d041e18387c4820742cc63c821881ff010423740ef84ce1792069cbe517022f245eb8169165901e62ac8078817b11d44d440738b2e01cc387881280ab048c02a407985422ac415b407380e60d6c03c80bd028603bc07f8af904322a342cb858f01de01cc1ad80d301fe2be410c807908620efc0d940ff8b1e01cc1ad807901a60274077807b0b2603fc0be82c10596103c08180711059040e391882c81ff0b7c17d8c3881df01cc1ad8079017a050c0fd82fb005502f6205852d21ae1a12039c33115f201cc19a80d3080202f45038c4a817b087c10c807903f600aa039c0ef01a60cd41988401004a00641378c19058e2bf457c8073017a165c2c7818307b610c2077c0d306621004183807b15f2166c196848081a701b401180d301bf14441bb8af881a73b7420283a106b601e461c82cb0b1e01b42c98513097e20b452e882e81a30504261834b1dae07bc19180c58e2a0b1a061c6df033502e620a8f928007000c35040af928202b605680b90336239c76c882a814f02b422980af130a029c4b389910156319a060c307010d02e605380b90946006c2b286b90cca042c1338991015e26140568967214a0c1c4d8895520123e8205cc0af130a02b447385911362128c0858267003632c40c689770d6e305c35c86931bc6268c18384511e5631943d48086815f02bc00d80a712ce159435c8653017228344bb40b9928202e44d88fdd105502e64a080af003602b42b286b7182e1afc34586b90d2621ec0cd80c1134611444158f65017103066f182d504ce24aa05cc0af0036159435b8c1703363dc45b089a3097e3e02057c0ad015e021c4a088e70163114c07981a90356438c1a0802a815f0c1c056c0ad12ee029c2d58966815b02b44cd80a712ce3e6431740ad815a006c03887b7125612fc27389c9136102b605389670c5e266a055c3890391029e41580a707a225da053c3df13223054360867d07ca1f540ba8ae70876261420783951b2e2502052c3b10335028e0dd800081432a443e5407f85960b3403f40838fae30747ce82cb00ff1f0484e87c280fb163c3ec406785ba0512032c7bf041e1f0a031c2510f55015e29a81b108f9014e03a821a8097130412886728087239c021825110b9010e02188db1bb2096c1ed804a8087376412d804300970adc5eb40439bb223a429b85610d72194c02183e501ba373c46c40439bb223a4473825b035e2e8c02182af17ad010e4618b5317ae09cc0888ad3015e432402185af16de17543518131171d010e139828b050e2ebc5508bd880670f64021807110fa010c019800107b2155403889a508ee011e0f18ad68087014c019800104e62b74023804b165a010c5e440538066001c4e18559007230443e98c7316c60f1c152404b8066155400381930c2d011e01989c3000e10f402384210252386a023c04b020600cc21e8555000e000402389c317920174115805309fe0da41539109172e2fd44448bf70792185a029c03313861f4c019825b0879012e019855906d20a92021cd0b0db100ce0198451000e06440999043161900ce0038ec50322185a003c46f152a0c3c0038abf0fee04146084007806611bc22b8a9503a6001c55e4033860e021c1ec887c806330bc2e14015934a26f4006401388ee2f4a006ca8b17c9001e1ec82ae80032edc02b8033176a001c5d987210c6e16e40008b4f0026410456440078772001c5c5804300662ed40008b4f00262b240188127002a012c5bd800d08862ee45db816b07e602bc39e400d800e2e2c006818680930af4835404396d62ecc0198bb500022d3c0098ac90062010c031872080872b240248b6b17660ee41dd8bb9000e2e2c2218001169e00c40198bb517660bbc1b38013176e02bc02985af0b7218b4315864f21761b9c1958043070101265b58049176d018e3198637186e16e4041906c8093) (ReplayFast.packedGroup 6 0xd45b3816b09362504400893c82d715741f282b50f86043438e40a7806a05ac24d849f0922029c0c585ab1121062e44980a7831607b4085806b155216ac05388851fd228f20f6c5ab10c1062e085895f0632305435b8c17114a029c0f68294814f042c378820f014e062a18cca171436083c47c429591fa163c47d416b806a05aa0f6c8ef1f3623e20b5c2b1021601ac03f895302d624c44a48aa9129635c40f6827f826a0c8c463416b9f92158435b8c17021618bc4ad8933123a3e6c4b586f10b1e0c7201ac10b06320f445b380350f72062c13f8cb10d6e305c31780a711b224cc0b5891c84ff042c5b380350f72249a0c5c9b10e6e25aa01ac3d10632118c01a8295112d00d601a89c10c5e127c44640358e52274c4b1862f0ad2127c63389c90d721adc34186530c3a39c41d480350a3e0e341c58c3d04fe3a940c585a086371e9c43b8704863301fc08583190b1e0f44457831b063b042c2ae8831033e3e641bd862f1186258c12586cb034a1474499431b82160ac418c858f00d6157423188af13fa20c40cf89510ac21b2c35f81a50b5224c47ee81ff0a3a092c28584bf145a1f8218cc10b115e238c248862f07a2236217ec30d0eca0504421804485df0e5481942ed8b1e067a174c509117a10e2172cb5116da045456742d5805206ca167c10b12850a9e5b88218854301ac416402980520a6e230829a832f06cc0cb829b83fa04ea149c02b1686435a145c071128504ee25c87f509790416082826b004a156409d8b8884b3120c24e869e82a316342a982ff061e2d8c12c828b08da1cb40a8428b8b1a0c1c12c808705150a36326807685170c3c17f882d11d2250c4278c0c850f0c3c17f8b6310650966169828720860bfc2c68259060e021c4a1428788da001a141c9c709ca296a13cd0b31d92086213ad019127909a624d89a484c3114c25c89e10dd22a22062c1410189093e0cd801b1c99093609e845f0dea303464e84b8848f01c42b0423b84a221e2025c497009508a612881f4844f10c46ce4223882a15da110c3951c8a365c0a0822105e23fc45568fb4813302640ae42219b5e1c3a083c107108d07d62518a4683db14dc79741df84d6175a0e0c3710c6906c622e8c9a833f02bc4d7400989d200220cac5250b150626141880c8303169c28f83f682fb114484080ff0a86099c52b417784ce02c416c412980e232c2052c45301e63b6462583cb21c501fe439817d131605dc0cd80a5132204a44ca84c302a6094424e807f0a16248c3528c17200105f6094817702a602944c8819b132a208c46f887304a2291c4c983d90fa617040bb819b02a625344be832502522654052899112de279c6ef8e4882531634094898d0a9e05dc0cd80a51322054c4c9801b021601fc4c58451010e05a443981a50d7e094430385a903da142c0db84bf090905de411893902a625340bb898b0252263422c88df014a26446c280f3097e0c8c439849d04a2142c69e86a7034a1904478825282ef237c76c893882df0a5c84e415382a621ca0b5d00118e222ac0cd415382a602944c8849d060e262a0a9c15302fa054c0b785650d72194c0b5895f104624e465e8aed12f905ae0b78153060e262c094898d11be208c2b286b90d0628e42e784e702d61bc43598a7b0b6e2bc20b7c307131605bc158899282df16340a9c995014a264446f81530336208c1838ab91315054e0a984bf014a264446f8823060e097c4c58873034a094469e41538252263446f86df1271029646f8129131a02941078938814b054c4c5858f132a164c4c985330149054e094898d11be42040a9896f02660f6487b803282a70c2c4af858f132a1db40b741298252054c4c98873092e164c4c84153893221ca094c47102ee265409489931b8e1adc60b8153124631c477684bf081e24e446f810b03fe25d484c8d8513161cac294806b0562365c3f0415388e204a40bb89931b8e1ae4349899502a6066c0c08a13097e24e446f826703fe25d46c28da3131614a429186cb034a0874411813d00ea1bfa0a9c44f099612a460e81ef1bba24e2094c177132a11c42c9899102522a9c786892312720604133819b1bc61a4c35382e302a504a60c486d30b5205dc2c9899108e204a40cd87ed02a504a64ca8181025106260bb8593132226644c588df21020c3c17f8b0d104624e409e8b431b81060646f82cb213a24e20bbc1770b1e26420bec58d132505de2c68993127205dc4c5853511be21cc12880211696066c25f897482ef16345b3899282df164c4c9416d8b1a2ad20b5c4e7178505a60388564825342a4439407f929a01fc094882280ff130c4ca858d098626544c9816912de22844af83e500fe24e20b4c3d10e6e257a094ce7311be1a04393867512fa24e409480d11329059612a8a8082c302c4147415f898a12547064153a06e142a09dc2b704f1048e4c3812312f1049e3f98ae88247048c4ab410f8622021a083c0730f6102861728da68107122c612407f856e091a03ec3e500c5019635f85a905d221e2031c063020e1634032406380ca018c09387ce80c7018c3ea858f00c9018e032808300ca16443e287cd06f601f40318eb880fb0194038801b092a114c45687d080cb019409d83e300cb01943e7807d00fe1f5a032c06500ff1f641ec80a080cb01943ea87d700fe12843d5407f8f7e)) (q (ReplayFast.packedGroup 6 0xdec166874a822f031c02f805900222cdc02e8b1f03f607fc30c80490b1a2cbc00e859307ba03940df829506320b343a140c781ca031c0ff8f86818f007407280110d8e045c06381ed0b1a403c1a4802318460ad414d827e818f226c063858d0e55045e02c805d05562c6a063c347145629c42a685471cf500762c680c7003a03940088197046e1b1c44d8117068e28ac538854d1cf5045e0088116846f0af40ff8155205a0d1a0cbc01101ca031c0cb8059003a07b411b8349068e0bdc1b9902d0e72395c611815505320afc4df85490e52302c4f3827c8533016402e8b23164215bc58e41ed84a63b6484c8e811495065e02d805900ba403c5fe81ff1609031e008801d0b1a031c08bd02d02b9031e008805900be186402e8b1f057a2cbc0ff80e50b26045a00ec0e50022017c02c805d018e2c7c30c82bd03fe2cbc2c9801d0b1a045e02c805f00ba2c7c77a842f16762cdc2b782950f2d007600886190b26017c02c80e50d92017458f82bd027a07dc0fd81ff057e163400e8bbf01d228b4304401d80b2017c00e81170cbe1ca42798b3103a22c5a08bc05f00b218643648b13073a04242168b03166e1f8c08b8a92818f039400881ed053216341b88197046e0d2417b8c231cae05640728593056a031c13f419784a63b6419e803d032d0a661a3825300523b646b041ed80b6016402e86c9205a2c140ff834681cb004402d805900ba1c440a08dad155218640ac8b0503f607dc18f85c101ca40b414c858d03d90a660a0861900b6017402c8b0503ee0c7c6d681410c32056402d805d00b22c140fd81f70b8203947a18ff10531039634b80e5067630d218fc14102b21634198869703da0a641ec8430853305040ac8dad207a101c701852d043e2bec16141ed87a6245a008c58d002101466d1826f024d00462c9801100f607b414c829500a224e402f8059063e18fc19a429580b6017c3c587830ec20a546bd83d30c7e36ec3b54051802207b414c806f00ea01ec03f83191b4607fc295826f00a20b1218cc05f06561d6428b875c8533016c02f87890f2e1e043ab8d95082619a4335868f0daa3bb43a582671d4e0b1c6d182cb042a0d744658a950e5107b6008829903da1d5c008807b00ea2aa42e0829307420bc420541ed80ea01ec0f6807b06320dec3a7431980b6017c02e8b8316fa084c36b8b7f170e140c5c241ed95521b942e08f4b081e0a4c1d08e570e72017c02e81ed0eba1cec29f82cd1e2d07b66bd81ed0c7e3c643a34299802201d403d805f00ba1e243c5829912722aa43728f4b0f0e0ffc2618da11cae1a3c3a186d318e10a6620583a307420a4c49c40118b1a164c0088319028224e409f8341028201ec14c434180de01d437a84b7097a07f462f87048633164c2c6807b00be016418c8939063e18fc3ab833586aa1d3a18fc7510cc6016c02f8d950e710c6600885930b1a01d403d805f027a0c7418c840f085e0dd421683d3036a09fc18f832906561e4c63f8f810e510cae02d805f00b20d540f6863f20de1dfa194c05b00be01643cb87830ed60d546bf8e14863f016c02e865f18221ca418f87970f061e542608c26863f017c63f87930f1a0dec62241b580b61d6c3c387890f1606d43bd431d8dea03ca18cc0110b26163402d805f00ba0c643c387890f161dec6d084c30d3223fc335876f1ad60f4c4af431980f6016c02f805904fe0a6c2a583d306321e5c3c1876b06aa35fc6b5431986321dfc0f68780863301d402f805d08262f2c15f82bd03f60bd45df429b852a0a6c397429580b6017c02c87970f061de41aa8d7f198500462c9858d00f62ff400882b504fe0a5411b8349004e0bdc0a58e571846031e39c80c70537017c02c835503da18fc3318774818f016c3c0874b018e1dda14ac27f02820a52008c29b0b1a2ff403a801108061c1417ec567186500462c6829b042a09ec03d80110ea6085417e87290a92116421281ea85fb069417e874e802301ec014813d00210bf602f8059089639ba14dc2fd0b1a2ff42c9807500f60bc418c821905361c145168342853701bc03d829b14f60cfc6418c2a8633053c03a81fd096a00ac60f902e85fb16342c9807b056a09fc14a81411f0d0ad602f805d0f0e1e243c58da10d1e1b4c80089390e8605042a68267137d0a6613f82958eae1d540f6873884ff017c3af87610eba145c3ac81410e9d09f658c8b3d08f22cca0f6c05f00b201746cd8354831707fc38c8c9d097505ae2948399072a0e5c01488110b6e00aa053c93111ae2aa44a540819ae209fc6044035806a020448f808100d6042c053816b05fa01fc1f2892115ce05d4031408180fe01ac053816b006a0ac408580810316252460a86b70c3a19740f681ff04f9062e0408035056225240b5806b026a020408580a705fa0ac46b8894a810314e4035810b014e05ac17e80350102305435b861d052a0f940ff818b03da04d414c858f01590a6660a86b7182e3e6c14c42958102305435b865d00d6042c053816b04fb0bf403e900311b907b616282c70596098c13e807c810314e40b580a7006a02040f6890309360dec51288c283db01ac400858f120224141778491059a33fc54e40818a7201ac053816b006a042c554818b12ee163c29c85630d6e25b4040897a8317126c1bd85610d8219f46c7807c82d700d449a8919014e) (ReplayFast.packedGroup 6 0x59c0488969128e2a5407f817d02ee1aa44ad859512ba066c72a895e8123059c2288267022a02fc26f4057898a123c225827302d2015c7ae815f0d96284c35f81d90d1616a42fe847b1f5a0d8405a8090825b11445288484806f045401b85eb025900de08a855d041604b402182d305a2382c26c85970382144c2188c55006d04b606a80730259082e08a855d051604542ae812d05a20b4c0a08d2b04160a662cb8042851701cc02141ed98e629041d241678352280208ac30b060e059c2c78114838724c411d8868832b139c228826705a606546f94115815e059c0438557022a099c7998fa11be6064c06c8c4c822b04540d8c93100fe05a4360867d0d7e16a40388fcc82cf05a408a807f0d72194c0b384510aae06c40f68c86836305a435c865312b60ea41c283690a5d04562c88115059611442ab81690d72194c0388003050a121425f8c1d02cd04562c8811511d604540e181b083e30adc00141c390262a6446a41b18b2e02bc0b486b7182e1ae433288dd0362236a08ac1690d72194c2c8811502ce165c05786b7182e19940e1811512da256c7eb8168838706c43b6895c8363105c7d78a7914aa301a0b3c97b141a25aa08ac307010e06a422880bf0aae1aa417f8b6281f721c4114819b213a24da06ac55d008502fe0d58315010d004600885f281230044712403180220242001c4510aae0bfc187830b16c637cc14381b11c562c3425f80d501b240c400183ed0b2a16347dd818303e1000e18781b1152a06b42ab803100e22a541438e2b08a2420c0e682ff061e2d8c6f981b1161a03540cc9031060e1aa481380bf01b20c2c23880fb079a0b1c6ad8433042a04541f5828917aa2b6c5f4800317dd045603183ef038a2d6417285970a0e070a07dc28b006102fe18784e71a4633240ff82dc806300c45f581b1017e38aa018c0311b0502fe56e80bf17e20dcc53b40bf88e242ec3198c3706d211442ab8df3161a09cc05f80d501b240c45bb8b8116b6059c08a80fa806311448418add039a06c4183855701fe0bfc1b48031161a1aa406a903102762ddc5ad8ccb022a1ab459642799d8a09e214ad029134909fe3958430837f15b40df42478b2a01fa0dfc58d1311054e4c481530b1e26120a9c153131104961548121824204940ae41538b1a261c4388153129606d41bd901482a7261c43884a11042054c2b28435130e21c425081bf02ea018c1f2895d0d721a0c43884a1060e3da44bf82378a3611920dfc6c30c521afc2d4825105d6237416589370a1601ec25f830906b64264178828d177d054e2c88152836b164403f41978cce0d0a094c2f9091904765fb847717d102a60548986823704f43d740a99e5a32f432b865b0c8617841ab83510152018409a89af105a1a444c983eb00c605640ad817301ba047408d802f0c02380208bc1ff0846368a072cf3b047d02066dc8fe080bf0c1c7318a850e65017676b88b30ae1016e1658aea808b165c0a080770eca114c07f8a370089016673f8e46807f125c80340118022016435c8169007e1be402c86b9181e004201fc0590d720044607805b007e004402c86b90e9a1d2c0df8c150e7d016e01f801100b21ae4250907d19621d3201fc01100b21ae442587290e2200fc378805b20fa1c2202dc58f002202b438840598e22017402c8717002201ac383866500b501663838059007e004449481290e710176320805f00ba06d4389405d80ba1c1a02fc665074e045a02cc7070e22016435b8c170cca00fc008805f00fe1bcc1e88aa90e36020438f405f807e07fc008855d079e165c2c8871b033e1ce429b819705960b3484e870c80b700fc02d805f07a22aa438d83fb0e3d019e0b082d880b3016438386650e26045c02ec03f00da1c4202cc641036900fe01f80110036066c7a88d78807f066c008801b1ea200fc008810b00b2039439c4059807e08dc39482470e5e1c94008810b0aae006c02f805900ba114454a885700ce099c13f89bf179a2ce410a8d7c80cf004400d805f00ba32340338bcc84ff114407f8a950022042c2ab801b00be017413382f50d52211c0c98bcc848f091c183878e848f0044085803f046e1ca402f805d052a112428a82470d72199414c827f097e12aa14cc05b00be1e443a980730efa35ac1fe87671cf21dc214ac05f00ba12b213fc0111c56042a11bc05f00ba3b8a01fc27f046e1ca401f86b90d261904008805d052a26e42c887871af60c1c3ae42958b1e017c02e8ee30f2509fe11b8729002201743c689b90b1e1e3a13ec1fb062d08de01f86b90e4a1a4c008810b033636240f6c4bf1c5506fe008884b0e5232c43dc801a836b017c02c8356822f016c02f8116832f15cc78684bf20521ca2095c1ff060e098208bc7171ad61c7a072c01100be017477f8128807f004400d856480231bcc39a859500221c1a00ec3bb0db5004638880e5003a163450a86c50022039400e858d0b26285402d805900ba045c5828b0f190a056c0ff81f70dae00fc5888b0b0d5e04ac16f8dc10bfe2c245528b010ade0eec3bc412b80b6016472b8b071ede04ac81641178022016402e8117057a15ac58d41178c9a0074063c13d0f450076008805f00b20074063811705562c9a08bc01100b2017c063805d163e07ec0ff861900922cbc0728117081e164c2c6842d036a0f4c13f8b350652)))) (q (q (q (ReplayFast.packedGroup 6 0x2062092c0df000a164408585450122206206fc00500f202fe085801b02d21ae434188291ce6209203cc00500f2029e053881280f31574150800580f2163c002809d0216157403280bf0085031e46988e30376217205fc4531b0603fc3b9904b1482332425282c7122a13b41268e9a813b042c251855d1db207fc378805114e2087471d88c1055e2f2459680010456063c652405180de01d4028813d024d00162c88079006a24ec002807900ca164446a810b08a60c1c05f808703521c14354857d084e09c43758d9f064240c43f24005813a01e408588d5060e00a400281cf0dc616442c7855d018e14e42b186bf0b5201fc3f481c3033d031e41885630d7e24ac3f4893110d216a411d807e813b164403c80351275001603c810b00ca025404e84ef018e037c22986eb1b3e08041038197062a0cdc818839f0a5e035c002815a81bf01e408584ef018e163c06a40c7813a29ec0fc8e6d0fc23c9439940798b1e031c2ae80df1252010c0638f330b22080c57689291f42099c169855d00ca114c5518a53010e0654718807903d9037e06f830702a104060388ef281bf24c4499859101be01fc063807100ca18bc49d81690d8219f435f85a900e225041bd8ed3087e08fc43c82e9081e05cc25f824b05ae1bac70c8193042a0c6c74140df810e0542063c58f018e0c1c06f85910362250206fc2d3018e040418380870352037c2c880651e66099c0488865040608540e88124818f05a4360867d0d7e16a435c866500e21644032858f02a23ccc1698fa115da07bc09a80c702ce27fc4c582e906f6253a0b3c1690d721a4c0ef819b089a059a0efc0710c5d031e08081511e6607ec0638fa081bf16442a2855d01be077c048885083bf05a435c868300e2077c0cd8e7312c1077e0b486b901be2bb42b68fc102a5037e06f815180e224cc317893a824305a435c8683049d037e2ae859102a20fba053c929103101962c880df0a8e019429885630aa6257c01a854f12c2258c2c7819f092a029c1838946814f1afc2d4823b10d9019606f80650a623f9a032c5310a9e037c0ef85630242154c03f810b03e20194053881a83e313fc3f4406586f601920efc54705d9048629880df0ac61ae43298553021604842b68cbd02a504be2b681528243148c29287010b06367206fc54705da151c47485471286148c29380df033636042c28d8481bf151c43e854f134a154c025892c81b728dc41b4097800e0b3a045c819000f025c2c7808b02fa04bc2c9800706ea4204045817d0ec6036c15b80bd134a042c2ac89c3199e0a92045c0db0b2e163c003842d01be0484045843106ea164c0ec82b7017a269400d8b9707de1e9403e41218b1e001c04b90810b2e10c41ba8ee90ec5037e2cb8a05085a07640c240db800e163c2cb83db085a1f4c1d181430c21022e24383750861001e840808b01b6099c4e6852908aa114400381ab157e0a42003c0070115036e045908101b605f40e940db811605f42c9828a812f09bc3e9408b812e03fc237908105fe022c06d8b3f181a1f4c5a180d91c7a37cc85940dba0c231e464a8002816b3e1406d408b816a025c0458593090e420c288810b055e10f440740b5812e022c2c982ff01fe163c5a187d3027a0b1c0fb9081109a17ec16f84d303e1022e04b82ff01fe11bc2cb808b0fa62d0c09e82c7042a164c0ad80e114bd022e04b83070b1e077c0458f491ac6059416f408b812e03fc01190810fa602d42c9808a816b050c206408b8b1e025c0ef87d304ce11bc04586b50a5e036450e81210a25022e04b846f0616165c2c78307016a008c04580df20f22022045c5310422144c25f808a83bf0bfc07f846f21022cfc6068a4516be1f4c5a182110b260364297855b0a260a7c090d0470415025e2918455012e048422885290a560b040fb823d03be164c41641df821603bc0398a45010d0486295809702420b0a04bc58f0536164c15485110a521cac04b90810b2e0c1c3e9846d0432087c0248d6303be297a154c02306ee0a6e29584510b1e04ba145c2af021600044d2892d037621f2142c073020e008c747832f1ca61b1213bc6b7182e1ae43498827105e378c414420b8416164c56f420b9032082c40287d2841720642c98307016a1f4c1ba84e3097e165c6d5808b0a821b3442d408b8fce0ea43288659182e1b040b4808b10b5076618382768343438c3e941478da616a470440b5816a2074090c13d0fa502d605a8ea708a2155c2448285000502d61338ea705963e8405a86b902d21b3c033812112d6164c4d287031c3d04862ef896b1c3e258a05ac26700ce1a4c05a812103b207bc0fd81f7028e3e8440e84b11cee082c72b90331b2e165c0d0840f146228d45148f5d1465082e55786848343165c0d085df064612aa0a3c147024107660908267058e051e0a0881c8243099c090801903560764163821d00ea051a0ecc1d9089204840d5846e83b307bc13380670d26059a090c1211822112413380670d26207409e82c703de059e4a3819b1c8e2572090c0b504ce019c0b38169010e06a43b184df03b2154c4328f3305a6327c2978ccb01de048455b41d98d6e305c34981d912c6378c4b541d9946a28640c68a1e82cf059c2a6896882cf02d4349866504ce14bc1c2894712c6066c840844f0d5225742708c20816b1994133855708a2) (ReplayFast.packedGroup 6 0xd440988d511b604b44248004825b237c01a88d5025a3e8c6b8412d825a23aa097c59711cd04b61ef88d5006a237c038816904ce104c35c83ab0d0608da06dc0db0b9a126c44740db84e6157415782db03ce2512022c04501b5049e57d89e4821f22e40024049843601240aa40f9828240f4768900481ef0a1450a40d7827a07fc18e80f30976014c22c909a80a3014412940d386f63e8409a8d99000a2bb441240b58036314a055c26705ea0c4c422409b88da0612046cbdb18f90196128891280670e5c22d90d4805b07bc062402b87be00d2012c50717a9005e84e81ff02de2bcc330401581560012009c0791962202c2b0400d95361f0a005c00500160034185801500f226942c78d8308a6005c3e989dd04b61ffc000801317ad005e006830b002a01e44d2806508a603fc01283a30d520da406b81d7080e15f405e401585fe00ac006845301fe360c00a84b9096e064c19f8017028a30642cc803308a612e46c18e1b1c32027c10a817f1b06114c25c8215032622ec185808d0c1200b2046caf5005900ce73681ac802f114c00a84b904820b7417f8d8308a6005425c8193096e0cfc5868241002e03fc0928cc8802f114c07f859705ba02d40a18b431b8206e42184015802a114c00b8d1721be026c0468550802f00cc2298015049200ac07f859709ba10c400b808d05ba05848198812802f101c00b857e806700540198c9c802b00ac22980ff1b0600542cb84dd028a348c0c98685161a102c20280d708620f0c354409b867e0dd420440158136360c374830b005600342cc909b1342169400a827b1c7229043fc815902f640fa00acd8308a6277400682ff0b32107c07f8b3f00563de4130877301a626dc85b80150466436c47640d38b32107c297855b01a601c441c409b9b06114c37482ff005603fc0468551067e12cc86184fb181a28fc09388d4811b360c292852d0746100c3ed904a8057114c07f8d8306060ce44ef808d03261a140158fcf1b3a050c62f809b048502c603681608017000c002801d0015011e6648ccb01d607e40ac8af50861007654187f08017121c27584e9168a000c54f8d8307ce167c45780b10dae03dc223844107d6393c086800100160b7407c804703c61e8456d801d155503e603188810bb503de00188af168a00342cc4047808e2faa058cb5d0809003600685490006186c096400d8b1a164c22980ff1b0600346918c8f0aa100366c1845313ba0c1c2c9800d0a4a14b41d184030fb60fb4571825b1f6a00b621e87fc801b0c1c6c180f7005a02c4006402d9b06114c016400d9b06114c4ee858d0fa6276c1f6800c805b3594782400d85b600b4006893c81ef0f6422980ff1b060bf4088833f0b1a2de44ed810d0ace07ac81887ad1c5e2a6a041c0df14e1001600283d9000a0f8c4ae80831242054c166896d01f2018c07b90cd048d03e61f68004810700142c9800507c6020c4c2800512ba04bc4c484c307da16541ec806301f201fa041c19b010625fc22980050a9a0c1c1b482f50276074446e4083800a404c4388083124200140df8989104212740878e090d4e1a943418c17126e28e446e81ff213a037c472821c821f00140df89890986066c2628981097e237436f893681f3044c4b6408381062372061c1ff0582393c39582490fc102fe261819a8107020c4c28871000a06fc4c482cd215202fc25f84c31302030c49b40bf828e31c2041c5930009015e06f8252800b015c4c4858f0009015e05f8083130e015c085882101f225fa05fc083130e015c085800501b6241a041c98700ae02fc0024057926e001404180570946001c4bf8057130e05a435c868301f701c4739408380ae128c00288211c6a23ca02bc8dd00ae25fc49b819b1042261c0b486b7182e01c429981ff01be427410e82cb034a020a02bc005104224dc014ced9000d0016002819b02a626144c38005021605a435b8c170a66370c16589870052001407d810a8053054c002890b130e242400d81892015001643881db130e073c02b882100522624002810f034a248429c822f036e06ec3718980805315b40e788dd005224da0edc1cf1216208476c8940839f26144bf81cf0312261c02b8035093607cc2c8856113121adc60b8251110e31c455384bf03b5073e4c3897f0936015c4bf81cf0085076e44a86df116d073e4c380350b2226240af81f3169612fc0e786df1301073e4c3803503e60f7c78089d680af015c4bf882111ba03e676c893680af118c02181cf130a054c4c38057034a05a435f85a900e2260407c81d183fe24da0e7c98702d21ae4341807108d506c62298d2305e204ea06dc45301b5065e2ab889920623b2a0cac4bf098a0a520c7c51d03b607fc129884117b631ea0c4c863121500a60ff857b051e00a48718d2303562de20c2c2670aa63ccc13e852e81cf2ae40734167891e09a205dc0bb0309056e4e884c5139d049e0fc90750435016602c8e4081df104c07741259db204aa077c3891c7d037e0378075213a099c14b8da314fa04f437a40a58986029202fc1ff00bd029634a86d118e9025e8408097014a0a3a05fc597006901e6002807901be118c05f40df824a164403c8545000a019403c810b01be2064169826710ca3e84160818903f603bc0a187db041a0c5440f4125800a209206fc00501be0494273881312ea)) (q (ReplayFast.packedGroup 6 0x24413b40278b2e02bc015810b0b2e01a404d802b02160f7c03483d707d600ac032855d056e00642cb84f3021600c404381ab003632c435c8653088e028452480dd01da03240658ccb004e033416380050f86316c2ef85d8814300ac043801b19621adc60b8533003205740ab8ccb21562a6c3e1826705920b047d3842881371fbc05a4065806204bc0158087034a005404d85970a66042c032822f02be06dc48885550229026e0978229002901a61eb811480630c1c015c0310032004c4cf8015005602bc114819a8057165c015404780262382015c10b003201a40158047013605a413386b7182e02ac0508005153205041658da50f7502ae009899e81431aec0098413031a3c1c1d780a107a227bc1928a4c8143288c19289e88137042c13380f680d3004c1e040478026262a00cc1b5021605a435f85a900f2006c00c80470b1e0c14043809b03862502023c0190b1e00c403c83d1086a042c2a98013127625c405782d301a60a34055894e8063004c412402b802624ea00cc4350a89005600c801500f221fa00cc30b0031005600c8869005600c400a80690162006c0038cb110f61afc2d480a114ba08fc02388a7060a2272050c03110d2006403480b1000e21ec00a80a080d3005400c803110d200ac002841300d2001c05a887b0143130c18588a680d3001420990ad12e9005600c803110d200ac633806908a602c400a4069833614cc63386b7182e00c44348019000e01a443d403190d200ac21a80a10062001438787fa806302b4015841301420064434843518ce3ec41328b610d721b041b282cb097e08d4332867d1b6e02cc0b180db06460fd41fc8391026e17a401886fb06021bba06dc3111b3e01dc40140ad9fae319a050c0a118ce1ae432980ad197a0012056c019010e21a402287fa81430064185886c808b0504022402b8ffa004c43a88730b2e21ec42e859110d23b6401581690d6e305c43f819b0a6601a66e1804785c607d2013c1ab03521644183802704d6170481e813f152e1ecc19f827b088a011c0ab4045865a345201ac0450b3100ae42e810b00321ff476c8868803321d4009c12d0032004c0348529072e0e5401580a1029900ae05681a500d204b400980350a4a00641ca852d02d626fc0158071072614a410c821d00ea2bc40d18613102a163c2cb8511085a066c4f383d4806b07bc01a802b02d2004c0348395000a04b400c816b0d721a4c06d844d0335036e723819a815b01a4009812d003205ac090802b8056004a034c01300d200aa052c21902720872034c0fb0032029440f80ad025a2d9c02b893d0026006440f807102d21ae43418465089204b42ab88010caa14bc04c826b00ea01a2056c3b7002502960b486b90d0601c409d40a19022206201ac1530032004c09683d10142126c01a810b02d2099c35c86bf0d761a0c33280ad1c9a02940d2881f12b23e845768135000a1a1c25f8f5f081e31744a440ad833600d6050801307be04b427f855d006a24a42cc40a1814200642c780ac8143028400c89588143054c0a2801900260f4407180db19621b0433e80f913e627e4050816081f3042c65886b7182e1ae4349856d0032004c1e8815502de2a3c07c840f0c16362c11885c482df006400983d1021605541338cb10d6e305c35c86930cca1a0c1658ea7058204d40f7816f1c9a182c81c81a50ade207c118814112e63174002416f93e227dc66180051c8a20ea0aac56d02aa0b2c1cd8ea682ab2a3c207802281f327c42d689f681c7036c00c8013025a0f440aa909d05962a3c60e84bf14f603e407180051e4e27b2071c26701c6045c020881e82c327cc2d689f881f3103c2cb83e113e6111c20b800501f220f20aac035028b165c05740db802601c401540c39ad604d45564013828a01ac096810b006a165c03c801901b62aa4061852b1b0a12fc0aa816f00261afc35b85a9182e259c7ab896b05c6228a0aac14502c218ba06dc145006a165c03c846302aa036c4da416f828a058601a8597124d05560a280350b2e1cdc4a0414580e218bc0a24153803224c2052c533014902b60568930828b051440e893301f6099c096807902d21ae4332868300e2368c02b8aa9026a035c0d2800506463b7c233414580e205a435c86830276165c0968019103e05a435d807108c605441338057028a01fc0cd81530c5e0554808800482ab099c0b486b90d262a6445a82cb0b5a256a0a9c6c10cfa1adc60b86b90d26251c8528223000a22d44a4414580e201e4358410186121aa200cc2b1028a040400c82b1028a04040a9812d0b1e043e03f882f021e0b2c84e881882a7165c080814500320ac20a3c1fd0501006600c88188203051415881690d721a0c038812d0202165c12f813b834a11aa080c12d028a01ec15881690d72157403f813b0ada043c2cc82cb1cd64274182893302023f041c280050fbe089a09dc12d028a0ac40b486b9131e00147e0813b060a25aa0a2c2b101f705a435c868301f6066a09dc30500f1006605781690d7e16a435c868300e204b40ff826717b60b1c036892908be089460980191132003c2248467034a08641258f57119220ba087c1690d6e305c0388a1318d63c9c25f810e81d3101400240e384ce088457682ef01c603a42ac80f4825b04b4231855d053104b609688d903be00d2096c3df07a2) (ReplayFast.packedGroup 6 0x12200fc01f0052163c73d40298b2e007c12a8257006a027c13382d309ea092c0b982cb017600a40158009004e01fc0cd807b05d602940168625142a373433286930086011c45a8fe5000900ae13381ff04123b8453d8a7d0ec6148c65d401f806a007c15b801f0056086c15e8dff003900ae2cb801f003a01bc37e401f806a007400f824105a2059410c8053012e026a00fc5970056061c81680b7024e163c538821b05723d24014807b00be007c0f48a05096239da00fc19b09fe008c7038005003e01e42ac80411199007e5f78bf315b62cac1938325005e007a015c6970b1e1cac041859702f2163c34b872b04ce017c165819b00f602940538edd000a0f6c03c8bef064a01c4022803701e200aa053caf30a2502960e3863c80bf017c07b409b829e34fa04ac01d00f70f4404a807b006a01cc216802306b5025601a8043014a0f44185800903361134023809b05de066c0028079071e0c946a182630129029601a830b0336002422680a507a2099c1778079012b00140cd8095004e010c334866b0a7a0c9434786d50aea378425640a587a2011a004c009133902860048194813b0024054409b80120a0a04ac0090245024600489a48117002446840878012264a03ec009101d01e6004828880e300244fa406b80124082034c00911d101960048730808f00244bc4045801227aa021c00912ad00de00489fa806b00244a14031801224b2016c00912d100ae0048a10804f00244d9401d801220b200cc00910f9005600489b3017e067a009c2bd1b25003e81e8004801300241858012801300240078932801300b40b486b90ca60064015801308a6002400e8307010e2774013801506d21f4c301827b0a5e084465e843d000a1ecc156402d802a002400c801308a60c1c04389dd0aba0abc000800f04e9004e009800f127500ae00788d4804f003c46a801d00f2002400c80150aba009c157830504f205ac1858abd1e4a29ec2bc8c32804f01e41858079003a0064182816b061a15741f282b70aa601c42c883d10012005403e8027054e38f40fe81b31579009e2c389c50bed003e00e8019001e163c01389290139009e00c800f00f2163c004855d0086114c06083d107ca277415b886b018e0002007c01d0032003c06080271db2011418381b1040a111c53040278aba007400c800f1db200d2010d0b303a617747ed400f808e003c00e801903fe0084013825504ae393c29587bc804f07fc731851d00a62aa416a40218aba00244628013001e09e400a82af132e396c0ad89cf17f6426c26d400f803a002400c82670042165c01381ff00ae368c5ed813d001d009e2ae8299004300640098009003a05a435c8665008e099c55481ff00ae037c6d1800517b629c409a813d001e2be426e8ae909760c341918d6b07f2289c209895e801f003c02086f4803b004c41280191026007403580210b2e360c40c810f02ed008600e8019102600240958818803b01ac053801880130064010801d001200542ae81af055e010c77090b31579008600c845900120084018802701e6083c00e818f113e3b1c1368c4a804f00640188459041e07fc0138013003a23d44088aa91049009e05280188043006445780098012099c0184009803a008406a80270042002400e80190b2e155c22c852f0b1e0e140b4802b006e272a013c009003211642ab852f070a05a435c8665003a004c1828079005a13647058597127e0c8c0138004805b008400e80d4804300b41828019005a002400e801308b2155c29782fb061200841d280d900ca368c41a406588b201ec0cb402d803211642ab80310a5e29f4079802d20d100c6009801d127500b607981ff122900ae360867d0d6e305c35c8665002600140a483f50646382c6ab84bf0e9229d45018ed3150d009e0a483f48043051c0804009803200ac010800908b239dc00290f32086155c297838502d2007401681ff03fa052c26f8aaf00f21adc60b86b90cca004c013402d803201e42ae8ee10b31008622c809503f22162004c019004200ac22c90f3003a165c0048013127620940c780df15ea0fac524402b8032116400e90f31cee155c29783850aba00ac14c8013121900ae00c8459000a01e40b4801d0026072448740218042007402340218032116473b90f3178a0082013c853110601fa010c01908b220440a8801d803a0a1c08a401d8032007401084bf090d008601380af00320c2c03c8a9500421c2c2b186bf0b5200ac3e9830721c6007400a84a10a16092c21e855d0566092c00c80150262121c40384eb05c20b9c0f0402b8032009c00e80150aba096c157843c804f006422c8a951dc203fc6648a951dc213641088512804304cc0c88554803708fc7ef90348033008400c801b0056009c2a28007060e2514498807f03360c2c4998f6303b20012013c021003600ac0458544804300647b3801b8062006c01580190216009c01080911289008600c80210216006c2cb81690d721a4c4d689b1134e39947e5882f128a0c8c0164021821600ac002801b0b2e006400a855d02d21ae43498065022a00840cf819b1ff2269a010ca0b141e2824128802080cb00ac0438027035606a400d8065003220ba032c01b003200ac2ae894504ce024442f810501c2046a013c01b003223aa00dc065004e2064085802b004e006c658801904ce))) (q (q (ReplayFast.packedGroup 6 0x444855811f07d2060c00383e902223eea019c007038a04441f48183205a0f642c6843115c627645f940158a7614f44b94011802a0042018c58d000d00a603f8029005600c4003858d12ce26c44d1849307b2266c4bb8113097e1fbc4f180bc8063001c1ec8007005201fc2c6803112ee26c400d892a8063001c2a4858d12ee26c4016c1751b9a016c4a0402b87c6001a014c00707c6001c1ec849700fe163401489730056269c4b181130fde24f409288e28057127424b89968053001c1ec849d0b1a1524013899f13aa25c46e6801b059624ec5758924804f001c2a48451000612245418f3e80472b545d281e517a1007e2c98006803b0f6400340198b2a001a00ac0d90031003e1d98a7e800f00d40038068800b004400a800f000a0bdc5578292802b004400a401b882a0b340c0401987e20e9200bc3f1029500162038004802b1024002401182820012004c26b0331001e00e8007002216440048305005a01fc6d781411fba0374642804702e619ec20783090dc9002600e8005002e005401680070022164403f858f033e00dc50a800503360c1c0048fc10cf20c8c00c8d8f07b6018a00cc389197a1a2432b85010855005e00a802d000e00442c8807f008e00747e086791ee605cc50a8ddb0646037462c4015860a004601b819b000e163c0cf8043002e01fc1bd8011000a0c9400a83d11f66011a00ac04303360014192809d0059004600380111fba0072008c019008e005c03f8043000e163c0cf801116ea00b2008c007002a004425f8037003a0e542a78f7515da3b447f88129006642cc0154011800e163c0cf8043002e01fc01b819b0022002400c8ed70d3219143484019800e010c01b819b06460c94002801d0dba160476e4015800e163c0cf8043002e01fc1bd80370336004400480910982069a008c0110122005425f80070a9e374a00bc591000d005600381b5000e163c0cf804306f600dc0cd806b0a1a1a9c3208653003a005480f8004802b3f741858047141a00b2008c0430032001c2c7819f006e066c24b8011009600c2008c4c11e6607bc2c88fcb01ca01fa003c011033e00d400380370069004601a80170086004400284ff0046002401b819b002a37643934017804e13fc0118009006a00dc00b819a80230044021801b00da00d200dc03503360044021802709fe008c004801d060a00b400d80470a7a0e1c01c401b87ae1662008c3f1069a00440148034802300d40138091098a008c00481670086019400d8037005a066c31385a3145e13c462b837b06f20df40b8822d0021006e021802709fe008c00480370336005422683d1008e14f445480050052007c0b383df0d4a006c03f4029808600fc27f802907a2011c01383df007a01fa01fc027004600240218037033600fc1eb807f06f6172c00c403f805a011c29e83870072007201ec37b14e500e622680d10d2a1a3c34686d304c601346e14029897e1b7c00a4023804e0c1c01a8039033e008c01b819b08a2067c021908102fa03fc02380291f560012014c6850052215201cc035060e001c04b81771b05008e0488035004e13fc092819b0032131427f806b009600fc1338030802f00746ec80e6800f00742c78027002e165c03f8095005a008c36e8005000e0b14160813504ce40940184007802e008c36e80050b1e165c04a802d051a01fc0cd80070012113401381ef040600e4018853f059a03bc5668263026a13da01cc01700461b74002858f0b2e0254016807f0336001c004844d004e3a9c50a813500b2010a011c0170b2e0a340cd8007001211342c780270646041c01182f9081e2ff463f82c3058a3a9c0488527040600c4748853f0f6900de0ff8037033e005c00e871921320dcc57c8ff3041100de00e84ff007a1a0c01b80390646035c463403d9db213fc302803d004e1bc449480510122231401881a500d6301400c403d8d4e3b6400481ff0142382400c4037806e001434186650072009c7b6804707a2030c01640399db2002437880512146024201bcaa9003900ae16280298282007200fcc170cea017200bc58f003e005c2cb8094802f007c1e885970052163c7708091005600dc538825304ae2be471d8017041212ec19f8079178100de014801f060a00ac13382c705a2037c41f8217007200dc0a1811701ea0644047843d00f900de00f858f00520c1401580df107e099c03382d11dcd00ae2cb801f0b1e0c143958f4904fe00ac01b8aa91d36062a01bcf79107d00ae00f858f0e5600a4182816504a6393c29582bb097a33a404b8a4e803f163c00e80290056007c10c80571cf500ae014801f04320874030825504ae00ac0cd858f006e00146958135005a010c1928080806f39ec14b801d0382031200fc58f005600a42cb82cb003e06840138ee1012200240d2844b00fe11a400e86811552305c4658004803f001c00e801f0282281c017c32d0365007e01581a50336001c0048005003e04d401680430712383a00fc01d0052007c163802f00ea13f2017c00704da06ca015c0730b2e007c00e8c851136017a014c02904260af400f8159003900a600e81ff0336001c00481fb057a07bc2cb801f059600a410f806f00ea163c01582970a2612fc57984e320721eb404886950d1e021c002867f0da6232c04587688057040c1578ba1003100a610a81b3007a) (ReplayFast.packedGroup 5 0x1347dd82f30021001e00d8001003a00d44e2800b1e36072c1688003000e40b42c3800d0026003c0178126801f01dc22c8044801b40a40078076800f006c000801d006a27140058f1b03960b440158003003e001c009902900ee29fc0468c7b1491001e00d8001003a00d44e2800b1e36072c168802b0006007c0ab8d2b200a05647a1825d183e001c744400b80360b742bf81cd12ca313a003c01b008e3dfc22c89bb0e8201da000c01d006a0002002c02b11ee055a000c01f00560004002805518c2060c4158827091e2e5c56e8b5b103a0464313879e800b006c0158007019e0bcc0028fbb00220cca003c01b000e298c005826b04ce2b8c006400b8036010c29040078036010c11e8050800b060c027879a800301fc002801f00021f5400f89b10036010c016400180fe0014000800700c605d405c819a80031f64000807f000a007c4d3800b03361304025802910fd002e015896b060e002c4ac841106f6318a003c01b0002001402184531b06002c1b48a65082e322c0198bf71c760092002c00112de25ec0318175002a25cc00f8977098a0a74005893509e62e640c186f7000a001a000c9710002007c4cb86f700a6267c03f899b098a27545cc40018002267c20a898a8003265c5f4801f023a2fdc0008473006e2fe200dc01d006a043400c80390042007c00d80350056009c43988df004610f455e8587042e2922011d0b3001e08e463b8c7c803700d400e80310046018c43f886f0036219a011c019006a0084013801f0046161c02b802900c5015e2fb8062804710f4859800f0f7e05d40148b9714c62b7421e8bd703ca3b3c5d340218032015c03f802110ce00d40318175087619dc60b8eed00b10086015802300b600844b1405b80562472011c01d00b625cc48f80218046008202dc01900ae01fc01a801d00c6185433c86531b9e037454d8b5900621bda02bc01900fe007402b802100b300c443f402180b200c44d380a30042251202cc031125d015e20a897310de247c011c1bb059a008c0004039803200e40138056804717747648ec50045015e01a87fd03060074413881700fe06ec00080310bba075441780591722429c02b4039803e00d400e882b0ffa209424e803916ed00fe0c18b5b007e2d2202cc82f059a205a02bcc69048a2f8a01bc4f31ef600dc824405398d236fa028c2a51d820a7a026c0cf0111001e5ff8006809705b400340499d56001a023ce57000d011679f800680871534003403f84b21e6201ec56b000d00e603189ab102d00de0ce80fc806b0fb40034033800e0fb4031800715b200cc5c9811916e62d5c1ec80928067001c1ec80070066)) (q (ReplayFast.packedGroup 2 0x1c021847f001200ac81f8fba8017001c00d8001001a072c005400d83ba006a005c01b000200d4003800b0086073423f8009003a00ac084903f002e06f40068b7901d228141ba809e801b007c020803b01322352005c01b0086099c5758cdf1d99001e01a801b0002007401589c50016099c78d80070112) (q (ReplayFast.packedGroup 1 0xfc0148add02322e5a002c01d006a2714003801b0002001402190ef0545001600e801b000e0024024829f001600d404280048013002c000801b006a) (ReplayFast.packedGroup 0 0x3d0062006401a80050002007c00d8183000600ac07587fd00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29956 : (runProg 6 (evenMask 217) (s29956,get4 s29956 0) p29956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h79 h84 h90 h96 h98 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u104 := (R u108 (R u100 (R u98 Z1855 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s29956 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1062,Z5741,Z1062,Z1062⟩,⟨Z2336,(R Z7840 u116 116),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R Z296 u69 69),(R (R Z5088 u29 29) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1366 u28 28),Z5856,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2657,Z3775⟩,⟨⟨Z522,(R Z5280 u22 22),Z522,Z522⟩,⟨(R u98 Z1743 98),Z6901,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2884,(R Z4162 u84 84)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5392 u26 26) u90 90),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z2053 u36 36),(R (R Z7360 u28 28) u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u128 Z3247 128),Z4639⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z5769,Z1129,Z1129⟩,Z2429,Z3611⟩,⟨⟨Z334,(R Z5149 u84 84),Z334,Z334⟩,⟨Z1389,(R (R Z6746 u68 68) u116 116),Z1389,Z1389⟩,Z2684,Z3824⟩,⟨⟨Z575,(R (R Z5319 u26 26) u90 90),Z575,Z575⟩,⟨Z1791,Z6979,Z1791,Z1791⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5408 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R Z7512 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325,(R Z4744 u14 14)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5013 u14 14),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u71 Z1169 71),Z5794,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u128 (R u108 Z2486 108) 128),Z3672⟩,⟨⟨(R u1 Z389 1),(R Z5178 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6795 u68 68),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2826,Z3863⟩,⟨⟨Z635,(R (R (R Z5337 u26 26) u29 29) u90 90),Z635,Z635⟩,⟨Z1914,(R Z7043 u28 28),Z1914,Z1914⟩,(R u57 Z3032 57),Z4342⟩,⟨⟨Z940,Z5468,Z940,Z940⟩,⟨(R u108 Z2219 108),(R Z7615 u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3376,(R (R Z4784 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5064 u22 22) u84 84),Z247,Z247⟩,⟨(R (R Z1234 u84 84) u96 96),Z5820,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u121 Z2551 121),Z3722⟩,⟨⟨Z467,(R (R (R Z5202 u22 22) u26 26) u90 90),Z467,Z467⟩,⟨(R Z1605 u79 79),(R (R Z6854 u68 68) u116 116),(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2856,Z4010⟩,⟨⟨(R u7 Z710 7),(R (R Z5376 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1984 7),Z7193,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4551⟩,⟨⟨Z977,(R Z5574 u29 29),Z977,Z977⟩,⟨(R u108 Z2281 108),(R (R Z7736 u28 28) u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3439,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4915 u14 14) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u69 69),Z5746,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z2345 u110 110) u125 125),Z3517⟩,⟨⟨(R u7 Z309 7),(R Z5095 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1374,Z5865,Z1374,Z1374⟩,(R (R Z2663 u99 99) u116 116),Z3782⟩,⟨⟨(R Z541 u79 79),(R Z5288 u22 22),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u100 (R u98 Z1751 98) 100),Z6923,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,(R (R Z2899 u54 54) u64 64),(R Z4195 u22 22)⟩,⟨⟨Z811,(R (R Z5396 u26 26) u90 90),Z811,Z811⟩,⟨(R u57 Z2089 57),Z7412,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3257,Z4663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z5779,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2441,Z3619⟩,⟨⟨(R u7 Z338 7),(R Z5156 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R Z6753 u68 68),Z1393,Z1393⟩,(R (R Z2741 u54 54) u61 61),Z3828⟩,⟨⟨(R u108 Z582 108),(R (R Z5323 u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1893,(R (R Z6996 u28 28) u104 104),Z1893,Z1893⟩,(R u121 Z2961 121),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z897,(R (R Z5412 u26 26) u90 90),Z897,Z897⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z7568 u28 28),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3335,(R Z4750 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5036 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z5800,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2507,Z3690⟩,⟨⟨(R u65 Z415 65),(R Z5184 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1499 u125 125),(R (R Z6808 u28 28) u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2834,Z3875⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5364 u26 26) u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1922 u69 69),(R Z7072 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z3046 121),Z4358⟩,⟨⟨Z954,Z5480,Z954,Z954⟩,⟨Z2228,(R (R Z7650 u28 28) u116 116),Z2228,Z2228⟩,Z3384,(R (R Z4790 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u121 Z1276 121),Z5827,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3738⟩,⟨⟨Z484,(R (R (R Z5206 u22 22) u26 26) u90 90),Z484,Z484⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6887,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2863,Z4030⟩,⟨⟨(R u7 Z719 7),(R (R Z5380 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1992 7),Z7201,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u108 Z3107 108),Z4570⟩,⟨⟨Z986,Z5711,Z986,Z986⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7751 u28 28) u99 99),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3446,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4920 u14 14) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z5752,Z1103,Z1103⟩,Z2402,Z3525⟩,⟨⟨(R u7 Z317 7),(R (R Z5105 u29 29) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1378,(R Z6713 u68 68),Z1378,Z1378⟩,Z2668,Z3801⟩,⟨⟨Z546,(R Z5303 u22 22),Z546,Z546⟩,⟨(R u98 Z1755 98),Z6931,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u128 Z2913 128),(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5400 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2102 57),(R Z7444 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u128 (R u126 Z3293 126) 128),Z4691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4960 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5783,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2452 u79 79),Z3645⟩,⟨⟨(R u7 Z342 7),(R Z5162 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z6780 u68 68),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2758,Z3835⟩,⟨⟨(R u108 Z591 108),(R (R (R Z5329 u26 26) u29 29) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1899,(R Z7016 u99 99),Z1899,Z1899⟩,Z3018,(R (R Z4305 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5416 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z7588 u28 28),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3352,(R Z4758 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5042 u14 14),Z162,Z162⟩,⟨(R u32 Z1200 32),Z5809,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u121 Z2535 121),Z3707⟩,⟨⟨(R u65 Z424 65),(R Z5192 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1590,(R Z6830 u68 68),Z1590,Z1590⟩,Z2846,Z3883⟩,⟨⟨Z683,(R (R Z5368 u26 26) u90 90),Z683,Z683⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z7118 u28 28),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u121 Z3056 121),(R Z4391 u29 29)⟩,⟨⟨(R Z966 u84 84),Z5498,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7688 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3390,(R (R Z4794 u26 26) u90 90)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5080 u26 26) u84 84) u90 90),Z288,Z288⟩,⟨(R Z1282 u90 90),Z5837,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2613,Z3754⟩,⟨⟨Z493,(R Z5218 u22 22),Z493,Z493⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6891 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2868,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5384 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2018 71),(R Z7248 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3232 u61 61) u64 64),Z4599⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5721,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2295,(R (R Z7757 u28 28) u116 116),Z2295,Z2295⟩,Z3471,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5757,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2423,Z3551⟩,⟨⟨(R u71 Z328 71),(R (R Z5112 u29 29) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,(R Z6737 u68 68),Z1385,Z1385⟩,Z2675,Z3808⟩,⟨⟨Z557,(R (R (R Z5313 u26 26) u29 29) u90 90),Z557,Z557⟩,⟨(R u98 Z1763 98),Z6968,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u57 Z2941 57),(R (R Z4278 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5404 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),(R Z7452 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R Z3315 u96 96) 128),(R (R Z4733 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4977 u14 14) u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5788,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3661⟩,⟨⟨(R u71 Z363 71),(R Z5171 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1484,(R (R Z6786 u68 68) u99 99),Z1484,Z1484⟩,(R (R Z2767 u118 118) u125 125),Z3859⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z5333 u26 26) u29 29) u90 90),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1905,(R Z7025 u116 116),Z1905,Z1905⟩,(R u57 Z3022 57),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z919,(R Z5425 u29 29),Z919,Z919⟩,⟨Z2189,(R Z7594 u28 28),Z2189,Z2189⟩,Z3359,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5050 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5815,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u121 Z2544 121),Z3713⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2852,(R Z3978 u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5372 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1957 98),(R Z7134 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z3060 121),Z4523⟩,⟨⟨Z971,(R Z5550 u29 29),Z971,Z971⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7703 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3427,(R (R Z4798 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5084 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨(R Z1362 u28 28),Z5851,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2632,Z3759⟩,⟨⟨Z512,(R Z5268 u22 22),Z512,Z512⟩,⟨(R u65 Z1704 65),(R Z6896 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2875,(R Z4131 u84 84)⟩,⟨⟨Z795,(R (R Z5388 u26 26) u90 90),Z795,Z795⟩,⟨Z2033,(R Z7256 u28 28),Z2033,Z2033⟩,(R u128 Z3242 128),Z4619⟩,⟨⟨Z1053,Z5735,Z1053,Z1053⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7767 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4911 u14 14) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,Z5742,Z1064,Z1064⟩,⟨Z2339,(R Z7852 u116 116),Z2339,Z2339⟩,Z3506⟩,⟨⟨(R u7 Z304 7),(R Z5092 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,Z5857,Z1369,Z1369⟩,(R (R Z2660 u99 99) u116 116),Z3776⟩,⟨⟨Z529,(R Z5282 u22 22),Z529,Z529⟩,⟨(R u98 Z1744 98),Z6911,(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2885,(R Z4170 u84 84)⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z5393 u26 26) u90 90),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z2055 u36 36),(R Z7383 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3254,Z4647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),Z5775,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2433,Z3613⟩,⟨⟨(R u7 Z335 7),(R Z5150 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R Z6749 u68 68),Z1390,Z1390⟩,Z2719,Z3825⟩,⟨⟨(R u108 Z576 108),(R (R Z5320 u26 26) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1871,Z6981,Z1871,Z1871⟩,(R u121 Z2955 121),(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z859,(R (R Z5409 u26 26) u90 90),Z859,Z859⟩,⟨(R u121 Z2128 121),(R Z7520 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326,(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5021 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z5796,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2487 108),Z3675⟩,⟨⟨(R u1 Z392 1),(R Z5180 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z6796 u28 28) u68 68),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2827,Z3864⟩,⟨⟨Z644,(R (R (R Z5338 u26 26) u29 29) u90 90),Z644,Z644⟩,⟨(R Z1919 u69 69),Z7050,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3033 57),Z4343⟩,⟨⟨Z941,Z5472,Z941,Z941⟩,⟨(R u108 Z2221 108),(R Z7630 u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3378,(R (R (R Z4785 u26 26) u29 29) u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5065 u22 22) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1235,Z5821,Z1235,Z1235⟩,Z2560,Z3733⟩,⟨⟨Z473,(R (R (R Z5203 u22 22) u26 26) u90 90),Z473,Z473⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6884,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2857,Z4014⟩,⟨⟨(R u7 Z713 7),(R (R Z5377 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1986 7),(R Z7195 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4554⟩,⟨⟨Z980,(R Z5576 u29 29),Z980,Z980⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7738 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3441,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4916 u14 14) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1073 u69 69),Z5749,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R Z2346 u110 110) u125 125),Z3519⟩,⟨⟨(R u7 Z312 7),(R Z5096 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1375,Z5866,Z1375,Z1375⟩,(R (R Z2664 u99 99) u116 116),Z3784⟩,⟨⟨Z543,(R Z5289 u22 22),Z543,Z543⟩,⟨(R u100 (R u98 Z1752 98) 100),(R Z6925 u99 99),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5397 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2091 57),(R Z7413 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3263 u125 125),Z4671⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4949 u14 14) u26 26) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1141 7),Z5780,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2449 u79 79),Z3620⟩,⟨⟨(R u7 Z339 7),(R Z5157 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1430,(R (R Z6754 u28 28) u68 68),Z1430,Z1430⟩,(R (R Z2743 u54 54) u61 61),Z3829⟩,⟨⟨Z584,(R (R Z5324 u26 26) u90 90),Z584,Z584⟩,⟨Z1894,(R Z6998 u28 28),Z1894,Z1894⟩,(R u121 Z2962 121),(R (R Z4297 u26 26) u90 90)⟩,⟨⟨Z909,(R (R Z5413 u26 26) u90 90),Z909,Z909⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7578 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3337,(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5037 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z5802,Z1182,Z1182⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨(R u65 Z418 65),(R Z5185 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z6809 u68 68),Z1553,Z1553⟩,Z2836,Z3880⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5365 u26 26) u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1923 u69 69),Z7079,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z3047 121),Z4359⟩,⟨⟨Z958,Z5482,Z958,Z958⟩,⟨Z2234,Z7675,Z2234,Z2234⟩,Z3385,(R (R Z4791 u26 26) u90 90)⟩⟩,⟨⟨⟨Z285,(R (R (R Z5077 u26 26) u84 84) u90 90),Z285,Z285⟩,⟨(R u121 Z1277 121),Z5831,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2586 u34 34) u54 54) u58 58),Z3739⟩,⟨⟨(R Z489 u90 90),(R (R (R Z5207 u22 22) u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6888,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,Z2864,Z4034⟩,⟨⟨(R u7 Z720 7),(R (R Z5381 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1995 7),(R Z7217 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 (R u108 Z3116 108) 128),Z4587⟩,⟨⟨Z989,Z5715,Z989,Z989⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3447,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,Z5753,Z1105,Z1105⟩,Z2404,Z3545⟩,⟨⟨(R u71 Z319 71),(R (R Z5106 u29 29) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,(R Z6725 u68 68),Z1379,Z1379⟩,Z2670,Z3803⟩,⟨⟨Z547,(R Z5307 u22 22),Z547,Z547⟩,⟨(R u98 Z1756 98),Z6940,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5401 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2112 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 (R u126 Z3301 126) 128),Z4711⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4971 u14 14) u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z5784,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2453 u79 79),Z3647⟩,⟨⟨(R u7 Z343 7),(R Z5164 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6782 u68 68),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2761,Z3837⟩,⟨⟨(R Z593 u68 68),(R (R (R Z5330 u26 26) u29 29) u90 90),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1900,(R Z7019 u99 99),Z1900,Z1900⟩,(R u57 Z3019 57),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5417 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z2166 108),(R (R Z7590 u28 28) u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3353,(R Z4759 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5046 u14 14),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1205 u22 22),Z5810,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u121 Z2538 121),Z3708⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1592,(R (R Z6837 u68 68) u116 116),Z1592,Z1592⟩,Z2848,Z3884⟩,⟨⟨Z689,(R (R Z5369 u26 26) u90 90),Z689,Z689⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z7126 u116 116),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,(R u121 Z3057 121),(R Z4399 u29 29)⟩,⟨⟨(R Z967 u84 84),Z5502,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2271 108),(R (R Z7690 u28 28) u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3413,(R (R Z4795 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5081 u26 26) u84 84) u90 90),Z289,Z289⟩,⟨Z1341,Z5838,Z1341,Z1341⟩,Z2619,Z3756⟩,⟨⟨Z499,(R (R Z5227 u22 22) u29 29),Z499,Z499⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6892,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2872,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨Z758,(R (R Z5385 u26 26) u90 90),Z758,Z758⟩,⟨(R u71 Z2019 71),(R (R Z7252 u28 28) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3233 u61 61) u64 64),Z4602⟩,⟨⟨(R Z1046 u22 22),Z5722,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2310,(R (R Z7760 u28 28) u104 104),Z2310,Z2310⟩,Z3472,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4941 u14 14) u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5758,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2425,Z3560⟩,⟨⟨(R u71 Z329 71),(R (R Z5114 u29 29) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,(R (R Z6738 u28 28) u68 68),Z1386,Z1386⟩,Z2677,Z3818⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5316 u26 26) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1787 u36 36),(R Z6972 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2945 57),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z5405 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2121 121),Z7490,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318,(R (R (R Z4735 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5008 u14 14),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z1163 71),Z5790,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3663⟩,⟨⟨(R u71 Z368 71),(R Z5172 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1485,(R Z6790 u68 68),Z1485,Z1485⟩,(R (R Z2769 u118 118) u125 125),Z3860⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5334 u26 26) u29 29) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1908,Z7026,Z1908,Z1908⟩,(R u57 Z3029 57),Z4327⟩,⟨⟨Z926,(R Z5426 u29 29),Z926,Z926⟩,⟨Z2207,(R (R Z7595 u28 28) u116 116),Z2207,Z2207⟩,Z3372,(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5056 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5816,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u121 Z2547 121),Z3715⟩,⟨⟨Z436,(R (R (R Z5199 u22 22) u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6845 u28 28) u68 68),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2853,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5373 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z7135 u28 28) u116 116),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3069,Z4527⟩,⟨⟨Z973,(R Z5553 u29 29),Z973,Z973⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7730 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3428,(R Z4799 u29 29)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5085 u26 26) u84 84) u90 90),Z293,Z293⟩,⟨(R Z1363 u28 28),Z5852,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2634,Z3760⟩,⟨⟨Z514,(R Z5274 u22 22),Z514,Z514⟩,⟨(R u100 (R u98 Z1739 98) 100),Z6898,(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,Z2876,(R Z4149 u84 84)⟩,⟨⟨Z797,(R (R Z5389 u26 26) u90 90),Z797,Z797⟩,⟨Z2044,(R Z7322 u28 28),Z2044,Z2044⟩,(R u128 Z3244 128),Z4623⟩,⟨⟨Z1054,Z5736,Z1054,Z1054⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7768 u28 28) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4912 u14 14) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z5744,Z1067,Z1067⟩,(R (R Z2342 u110 110) u125 125),Z3509⟩,⟨⟨(R u7 Z305 7),(R Z5093 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1372,Z5860,Z1372,Z1372⟩,(R Z2661 u116 116),Z3778⟩,⟨⟨Z535,(R Z5284 u22 22),Z535,Z535⟩,⟨(R u100 (R u98 Z1749 98) 100),Z6920,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,Z2888,(R (R (R Z4190 u22 22) u26 26) u90 90)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5394 u26 26) u90 90),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z2083,(R (R Z7390 u104 104) u116 116),Z2083,Z2083⟩,Z3255,Z4654⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z5776,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2438,Z3615⟩,⟨⟨(R u7 Z336 7),(R Z5152 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R Z6750 u68 68),Z1391,Z1391⟩,Z2735,Z3826⟩,⟨⟨Z578,(R (R Z5321 u26 26) u90 90),Z578,Z578⟩,⟨Z1879,(R Z6992 u28 28),Z1879,Z1879⟩,(R u121 Z2956 121),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z864,(R (R Z5410 u26 26) u90 90),Z864,Z864⟩,⟨Z2131,(R Z7522 u28 28),Z2131,Z2131⟩,Z3328,(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5022 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z5797,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u128 Z2490 128),Z3677⟩,⟨⟨(R u1 Z398 1),(R Z5181 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6804 u68 68) u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2830,Z3866⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5339 u26 26) u29 29) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1920 u69 69),(R Z7051 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z3034 57),Z4350⟩,⟨⟨Z942,Z5478,Z942,Z942⟩,⟨(R u108 Z2222 108),Z7631,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3380,(R (R Z4788 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5071 u22 22) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5823,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,(R (R (R Z2581 u34 34) u54 54) u58 58),Z3735⟩,⟨⟨Z477,(R (R (R Z5204 u22 22) u26 26) u90 90),Z477,Z477⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6885,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2858,Z4018⟩,⟨⟨(R u7 Z714 7),(R (R Z5378 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1987 7),Z7199,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4562⟩,⟨⟨Z982,(R Z5580 u29 29),Z982,Z982⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z7739 u28 28) u116 116),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3443,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4918 u14 14) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1074 u69 69),Z5750,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2347 u125 125),Z3521⟩,⟨⟨(R u7 Z314 7),(R Z5097 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1376,Z5868,Z1376,Z1376⟩,(R Z2665 u99 99),Z3787⟩,⟨⟨(R Z544 u79 79),(R Z5292 u22 22),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u100 (R u98 Z1753 98) 100),Z6926,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z5398 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2093 57),(R Z7421 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u128 (R u126 Z3291 126) 128),Z4679⟩⟩,⟨⟨⟨Z35,(R (R (R Z4950 u14 14) u26 26) u90 90),Z35,Z35⟩,⟨(R u7 Z1143 7),Z5781,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2450 u79 79),Z3642⟩,⟨⟨(R u7 Z340 7),(R Z5159 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6761 u68 68),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,(R (R Z2744 u54 54) u61 61),Z3830⟩,⟨⟨(R u108 Z585 108),(R (R Z5325 u26 26) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1897,(R (R Z6999 u28 28) u116 116),Z1897,Z1897⟩,(R u121 Z2963 121),(R (R Z4299 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5414 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),Z7579,(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,Z3341,(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5039 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1189,Z5803,Z1189,Z1189⟩,(R u57 Z2512 57),Z3692⟩,⟨⟨(R u65 Z421 65),(R Z5186 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1560 32),(R (R Z6816 u68 68) u116 116),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2838,Z3881⟩,⟨⟨Z679,(R (R Z5366 u26 26) u90 90),Z679,Z679⟩,⟨Z1924,(R Z7080 u116 116),Z1924,Z1924⟩,(R u121 Z3048 121),Z4367⟩,⟨⟨Z961,Z5488,Z961,Z961⟩,⟨(R Z2241 u99 99),(R Z7676 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3386,(R (R Z4792 u26 26) u90 90)⟩⟩,⟨⟨⟨Z286,(R (R (R Z5078 u26 26) u84 84) u90 90),Z286,Z286⟩,⟨(R u121 Z1279 121),Z5835,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u98 Z2596 98),Z3750⟩,⟨⟨(R Z490 u90 90),(R (R Z5208 u22 22) u29 29),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,Z2865,Z4046⟩,⟨⟨(R u7 Z722 7),(R (R Z5382 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1996 7),(R Z7238 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3211,Z4594⟩,⟨⟨(R Z992 u28 28),Z5718,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7753 u28 28) u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3449,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4934 u14 14) u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5754,Z1108,Z1108⟩,Z2407,Z3547⟩,⟨⟨(R u71 Z321 71),(R (R Z5107 u29 29) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1381,(R Z6733 u68 68),Z1381,Z1381⟩,Z2671,Z3805⟩,⟨⟨Z548,(R Z5308 u22 22),Z548,Z548⟩,⟨(R u98 Z1757 98),(R Z6961 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u57 Z2939 57),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5402 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),(R Z7450 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 (R u126 Z3302 126) 128),Z4719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4973 u14 14) u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),Z5785,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2454,Z3649⟩,⟨⟨(R u7 Z344 7),(R Z5166 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z6783 u28 28) u68 68),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2764,Z3854⟩,⟨⟨Z599,(R (R (R Z5331 u26 26) u29 29) u90 90),Z599,Z599⟩,⟨Z1902,(R Z7022 u104 104),Z1902,Z1902⟩,(R u57 Z3020 57),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5421 u29 29),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z2171 98),(R Z7591 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3355,(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5048 u14 14),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1212,Z5812,Z1212,Z1212⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1594,(R (R Z6839 u28 28) u68 68),Z1594,Z1594⟩,Z2850,Z3885⟩,⟨⟨(R Z699 u94 94),(R (R Z5370 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7128 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3058 121),(R Z4407 u29 29)⟩,⟨⟨(R Z968 u84 84),Z5508,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z2272 108),(R Z7694 u28 28),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3422,(R (R Z4796 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5082 u26 26) u84 84) u90 90),Z290,Z290⟩,⟨Z1358,Z5842,Z1358,Z1358⟩,Z2620,Z3757⟩,⟨⟨Z500,(R (R Z5232 u22 22) u29 29),Z500,Z500⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6894 u99 99),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2873,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u32 Z777 32),(R (R Z5386 u26 26) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u71 Z2023 71),(R Z7254 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3234 u61 61) u64 64),Z4607⟩,⟨⟨(R Z1049 u29 29),Z5723,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3475,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4942 u14 14) u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5761,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2426,Z3572⟩,⟨⟨(R u71 Z332 71),(R Z5144 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,(R (R Z6741 u68 68) u99 99),Z1387,Z1387⟩,Z2679,Z3821⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5317 u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1788 u36 36),Z6973,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2946 57),(R (R Z4282 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5406 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2123 121),(R Z7491 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3321,(R Z4741 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5009 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z5791,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2478 u46 46) u64 64),Z3670⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z5173 u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1487,(R (R Z6791 u68 68) u116 116),Z1487,Z1487⟩,(R (R Z2770 u118 118) u125 125),Z3861⟩,⟨⟨Z631,(R (R (R Z5335 u26 26) u29 29) u90 90),Z631,Z631⟩,⟨Z1909,Z7035,Z1909,Z1909⟩,(R u57 Z3030 57),Z4334⟩,⟨⟨Z935,(R Z5429 u29 29),Z935,Z935⟩,⟨(R Z2212 u44 44),(R Z7596 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3373,(R Z4767 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1231 u84 84),Z5817,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u121 Z2548 121),Z3716⟩,⟨⟨Z440,(R (R (R Z5200 u22 22) u26 26) u90 90),Z440,Z440⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2854,Z3990⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5374 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1977,Z7189,Z1977,Z1977⟩,Z3071,Z4539⟩,⟨⟨Z974,(R Z5558 u29 29),Z974,Z974⟩,⟨(R u108 Z2278 108),(R (R Z7734 u28 28) u99 99),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3430,(R Z4821 u29 29)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1364 u28 28),Z5854,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2635,Z3762⟩,⟨⟨Z515,(R Z5276 u22 22),Z515,Z515⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z6899 u116 116),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,Z2877,(R Z4150 u84 84)⟩,⟨⟨Z799,(R (R Z5390 u26 26) u90 90),Z799,Z799⟩,⟨Z2046,(R Z7338 u104 104),Z2046,Z2046⟩,(R u128 Z3245 128),Z4627⟩,⟨⟨Z1056,Z5738,Z1056,Z1056⟩,⟨(R Z2321 u61 61),(R (R Z7830 u99 99) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4914 u14 14) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u69 69),Z5745,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2344 u110 110) u125 125),Z3512⟩,⟨⟨(R u7 Z308 7),(R Z5094 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1373,Z5861,Z1373,Z1373⟩,(R (R Z2662 u99 99) u116 116),Z3780⟩,⟨⟨(R Z540 u79 79),(R Z5286 u22 22),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z6922 u28 28),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,Z2897,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5395 u26 26) u90 90),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u57 Z2086 57),(R Z7391 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3256,Z4659⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5778,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2439,Z3616⟩,⟨⟨(R u7 Z337 7),(R Z5153 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R Z6751 u68 68),Z1392,Z1392⟩,(R (R Z2740 u54 54) u61 61),Z3827⟩,⟨⟨(R u108 Z579 108),(R (R Z5322 u26 26) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1885,(R Z6995 u28 28),Z1885,Z1885⟩,(R u121 Z2957 121),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R Z887 u22 22),(R (R Z5411 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2136,(R (R Z7529 u28 28) u116 116),Z2136,Z2136⟩,Z3333,(R Z4748 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5023 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5799,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u128 (R u108 Z2499 108) 128),Z3689⟩,⟨⟨(R u1 Z404 1),(R Z5182 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6807 u68 68),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2832,Z3868⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5363 u26 26) u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1921 u69 69),Z7069,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z3045 121),Z4355⟩,⟨⟨Z943,Z5479,Z943,Z943⟩,⟨(R u108 Z2225 108),(R Z7643 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3382,(R (R Z4789 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1274 121),Z5825,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2582 u54 54) u58 58),Z3737⟩,⟨⟨Z479,(R (R (R Z5205 u22 22) u26 26) u90 90),Z479,Z479⟩,⟨(R u32 Z1614 32),Z6886,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2862,Z4022⟩,⟨⟨(R u7 Z716 7),(R (R Z5379 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1990 7),(R Z7200 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u128 (R u108 Z3103 108) 128),Z4567⟩,⟨⟨Z983,(R Z5586 u29 29),Z983,Z983⟩,⟨(R u108 Z2284 108),(R Z7740 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3445,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4919 u14 14) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1075 u69 69),Z5751,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2401,Z3524⟩,⟨⟨(R u7 Z316 7),(R Z5101 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1377,Z5872,Z1377,Z1377⟩,Z2667,Z3789⟩,⟨⟨(R Z545 u79 79),(R Z5302 u22 22),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u100 (R u98 Z1754 98) 100),Z6929,(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,(R (R Z2904 u54 54) u64 64),(R (R (R Z4258 u26 26) u29 29) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5399 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),(R Z7442 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 (R u126 Z3292 126) 128),Z4683⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z5782,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2451 u79 79),Z3644⟩,⟨⟨(R u7 Z341 7),(R Z5160 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z6762 u68 68) u116 116),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2757,Z3831⟩,⟨⟨(R u108 Z588 108),(R (R Z5326 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1898,Z7003,Z1898,Z1898⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5415 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7586 u116 116),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3351,(R Z4757 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z5041 u14 14),Z158,Z158⟩,⟨(R u32 Z1191 32),Z5806,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨(R u65 Z422 65),(R Z5190 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u29 29),(R (R Z6829 u28 28) u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2843,Z3882⟩,⟨⟨Z680,(R (R Z5367 u26 26) u90 90),Z680,Z680⟩,⟨Z1928,(R Z7097 u28 28),Z1928,Z1928⟩,(R u121 Z3055 121),(R Z4379 u29 29)⟩,⟨⟨(R Z964 u84 84),Z5496,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2269 108),(R Z7685 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3388,(R (R Z4793 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5079 u26 26) u84 84) u90 90),Z287,Z287⟩,⟨(R u121 Z1280 121),Z5836,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3753⟩,⟨⟨(R Z492 u90 90),(R Z5212 u22 22),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u1 Z1672 1),Z6890,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2866,(R (R Z4049 u14 14) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5383 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1997 7),(R Z7246 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231,Z4595⟩,⟨⟨Z1023,Z5719,Z1023,Z1023⟩,⟨(R u108 Z2291 108),(R Z7756 u28 28),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3469,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4937 u14 14) u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5756,Z1114,Z1114⟩,Z2413,Z3550⟩,⟨⟨(R u71 Z322 71),(R (R Z5109 u29 29) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,(R Z6735 u68 68),Z1384,Z1384⟩,Z2673,Z3806⟩,⟨⟨Z551,(R Z5310 u22 22),Z551,Z551⟩,⟨(R u98 Z1758 98),Z6965,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u57 Z2940 57),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5403 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 (R u126 Z3304 126) 128),Z4727⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4974 u14 14) u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z5787,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2463,Z3651⟩,⟨⟨(R u71 Z362 71),(R Z5167 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z6784 u68 68),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R (R Z2766 u118 118) u125 125),Z3858⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5332 u26 26) u29 29) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1903,Z7024,Z1903,Z1903⟩,(R u57 Z3021 57),(R (R Z4310 u26 26) u90 90)⟩,⟨⟨Z917,(R Z5422 u29 29),Z917,Z917⟩,⟨(R u108 (R u98 Z2177 98) 108),(R (R Z7592 u28 28) u104 104),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,Z3357,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5049 u14 14),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1224,Z5814,Z1224,Z1224⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1597,(R (R (R Z6841 u28 28) u68 68) u99 99),Z1597,Z1597⟩,Z2851,(R Z3974 u14 14)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5371 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z7132 u28 28) u104 104),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u121 Z3059 121),(R Z4411 u29 29)⟩,⟨⟨Z969,(R Z5543 u29 29),Z969,Z969⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z7695 u28 28) u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3425,(R (R Z4797 u26 26) u90 90)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5083 u26 26) u84 84) u90 90),Z291,Z291⟩,⟨Z1361,Z5846,Z1361,Z1361⟩,Z2623,Z3758⟩,⟨⟨Z503,(R (R Z5234 u22 22) u29 29),Z503,Z503⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2874,(R Z4130 u84 84)⟩,⟨⟨(R Z780 u14 14),(R (R Z5387 u26 26) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z7255 u28 28) u116 116),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R (R Z3235 u61 61) u64 64),Z4611⟩,⟨⟨Z1051,Z5734,Z1051,Z1051⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7766 u28 28) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3495,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4943 u14 14) u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5764,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2428,Z3575⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5148 u84 84),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1388,(R Z6745 u68 68),Z1388,Z1388⟩,Z2681,Z3823⟩,⟨⟨Z573,(R (R Z5318 u26 26) u90 90),Z573,Z573⟩,⟨(R Z1790 u36 36),Z6976,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2947 57),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5407 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2125 121),(R Z7499 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3322,(R Z4742 u14 14)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5012 u14 14),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u71 Z1167 71),Z5793,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3671⟩,⟨⟨Z387,(R Z5177 u84 84),Z387,Z387⟩,⟨Z1490,(R Z6793 u68 68),Z1490,Z1490⟩,Z2825,Z3862⟩,⟨⟨Z632,(R (R (R Z5336 u26 26) u29 29) u90 90),Z632,Z632⟩,⟨Z1911,Z7040,Z1911,Z1911⟩,(R u57 Z3031 57),Z4335⟩,⟨⟨Z938,Z5467,Z938,Z938⟩,⟨(R u108 Z2216 108),(R Z7603 u116 116),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3375,(R (R (R Z4768 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5818,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u121 Z2550 121),Z3719⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5201 u22 22) u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z6847 u28 28) u68 68),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2855,(R Z3994 u29 29)⟩,⟨⟨(R u7 Z707 7),(R (R Z5375 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1981 7),(R Z7192 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4543⟩,⟨⟨Z976,(R Z5572 u29 29),Z976,Z976⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7735 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3437,(R Z4825 u29 29)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1365 u28 28),Z5855,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2652,Z3763⟩,⟨⟨Z519,(R Z5277 u22 22),Z519,Z519⟩,⟨(R u100 (R u98 Z1741 98) 100),Z6900,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,Z2878,(R Z4154 u84 84)⟩,⟨⟨Z802,(R (R Z5391 u26 26) u90 90),Z802,Z802⟩,⟨(R Z2052 u36 36),(R Z7348 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u128 Z3246 128),Z4635⟩,⟨⟨Z1058,Z5740,Z1058,Z1058⟩,⟨Z2332,(R Z7831 u99 99),Z2332,Z2332⟩,Z3503,(R (R Z4906 u14 14) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29956 ok29956)
