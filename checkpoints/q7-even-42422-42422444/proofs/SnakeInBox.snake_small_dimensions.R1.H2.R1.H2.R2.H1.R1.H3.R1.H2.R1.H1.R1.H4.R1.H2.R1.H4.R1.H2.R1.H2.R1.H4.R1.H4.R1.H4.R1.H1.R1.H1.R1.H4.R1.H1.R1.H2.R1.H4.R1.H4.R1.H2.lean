import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s37693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7305649328194964455450) (lf 90117)) (node (lf 10625756967207516209168) (lf 6641602571436743295004) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624729795) (lf 8412670166292385923136) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3506539) (lf 7231916401692590342182) (lf 1269899)) (node (lf 10846928735012479320070) (lf 8412724189696705167388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 9150611997831264501844) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177901) (lf 7453232278088559411208) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 810742494416699403) (lf 1071978769453793374) (lf 1812111379)) (node (lf 16040468655) (lf 1053936877918928940) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 9372063005305799114848) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7231817308207136849932) (lf 2007219) (lf 2007219))) (node (node (lf 14563942537) (lf 1080969472745799744) (lf 14563942537) (lf 14563942537)) (node (lf 12282388631) (lf 1035926877187522612) (lf 12282388631) (lf 12282388631)) (node (lf 122060489179290) (lf 1103478676466827296) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3490121) (lf 6493992592248802672672) (lf 1335431)) (node (lf 8265006124671624773776) (lf 810733700605444124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 8634058116775067467840) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 7305577260705321746440) (lf 16040911075) (lf 16040911075))) (node (node (lf 253969) (lf 3473779) (lf 8191246172719034187814) (lf 253969)) (node (lf 12416491657) (lf 9371999917527620468764) (lf 12416491657) (lf 12416491657)) (node (lf 129756332327052) (lf 1026943867054456918) (lf 129756332327052) (lf 129756332327052)) (node (lf 61030076833839) (lf 7674638242969750470664) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004465171) (lf 1053936879865249836) (lf 8191291228506517274698) (lf 29139004465171)) (node (lf 16174686383) (lf 8486529189186280128556) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070630109332) (lf 9150666053121420951658) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 7969732107153134878732) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 1117009263874179083) (lf 14698127515) (lf 14698127515)) (node (lf 1581241) (lf 9150593965840568942644) (lf 1581241) (lf 1581241)) (node (lf 123710025195727) (lf 1103489671985922086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 972878684514615316) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 936849888300892192) (lf 4630618117)) (node (lf 12013887651) (lf 8855256896282189807644) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250566) (lf 8855473088855513284672) (lf 126457663250566) (lf 126457663250566)) (node (lf 16711999717) (lf 5903651732698609958920) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695883) (lf 3441023) (lf 891813893100847152) (lf 1695883)) (node (lf 15772016811) (lf 7084369473998944649260) (lf 15772016811) (lf 15772016811)) (node (lf 13893198023) (lf 1144042956669141078) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485263) (lf 7674737322161552801800) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12147925125) (lf 1026919680415924276) (lf 12147925125) (lf 12147925125)) (node (lf 3691405347) (lf 7822239241346715402292) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 1103496267042521096) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25233924214) (lf 882806691430170636) (lf 25233924214) (lf 25233924214))) (node (node (lf 86322065875085) (lf 1117012562409111563) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581215) (lf 9372062981116543303732) (lf 1581215) (lf 1581215)) (node (lf 53332689952801) (lf 1103500667773452336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 7305604289999667413014) (lf 3326235) (lf 3326235)))) (node (node (node (lf 319495) (lf 3490145) (lf 7305703376888051138596) (lf 319495)) (node (lf 125906229436579) (lf 8634031075386093895708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1144030862041071700) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 7969714090555602108424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 810733704162213916) (lf 936856486981271620) (lf 3288604689)) (node (lf 97318390243469) (lf 8633941012189639344172) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 9371999951612480929882) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 6272559594774731063308) (lf 16175194321) (lf 16175194321))) (node (node (lf 819742003734659206) (lf 1026920777309929483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319124) (lf 8633941016587685855284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950553) (lf 1103469879702585366) (lf 16711950553) (lf 16711950553)) (node (lf 17114718431) (lf 6124994653782087483412) (lf 17114718431) (lf 17114718431))) (node (node (lf 1319071) (lf 1080989262411497483) (lf 1319071) (lf 1319071)) (node (lf 12953526449) (lf 1053942375477067830) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 1103496271203270726) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 1071957876451164182) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 882806692369694746) (lf 286731)) (node (lf 15100813471) (lf 774704903586414620) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 7453115184498247565320) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 909828290939273254) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 9150593952646429409308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415693) (lf 9371981933915436531796) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 954857688062918700) (lf 8191246189211708604484) (lf 5570224147)) (node (lf 1433767) (lf 8265123224305089069100) (lf 1433767) (lf 1433767)) (node (lf 14698569875) (lf 9371981942711529554020) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 6125039685380314759180) (lf 1859795) (lf 1859795))) (node (node (lf 972865490509791368) (lf 1144019866924613643) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12416639157) (lf 1144013269855027252) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 1103503965234642976) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260747) (lf 7674584212968361459744) (lf 1597579)) (node (lf 3422855203) (lf 8486313007608072929308) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 8191020976244990836744) (lf 16040911015) (lf 16040911015))) (node (node (lf 385031) (lf 3408249) (lf 7305703380186586021930) (lf 385031)) (node (lf 1515697) (lf 6715425585324827770924) (lf 1515697) (lf 1515697)) (node (lf 6376005711) (lf 1117015860944044118) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 891813890416492552) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836931262867980292) (lf 1116987273641295883) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 9371972904725949218860) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721043) (lf 1103463281693196296) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 125351037157387) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 8855464075059188760628) (lf 1466539) (lf 1466539)) (node (lf 140202833862815) (lf 1103500667102363686) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293461) (lf 7674728321559367811092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 55528357404707) (lf 8043645193033766928412) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294601) (lf 9150639008433912496192) (lf 4765294601) (lf 4765294601)) (node (lf 2040039) (lf 7453178234893030866952) (lf 2040039) (lf 2040039))) (node (node (lf 1433759) (lf 100064618266635) (lf 1071957878195994672) (lf 1433759)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 7674755336560062316552) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525670533) (lf 1053941277911760948) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482931) (lf 8412535051706494795828) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 1103463281961631756) (lf 66526426882133) (lf 66526426882133)) (node (lf 16711884985) (lf 999900281742016524) (lf 16711884985) (lf 16711884985))) (node (node (lf 87971467575436) (lf 1035951068658057312) (lf 87971467575436) (lf 87971467575436)) (node (lf 17114341535) (lf 8412580088802280210486) (lf 17114341535) (lf 17114341535)) (node (lf 1585320401054597152) (lf 134703463465030) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 7305649325995941199894) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3424613) (lf 891813892295540772) (lf 1368199)) (node (lf 12148056197) (lf 1008892084881113116) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 8855419056655101018196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962059) (lf 6272631650169745866760) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715085) (lf 981870486713761803) (lf 909835988728627270) (lf 10805715085)) (node (lf 1062946280693907596) (lf 954857684774584364) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948497) (lf 8486529217773582450784) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 7305577262904345001996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805764233) (lf 954868683179196480) (lf 10805764233) (lf 10805764233)) (node (lf 1499191) (lf 954862082821095476) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 134702523662358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7674521155976508391444) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1080990361923141643) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 8634085132875273601078) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 1103500669518282826) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 8191237156723686408214) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 999900282681540634) (lf 548899)) (node (lf 15100813469) (lf 8486276978811053899804) (lf 15100813469) (lf 15100813469)) (node (lf 6778560579) (lf 1026926274868330560) (lf 6778560579) (lf 6778560579)) (node (lf 15369543845) (lf 8781280757807751200776) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3375473) (lf 1071957877524906022) (lf 95118293082253)) (node (lf 12416589991) (lf 8855464061865049227292) (lf 12416589991) (lf 12416589991)) (node (lf 15906513093) (lf 9150666041026793046100) (lf 15906513093) (lf 15906513093)) (node (lf 62129856929839) (lf 7305676339897124077576) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 981879282806915079) (lf 8191291225207982391364) (lf 12013707411)) (node (lf 62126769446957) (lf 9150566939844758159404) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522516036) (lf 9150666049822886068324) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 7305631306099873546252) (lf 2040053) (lf 2040053))) (node (node (lf 972878685320413320) (lf 1008922873824018516) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 8634058110177997701172) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 1103489671851704356) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293453) (lf 8781397857995132813332) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 9371756723147742019612) (lf 6644097059) (lf 6644097059)) (node (lf 6912794691) (lf 9150593972437638709312) (lf 6912794691) (lf 6912794691)) (node (lf 131407143526567) (lf 6124994647185017716744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 936849888971980842) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1080989262411497558) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 999900281473581064) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147925139) (lf 864790088797028363) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 9371981911925203976236) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 1103472077786349576) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 136348502523990) (lf 15944730714125) (lf 15944730714125)) (node (lf 532533) (lf 8855473082258443518004) (lf 532533) (lf 532533)) (node (lf 1008928926708908190) (lf 1103496269324222506) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 7969885233938512265236) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 7674737335355692335136) (lf 11074117765)) (node (lf 55528894275589) (lf 8633941003393546321948) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352517) (lf 9372062987713613070400) (lf 5973352517) (lf 5973352517)) (node (lf 136355549855972) (lf 6125039683181291503624) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187857) (lf 126452897726475) (lf 8191237171017337569328) (lf 1187857)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 9371954915616207143002) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 8781587002582412951560) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 1080962874132037643) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 9150404814656219037748) (lf 1466531) (lf 1466531)) (node (lf 6510288981) (lf 134702523580428) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 7453376395475658784780) (lf 2089087) (lf 2089087))) (node (node (lf 2214846491) (lf 1080987064931844192) (lf 2214846491) (lf 2214846491)) (node (lf 2089135) (lf 9150449851752004452406) (lf 2089135) (lf 2089135)) (node (lf 123709622460577) (lf 134705074077790) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 7674593214670058078230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122437) (lf 3359079) (lf 1071957877390688292) (lf 1122437)) (node (lf 125906229502117) (lf 1080949679992782876) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198019) (lf 8486511196778003169364) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458493610) (lf 7674584199774221926408) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456905) (lf 1035913683047514123) (lf 1071965575314260038) (lf 11879456905)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 9371972933313251541088) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 14563860617) (lf 981890280943468608) (lf 14563860617) (lf 14563860617)) (node (lf 1396180759362289686) (lf 8486457135990288580660) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1558297154224209946) (lf 1103503964563554326) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326211) (lf 7969687075554907602964) (lf 3326211) (lf 3326211))) (node (node (lf 35736342749213) (lf 1144040757645852683) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570617411) (lf 8855473083357955145782) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 1103503968992739416) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7969885237237047148570) (lf 1204357)) (node (lf 12953329809) (lf 9371720694350722990108) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021381) (lf 1116998268757917760) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 6124985639985762959368) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537246853) (lf 3482023) (lf 8191237165519779430438) (lf 10537246853)) (node (lf 1368201) (lf 9150620974244193681436) (lf 1368201) (lf 1368201)) (node (lf 129756332376260) (lf 1053962166686400598) (lf 129756332376260) (lf 129756332376260)) (node (lf 69826572574799) (lf 828759097586614280) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 1026915279751708679) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 8634085127377715462188) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257522401300) (lf 9150639029324633423974) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023543) (lf 8191075021639542636556) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 1053958870097805396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184565) (lf 8412724202890844700724) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909938719) (lf 1103503965503078436) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244303) (lf 7674638249566820237332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 7305703374689027883040) (lf 2483101701)) (node (lf 15235063971) (lf 8264961085922410414108) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8855464081656258527296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3416479) (lf 7969876238833885413418) (lf 1433745)) (node (lf 11745468587) (lf 8633886968994110799916) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 1080990361923141718) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735727) (lf 7674728314962298044424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 981883680853491723) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 9150666019036560490540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65427317907479) (lf 134702523547656) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781943) (lf 7305703363693911605260) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329101) (lf 1026940568519524363) (lf 1946329101) (lf 1946329101)) (node (lf 434205) (lf 9150639001836842729524) (lf 434205) (lf 434205)) (node (lf 1144036915530023070) (lf 1103489672657010736) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 7969930269934786052116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 828753601907441700) (lf 13221798021)) (node (lf 12148056227) (lf 954848888681562140) (lf 12148056227) (lf 12148056227)) (node (lf 1477229061658427460) (lf 1035944469373567060) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 58830516477995) (lf 7231844327605877866504) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5435957261) (lf 774704906874748956) (lf 7674755358550294872112) (lf 5435957261)) (node (lf 11068262641749675245580) (lf 8043645201829859950636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7583965201) (lf 9371972930014716657754) (lf 7583965201) (lf 7583965201)) (node (lf 202317723713616) (lf 5682263784414951669772) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10256777044238822162438) (lf 864791188308672523) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557072917) (lf 8043645206227906461748) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987498068) (lf 1103512759985618956) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 210015244632158) (lf 8191291194421656813580) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 6375596059) (lf 1144037459110920203) (lf 6375596059) (lf 6375596059)) (node (lf 1144019870683611294) (lf 8634031089679745056822) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1013431976446263456) (lf 1103500669115629636) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 221195) (lf 3359083) (lf 8191246171619522560036) (lf 221195)) (node (lf 1368103) (lf 8486484144393913319452) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 9371954912317672259668) (lf 15772246211) (lf 15772246211)) (node (lf 1941739) (lf 6494001586253917896712) (lf 1941739) (lf 1941739))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 999913478834339920) (lf 14027202705)) (node (lf 7449468971) (lf 981879282807259180) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 9150639026026098540640) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 7674521151578461880332) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563942549) (lf 1026926274868150283) (lf 14563942549) (lf 14563942549)) (node (lf 12416639127) (lf 9371900851529957670964) (lf 12416639127) (lf 12416639127)) (node (lf 122610245066907) (lf 1103490770692259866) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 1144042957273284714) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 9372026953419035902006) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 5534653800828964536328) (lf 15504007331) (lf 15504007331)) (node (lf 3309875) (lf 828750302701420570) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 828753601236353050) (lf 155653)) (node (lf 10805829789) (lf 6715389547731715719196) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 8486457142587358347328) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 828739306377019400) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1400971) (lf 3539307) (lf 7674638259462424887334) (lf 1400971)) (node (lf 10847144907794593103878) (lf 8486511165991677591580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 9371972926716181774420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 7674593206973476683784) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 864785695515344940) (lf 7453376426261984362564) (lf 3422724115)) (node (lf 11745452199) (lf 1080958476085805100) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8634112179761805312100) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651))) (node (node (lf 14564139169) (lf 1080969471201902603) (lf 14564139169) (lf 14564139169)) (node (lf 12282290327) (lf 1053941275965440052) (lf 12282290327) (lf 12282290327)) (node (lf 120410617757850) (lf 134702523744288) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3162443) (lf 828752502127362080) (lf 1597575)) (node (lf 1335331) (lf 8043591149838238384156) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 8855419045659984740416) (lf 15369674949) (lf 15369674949)) (node (lf 15504007367) (lf 7453151213295266594824) (lf 15504007367) (lf 15504007367))) (node (node (lf 385041) (lf 3506547) (lf 7674755353052736733222) (lf 385041)) (node (lf 1515685) (lf 9150666010240467468316) (lf 1515685) (lf 1515685)) (node (lf 1695823) (lf 1035951066443415638) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834670) (lf 7969786148149640167432) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801122323) (lf 1053936877918584843) (lf 8191327260602071187536) (lf 46732801122323)) (node (lf 132504104607919) (lf 8634103141776224976940) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 9372063010803357253738) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 828753600296828940) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698143899) (lf 123154362794070) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 9371954894725486215220) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 1103490771497566246) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 999900282278887444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 972878685319921696) (lf 2483200005)) (node (lf 15235113123) (lf 9371765730346996776988) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 9150620994035402981440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 828747002958528520) (lf 1892581) (lf 1892581))) (node (node (lf 1302663) (lf 3473791) (lf 936849889374634032) (lf 1302663)) (node (lf 15771984035) (lf 7822239236948668891180) (lf 15771984035) (lf 15771984035)) (node (lf 14966972619) (lf 1117024657037197398) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485231) (lf 7969885227341442498568) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408773) (lf 1035926879402246196) (lf 14295408773) (lf 14295408773)) (node (lf 3691405331) (lf 819754093999734836) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 1103500665089097736) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 891813890684928012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223348365) (lf 1144034161180262490) (lf 88521223348365) (lf 88521223348365)) (node (lf 2089153) (lf 7822284278442500816950) (lf 2089153) (lf 2089153)) (node (lf 53332287299617) (lf 1103503966308384816) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 7231844335302459260950) (lf 3391773) (lf 3391773)))) (node (node (node (lf 581639) (lf 3514795) (lf 7674638258362913259556) (lf 581639)) (node (lf 12148121765) (lf 8855392004271011168284) (lf 12148121765) (lf 12148121765)) (node (lf 58829174300739) (lf 8412697198885266473044) (lf 58829174300739) (lf 58829174300739)) (node (lf 13355938164155175485482) (lf 8191075019440519381000) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436088337) (lf 864776899422322716) (lf 972885284000301124) (lf 5436088337)) (node (lf 130304007577765) (lf 8855301941074556616748) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 9150666044325327929434) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 6493920523659648335884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805764245) (lf 1035927976698888203) (lf 10805764245) (lf 10805764245)) (node (lf 9002839869819446395028) (lf 8855301945472603127860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354476007636) (lf 1103472078725873686) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204243271902) (lf 6493929535256949604372) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966595743) (lf 1117018060974129252) (lf 14966595743) (lf 14966595743)) (node (lf 12953526433) (lf 1080963973643943990) (lf 12953526433) (lf 12953526433)) (node (lf 6778806339) (lf 1103500669249847366) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 7305793441184017317910) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3457347) (lf 891813891624452122) (lf 548875)) (node (lf 123708011454623) (lf 8043555121041219354652) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 9371900858127027437632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848296484) (lf 7674476113383164837896) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 936849888703545382) (lf 9887580933094851559428)) (node (lf 12416508069) (lf 9371954881531346681884) (lf 12416508069) (lf 12416508069)) (node (lf 15906463941) (lf 8855491114249139077204) (lf 15906463941) (lf 15906463941)) (node (lf 62129856929895) (lf 6494019600652427411464) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3422773267) (lf 954857684640038923) (lf 8781541999571487998020) (lf 3422773267)) (node (lf 1958063) (lf 8412697176895033917484) (lf 1958063) (lf 1958063)) (node (lf 981901281160872082) (lf 8855491123045232099428) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859763) (lf 6493974566855176880140) (lf 1859763) (lf 1859763))) (node (node (lf 972878685320429716) (lf 116554004594695) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12416639157) (lf 8265123228703135580212) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 1103473179177041956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3293515) (lf 6494001599448057430048) (lf 1335443)) (node (lf 6644080675) (lf 8633886960198017777692) (lf 6644080675) (lf 6644080675)) (node (lf 1026937276495052932) (lf 8486511185782886891584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 8781316786604770230280) (lf 16577781959) (lf 16577781959))) (node (node (lf 385055) (lf 3424633) (lf 7969786166841337839658) (lf 385055)) (node (lf 1450121) (lf 7084360466799689891884) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 1144037459110920278) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 909828288926007304) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 819754091852234763) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 8634112148975479734316) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106587159) (lf 1103464381204840456) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 7674593209172499939340) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 125353654517846) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466523) (lf 9150611980239078457396) (lf 1466523) (lf 1466523)) (node (lf 140202699612367) (lf 1103503965637296166) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 8191237155624174780436) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7969876233336327274528) (lf 10000343173)) (node (lf 55528894275619) (lf 8265006121918684200988) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973352519) (lf 9371999937318829768768) (lf 5973352519) (lf 5973352519)) (node (lf 1974501) (lf 7674539163777948139528) (lf 1974501) (lf 1974501))) (node (node (lf 1695903) (lf 9060401163) (lf 7305793455477668479024) (lf 1695903)) (node (lf 3288703019) (lf 8412535047308448284716) (lf 3288703019) (lf 3288703019)) (node (lf 16040845519) (lf 8634085152666482901082) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 7969903241739952013320) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 1053941275965161483) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 8486322028001467220020) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 1103466580496564236) (lf 6510288983) (lf 6510288983)) (node (lf 1121531563521802424) (lf 1071957875780075532) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86321998758028) (lf 1035951066443415563) (lf 86321998758028) (lf 86321998758028)) (node (lf 1499311) (lf 8486367065097252634678) (lf 1499311) (lf 1499311)) (node (lf 123710025179345) (lf 134703731900490) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 7674584207470803320854) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3457381) (lf 936849888569327652) (lf 1630343)) (node (lf 15369412773) (lf 1026906483659030556) (lf 15369412773) (lf 15369412773)) (node (lf 12175328513094792527882) (lf 9150566961834990714964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 828752500516749320) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 936857586492899398) (lf 11879456909)) (node (lf 1062944631225090188) (lf 8043735273822407524396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 8634103170363527299168) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 7453151215494289850380) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416458903) (lf 954868679756480523) (lf 12416458903) (lf 12416458903)) (node (lf 30239992635415) (lf 8043735278220454035508) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1103489670912180246) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 828747003763834900) (lf 3260675) (lf 3260675))) (node (node (lf 1302679) (lf 1117019160485757030) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 1103503968053215306) (lf 7181459491) (lf 7181459491)) (node (lf 3326251) (lf 7453376400973216923670) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 7305793443383040573466) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 8633850931400998748188) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 1035933474257289280) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 5534689829625983565832) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10537279629) (lf 3408241) (lf 7305793449980110340134) (lf 10537279629)) (node (lf 1450151) (lf 9371972895929856196636) (lf 1450151) (lf 1450151)) (node (lf 14027366541) (lf 9372026969911710318676) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574823) (lf 7453250292487068925960) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 981879285827190828) (lf 8191327254005001420868) (lf 14161191059)) (node (lf 62125695672337) (lf 9371927868729675431980) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522515988) (lf 9372026978707803340900) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 7453205258689818394636) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 1026937269984591883) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8855419039062914973748) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701903) (lf 1103490771363348516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326221) (lf 7231916391796985692180) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244369) (lf 7674593220167616217120) (lf 1089541)) (node (lf 3422904355) (lf 7084369465202851627036) (lf 3422904355) (lf 3422904355)) (node (lf 5839118407) (lf 9371954901322555981888) (lf 5839118407) (lf 5839118407)) (node (lf 127008828350631) (lf 6493929528659879837704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 3539321) (lf 972878685991010346) (lf 1187979)) (node (lf 10994466657705893576714) (lf 8264952087519248678956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 1117018059967332438) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 1071957875511640072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408787) (lf 954862082686615563) (lf 14295408787) (lf 14295408787)) (node (lf 16174817457) (lf 8855491092258906521644) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470487) (lf 1103473177297993736) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130743) (lf 7969759128750899150860) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378261) (lf 136347495612427) (lf 1946378261) (lf 1946378261)) (node (lf 532525) (lf 9150620987438333214772) (lf 532525) (lf 532525)) (node (lf 1144037465621479582) (lf 1103500667370799146) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 8191246162823429537812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 7969885240535582031904) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 8855301932278463594524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436383241) (lf 981901273039814740) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 6272613635771236352008) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 128651921014795) (lf 7674737344151785357360) (lf 1140957193)) (node (lf 3288703013) (lf 9371765739143089799212) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192783) (lf 8634103167064992415834) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372022478413690945710) (lf 8191327221019652587528) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447049751) (lf 1116991672695062580) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466515) (lf 9371765743541136310324) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1103490769752735756) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 7674737324360576057356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846487) (lf 1117015861950873696) (lf 2214846487) (lf 2214846487)) (node (lf 2089119) (lf 9371810780636921724982) (lf 2089119) (lf 2089119)) (node (lf 123709958062288) (lf 134706147819630) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187977) (lf 3408231) (lf 7674728330355460833316) (lf 1187977)) (node (lf 125905692565637) (lf 1116978477548617756) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 8634085149367948017748) (lf 14698537163) (lf 14698537163)) (node (lf 1062978719843958954) (lf 7969732104954111623176) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14026940553) (lf 1053928081825431559) (lf 936859785516154954) (lf 14026940553)) (node (lf 3288719399) (lf 8855392013067104190508) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8634112177562782056544) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 981890277923356683) (lf 14564139159) (lf 14564139159)) (node (lf 11437512780695877238806) (lf 8634031088580233429044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 1103473178505953306) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 1080992562489983082) (lf 53330676293663) (lf 53330676293663)) (node (lf 6644359235) (lf 9150620988537844842550) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 1103512765085892696) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 8781541974282720559126) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8191246166121964421146) (lf 1335429)) (node (lf 15100813457) (lf 6715425576528734748700) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 1144019866924793920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012121219142) (lf 6493920521460625080328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11610988677) (lf 3359091) (lf 8781532975879558823974) (lf 11610988677)) (node (lf 12416589989) (lf 9371981903129110954012) (lf 12416589989) (lf 12416589989)) (node (lf 114362766885004) (lf 1080983764853276758) (lf 114362766885004) (lf 114362766885004)) (node (lf 69826572574767) (lf 7231916385199915925512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 1026915282100977708) (lf 8781587036667273412678) (lf 12013756563)) (node (lf 11879702701) (lf 8855446056262632734764) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 9150666050922397696102) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 6125057699778824273932) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671595675) (lf 1080980466318344199) (lf 10671595675) (lf 10671595675)) (node (lf 1515701) (lf 8486511179185817124916) (lf 1515701) (lf 1515701)) (node (lf 105784551419033653416149022) (lf 1103512761596231716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 882806691967041556) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 7674638256163890004000) (lf 4630585349)) (node (lf 11476983971) (lf 8412535038512355262492) (lf 11476983971) (lf 11476983971)) (node (lf 113263053914246) (lf 9150611986836148224064) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805189808295) (lf 7674521149379438624776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 3359103) (lf 7674737340853250474026) (lf 1695889)) (node (lf 11611234467) (lf 8855247897879028072492) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 1144040757645852758) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485287) (lf 7969876220142187741192) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537312389) (lf 1008905281637974068) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 9372026947921477763116) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1103489669972656136) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371723958) (lf 7674638245168773726220) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10477894764999764770828) (lf 1035947767908483083) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 368669) (lf 9371999930721760002100) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 1103490772168654896) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 8191291198819703324692) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7305658340891777351716) (lf 1105927)) (node (lf 15369281699) (lf 8265096193911231774748) (lf 15369281699) (lf 15369281699)) (node (lf 1477229060987322376) (lf 1053958868151484500) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1630363545429098570) (lf 7305631303900850290696) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731785) (lf 774704900767711243) (lf 7969930285327948841008) (lf 2214731785)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 9150621008329054142554) (lf 62128917192721) (lf 62128917192721)) (node (lf 202317723713584) (lf 5903624713299868942348) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256777044239291965446) (lf 100061329932299) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387137825643986964) (lf 8265006135112823734324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 134702523645972) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388959) (lf 8781587004781436207116) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 1035953265466703883) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 8855392018564662329398) (lf 1581121) (lf 1581121)) (node (lf 123709555343520) (lf 1103503967650562116) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227943) (lf 936849887629803542) (lf 3227943) (lf 3227943)))) (node (node (node (lf 352267) (lf 3391851) (lf 7969930278730879074340) (lf 352267)) (node (lf 30239724199971) (lf 8634058096983858167836) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772377291) (lf 8486529211176512684116) (lf 15772377291) (lf 15772377291)) (node (lf 15906726061) (lf 828753600028393480) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674638256168252833928) (lf 1116978477548142603) (lf 1071971072872398928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1008900880974135340) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 9371999954911015813216) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 14563844233) (lf 1026926277485690944) (lf 14563844233) (lf 14563844233)) (node (lf 101717107859607) (lf 981883680853770292) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1103492969715548186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884652048) (lf 1117024658043895920) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 954868679890862144) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 7231844337501482516506) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7305658335394219212826) (lf 286725)) (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8634031095177303195712) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542244) (lf 7231754255613330292744) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1663115) (lf 3162479) (lf 882806693175001126) (lf 1663115)) (node (lf 10847144912193109417990) (lf 8634085118581622439964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027415749) (lf 8634112170965712289876) (lf 14027415749) (lf 14027415749)) (node (lf 15906676909) (lf 7969741112153366380552) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 864785690750451723) (lf 7674737355146901635140) (lf 1812127763)) (node (lf 1433771) (lf 1116987273641639980) (lf 1433771) (lf 1433771)) (node (lf 14295916691) (lf 8855473108646722584676) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 7969687071156861091852) (lf 2023635) (lf 2023635))) (node (node (lf 14564139145) (lf 1116998269764829248) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 1080962874132316212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 1103489671583268896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3195211) (lf 7231862355198526914592) (lf 1204363)) (node (lf 2617548835) (lf 8264952078723155656732) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 9150566950839874437184) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527))) (node (node (lf 647185) (lf 3252619) (lf 7969930279830390702118) (lf 647185)) (node (lf 1351817) (lf 9372026939125384740892) (lf 1351817) (lf 1351817)) (node (lf 5436465227) (lf 1053965465221333078) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 8781442887394336833544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 1080958476085461003) (lf 8781623070961850581072) (lf 46732801187861)) (node (lf 12953460909) (lf 8855464070661142249516) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 9372063014101892137072) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800663) (lf 7231871351402665394188) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 123151745466379) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 8486529193584326639668) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 1103492970520854566) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 1071957876316946452) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1071957877122252832) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 7822284264148849655836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436399685) (lf 9371981922920320254016) (lf 5436399685) (lf 5436399685)) (node (lf 16712081639) (lf 7231817306008113594376) (lf 16712081639) (lf 16712081639))) (node (node (lf 1433735) (lf 3506559) (lf 972878686393663536) (lf 1433735)) (node (lf 8633859947400709554314) (lf 819749695953223724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 1144046255204073558) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 8191246156226359771144) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670933) (lf 1035926877187244043) (lf 14295670933) (lf 14295670933)) (node (lf 11289650596080848748562) (lf 8043600170231632674868) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53332287348821) (lf 1103503963624030216) (lf 53332287348821) (lf 53332287348821)) (node (lf 25233924184) (lf 936849886958714892) (lf 25233924184) (lf 25233924184))) (node (node (lf 720662262378037388) (lf 1026943869403299936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114341559) (lf 864791189785149494) (lf 17114341559) (lf 17114341559)) (node (lf 1585320401457315920) (lf 1103512762401538096) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 7305631311597431685142) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122439) (lf 3375461) (lf 7969786163542802956324) (lf 1122439)) (node (lf 11611185285) (lf 9150539909450900865052) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 8486484175180238897236) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407546245323) (lf 8781370829800298774536) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 864776894657298443) (lf 999906881764573252) (lf 5436219409)) (node (lf 130303739076749) (lf 9150449846254446313516) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 9372026973210245202010) (lf 16175079633) (lf 16175079633)) (node (lf 16175177937) (lf 828743704692031500) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659209) (lf 1116992771199516683) (lf 10134659209) (lf 10134659209)) (node (lf 1098977826827436180) (lf 9150449850652492824628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 1103473178237517846) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7231799298206673846292) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 1144039658134208523) (lf 10671579287) (lf 10671579287)) (node (lf 12953460897) (lf 1116992771199778870) (lf 12953460897) (lf 12953460897)) (node (lf 6778806307) (lf 1103503967784779846) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 936849887898239002) (lf 286739)) (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 981890277923536960) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 7969624018563054534664) (lf 15369789637) (lf 15369789637))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 972878685722574886) (lf 9887652990688889487364)) (node (lf 11208532105) (lf 8486529180390187106332) (lf 11208532105) (lf 11208532105)) (node (lf 13624713357) (lf 9150639019429028773972) (lf 13624713357) (lf 13624713357)) (node (lf 69826572574827) (lf 828755799051681800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 94567060389932) (lf 7969903274725300846660) (lf 10134659219)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691))) (node (node (lf 972878684649324680) (lf 116557292945492) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136902151184567) (lf 8412697181293080428596) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001999) (lf 1103478676735262756) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 7305658332095684329492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342667) (lf 828753601639006240) (lf 1597587)) (node (lf 2886000675) (lf 8855247889082935050268) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 8634085138372831739968) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 5903633718300100444168) (lf 15503777959) (lf 15503777959))) (node (node (lf 647199) (lf 3449251) (lf 882806693443436586) (lf 647199)) (node (lf 1515657) (lf 7822230229749414133804) (lf 1515657) (lf 1515657)) (node (lf 5302214727) (lf 1035953265466703958) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 936849886690279432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981059645083369476) (lf 864790088797028359) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132504104607917) (lf 8855473077860397006892) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 1103466580228128776) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 8191102043237306908684) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 126450683002891) (lf 18143888236557) (lf 18143888236557)) (node (lf 1400987) (lf 9371972909123995729972) (lf 1400987) (lf 1400987)) (node (lf 140202699612319) (lf 1103512761730449446) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 8191237162221244547104) (lf 13221568645)) (node (lf 55528894341157) (lf 8412580074508629049372) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 9150666030031676768320) (lf 5436399625) (lf 5436399625)) (node (lf 2040037) (lf 7969687068957837836296) (lf 2040037) (lf 2040037))) (node (node (lf 1695919) (lf 123154362793995) (lf 7674728336952530599984) (lf 1695919)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 7969930263337716285448) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283269) (lf 1053941278180196404) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 8633895980591412068404) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 7305793435686459179020) (lf 2007277) (lf 2007277))) (node (node (lf 87971467526284) (lf 1035951068926492768) (lf 87971467526284) (lf 87971467526284)) (node (lf 1499295) (lf 8633941017687197483062) (lf 1499295) (lf 1499295)) (node (lf 123710025179297) (lf 134704134553680) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3506533) (lf 972878685588357156) (lf 1122313)) (node (lf 15369281669) (lf 1035913683047989276) (lf 15369281669) (lf 15369281669)) (node (lf 12175328519692063694858) (lf 9371927890719907987540) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1071986469458690250) (lf 7231862342004387381256) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940557) (lf 1008892084880637963) (lf 972886383511928902) (lf 14026940557)) (node (lf 1062946280693858444) (lf 8265096202707324796972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670224) (lf 8855464099248444571744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919390896) (lf 7674512144379207122956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563942551) (lf 105562176667712) (lf 14563942551) (lf 14563942551)) (node (lf 65424633159703) (lf 8265096207105371308084) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275530) (lf 1103490770423824406) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293443) (lf 7231817312605183361044) (lf 3293443) (lf 3293443))) (node (node (lf 1826975) (lf 1117019159478976523) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 9371954895824997842998) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1103512764146368586) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 7674737329858134196246) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7453376403172240179226) (lf 1106053)) (node (lf 123705863938193) (lf 8855211860285916020764) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778691653) (lf 1053947873035206720) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 5903624711100845686792) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3441009) (lf 7674728331454972461094) (lf 11611021453)) (node (lf 12416508041) (lf 8634112140179386712092) (lf 12416508041) (lf 12416508041)) (node (lf 15906513037) (lf 9372062998708729348180) (lf 15906513037) (lf 15906513037)) (node (lf 62129856897103) (lf 7674611221371986198536) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 981879282806915083) (lf 7969903275824812474438) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544182333624451366932) (lf 9372063007504822370404) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007253) (lf 7674566187574735667212) (lf 2007253) (lf 2007253))) (node (node (lf 10404098780955983101962) (lf 1035944471588290644) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526453) (lf 9150566944242804670516) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 1103496268921569316) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3342673) (lf 7305676353091263610912) (lf 872488965)) (node (lf 11476967587) (lf 7822239228152575868956) (lf 11476967587) (lf 11476967587)) (node (lf 6912860231) (lf 8486529200181396406336) (lf 6912860231) (lf 6912860231)) (node (lf 135805726941383) (lf 828744803935240200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 3187075) (lf 1071957877793341482) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8412526040109193527340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1144039658134208598) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 7305793433487435923464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 98965106901044) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 9150638997438796218412) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 1103475376321282056) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 828759097855049740) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888187405) (lf 139646433148939) (lf 18143888187405) (lf 18143888187405)) (node (lf 532509) (lf 9371981916323250487348) (lf 532509) (lf 532509)) (node (lf 9371954918371161129118) (lf 1103503965905731626) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326231) (lf 8781541973183208931348) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3211615) (lf 8191246169420499304480) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 9150449837458353291292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973254153) (lf 1008922871206690900) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801099) (lf 6493974564656153624584) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 131950455947275) (lf 7969885249331675054128) (lf 2214731789)) (node (lf 26941055082509) (lf 7822284272944942678060) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 8855464095949909688410) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 8781623031379431981064) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856606773254) (lf 1116991671687872523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 1103500665357533196) (lf 8120901717) (lf 8120901717)) (node (lf 210015244697710) (lf 7969885229540465754124) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6375612447) (lf 1117015860944044043) (lf 6375612447) (lf 6375612447)) (node (lf 17114259631) (lf 954863182332723254) (lf 17114259631) (lf 17114259631)) (node (lf 123709958062240) (lf 1103490773510832196) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227941) (lf 7674638250666331865110) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3424615) (lf 7674737337554715590692) (lf 1138699)) (node (lf 125906229436549) (lf 1144000075715493916) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772278987) (lf 8855446078252865290324) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 8781388844198808289288) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879587985) (lf 1053928081825431563) (lf 972888582535184458) (lf 11879587985)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 8855473106447699329120) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 10805747849) (lf 1008911878707740736) (lf 10805747849) (lf 10805747849)) (node (lf 101717107957911) (lf 8855392017465150701620) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1103475377529241626) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3482023) (lf 7231844334202947633172) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 1117021359509012586) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570650179) (lf 8855491097756464660534) (lf 5570650179) (lf 5570650179)) (node (lf 15772475619) (lf 1103512765488545886) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 7969930271034297679894) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 6125057710773940551712) (lf 1597573)) (node (lf 15101075617) (lf 7084360458003596869660) (lf 15101075617) (lf 15101075617)) (node (lf 14295802051) (lf 8265123235300205346880) (lf 14295802051) (lf 14295802051)) (node (lf 13208400242012121219110) (lf 828743704423596040) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11611119757) (lf 3391859) (lf 7674737338654227218470) (lf 11611119757)) (node (lf 11879620745) (lf 8855491083462813499420) (lf 11879620745) (lf 11879620745)) (node (lf 129756332376204) (lf 1117012562409111638) (lf 129756332376204) (lf 129756332376204)) (node (lf 69826438324327) (lf 7305703361494888349704) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 132503030849709) (lf 9150593961442522431532) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 9372026979807314968678) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 7305649320498383061004) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 1080980467862077524) (lf 10537361555) (lf 10537361555)) (node (lf 16711622837) (lf 8634085131775761973300) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424395685918) (lf 1103478676869480486) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 882806692772347936) (lf 1409392645)) (node (lf 12013854883) (lf 8486322014807327686684) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 9371972915721065496640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 7969669054559328321544) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 3383707) (lf 7969885246033140170794) (lf 1302667)) (node (lf 15772000427) (lf 9150395803058917769260) (lf 15772000427) (lf 15772000427)) (node (lf 14966989007) (lf 1080992560946430038) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 8191237149027105013768) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12147990677) (lf 1008905281906409524) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 9372062976718496792620) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103490769484300296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7969786150348663422988) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 1053962168632688730) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581239) (lf 9150666023434607001652) (lf 1581239) (lf 1581239)) (node (lf 53332690018385) (lf 1103492971191943216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 8781587009179482718228) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3408225) (lf 7305676355290286866468) (lf 73735)) (node (lf 99517413499043) (lf 8412670146501176623132) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477229061658427400) (lf 1080980466318360660) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1630363545429098538) (lf 7453205256490795139080) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 810733698323546119) (lf 8781623053369664536624) (lf 3288473609)) (node (lf 97318390292621) (lf 8412580083304722071596) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771728) (lf 9371981937213971415130) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792661942320) (lf 6051198665889813790732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 8412580087702768582708) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 1103489670777962516) (lf 15101272277) (lf 15101272277)) (node (lf 17114783983) (lf 5903633724897170210836) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805829787) (lf 1053967664244621323) (lf 10805829787) (lf 10805829787)) (node (lf 4362477601) (lf 981884780365398070) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 1103512763743715396) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 972878684648833046) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614411) (lf 3441003) (lf 828755801064947750) (lf 614411)) (node (lf 56628540137507) (lf 8855419025868775440412) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416439491) (lf 8634103163766457532500) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177957) (lf 7231871349203642138632) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 810742494416699399) (lf 999917876880851032) (lf 1204243)) (node (lf 11879702699) (lf 1026915279752052780) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 9150666047623862812768) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 14564139157) (lf 1035933474257109003) (lf 14564139157) (lf 14564139157)) (node (lf 135802102669463) (lf 1008905279020646452) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489244874) (lf 1103472079396962336) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178761) (lf 8191075026037589147668) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516225564) (lf 1117024657037197323) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 5903588682303826657288) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 7305631313796454940698) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 7305703371390492999706) (lf 155659)) (node (lf 12953329823) (lf 7822194192156302082076) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 8855392024062220468288) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 7305541231908302716936) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 3211631) (lf 891813892429758502) (lf 1155085)) (node (lf 15503646887) (lf 8855446047466539712540) (lf 15503646887) (lf 15503646887)) (node (lf 15906513099) (lf 8855473099850629562452) (lf 15906513099) (lf 15906513099)) (node (lf 1941677) (lf 8191102041038283653128) (lf 1941677) (lf 1941677))) (node (node (lf 3422740499) (lf 954857684640038919) (lf 7969885260326791331908) (lf 3422740499)) (node (lf 16040452267) (lf 1144008871808516140) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 6051252709085342334988) (lf 2023603) (lf 2023603))) (node (node (lf 828750302433935496) (lf 1116998268757737483) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288719541) (lf 1116991671688151092) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1103490771094913056) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 6494001592850987663380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3244363) (lf 7305649331493499338784) (lf 1335435)) (node (lf 2885984291) (lf 8412526031313100505116) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 9371927879724791709760) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047))) (node (node (lf 385035) (lf 3375481) (lf 8191291208715307974694) (lf 385035)) (node (lf 12416589961) (lf 9372062967922403770396) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 1080987063388209238) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 882806691161735176) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801122309) (lf 1116987274648551468) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070629994644) (lf 1103458883646619656) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800631) (lf 7305658327697637818380) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043492070650799079562) (lf 123154631229526) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2039993) (lf 8634103146174271488052) (lf 2039993) (lf 2039993)) (node (lf 140202833862863) (lf 1103496269055787046) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 7305793446681575456800) (lf 4630814725)) (node (lf 1351717) (lf 864776896133988380) (lf 1351717) (lf 1351717)) (node (lf 5973270597) (lf 8855491103254022799424) (lf 5973270597) (lf 5973270597)) (node (lf 1974503) (lf 7305604282303086018568) (lf 1974503) (lf 1974503))) (node (node (lf 1695879) (lf 85771235328007) (lf 999900284157935664) (lf 1695879)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1144050653250650198) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 8781541966586139164680) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 1053941275965161479) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1103512759717183496) (lf 5973401685) (lf 5973401685)) (node (lf 16712130777) (lf 972878683977744396) (lf 16712130777) (lf 16712130777))) (node (node (lf 87971467575444) (lf 1026943867054456843) (lf 87971467575444) (lf 87971467575444)) (node (lf 17114341551) (lf 8265006136212335362102) (lf 17114341551) (lf 17114341551)) (node (lf 1585320401457315872) (lf 134703329247300) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 7674566193072293806102) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3391845) (lf 882806693040783396) (lf 1237127)) (node (lf 15369347237) (lf 9371900838335818137628) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 8634058127770183745620) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307900137643) (lf 6125057697579801018376) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9731940489) (lf 85770967367708) (lf 1071964475802632260) (lf 9731940489)) (node (lf 1062946280693907620) (lf 9371810775139363586092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206673) (lf 9372063002007264231514) (lf 15101206673) (lf 15101206673)) (node (lf 16175177905) (lf 7231790286609372577804) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563860629) (lf 954868679756480519) (lf 14563860629) (lf 14563860629)) (node (lf 1098979476296204436) (lf 9371810779537410097204) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909905995) (lf 1103478675795738646) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 7305586274501646270484) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 1053968763756265483) (lf 1302683) (lf 1302683)) (node (lf 106115221553312) (lf 1144014369366655030) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 1103496271471706186) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 7969876227838769135638) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 972878684917268506) (lf 548883)) (node (lf 12953329821) (lf 8412490002516081475612) (lf 12953329821) (lf 12953329821)) (node (lf 5704818755) (lf 1008911876090413120) (lf 5704818755) (lf 5704818755)) (node (lf 15906676933) (lf 8190984947447971807240) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940485) (lf 3342703) (lf 999900283486847014) (lf 9731940485)) (node (lf 1368229) (lf 8634103132980131954716) (lf 1368229) (lf 1368229)) (node (lf 15906463885) (lf 9371999948313946046548) (lf 15906463885) (lf 15906463885)) (node (lf 62129856929871) (lf 7231889363602151653384) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 94563771711499) (lf 7969930296323065118788) (lf 10403094675)) (node (lf 62126769446959) (lf 8855419034664868462636) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 9371999957110039068772) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019663920054450) (lf 7231844329804901122060) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972878685320429704) (lf 116554004594699) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1515703) (lf 8486484157588052852788) (lf 1515703) (lf 1515703)) (node (lf 69825498701911) (lf 134702523777060) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7674593213570546450452) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3178833) (lf 7231871362397781671968) (lf 1597603)) (node (lf 3422871587) (lf 9150395794262824747036) (lf 3422871587) (lf 3422871587)) (node (lf 5839052867) (lf 8855446067257749012544) (lf 5839052867) (lf 5839052867)) (node (lf 131407143526599) (lf 6051207670890045292552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 3473785) (lf 891813892698193962) (lf 647215)) (node (lf 828759099600830600) (lf 810742496698466348) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 1053967664244621398) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735787) (lf 972878683709308936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312403) (lf 864790093561856052) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1103469878763061256) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 828755799320117260) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214830107) (lf 131950455947350) (lf 2214830107) (lf 2214830107)) (node (lf 11946770586) (lf 8634112153373526245428) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621479630) (lf 134702523826218) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227927) (lf 7674737328758622568468) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 7453376406470775062560) (lf 10000375941)) (node (lf 55528357404677) (lf 8486367050803601473564) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973270537) (lf 9372026958916594040896) (lf 5973270537) (lf 5973270537)) (node (lf 2040049) (lf 6051252706886319079432) (lf 2040049) (lf 2040049))) (node (node (lf 7600842271574581133446) (lf 125353386082315) (lf 7969876242132420296752) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 8855256905078282829868) (lf 3020251173) (lf 3020251173)) (node (lf 6510223439) (lf 9150593986731289870426) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762365821102) (lf 8191291192222633558024) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 1080962875676033076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499315) (lf 8855256909476329340980) (lf 1499315) (lf 1499315)) (node (lf 8120901719) (lf 1103473177566429196) (lf 8120901719) (lf 8120901719)) (node (lf 1999084) (lf 7969876222341210996748) (lf 1999084) (lf 1999084))) (node (node (lf 1302559) (lf 1053965467167572064) (lf 1302559) (lf 1302559)) (node (lf 2089143) (lf 8855301946572114755638) (lf 2089143) (lf 2089143)) (node (lf 123710025113761) (lf 134704671424600) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 7305658333195195957270) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188959098322862084) (lf 3539301) (lf 999900283352629284) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 1053928081825906716) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 8412724220483030745172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 7305649318299359805448) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715081) (lf 1026906486007955484) (lf 999907981276201030) (lf 10805715081)) (node (lf 1433647) (lf 8412670155297269645356) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 12416376969) (lf 105558888153099) (lf 12416376969) (lf 12416376969)) (node (lf 1396180759362289702) (lf 8412670159695316156468) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1558297154224275482) (lf 1103500666028621846) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1117019160754192486) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 1103500669920936016) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 7969885235038023893014) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 7674737332057157451802) (lf 1138821)) (node (lf 123708011454621) (lf 9150359765465805717532) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704818693) (lf 1080969471202082880) (lf 5704818693) (lf 5704818693)) (node (lf 65428391780423) (lf 6051198663690790535176) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293049477) (lf 3457393) (lf 7969876236634862157862) (lf 95118293049477)) (node (lf 1515687) (lf 8855473069064303984668) (lf 1515687) (lf 1515687)) (node (lf 15906414733) (lf 1026940568519524438) (lf 15906414733) (lf 15906414733)) (node (lf 62129856897071) (lf 7969759126551875895304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 1008900880973791243) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8486511174787770613804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 8855491124144743727206) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007221) (lf 7969714092754625363980) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 1035944469373550603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 9371927873127721943092) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 1103500666968145956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 7231916398394055458848) (lf 1409359877)) (node (lf 12013838499) (lf 819740899860201500) (lf 12013838499) (lf 12013838499)) (node (lf 6912925767) (lf 8634103152771341254720) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941351) (lf 7231799291609604079624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3219847) (lf 7305793452179133595690) (lf 1302673)) (node (lf 10994736874783047434250) (lf 8486313016404165951532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 1053968763756265558) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 7453367386077380771848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 98965375336500) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 9371999926323713490988) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 1103478674856214536) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 7231916387398939181068) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214830101) (lf 1008926169741606923) (lf 2214830101) (lf 2214830101)) (node (lf 434221) (lf 8855491096656953032756) (lf 434221) (lf 434221)) (node (lf 1144037465621381278) (lf 134702523875376) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162395) (lf 7674755343157132083220) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 7674755349754201849888) (lf 13221666949)) (node (lf 11611185315) (lf 9371810766343270563868) (lf 11611185315) (lf 11611185315)) (node (lf 5973352457) (lf 1026937269984608340) (lf 5973352457) (lf 5973352457)) (node (lf 61030076604459) (lf 828750301493461000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 136348502523915) (lf 8191246178216592326704) (lf 3288473613)) (node (lf 3288702989) (lf 864785692227010604) (lf 3288702989) (lf 3288702989)) (node (lf 6510223377) (lf 9150612001129799385178) (lf 6510223377) (lf 6510223377)) (node (lf 62129856716849) (lf 5534689831825006821388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777031044682629126) (lf 1144013269854748683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187621) (lf 864790090273521716) (lf 3557187621) (lf 3557187621)) (node (lf 8120967257) (lf 1103503963892465676) (lf 8120967257) (lf 8120967257)) (node (lf 210015244697694) (lf 8191246158425383026700) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 2080595991) (lf 1144037459715145824) (lf 2080595991) (lf 2080595991)) (node (lf 17114259615) (lf 8486457137089800208438) (lf 17114259615) (lf 17114259615)) (node (lf 123709957996704) (lf 1103496271069052996) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162407) (lf 882806692101259286) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3457383) (lf 7969885242734605287460) (lf 106507)) (node (lf 8412526040113556504708) (lf 8412697168098940895260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 9150593983432754987092) (lf 14698504387) (lf 14698504387)) (node (lf 15906726117) (lf 6272640657369000624136) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027071633) (lf 1080949679992307719) (lf 972891881070067792) (lf 14027071633)) (node (lf 3154468903) (lf 9371900847131911159852) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7305586270103599759372) (lf 679987) (lf 679987))) (node (node (lf 12416458901) (lf 1008911876090232843) (lf 12416458901) (lf 12416458901)) (node (lf 12416639143) (lf 9150539922645040398388) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066955) (lf 1103478676064174106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7305631310497920057364) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293649) (lf 1117021358502264843) (lf 53330676293649) (lf 53330676293649)) (node (lf 97322144410151951708749891) (lf 9371999931821271629878) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 3277107) (lf 6051252716781923729434) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 6272631663363885400096) (lf 1204359)) (node (lf 123708011454609) (lf 7822230220953321111580) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 8412697187890150195264) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238163494748198) (lf 7231790284410349322248) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 7969885243834116915238) (lf 6346382602072256233604)) (node (lf 1450149) (lf 9150638988642703196188) (lf 1450149) (lf 1450149)) (node (lf 129755929673868) (lf 1144034160575987798) (lf 129755929673868) (lf 129755929673868)) (node (lf 61030076833871) (lf 7453277314084833198088) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 8781623065464292442182) (lf 1220629)) (node (lf 12953460911) (lf 9371954890327439704108) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109380) (lf 9372063008604333998182) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 8855446060660679245876) (lf 16711622837) (lf 16711622837)) (node (lf 105785658223678075989245982) (lf 134702523793446) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 891813892027105312) (lf 2483134469)) (node (lf 15235080355) (lf 8633895967397272535068) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 8634112159970596012096) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175128805) (lf 8191029983444245594120) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433739) (lf 3408255) (lf 882806693846089776) (lf 1433739)) (node (lf 11745452195) (lf 9371756731943835041836) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 1117021358502264918) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 7453376393276635529224) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295474325) (lf 1026919677798285323) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 7084369478396991160372) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1103492968507588616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 8191147079233580695564) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223397517) (lf 1117012563415990362) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581231) (lf 9372026952319524274228) (lf 1581231) (lf 1581231)) (node (lf 53332690018337) (lf 1103496269726875696) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 828747003898052630) (lf 3293467) (lf 3293467)))) (node (node (node (lf 188423) (lf 3440993) (lf 7969759141945038684196) (lf 188423)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061658411016) (lf 1117009263874195540) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1630363545428901930) (lf 7674566185375712411656) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 810733703893778460) (lf 891820490707484740) (lf 5435957257)) (node (lf 95119232770189) (lf 8486367059599694495788) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 9150639022727563657306) (lf 15101206735) (lf 15101206735)) (node (lf 202317723467824) (lf 6124985642184786214924) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12282224791) (lf 1008906378532012043) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319140) (lf 8486367063997741006900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885013) (lf 1103490770289606676) (lf 16711885013) (lf 16711885013)) (node (lf 17114783967) (lf 6051207677487115059220) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805829783) (lf 1080989263955099748) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 1026920777310191670) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 1103492972668338246) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 999900282413105174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155211) (lf 3457387) (lf 828759099599880230) (lf 1155211)) (node (lf 56628540203047) (lf 9150566931048665137180) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 8855464092651374805076) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974509) (lf 7305658325498614562824) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 810742499986800684) (lf 1071975470918910040) (lf 1543675923)) (node (lf 1450159) (lf 1035922479141011500) (lf 1450159) (lf 1450159)) (node (lf 6107586579) (lf 9372026976508780085344) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 12416458889) (lf 1053947873035026443) (lf 12416458889) (lf 12416458889)) (node (lf 12282388647) (lf 1026919677798563892) (lf 12282388647) (lf 12282388647)) (node (lf 122060489244826) (lf 1103473178908606496) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225552) (lf 1144050653250650123) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 8265096213702441074752) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 6124949611188743929864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 7969714100451206758426) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41402f91eaa4f7074493d525189764942181c08306054536035914ca50303cc8a7515981ee45621b1c71706c50d9638b8364851301a414442c581060b12290c7150a4105860338160813f01fc04f46138e26184a293c7150a4d148e38a85228a3f1c5428f45258e2a14921b0c71706c10d9e38b836686bf1c5c1af474b8e221d2a0d3c081034d10fe035843e888301ac220516b8e2e45aa8b3c40122cd44be034912ea43b0c2c90e527f8f9607e293ec6830e9d49ee03c81010356065293cc5fb0061484e06e92128fe312543a747e58fe21f928b0c68709311e562e79160816302c425485c10f2a22d43e3882f03fe0c4426e52778ba213b2221c06b088549d607b84eca4e71734938c1e30b6d49be33d82e8a4db163c57c482d900a20b2935c7890f6f22d43db526980ee035c16a803f0111499e07f8154a4cb02040f4925ea4c700b400c842a8507018414140b181ca12a4058479b8f3602c2921c01324860222930c0f90976033a92fc0f924bb12f40675243a4861e3292dd2050119496618f80cea4af0c8406747a791161e9a92ac8110ef9494e3dc8812a4a301a43168440a49f186c439c89d10e547be8f780b0a49b03e49264825916e2092926c08305fa033a197c32f019d47c605891f102ad120e042848284a7094c1d88314a49712f42dc5249899616e2923c035011949163c087e68f3f1e7c0585243914a1da2920c05d02ad48b63ca80b0a39f473c141489d9172227437c47dfa45a1f7a91ec05d247948fe3c087f2a47b00e4037523b81b60bcc8ee51f980ba47628eec05d23f2215c3ef8281001a00148ee51f980ba1e143d991f8a3df47bc14252398f5e1eea8f2c013016247943b347e990ae1fa291bc0cd09d9206e402881aa40b481405847978f2e02c291ac7810f1948ce27b85890add48c62c48cf0856701ec159522f906a20143c9522d90ae1e42907c71b0b161de2170c07f01d60b84907522b841e071a914c21d0bb5201e45588068ee71dcc41a47778eee20fa913c71b0e81489645f884d91722132455c8ad11551e763ce80b0a447211c43188c4907322e441c522189ca1bb290fc7250b1e1d5a3d1c7a3116e1dfa90ec4bf019d486e26585b48093039c02451c7816e02f48e347e3916a1f8a3edc8a50fb548663e58781914a1e02909c0612425057602f80b123e2057290bc3fb094148563f287f1062d484e01b806e8f1722dc3c547ef8fde0c5a908d13d10c9475637c91d510c9483e028809ea3fb01ec030822d23fa0ad43ec920d916e1f928f7d1ef0fb5482e10b83e6a41301848fe520783a206b4058808b240b1e5445a8788a407035c16a8316809301fc024809ea4031a34596477381621dcc3cf47998f3202c240ac8a5102947fe3ef8857103147f61168282a3f70fbc29b8438a3f301bc0018154a3ef1e2c3f8c8b70fe147d604291f38972033a3fac7f501611ebe45287aea3e31ebc8f7c8a50f311fd63cd87b102a91dbe3b787f48f5722d43d551ed80be00e406d91d980de472e05891cb0ef91ef644587bc8faf47643eb51eb83ae05528f4c8b50fad1ee645b87b8a3cf130c2dc4811916a20428f2c8b70f2d478e3e381faa3c303848efc1f90162472c3e351dd82aa01bc8edc7ab23b322d43be51d7916e1e8a8eac8bd1135474e3b787dea3a322fc43dc8b910f5473e3ef80b10ede1e728e6c3150fdf02c43f791cb916a1e528e4c29f07cd471e027809e912f230c36d87758eea225a8e2c71b0ef61d528e1c4cd09314706135916ea283153c58348038e3645023bcc55709aa45fa11fc779100508f611e823f0e1d46fe26a85c4a37b144c45dc83f0e861dde3bb88b08ef71dec45d51bb812612828dcc71d0e7d46de38d87568ff722e43fd51b38e2e46ca3bdc77b114e1d0a8dac729086e14f28d9c34706c146c606685b6871b1ccc388838d0e9546be38d8742a35b08dc01851ab9076144a8d4c7270ead469e09e839e8fff22f43ff439f8e220d241cf8360a34b20e445c885ca34708348cf51a183de467e09f81c6a33b0e6c8cc519b8aa61d0a8ccc715069205141b051978d2610dc88d51958a9610dc88f51938e220e8c3a5489f913e1be241dc8ad1075464641b884b917a212a8c7c84b117a229a8c6c6f9109e22b444f48418a7a20dc19bc8bd10810c8e19b8323019d462e015802d0bfd462604982150391461e10980930391461637e874e86070c0c16251838cf211ec24c51818ea61b6445d88bd112145fe39f917d8b8a45ee45588ad10bd45e62a3917789e214428bac3af22e7020c11a8305058945c604284c10802120a8b7c717072a0d7a8b6c7d7116a1fba21dc06b08751ec644587b0887b10f4311862b0e1d45ae1a4835ea2d303040638030846f08dc11c870ea2cf01ac260843aa2cb1cbc2d751638996033a8b0c4bd22bf078c2d8515d894a13728adc7110e5e1d2a8acc5cf22af12f42765155819208828a9c72f0e6a19428a8c3010da116ce03583f9087916be2d980cb0b5d453e25d84eca29b12ec21d514b8dfe1d3a8a4c7410c0a451e45488679172219a8a2c6ff22871a1c3a751418e821d5489fc8a7227b22f445d513b8e421d0a89ccc0707662bca89bc3b507762b8a89aca5307662852899c5030a0a00c2898c3110dbd44be11d8303051144b62c4912b89ee15b2894c54f0aae303a893c43708b1) (ReplayFast.packedGroup 6 0x4d0c3a1534990f219829a1c54f135946f621186128f8746f43e189bb023e1d3c38a89970aaa4d0a98cc3bb076e23c409e89448f871f0c8ded34926311f0e8de87c313961d3c6a5c8d100ea01e403b8717128a0ec41dc83b712fa23c448f81a10afe352c1e083bf0b420244067534f8e2e1d3a9a6c2bd075d4d263e189cb261227c438d807d00f619e44f3868d263e21f443c887b1156230c44987530b0e1b6439f84cd0a86174a8dec11f261227c438d84ef0a02265c4d6854923794d1e4f3931f8d1a197a42fc7010e9d1f0e98f89970aa6047c42f811f0f864c7c4cb8553268e4d0c4dd807d00f617142c39349115220e443d85130de619844f3934b88f615f29a4d30913e24c7c4cb8553235d4d1e98489f109de144c4d693459072163c993c85d0b894c7e09f931f11e1460e0d0857e8f871f0c2a689ac8f874c244f8871b0e7e22a4453913d0eae460c4cb884d265a1f0c08f930913e201e403b85870b1617044dd81bb264e15fa98fc3b9263d4cde2c58570a65b01e403e84ef0a024cb28c1c4cd023e01f403d8553268626ec99b885d107221ec28985190de610348c153378aa64c244f8871b266e170499ed33d0e7d4d0e03c807d25f24d0627991aba356213a99dc67b0e9d460e8c1933aa67f1c6c99ec8a7227a1d5a99dc66113cd4cde2a993370b8d4ce619983e6a66f4c244f8858f13594cd6389927c90bf217442f88391156144c37887428be7052429245f18be617c401853338aa6144c288811f081a4cc60e684a103de13342e4532f8a0215f2197c31d065d4cb62b989baa6571ae435b80cf265213ac2eb5329842a08140675327834223c2992c14b06c94c8e09f8520a64309ac1af531f828a2512332c6650e9d4c764dd92f9132d4c4615e866ea6134c443a78717128a0ec4984531b865a1bb298cc67f13d14c5e11a82c4a62b19e434189e713b64c4e03e807b25f94c46343891f07664c22987c661261b1cfc985c8ab10f94c261e1897ca60f1bec3a75305a4664c0e427930191561d0a97fc07d00f619f433a89db13ce4bf62f08660a5f7131436652f989e615ca97bc061103220548e992f58f3200260048282a5e701f42588862a5e301fc07480ce90e7461c067807f03911876439861ca42f485c24152bf81ee4afa92ec1e301ee4972977c1b501114bb62fa866ca197433c86a84552195433e224844f219d4bae18086e3097e1b32974c0810b4e168c067801f034d4b9e343849ea55b022495681faa3df037417b822d23dd4aa633b92a8a42b0b241139214a5cb1b8c27652798bfa49e2971c5650b614b8625e85b68c5f18bc31a870ea5bf185422052dd8e2a1d3a96dc2ff0671101620284030e1d4b6635b8762a5af16240fd52d586b204a2969c225247a1f5c14052d1868e0d7a967c4a910c54b361fc914ca597019c0f580cea59319e433951e38f56478a963c675258b1abc33846e98dd21d3a961c0d3258300d403752bf8b9e08820cac10503294af633f874ea5770f04067525f85fe07b492f52b983da458a95bc6d10d9e17d433946b18d62033a95ac10d02c148760f5806724394ace016843aa56307ec957c08b255b1e2c3e4529da3d610aa3fcc4cb25390fde1fb87f8a2c70c2c8b152ab898e1102954c5ef0ce54a9e3d2878ca54b19d433952a3a53213b290cd21903f54a861fc929f898e10ea94ec76125194a6e0ab87b10ed54a66372874ea52b0bc494a9212a52f0fe421d5295856e1df2949c7110e9d4a460ab87ab0f414a3e43191e2a51b0c2c368528b881e04aa944c50f02554a1e0ab9239032d4a163d3876a856f08b415b51ef859a00d48f742e585ca1d3a941c4970e9d0ade3f182b6a4cf12ec221521585e2485415a52618ec216da92dc6790e9d491e3b0830b07b14906308842aa477211c37c522d800a481e3c0806ea3fb18448fdc3f9085547be15a924500dd47b68ed806ea3d70ffc1fe870ea39f0b1c04f513780de476c8f551358a0e160a45ec8610b8922e63ec920d056d02c607280b0916f01dc92d48b580c2473a456c06123dd229606a9206887b01ac21e48a383a647b2450c4af23f5227e0e99266913701ac930489983a64902447c1d32475223603b924691170bdc8fe406f80ba01ba0cac07903290a060308280811b01dc04642b580f60ad20cbc079032d066603c8198811301dc044446b80fa11aa21cc06308710a16030828482af017c0ab415980be05620adc05f02b5055602f815488d301f4234446d80fa11b2045c07701150ade03d82b688df01f42374885a26e44d243fc8ad113d21d64568874908b22b44224869915a21a23f6c8b90fd91f0e45c87c28ed322943b447d5914a1f523d2c8a50f49218e45a922c8ecb22d43b24823916a2212404c8b510451ff640487fc8f8b20243e2486190c62182429c86310a5211e4318846907f218c41f482190c620821fbc89907ed21e644c887e90ef226443b481f9132207a435c89910d51fde45e87f690e322f443c4859917a21c2402c805111d215e4028858909320144244835900a20d23b8c8570ee1202e42b888c868b222c1a247cd91161f323b3c8b70ecd1f4e45b87d28df3228c37c47f991421be23fbc89b0df10fde40583f6868b1fdc1a247718ff20d12009c77100251db63b680128ed71dac00947698ed2004a3b3c76700251d963b28012a3d7)) (q (ReplayFast.packedGroup 6 0x15a40cc545780f601e474a8e4b875a392aa2ac0e9037e027aa29c4090e1d514608c8160a50f075c08281ab250d513e30c807d0cae08b445a828311161f8418988050d49513638b9142a897087c27385d6a893139ca23d3290bad511643c8850a887485c24e544180ce019410e8188a87f22a443386028d6b1ad4a1ec7350ec550ee399839187221d2aa1cc6f506b550de20a94358bc2180aa19c38b236550c60f09382a66f162c99b86f30de2196c8e88752a66f162c99b9428a85f1544a16c41526bd50ae44986dea6b71a342f0935b0cb504e61a6813906c950a62c5856ca84f1a2c2f3865aa84b1a1c04e82e8a84715746a55421a1ce3acca0fc44921e1507673d9085283711248435419a0fa422432b9090a82f21a444a541580fe020c342827105d5504e2af874aa8230fbc8f2540f8dc213b2a06c21d0315502e10e83e6a80b44f43aa52a9810a020c954807f0052005c33c9404916719d445954098df2501e41f85109ee720fc37c4f6b9ee63dac0d68ee4a80b10ac24f53ef80fe020c19693eea7f301fc04093f8a80712c4a00c6a910161e729ffc24d22914ff62f08604a7f7021404085a30b014fe610b81c8a7ef13cc28953f5810a02042808582a7e7161c2b753f18c421c3a9f7c68105d14b1643586029167021404192c4847f1c841b88743047e22ca9f6c29d07cd4fae276849ca7d3162c2b753e780fe02049f2c21103914f8e43f88c0a7c31abc3764f1783623c5a9efc6ef0de614f2120c24104861c3a9eec70f04860eba9edd12d0a9a1624426885d0b8d4f6603d82f10f394f5e2e685b6a7ab01841128764a7a712c41f7861908714f4608291f0a79f01f42578862a79b035c0708dfca7970e5c9e4c14106cd4f1e9e385bd0b8641329e3d1130b82412a9e2c65305894f0e3918754a78303d49dfc1e1019d4ef6245874ea777438c22990f6a7733e7c2298f9aa76f132422053b5876630da9d9c3b316414ec662683b316714ebe59a83b318914eb6279856ea757451c3a053a9967a4e9e1d98c50a73f4e7c61253a595ea0ecc60446098bc218229d1d383019e02041d753a1980a0ecc578539f87662c429ced30b0cb94e6e36d93998eea22ba9cbcb4d07622f32921c05f00fa195c7088ec71d1238ac06b803d059a0fbc11680ff24854e56912856ea72703dc0748eec9f230bcc17a8f90a7230b2415952158cae48529c7c03501154e362b48468a717195c23553898f7a1e3c045419583ae06528fbc03f23ed4e1e903878ca70b034c01a92bf0352022a944c04525114e0e0418305019d4e0633c866ea6ff0374037537d81fe041476c537b8ece1dfa8f8c05f23e1491692282b2a6f30b349bbc22d05654dd602c8030a6e717dc39c870ea6e302ec05c87610d9d4dbe195868726db025417447e585e20c543f282b2856b0bc411382c9056947de16a808d23ee0c5a9b3c6d706314d1e0f2811502c14c662609318a66f214c462885110f21a3432d93158dde1d4a984c09d039927c64f883e6a5ff08749b349f1a4be176a44bc8970ea927b60f785c693d3177c30249e789e2151428949db90b221924b1c4f112c5272e2a289ad8b1e487c4cbc5c712fb218446249638a8a487c289883b118125162b085d4923f0c941f348f1873a0d82441c13d06c11f16131835e8f8704f4171c39b06c106ee1cb8360826b01dc03c930913e21f0c4f6813511e226b444188790f8a230c1da83bb077225f448f894507320d248b58361023e06ec0f783e7077a0b8c1968963132e27a439389e713771a343aa49ada62a04d447887c313da0ed41dd83b9132e25f448f894513ce0e641a4931306be09c44ed4997826a23c43e189ed11a201d41da83bb077225f448f894507320d2415e836106be0f041d7805504ba043c01881a70bf612043394135a5fe04d44dd87c313da265c2b089ca932f4c244f885430f8627b403c807d0b164cdc427884d1076211442e85c50abe265c4d684f322f21c94222853c826b1f0c4f68711026a1d3a89ac30507b104d634381348ccf140428f4135a68e1f0c4f688d100ea247c1d983b712fa25141cc8135028e06841a4916b075e08d48ba8667226a00c29a3c7c313da1c449a3874ea6d71c4495e53698cea1d3a9a1c4cb0da14c662008442a5ff4d0c98c92fea6cf176c2ea925f07cd4d96342874ea6c31c448a15343923e1a1c9a1535b8c064d46434887ca5ff1f0c4f6871125fe1d3a98ec70b0c254bfe97f899700fa01e498e92f913764d1e3439346a63b4bfc98e8996a68f4d4448f531d90a221e498e8415268e276a9a1c7c3252627b298ed31d109d4cb61d3874aa63b20ec8bc89aca5ff352c4dd930913e2148499689ad10a61c942cb88c50ead35d62c585c69a97140429047c38f8622a49a147c3a6b6276c43d87c32626279a3e1c87b26c24bfc426807900fa1f0c4e5874f0dfe1c546a5931c8f8721ec9b092ff109a1f0c98489f100f201f499b89bb26a2247c6ba874ea6c70d241d74d7580f201ec38b8945077223c415e81a11ae94d869ad873d0ca14d7e41c88670c061bcc28845758b2e15d29aec5010a494d6e9a188a910f64d1e9ac930913e201f403d867d0cee4d1c4f453598e261d3a9abc27106c94d56138935386920d92998c09d26614d461d983b7077625f44a288f1069206841b083e3038d4d0e98489f10e36) (q (ReplayFast.packedGroup 6 0xade01c806b00d2427c46b80dd05f6019c7f788a300de1a7c1cd877d13ea0adc4f182bd217951b62679479018e02d403586a7222e517632384eca54f45f44f550d7899e031c05a806b21ae3ebc276806b1f5e357c94c50d78012133c224844f1aba3ed47d490d708464a9c7c2c2a31f094a9e9208fb91f7651e47de914322fa0e544f14fbd80d23e3c17980dd044a019c7b480c303063de4447923d06d21df48f49247050618647de524185523e628bed17d0e89435e22784491aba3ed4a5b8fb89abb008c00a87150e2610ac6ae50a1806a4762004c4cf018e02d40048f9f1ab64a8a004c00902f2133c4448dcf21ee3ed6a44874e911351e4353400980ce01940c794790ac61474032806b099e51dca379421018e02d427686eb0daa030c034806700b63ed486f90e5210a3f5c81e84b50c3216dc17d80db03a61d443548889100a1f6c004879e9f6b01ac034806700b6112401d90871fb240fc86082fb01b6074c037877d0efe1e14979878b0ede43a418c848903ea022c7a149f38046005492047a7a8da002c21c44cfa8f201ac032894f0f4e3aa422b949b21da133c7ce89df8a3a158a267c7a700d6253c0328ea908ae43b4a4d90ef00ce3f6426784d709aa51e4061811f006e03fc4ef877d0efe1e143c591d70ede27cc7a18fb5030e51740d49079825614342b14fb580ce01ac7ec8065023e01a484380b500b6005486082f3062e0b1c04f848d21d201f443181d7030e06fc80549f380ca01ac7548037023e030c033808b111a06a40da81b1207e402c1d6945d215e0b3486049df80ca01ac754803700dd1e9e4a7806b00ce1e9c4f98ff08f4f51e426a84d7129e09f4a4294bb0ac6060c2298457099e133406380c300d61e9ca508fb31eee16c42b289df1f6a003c00181051ede15ec7d68469240e209a7dac06b1eee3ed491e82a31f053ed62b281d300d201ac7c680c300b61df43c187ab0f6e1f340aa819703f20da47b783db248e15ec7da8fad05f64bca82ac03520374e1c04549df8e2a01ac9418ee9035a3dbc2bd842313be12723d3d47909ae253c13e94852976158c286818308a6030c035801f006e03fc4f990552212146c7fe8f570f4e06a40d5901b091a15f40d347a780d201ac850803702561e9c3c1923d242641e414d90d69ffb06d495349f384fa51e426a894f290a52ec2b1871508a6115c06380c30b621404292842313e53c0e7818ffd03623c42781c1b503563c0aa5dc45308ae031c061806b1bc6523488385b11a9652bea4c874ea90b09f422b817d09aa253c03584531bc651e499a89f38e9e277e33f89f313f6277c2f0943f0e894a1e38d875291ab11ec336427da8f209f4353c5570a9626c213ec4d5129e01940358ec511aa01a473f80671c72133c26b9479018e030c02d8ec302fa060c7108e5b01fe074c94385630b6216dc2b285010ea21494a4287f50f321e5c3cf836b104a20143b08ec70d4e1aa42f3827d247613e43b48469007a3afc2468e06a90b01a403580651cfe0bec3b08ec6a50f019403580671c72074c07f80691cfe031c06191f105f60bdc7638e910ec216d42b283ad250e391a46ac06500d634f495e88d493031a1c04e84a0929f1354a3c844b088a52bc4fd8745115220e44a7899d22f226ba4a7c44d089601944a794851d5d253e26a94af07420e6c4c083b1129d52e6112946aa96f51e42b154af888a11342259479018e030c03294af1d763a9c75e94b70b6214040be8524a96f0194222844d0896158c75d54b587de11a2a59c6190d514f460eb93d0a96313cc2888837109649ec2b754af80460054a56864b0855500603480651d0a016c76a949505f65002a56c67f25b9278e4938953049a278a6fdcdfb1bfa06c47204dfb836a06ac6fd54a390ce093430554858e2a4af4226844500ca3a9c28e854309aa51e44fd874511622184033806513da061a953c08b254e04aaa3dc8cb23e151e6a3c94850e92157c035806500460054a518ea928f6526aa51c065004600542268445294552aea4d8ea8930325d426a8980a9530d3c1c249f38cfe19e44f954a78bbe180aa52c32d07cd528ea3d8ea6a94301aca50844d08a63e9aa50c06b00ca38842228e1ea93f0d241b0549d8c9e26baa4dc44d08a6437aa4cc023002a183c215548d80d60194769844d22395216a4283a72919522e91e877d04fe218aa42d479074e522c2259484a92f01ac03480650896115c73f5479874e51e2a4ac06b00ca3b5430c8ec2a927030c03591170c32491c892548f80d6019c0328ed31c7e14c47625479a8f20194a458eb128f2522ca47549180d6031c05a84ed2246113c88c548f80d643f422790eea917031c061948aa91b031c06190fd29171d2c39785b6a913031c05a867f09d9521e87786192201521603590eea9071d5ca40c8bd118951fe00a80210d061a1c13b547d8342071a3d1c12b0f4601ba98ec68504e24c741af54798abe0e9c06380b50046005432784ed28f251ee326842aa8f30194756806b28ef43aca3ac44921c151cea179326a4771ca491d91b4a8e313c48da85c5066e216aa37c0c7016a503a8edd1db02b551b617992f6a8d70bcc45a5469844a519e17d8282a8cb00740118029005e44cc2915463a2d2110aa30c4c90885517e05d80b90ec21b4aa2ec0f507ca08842e6818ca8b70bd406b8798a8b3) (ReplayFast.packedGroup 6 0x39b6179822505aa22dc04684350f1a1f6c1414e6980d2019474282f300d63b0c062805b0042121c3438679092a3b2c1628e0d095a4f7a46cc0090d3e0adc4c892a728da0a8c2e780c500d6019c03280211cda38e472d8e6f1d6a074c02382a91d3a03843a786870cf212541628e071cd24ab41cd81a911b139b62e7806700ca111c71b8e5903a60aa474d80e10e9e01940348e7d05e639b4062805b0042121c3438679092a3adc1628e05095a39a401f88b6a8db01ac0328d431a7a111c69d53df9cd222da953c491236b27443a74e7780d2019417982f11ced236647f83b911b139a616682d51cd143464d7896d062224324e8c023002a1c54389842a932301940358ec51da6111c75e844b1d9e35144f142b78d3e1a9c0328991056e172c4e84d5d859a22da4e8c17d1d610ade353869f1322274403282b7088a05f42ae8d39295e3a9a15bc99100ca0adc35349d19322274435349918d3e1a9c4c88d5c9f57121c3a749918892114c206806b1322172c7d5499180d626426aec69f0d4e01ac01180151aba172c0be855d21a210aca4c9358a1a3526c8705077a082113481f4fbda08e11348244fab82fa43ba6aec55d1ab93ea615490d09abb277c0be90e493bf008c00a9335085524ee87085cb21c91a7e004869f127635744e4493b927651e435389df0d4e1a7c49d8fa9018e02d40328fab1d4e1114a2e8eac9f5724ec0be86a69f53008c00a8fa90a3a38a27d4c44d018e02d4035864709da26460be9476927724ec4c849cf8e2a01ac03488a910ce183431e870f0d760cec4e7889d0bc2108c4e24d5d886e268a4c8c69f001251e44e980c7016a01a403289910aaa3ea47428d5d1d76111420a8ecd1f5627126aec00928f2274c4c88555081a35727d5c4ed28de18fca4a89c89f530024a3c89d31322155434f8449132235767d487448d3f0024a3c89d3018e02d403580650d3e24ec4c88555296e3b0c8838453082a445c7d589c493a301ac032817d1d511a7e00486a71aba24ec266947913a62334035806700ca008c00a8991085615542b18f911d8643b47f782a31c46192c15489d121aa134417988a30d3d357600486a70046005449d842b018e02d4a3c8d5d1f57192c276493b80121a9c09f814511d60ee449d4d5d93a601ac875817d1ab93e460358069213e525c84e4e23a0ee115c83a4d5d9c46445a353c0090d4e01ac0328e211aba3ebc7ce84571f621d247d589d3119a114c06f94a100d23e3402d8fbd0846268c7c889c49f7b01ac0328e2108ae3ec47d9c7490ac53eae353806b00ca38846ae8faf08ae3ec4a508d5f22f93ea645488390a313e4638f873f1152229c433833727be14f430384f909f600e4112937b24793576032806b0d4e3ecc0338f9100121a9c26680c7016a51e44e984ed0c96191c4e289c91aba388e2a789a29abb51e44e9871d0e7e22bc453881f066e116420684151322149427791b513451a9e3538449089a388c6ae8fa91f7535766ae8fb49f53113c2268f9f1f723e141d082a91f7a3e62711c6a708923574227844d1c463eac7d48fb922fb1574a574fab80ce01947c8c5cb0b9e0622714c6430855388e6ae8fbb1f56278e248874e902b01dc03e8df7091a388a1f9c06500d2386417983f18552386a117c231045e1fda0aec61905f61e6440a8439001e0fcc1f8815d06da0dac4a9c73f0fee229a444ce2708963892353c0651c52019c7098e1d00121a9c70a81831c4e112c2988e250b9e268a353c0651c52019c69481ef03121a9c2e5855d1c4a52bca5046a78a86019c0328e1300d238a400480c7018601aca3c89a30b6e16c44e98563086e14ec28089c90a4a1cd439f88a910ce18343b0863c8c1b10342ee860d0c062712004c0c7018602d4035806900ce019402d85bb099e0024a3c88890d4e38947108e1d1c2638a471384ed030638540e985630b6215942808525090a124c7118df700fa12b41f7846901aa1baca37882d1c363e443cf400780ce019470981d3018e02d427680691c3201ac710805b0dd651bc70d8e2b1f22038425a8619000e10e4005800f23e1001e40b88150f621e6400381568d4f22242dd800900d601943538ea902fa3b0a444c5bb11111a9ea3c89530d4d23e61518e708d4f51e42678009018e02d403480650d4e3ab473d84ed28de278c75946a782fa1a9c0048065054639ca353c0090d4e01948be817d11f145f60049479099e254c0328ecd21af350c7da48f982f2395a353c0c7016a002435384ed0dd623e40be824700d20194157499f85aa22da47cc0c7016a002435384ed28de133ca3c88f921ae155c2a8899ea1af01a40328ed51d0a278e30c8647254d23e6033806503de063c2679479027e0e844f1840d11f2155c3a2845f1043208445848f991f207d44c249e3818e030c032851f0a0216c476984471d791a9e267947900ca278c3538ecc93c7019426782b782fa3ab2004c00921ae05f415b48a580f2229215bc4cf056e113c8be82b7089e002426780c7016a01a44f1949109da4294151907b0072089415490db01ba0bcc03783a1071e1df4a4991e90505278e15b94790c8e27ac21b89b0856f435ca3c82b712a7155c2a8899f028a04fc4a983b911f10ade00490d728da133ca3c80c7016a01ac88b84ed28de1bac88f90d522fa27ac151864b20ee0adc34fc17720a5)))) (q (q (ReplayFast.packedGroup 6 0x3864a3b908502ba13b4a3786eb284242fc30c80dd0f4e44520aec069210a14dc0ed84b30a86016c27285d1207a158406d89af11964e1c4d8815d0e8a4e6436e4e1980121a7c1f88449102a01a40be8f8b05524e1c7c94e178552433240ac0671fae05f47b244d98ba240f21f8d1030d3e05f41f843f380ce01940ea81db1c590fc60048f830d3e440c1f883f3102a14dc20685430e92136422f881f115e1d144d844d98d3e440c0048f8307e20fcc40a853703b612cc03482a909b23864249848d1f1e3e6470b8fb69c3301a402d8eed1dbe3b8c2428eeb00fa445226cc4b3102a076c154853700d2016c03b80d309b212141518e2b1f0e3e0470c923d2916476a715c0d3006a01dc034805b222a01bc7bf877f05aa1e2c0464e1980b63e5c7c088a124aa48f226cc4d91f3120560338f690926174476b8f5d03aa20541548f62902b019c0328e1301a600d40348f6100b639b41518f5e87e70fc47c189d10012019c1f985371f6a3da21f9c3f100123e0c259910313a201a403383f31f6a3da47c781db102a3bb42468fb705523e6470bc07d00b6445240ac9d11f6a490426cc0d3006a01a47c7805b1cda3e121f9c06513a2278c71243f180123e0c25991030d3e019c032844d1c2614dc95383f10b82060c70a43f180ca20543088e1707e6019c70981db00b613643b980e507e11dce3b984dc89b3136403280691c3208941f980671c26076c02d879f10ae167445a87510daa031c06280650c2a1a4c3688e2aa54f3e0c226910300ca0fcc34f87490012019c709853703b601a470c84b3254e1b5426c86510c2a0a8c97b8e170872089400588b4a54f274495e89ae9f07440c34f800900d64a9ca488faf1f0617040c18f769f0701ac0328e211f2a1d240338f6703b612a406f80691f1a016ca4a87990f3e1e043ed88352976137436a86510c2a0a8c14182251f0552ee308923d1f0552764518f82a92f08941404f9580d201ac7c682f305523e52a4ac06b00ee01f4774848d1f59524688192f382fa1a7a960c6930c35442e34993c2a20727444f1869f00d601944ef851d1c3a3e742268f9e9f73389c754845521bd389e22784471d4d222638f87428d3f00242c3910b1c4e26444448fb922064b042e981770d3d4b06881858700ca112c29685d3134605dc960510380d601942c380671d823b0c71c85bd0a5e174c4d14fb99322161c03580671f72440c22b8fed0a5e0e9c0bb89b10bb2155c4d1510380d63e442c38067222e43547f784a905e60a8c71185d302ee414c2e088cd11453ee60348067089e11348528ff5270e436a713c0671c4e3ee4224844f2096440c4f18fe6a20700247dc910b1c4e11242279103254e433e9c390cea20701a495390969f73389c03580671f7235b47f7845513c63f8a85ec2cd21793ee6713800922063ee42c392f30a5e0e841cd896d076224d2979c06b25e63ec27dcc0c7016a01ac2768fb92922378c94c54919f72521606380b509da11248259298a70f12cc02d81db0a6e232c88ac0dd05e6218c8f8877d000601ba886c77d00dd3ee67dc854b0a9e0e9c4e95103a206389e0358065221a389c0049387290a05dc88a852d1f714456035806700ca4452a42c06521ad51b60328d430e9d4e1e0048e270b0e4bce0bb85d49c4f01ac0328e211a52389c22389e31c3d3ee606380b509da268c36a8557293a26c2444c06b11123ee47d884571f5d3ee6227844d1f712226035806511123882960c5bf1cbd445671c8e5b0a5e16fc4d1510b80d601941548991221644367548eaf1a72111c4f18ea6a2172644881c06b220643b46e4845513c6437a881c9910892113c82589e321c5264603589912206113c884c44d21ed440e87690b988ae43aa4cecde308aa375246ccde108a6375234fc06700ca39847668e3d0b8214dc4d142b78d0e0ce2004c2b711b20024226844f0d3e267415490f6933b1124227904b13c61a9e15490e28d3f236400486a70d3e0adc4ce50b7845a22d24cec449089e412c4ce90b6a09727446ec499d889e1124062806900ce016c010874f0922444c7f39097219e173c24380dd05e6412c88681d30d0e19e424a84ad058a3d3c4ce90b8a16f113c226946d21ed0026353869f056e23640358009216e115ca3690eaa16f01aca3690eca0330bdc904400991b20adc03590b70d3e44242e7905301b643b400492a7220e00ec037806700d63fbc2e7905303a6036c034909f018a030c05a805b0efa1e0c3e681fb03fe06a41ed82a921aa0bcc447836907b2491c974911f20324bcc0d6911509123d5285bc69f056e236488485cf00ce01940c788d908aa1a7c15b91090b9e002403592a7208e42dc15490caa16f01ac0338fe303a6036c6ea80692126223c1b490b707b607fc3a787cb092a1e049608f4ca16f01ac034909305e6375406280c300b60084923910b0e9e121c3438679092a440c1628f4d096242dc4cec0351ab925a64b483111339416e06e806b00d2416c793803922330b549c3888ca21301ac88e8de508aa115c88489e32231236615b869f0d4e23644c8946d82ee176a9efd33f244d264603580651d523abc2258eac91b31a7c15b899100ce01942e788d9031d39ce16a87ee9cd31a043a748d98d3e0adc4c885cf00ce019495382a328da236471e8e611ce63aec0e9804705523a8c0708e690e9d) (ReplayFast.packedGroup 6 0x133a4e2c0e300ca01ac0338e3903a603fc0ab87b30ede1ec40348e7f016a016c00a809f058e357474889c505ba13542688e9d119a0bcc3cd4d5d80ca01ac0338e3903a603fc0ab87ad241a01a473f82f726ed227e06380b5113e13b24e2c0b5002a027c163806900d6019473f82dd1d3a0bcc070831682fb06d40be48d7816a005416f809e913f01940358d3d25311a7e03d822d0ecd08c601e817d81aa022a0aec06500d605740c18ec282bb05f4286806b00ca143c75a949902b905f6032806b00ce150c08f80c3003e05f41188e070d3e391c0d381bf03111a7e032806b023e05f41188e071a7a02d400a869f1087450c04f469f80ca01ac0338e3901fe075c0ab87ad23ae08c470381a90256011475a849702bb0194035815c8463019403580671c7203fc1188e4703ae4a444214231807a019403580671c7203fc061801f034e06a409587a10f4a1eac3c6815701420eb40448e6d1d2105f62a18d4b1319004e003806500d6019c71c8ea9002605f476082311d8614bc2288ec50d3e3ad2421c03d036204aa410c7a50f751a7e034806b00ca39fc0338e391a7a047c06380c5018602d4010874f0552526474e8d4b0a420bcc2dc91450cf24ef424b869f058a3afc70381d71d22391c166876125d224840d492428d3f01940358ec11a7a047c062805b00421d3c15494991d3a148407291450cf24ef424b82c51d7e381c74884a5007a3572118c54300ca01ac0098ea90aba15840c1800700ca01ac0098e5b02fa34f405a80150bae1d3c2c394991d6a08c40d481b51c0e1a1c04f4231800e0114032806b02fa3b0407180671c72074c00985bb01fe01a473f805b03f61f2c3d287af0256227c278840f06d60db429e8843108e227445882310e8a235c3b4459d836a4ac2117c06500ce06220bec00700ca01ac033801302fa396c08f822f031114e601e83f181aa3ff2117c00700ca01ac754806500d6172c76280671c72074c0348e7f1a7a0aa474e80e10fe21d3c703803d1cdd05f6032806b00ce38e42e785d11d8a14bc761401380ca01ac009948902bb34f43a7401380ca01ac75483a700ca01ac76080071d52019c71c80091d86060c72d817d0b82233425485330a72038c0e980ff00d239fc08f856313a6057420680450e7e229c11780130a4a1c241f886510c2a0aa4a358e9c87e31a0c15186128027233402d86d50026192c4e240138822137441a801282fb01ac03280671c7200247618007023e031c0618ec528f2133c2d8856313a6140438f8525081a057639f882108b50026297854b0a9e51e44e9400780d60194004869f02ba16741f88f5f000e05f4710400780ce01940c1817d1c26385429b80069ebf031c2ce80b507e213b40ae80651c4b34e494c43f182ba0fc403580651c4a3aa475384451d5938961f8815d1c493a3603580651ce3396472f84451cb538969798e249c3f1114741499f9c161114702490d9d361114750459d82ba0fc434f800900d601944cf859d121a387c0c18e5a9c3f019473885d11c3e39de1548e549c3f39c42e887491c3e1d3c70cc2f300ca019c71683f30966161c02d8495102a121c9e686151cba4bdc450490d8b3a05741f8869f00d601947548ea71cae11142e88eac8b3b267c2dd815d07e20024035806503aa243469c8ea91d4e12cc22283eb1d5a167470c87f11c0538663c9806500b601dc06a80410f3e0bdc746808b035a0eb4721459d80ca01ac75480671c6a14dc25980c7018a206c42b84390b3a185430c87511c323aca486c99f02ba0fc434f80091c3e243403580651d6a3d7c703804101aa07540f785871cee175a7afc1ef0b0e3d763f885d69d171fc47034e778e9e39be062806b00ca016c01086870cf2121c1628ebf1d2212bc17b88b71cdb0b341688e9d053639ba486c0090b0e07bc0ae8e6d0bae01949798495121a37da715c1ef00ca016c715879f279a03547004e2b85e638aa73ac4b303de161c40d84390c2a2052738c17d1c4939b634f815d1c3e1d3a733c06700ca38dc2228e3a9c4b0194a508e249c3f01940be8d289c374e6436c490d8d3e158434f83f102ba0194486817d1c3d2436004869f07e205744cf82a303aa357c29b8065055224340be8e1a9c570bdc745490d87d6111406a8077096607540f785bb0b0e031c062806500b60bcc3cf881b10ae10e42ce86150c321d4440a82ed121a0b547388e751c331b8436848158e9a175c94c88149abf019c032805b1c6e37e402080d505460aa47178e6d1c65267e0ae83f10d3e0024035806900ce019473f8e7b1c6239f425981db088a3a0c2e88e510f4f01940348d33018a016c010874f05460aa43438679092a399c73c82c51bfe011c0708e77133d057634f806b00d205743d3908702fa3e323d3c15d0d3e01ac3d38d5f1b921d3a6afc06b02fa357c3a748d3a43201ba3d3c7a708a6057434f80091c324bcc03580671ece3ebc24388d31f2a3eb47bb807d095e0a8ca4e4e198f4e00ec229815d07e21a7c00480c500d6019c02d802128ee3f6424388d303b643a481f86870cf201f425780db058a42bc17b91d8935f0b5404648d38ba25222467c8d7119e1d14454867910f64c4c46948158d0619423d3c06b07e2057486f869f02fa3e9a36ec8af0e8905762268449001212cc1f8869f018e02d4035806900ca016c40a81db0a6e)) (q (ReplayFast.packedGroup 6 0x4c003806700d63f6401b800905c20fdc87580df07be173487781db0952372420790c107ca07c43a7440f80d601a4843805b05e6118a1efc01302ba01ac00380370012019c7ec82e107ee43ac06f8069210e016c1ef90ef03b612a420790c105e6484c3be846390c601ec03c90af075a402a207c15d0026001c033806b1fb203fc01b800905c20fdc87580df018602d41f282210352103c28687a2881f008c00a842b0c9a158a1efc15d00d6004c003803700120b841fb90eb0a86161ca3c84cf13a6103c03590c103de0f944ba83df100e1d12207c013000e019c035815d1fb200dc00482e107ee43ac06f80ff00d2421c06380c300ca0c3417992130efe1e1415791d70ede27cc286812d27ae0ec43b0936721e10fde033806b1fb2031c06180b500b6174418a84ed28de3d0c24286d50dd643c403b80d321d201bc86082f509621df43bf878510c61e2c3b781db063243bc1ed938485c3001c033815d00ca047c0c6415d8026001c03582a902ba0b841fb90d508ae434c03583151e72034c01b840f0efe01ba207c0d300d600dc3c5808b011a0a8c0d89061200e0b446bc43f785c205740048007002600dc0358023002a03741fb80ff081e0c547c882f324261df43bf878523d2475c3e9876f0546388c11282830c2a118c215860105a60952231c0b5002a1434211812b0352027c16383170daa0e9c328440f87ee037401b806b081e3e44909877f0f160a8c2318f5308ae3d52207c48501ba274401b806f0efa1dfc3c582a320b60bcc231840f09f34a648ac446380d6022c04681b1135e0b3480083ad20b9103e035805b1eae3d440ed93ce87ef037401b806b00ce3fbc22b8fed00de1dfc3c583151dee023416a82a31f910c564e887f085c3060c00442b783b605520aec0090026001c03582b70306057215bc2a900d6047c06280210306432c1708527056e125437286830d0e19e4162821d21a20c5448d8909082a151c883431580d625a42a390bd1ea90b86a4482b780d6060c4ce874e83e3031405a867f056d05760ae845708aa44120aed10708a6445a004c06b001240fc0ae82a920710576003806b001201a4818903f0026484c179877d0fc605740f88f111e060eb49bc903483e3001c009800900d640fc0ae81a900d240c490987850ede0bcc06e80b5002a027c16383b50629057603580671f8a03fc08f80692062484c3be877f0fa6475c3c580dd006e04ac286815d20a207c4823840f01163c44151902727aa01f4244904e83e301ac249808b1e210576034806b2062037405a8023002a13342298fbd13e610ac8138601044a022c12a8f11058e0b2404f9035075a071a004c007002600dc035806900ce036c0ae81f105c2002405580ad03a63f647e78fed1fa6114c22b836b24263f8c7f7877d0efe1e0c3c3874923d2475c3e987cd106a08041fb850d025600340818281047e15744e943f780ce01ac0348fcf004600544f9842b1f92180411284dd06220952004c013000e036c01b806b00d2019c1fb90eb213a3fb486980ff24261df43bf88d30f56475c2dd8899025600242868fb3222d0fde009800701b600dc1b588d285c307c400980db000e00dc035806705c20dac15488eb1fb10dae2dd8d5c85c3057403582a921d507c60ae8013000e036c05a806b00d200540d481b5035607c484e8f53202e027c163836b05c20b7483a90bb247a089417b924486d701ac034909d21a6381c909877d0fc60eb49bb90ba83e3001c0da81a90026036c03580b500d2019c02d801508a627141b58fd91f9e3bdc7f1809f091a0b1c1548feb1fa6381c03e84a524261df43c288630ede07c418a436b8352001c0098453138a06d403580b500d200541b590871e4e424c04f8497075a0aa415182e686d7074c00380ff0352004c22989c5036a036c01b806b00b623647a182a91e72381c909888f0efa1dfc1b6836b0f560eb444c8f3100f64a5434f886309f2118c2f483f691b305740098e13016a005404f868700d6123446c874e9c2702d400a809f0d0e46d424c4e0780d60bcc17b8d79875a42a24e2c1ab01b601ac034806700b63c0c802900b1f82404c0e9848d202a0aa403e84a5200e484c17991ca91d7074c46948439aba23aa0aec15d03a6019c03581d51fe2001c032811f1086227e2e581889087019c0358d6d1f690576009800701b600dc0ae94891086227c3a748cfa46a484a44fc11f00d6019c38989d11ada37546a981cd01fe06d47fe841511dd210ea44806b09261d3c38a87111baa11542b18de282bb004c00380db006e057440ad2070f9505762dd801301b607ec0358007002605740da80671dee03fc0348f271e86036c01b884309223d3422a8f550b961d2440a84870546190c7a8806f1e3a233c1f693d50ef9210e0358d530e9d05760d581a900d6030c00f849302ba069c4218dd50fe1210e244806b08aa1fc437f8de30b9615f20aec06b1af21fc2009c06b00ca001c0338d3d1d5238e407f801302ba396c0e981570f5e1f2c44f88431d82271406a8e8a938b16ec032806b00ce38e40e98d3d03f606d474548438b76019403580671c72074c07f81570f5e1f2c69e80b5002a038c0fd81a9036a210c703489f80ca01ac0338e39000e3aa4009815d1cb6074c07f81570f5e1f2c44f8ec101c635740fd81a9036a27147034d5d8b82) (q (ReplayFast.packedGroup 6 0xbd443143df818e02d427680690926368494c41f18012001c01b81530026060c0f883df01b60f8c231806f089a1124034909501fe031c061877d0f5620240ae8899214e10bc219848d0b62428c2b2846888c7036c224844d006e016c1fb82a300de385c02d83f7089a00dc07f877d0f562264217848d05524364831807d27a90fde0e980db01fe484c179877d0f021eac8f48899086e10cc97a43e385460f8a044c0db006e02221f1c0ff07c6036c22680c7018601a47958f1f247a1df43d591e902ba22647ac84370b6e51a43b08f5a87c71d2406d803701fe06d4037877f23ae41e2044c06f036a074c06d80370efe1e0c3c587cd01120ecc0fc422f80ee08ba1efc449089a00dc07f806b00d2016c7de903307be3c5403b80d3054640a4117c225045e48f4217937a87bf0f7c151902887bf01a4819803700b6089424682a920ae40ec03e83ef26f6484a117c22500ee034c91e877d0f5647a49ea8157086202ac14141f18aba16ec224844d030607c4154822e86db263421b8994862b24d421b8942845f00dc05a80690046005481d90cd2106036c0e9842b13e61804831923d044a234c3bf81a9036a1f4c79d91cf04a907c62ae81830546037401b806f0efa47a43d580ff00d2277c2268449212a412483982f31132089421b828282a7001c07f80130012047c0348153089e11340f8822f214a510415490db01ba484c179877d0f5647a4151907b25a608941b4828302ba524c891422f800e047c0338065045e0622170c1b503563c12117c22f03e2173c0a980090892113c034909722261a9c867422f8012054c22784492096278a0f8c009002607c41708537045d0b8600481f102a6113c003844d006e03fc009811f018602d4034806700ca51e40c48315214a0e844c2822103520aa486d921305c21dfa18ac44f290907c60048153089e112482580c7016a4a8c0048153089a113c224910f000e047c06380c3004600540f884370a6e14ec891873f0b6222c46a588610856171432189c883e3001c0a98009089a113c08f806700ca268c3a28189116207bc43085c882a7001c0a980090a62004c08f81f1062a5104108896d076a239a18ac9a30aae08be1d389b083e3047c1174153800e047c03380650312004c004800700ca07c47668445094e3aec1b6831507be054c07f806500b61fd403b807d1c1a1234765415382a60f3c032800903e23b342228ebb000e047c06380c303b65234a3694991a9616e20a9c31500ca00240f88ecd02a6004c25383e3018a030c05a88c907b2084420787510ba64ba475192471c9a075c1fb431580ca00240f88ecd02a6004c25383e3018a030c05a836907b21d442e99247062a4ba47268079081e075c1fb8ea2881f0aa400943f780ca3b5407286d728010c561088153802600240f8836d000e03fc0328ecd094e0f8c06380c3016a016c11081a9062a0f7c0a9879b23e21ef429b948f032a457c0d08e4c82a7019400981f11d9a0fdc0ed815304fa268a1fbc013001207c40328ecd000e03fc25383e307be030c05a8221062a0db402d87f503b609f41c7895c86db01a40328e8505e60db21efc06501ca0db61548ea2862b01dc03c8e0d037e39320f8c0650012001c0f890d685c3475c1d8812883e303fc0618065003e16ec2e78ed303b612cc29b815d0f6a084442b88e70b3615940d38e4d036215a470684891d95004e004800700ce01940098e3501fe0b8475684a706da076c29b83f71d320c540328013000e019c71a80ff05c226447568009094e1114753836d03b614dc1fb8e9907be1eb48eb81f11a7252bc03280671c6a03fc06180b50a1a04ac0d4855d07ca08821fbc06500ce38d40348e7b05e60394a3d436d83e2004c032800905c23ab42228ea71322150c0348e7b00d6019c75885cd129e51e44e9836d12ba4f7c4eb87610ebe3acc1c286190e1618f44e4436da8f2274c0328eb100ce38d40348e7b00d60db49ef873f13ae22a43b0875f10ce3acc30c89c90c1a18f21efc1f10026019400482e11d5a111475389910a86001c0338e3501fe01a473d806b02ba3ac42e6894f28f2274c9ef89d70ec21d7c7598619139218f4385860d070a21ac4ae88af06da1cfa18ac043053e39aa170c00900ca0b840098e271d5e07c42e880c7016a3894276427b807a01dc07f81d302fa03543c687890f5e1da4431827b02a9004e00980dd01a60024226844907be430c85f83151e690f7e00980db01a60024224844f018e02d41ef86eb09da0fdc24984d921c50fde78685d11e8d0f7e0358009089a51dc00980d31e8a37349414013800e00dc037801307be0fdc4e893bc87ef001c004844d00ce3f6c07f806921161dfc8eb877d006e016c879807d07de4f5434f906b216227cc286812b025a06a41aa88d728fe12721efc01305c307c44e880c7016a0f7c0328007023e019c0c641f1800e047c0338065030d05760ed853702ad004e3be87ab00121134224844f000e019c87190e11fae03fc00985d1127640f429b8898802700242248069210a113487087850ede1df441191e9018e031405a806b00ca0084276946f0daa1baca1090bf096a186417a831724121a9416393c52159002606380b500d6004c004815d1b920b840f8949b21d60f7e2e892a283e30b84003806b02ba004c004803707ee43ac06f910d02ba) (ReplayFast.packedGroup 6 0x1f425683ef03a6136470080e105e61e9c1f18537104a383c23485cb25c513664e8822f8dd208ba207c18300ca397c207842f85523a82207c0651d9212b403e80691d06274407f82f30f4e14dc8be94790846158a1efc40f07bd09ee3c6878b0f5e0f8c0ab80af085e09ea1efc0a5091a054c24280890026060c0048065004600541ef80771c1637f41b588cd0aba10ac46584370c8623421efc0a5091a054c24280890026060c0048007023e030c032801f07be397c72a8dfd094e039421981db03ae398c720857b039a069a219c03d00ca01a472882f300b622dc16a880687bf02942468153090a02240098183000e03fc00480c300d2019402d801f03a608c47058dff1c02129c071836b05e61e9c1fb853703f6383c0d48dfb0af6069a118c1d30112001c07f800900d2019402d803d036a0354118859d0f160dac1f18e8305e63a82052c08902a6004c0c1800701fe0024034806500b6103c1ef84d90f46208c0e987e90912029473e8e9b1c0a0bcc07081b504621e2c1f140a58912074c07f806500b60fac02284330b0e51e435380af014a12d41f1878b02fa51bc70846a7891201943538d271f551a9e0e9806900ca016c0da80d504f61a9c73c82f528de3a22219c04507d601a4032805b111e14dc2198e0f04f63a1a447c1d301fe01a403281570f5a1e2c0be8dff1c02383c17984b30f4d1fa60c184d9104603fc2dd85cb111e0fac02281d300ca12243f480a50966167470747e980d2019402d87e91cf209ec70047e983a603fc034806501c216746ff87e91c1d223e0e9806900ca39f474d8ebd05e6038429b84b323e1208e0328d2f1f55201e1518e4e8f4700240a9808907be136420780130306001c07f806900ca016c3d18e5d1d023adc74f81d307d6011407082f307c61ee434f8e93075a39240d581948f4f074c07091f08f470024009815301120f7c26c840f0306001c3d187a72912127a3d3c4d9030601942e585610f4e074c0ed8e628f4f201c3a783ef095a0314034806500424b9c33c82c510461e9c7288e551c32398a3d3c4ad0f4e0fbc256806500b609ec7158e0f0a6e39d2411c06900ca016c73e8e5904f63812403c74d093d1e8e25680ff00d201943d185cb0fe235146978d331a6e1fa60ed853701c20bcc8f847a3818e02d403284ed0fd2074c40387a301c234dc94c480780d2019494c8d3305e634da3f4c0651a5e4a623d1c0c7016a13b425691f10a6e51e42b1871525311b9638a86658e22158a26cc4d900fa019424484951a7e1d3a26cc07d00ee01946938fab1c110f7e004808900ca103c48681530026060c746800709b21b5433283df05e60384032945700ca3ae402283eb03a60f7c07f805b07c61d9c11288f887c71eb41f187968ccb002404483df00ca103c48682f302a6004c0c18e8d01c2074c003805b088a129c1b587a303f606ac72283ad1d1e01ec3b944d980ca022400480c7018a136425a84a7096612b47688d411d9e3b243b086650d9d13660328089081e002448681530026060c74684d9133e0f7c17980e103a6001c05a805b002a1b94222836b0f4607ec0d481ab013e391416383ad1d1e08b415987e927b11e8e0e980ff00ca016c1fb807b00f23a3c1d68e448dcb060c74683df05e603843a481d301fe019402d8eb907d6011437283f70f2e1a7c74a87a303f616ec35347a380ca06ac72546e580ca515a353c0ff10c61e8483c44d9801202241ef8065081e243417981530026060c74680e103a6001c07f805b00ee06d41fb81fb0b760dac75c83eb04f6019406380c3096a12cc76892611d9d0fde3e587c70f5e218c1f1c43302ad0f7e03480651c3e39f2117d14303e3031405a83a1067102260a9801303060024003844903e20224117849307be0aa481b43df80d2124c8178d8501fe031c05a92130efa1eac0ae904d0b964a8a117c089000e00dc0a98013030601a41178f090546034c80e82a9223240aa117c013055202240f881530026060c004800707be08bc06980dd1e1508be242818301fe031c05a822f24261df43d5815d07c60fdc78c86d50b9613b21f1d2130efe1e2c01b83e3011908be01b80ff00b63c2c11782a320410fde01b80ff24260bcc3be87850ede0c5c1f18f13054601f41f793d51e0d0f8e07f92130efe1e2c01b805b045e022c16681b10546407c1d68ff687bf02240048449000e00dc0a98013030603fc02d8f0f01a608bc1519024811307c40048449000e054c00980c7016a016c1ef83f707c613b404486eb018e02d424984ed1b724a62044c0c7016a13b402d83f70892136437580891e6d18360da905487c7074c06d803701fe16ec2e583e30b3a18340ae82a91e7d0f8e06d849323da05747d443df81b607c40048449000e00dc0a980ff00d20f7c2e5855d0ac20f8c306815d09264262306c0db23d90f8e0a985cb0b76074c00380ff001201a41f18f25213206d48f1815c87c7054c2e585bb03a6150c00380ff001201a402d848508c627cc2ce8f291e5a3c6c25683ef0a6e05744d887ad0f6a1d144128767103622a4234822b045222842b3871d11390f7e0e980db006e0f7c26c83e28bd305f47fe84ad07de1e343c487af0f6e20240ae94b108d1136606380b513a24a8a231c07700fa3ca21f1c0c7016a13b4034805b1e4a51bc375807702fa426c8408789096a))))) (q (q (q (ReplayFast.packedGroup 6 0x237c88885bf2091242638d872116a523e68d7913b16a523ae32386d291cf2d945b08b5d16ce46bc2f0930b0cc1237e2878fbb0b7e3de246cc8df076a24ba46bc2f1289d234e06a92ac814b035405248d18e464b02467c07728b52336072936687c71c7c1f1427d80fe09f2044c67b0111232e01f89ae91931a3499b48a183b25162447c2111289223606c808a910f0bfc9e04843807a4bba2bac4f70ae920be03188a0845f07a4117417d807a05f2411c3a52825201e0f692468fd3078c95f47df81a622323eac13d28651f460d085808f4706843b2c57f0e1a0eba365c4cb0a830c1c06744cf8a82133a364c3b1076e2412353c8ab0e811a7e10b85d684f7068413d45418d06150434383b7123915062a086870cfe183e1db89248a8319e41db868712464c4c2f0887d110221ec455886910c2224ca1b86030762242c20689050a8224a41d1859d0a86156c48b84d50bd3172436f81ef061a0f9a2a0c7410e3e243a267c4cf0d0e24043418679127e15044a5459d8a3e1c143a54541a626178443e82d310d2181226cd3032259133e267867f12a1133e33c894b099e04d426c93130c8624fa26cc679129621ec44986db0d1a255c343890107660f0c49844cf8cf2252c03e868b284e21ec44986da88671b7c9cc8744885f1f5c037440fa56a06421fbc4c5060e19ac36643f3899607b43b085b487e301540a743e38a9213c42a043df87720eec55e42e185c23c5c7ff436d8e521c7c3928d1e86d70ebc16d9174862b182c181d4170db509f603280e722c509ee280857e84ab17e401840c38e36030a11dc62728c108c611d8302845f130c2bd85b483ff19e42fd84790cd907c601b937e824707ac1ec40b58d9203343654089857a0b9a043d239033101a6029809e802b01e408281d723c9004e38e85df287e1d02004c61928cd001e00380870012004c2278067089a3fd42248fe7092235bc3a7401380ce01946958e3d0896111c71d89e31c6d001e0338065010e004c0048015000e01a40c18e2c80d3112409180c7016a4a8c226806703063f1a003c01500ce021c0098009000e01a404480370892113409181f11f6a3f4477c82a902fa233c7ea41f18892048c06380b52546112409181f08113001c043806700ca07fc6fc81b503de005408f81cd1086022471d41ff80ca021c0338d2b0012005404481f1a50607c2044c06500ce34ac7da4015810e002400380150112112409180370b9617442dd80670e9e1fc42488fc31fd23bd406d81d50b39048e03389d11ad5022600a806700ca021c00980091a561d3c2e885cb00ce019471f83f31c5a01a47188491092a357a00ac06700ca021c0098009000e07c40ff80151c75016e3c687d504a900562dd806700ca008c00a81830aba38b421589f30c0238bc02d82a91c65016e032806700d238c41128043094e0bcc09191e90112016a091c06500ce01a471882250086038c05a80150f121f1c3e8882f02fa095426e8df9058e0c4404f81a90401016e02d91e90506185421b836d11961d941cd8123062907fe004808703e2004c0038037089a1d2403380691fa227441518fcb044a0aa47ea80dd05e61d3c33f860f0ca2125c30a8ef905061f7c4d741f180ce399c224844d1fc9054e279851081871dec3a940a5807a1672044c4310505021e003800902a6004c0c1808907be029411781f101b2021c03b84a7099a019415481ff0462395406181db086507fea4c849c8187001c004801302a6022405283df045e157413e80c283e30224052806900ca07c46ff89d1250507c6052815303e215744ef41f18012001c0098153011202941ef822f094e060c07f806503e2397403e80c3099e135c0ed853723e20bcc73b40c382a602940098183011200243a485630a3601942a180c70186268c4e984370a6e14ec29a873f1392398c2db8735139d07c600380090026054c04480a507be08bc1b589a3086e14dc29d853528f2158c00480070026054c04480a507be08bc2a1836b0a36272446680ff00b607c40ff947913a61cfc03282f305f64f7c75289d70c4a273a0f8c0070012004c0a98089014a0f7c117836b01c6074c2538183023e06dc42181fb26121f3c0f888350daa13720ffc0e303a60fdc0ff83b503f508be0c1806500460054117842b0aba09ec1f884d91d92397c1f180e1085d0f8e07f8065085e074c1f784ad00fa031c061806500b60bcc3d383e30a6e20942078ece89b3060c1178023002a10ac2ae827b07e203fc06380c300ca016c2498e091bfa01f425683ef09b2074c70080e105e61e9c1f18537104a383c207d2e308d10fc603480651d06124c6ff427b802a008c215850d01fe01a4032803d04f60fc4728427b807a021c07f80c7018602d4032805b04f6397c72e84ed095a0fbc36a840f055239549e686a703b6075c7318e410b6e1a7c3a88761110e52cc732440f85e60bec72a86e31cc908be0c1806900ca016c207822f1d0609ec72f422f881e27442068183084608bc01e854301fe01a403287a31ca23a0406a85e88f47021c032805b04f6395472e93cd05e60fbc35381db1cc6172ca5b469f80ca016c34f83ad1ca51a9e02d827b007a021c03b80ff00ca0f8c3c5869f0116394c1d68dfa84f700f403b80ff03a6035413d817c881f060c07f80c7018601a4032805b081e124c7048dfd1bfe) (ReplayFast.packedGroup 6 0x20e474fc86126653a762798e47109e213441d885d26653a6e42988c50ea53a5620689809d27118494989d11c6f139471d49d197722eec5ce8e370aa6391c4e8840d109a047c42e93309c2f0274042832d2636384c2428e169d23066c0674e8d813a118426286cf2526388c20a8e369d171d3c37d87629d1320fc4364e878e6a18f20d7d359035d398e51483b516bd396672c8a22939327244604e538e461a744e986629ca322ac8d74a658d26471232fc1e5022a069a0d9c4f310fa220441d8853036506be94981af057235e4230865f1d1a2992725c3b907622952553ca2f076a2d92539ce5313bd2996158874f1d12392c7288a73077229944ca8a6694e729cc1dc85551d0e398a539c3b914fe2a9c3468df50b2e29ca728ce8b1ca20ee45314e5185620ee45528e51152229f438d85e109e6198443e887f067a0ef45204e8d898a1b3a745c3b91545392e7258e8b07722a845478e8d235e3a3ea1688a89d1b15245374e8b87722a7a744ce891d162de45ba899516ed3a2e7458e8d132a3972746cb95178213cc98f888110a615b42cb8b869d172e4c5df8ba909e61784330888110a615b42cb8b849d132eec5dc8b9114562dcc38d84f31d121cfc4548839109a06ca744c54917053a1e98f8e818e364c324e8ce4709e6154c8d54995a63e1c6c353c6a710f906ce97c81b30a2521464288e468cbf197c3a786fb07a61d8c26284831cfe0fec27380950941263645487448cbf0f0c4ab865f1d020f3c1e18461131a1d8c38c83b9076228cc5238a49149a0cf427885e10df2214c89689b0931b197c74083d307860ac423084c5090639fc1fd8095094203e4176824707720ec44c68a4c8cbf3a041e182b108c226bc4ab865f287a15444e883b5145a28bc5148995284d197e1e983c30562118434484c50cbe120c73f89df10f60fec04a889309423a0e26686d89d030f0c4864e7f8906008c9c149cf9c9a273a73ec5512682391a4a7c3b118092436486894e9cf30ee45454e7790f639d644986d89cdf1d2472b4e6d89aa1b624b4c32512d1399e39186930ea539961dc8a669cc7381c5494e5d975a381c5bc4c85990a322a72cc3b516b139566238693187d394e1dc8e518762294a727d3b91c3932163498c849c9b0ee41d88a569c970ee45304e498d1a1a7467a4c878d1a1a746434e3f8d1a1a745d84e158e221cbc3b184c50906101c2048e14835f38fc0d74e4789e650a2722cb5916aa2d6c5b28b671c3f13cca14871b1c3d3906288853d088a171271fc4c509c238ee19486ec9c0f178470394369c6f2e445ce8bb9177613cc2a994291c6346442884e2fa60e4b6248bc5511c4a38bc5c38917176538be38d873f238a22a434e884d170244b45c74e25972e28c45c48e251781386602c842a835f0ca40d74e158e5e38c20d7cd7909060fec20481af0e26184c16f9299094106be6bc864f1c320b7c0d784611c2a388c0f78e2f09060fec01182b9010a128427480cf07a638da718c3a90e1d06be16f8e230906091c32780231c2a0ae40428e31019e0f4c0d78e37876226c41dc8a4914aa295c4bac58b27bd06be711864f1c2a11847198461056238544ab80850572120c01180cf1c4600b400e814f07a606bc71682b108c215441da8a270bc225d2719ca2b16c22e740fa8e2e9c6313a415280fa9c3335e4241864f0046385423082ed091202547198e1903de38bc1d88e31136138be4d78e2f16b22d949ed8b569c3311846bc8e150906008c1fd802d003a053c32782ed0912021415c8095019e38cc1e983cd1c6e24341d88e19067a38e61dc8a329c6f0ac44a781af1c5a0ed45118a2f1462286c50f85bd8b7a13cc89d918f285138664d889570772292452a8a57149a13cc38d85e1231a50a20d7cb59143a2d6c5b38e190b1606bc0d98f7c9c6750c42eb4e318772292452a93db148d38be1da8a23145e4f6c5104e2d876a2892715d3bb1d5d216e425885a9c4b07d49ed4e199c322d52711c4e5242d388697c8e1fa31e1d0270ccb5916ba4be4428c5e12692214270ac2b9010a0cb4709848300460fec70a8e17894213a495d4e15865a384c04280952575384e27084c50dd9384618294492705383e2a98518881f103c0c74e0d86560bb2705c5c91c1345ec3a24e07a6a21982702c68b1911380621b861a8cc7179c34e86629bff1a340614dfd9176279a6fdd1af0e7e1c7c5c44df9824a279a6c2c41522f135e61d68d5e9adf10ec31e4d6b864a0bb26afd14b0afd357634691c493e71dec90f49df945a0ed45b149d7a63e1a344e9c87911861d524e8cb5d16ca2d5c2f0871f261d06de5ad8a1d16ae258c0db89ca939f28c41da8b66939322ac91349c590fe21f24d8c3b90762292a4d7ca25076a2d6a4d1c3b11859267e1338612933b22a48d74995a61646e24c8d3510c0926362f0866110fa21a420a860892eb25d4330887d115621a43a28605175525d65dd8ba717721c6c8a4496d907221ec28886f30cc125a613382ec92bb2d741da8a2692af255c1dc83b11489255e50f83b516a9253e51588e3876a2d8246cc8e311b125162a58c569287152c62d493b907e279a49acbbb176e2ebc5c184d5232d24960ee822092370c9c17649178d3a4652487c30711d5238e1dc83b111c524361d883b914a1237e18386ce8b7b150c46f85bd0b864f1c2878f7c91bf)) (q (ReplayFast.packedGroup 6 0x1c045b589af036e38945538e59076a16f450d4917835e245c64bc85f075d245e94981af0eca318c0d3802d090638bc4ab802d090613148b88461122e26c42309171005a120c26289170762319e1dc8e4d14aa387c5244917935e245c71941b7836e2d9a48bc6471c8a158c48b4c63865a0b9c1748e1305ca120c380802d075e079c0d34b6b89121ba417449f9865e27e418586ec8ecb02140d7847708e61d945b58c630346069446c832f05ce0ba404d82570061318e239832d05d212241df88eb26352dae23981af010a0f4c1e883c311b227e6197936d019d270e2628e3a937b12e42e949a38e6218f24ccce4b154d25a624184b90941253e06583d89193171c8bd873e8d4f163c64b45f3884a17ca2b6c4d50b9111c64269326884f027478241af835e35e415884610ada11c44a78999119225a4213899f07622654605442792d223244cc894f0ada0ac423083cf084e0ec460086a71785267e1d88c0692d323244cc894f0ada0ae41588e0726b202740638461137a2dac97e8969263e319a4b4c46125fa270c668871b1d6e150c1088e92919326644a782b9013a031c158846107863a344cf8969013a0ac44d189f918c6232498f8ecf18dd318e64185e125fa21f44348d6a93f30ac463f8c7525fa2204429912d18b9268e6348c6d1dea318a4cfc09d018e3a344fc809d08c2267c5b592fd19a24c7c6788553041e268a668cced1d3a344a4cfc09d133e334438d931f10fa21ec45588931d7e466c6644cd199b233442f085530cc221f444088ab1076218439f86f12665267e6728cd51d0233324ccc94f0ada0ae404e80c71332267c1d892931811267e23083c325263a3464a8c9118d6232463b4999884e267c4a7856d05720ac42308999137a2dac729931f07624bf461c4c67876230f24e1c3b1189d26f61d88c23183e3bd4613499985720ac42308e1513322dac33085e1076230ea4cfc94f0572027415883c312d2267a4d1c4f3013a4c240e4811f0326144c8c892f8933f4a4c230899f16d619842f08d11263e34524cfd29308c2335c6718ef519cd0d6e19e835a929f15b44e189bd129e15b44e189bd05720274063808508c2319c7038e17134608440e4899f0bad385e74e8e7e98cf15b44e189d1137b0ae404e80c707863a344de8c8b18ce323c9078c72937b02744b489bc93f302744b449bd813a26f470b8e3713f13a4e04281c9133e1762213c2bb013a109c063c023018d38de04e8461041e07240c992f9109e22ac2aa91ae93f327e47468cfa9c2f13cc78249bd813a26f46698ce11d1a1c6c66585530e7e22a475088670de635ae30282471ad5270e2b689c31c2e38dc9498c8c9c6f0ae471b9293137d39fe1d88c4a9c6f13cc04e8461252627d46918e8d1c6e33e270bd29319bd270e70a83c3137f0ec462444719af206bc2b682b9013a0ac423093591cfe11c470b89bf13863a4c77c8f0707623002783c2b10bc219841d8887d110221a44298f0717fe13944c0840d0c053c1e8968bfa9df31c6c04e84610aaa3ada77bc4e50ba53ade2798eb69d273a4c1d88c0a9d2711845b58e53876219842f08c3c9387385c94989c31ca60ec46044e5388c22dac72992fd2526191c6834e378b16391c427884d107621742a88ef893870ec462849bf8572385c7499359137e270c71b83b117f938de38d8e37056211841d88c1d183e154c2f0930e9c2f3a4c1968e171c26008c24149c39386385c748c3b1184d26fe94989bf1c2e26661d88c2488e335e40d782b91d26027473f856d1d2211c44cc8e17129d11c69ac809d08c213cc77b8e2309ca11c44c085d3081a150c288842b106e015c42581cb03264be277bc4f3013a118477b8f070e36155475b4f07813a33ec782c5531d421d1277bc4f32526118467c8d230b1650a4427884d1076217477b8ef98b8e144c0f7811f26113bde2a28cbe9d230ae4749856d137a385c4e8c3b11841267e25c84e71d2115b69ac856c884f109c4c084b9090610244cf456d85720ac4230856d1c0e274477b8ef910f62dac4498b6f16ea3afc5bc4ef98cc217845d6931f17513bde5c68b93172e3bd698f8ecf9d7e3b26438889096d713cc04e808508c221f4440883b10a64be40c981cb023e145c20689810972120c0118b6a9d7f1a349ad86d91d3f103426689809c431c9c3aa49d1813a11845c88b7317764a4c5dc89d10e364f940c98e209d1b021410b944b0392175c0cd91f29c0f381c7454e5d8e421d02353c5e10e421a9c3304e078572027404284c50906008c1fd8981075a2dae0e480f710a3080c067456d857202741588461252639fc746856d16de2dac5bc8b770bc2198443e887910d2230c4288b6d09ca26044b6c40d286921462c591b68adb4a4c230856d09ca26042e9840d0a8625b472e88a9235e381c5d5456da52602742308ebf09e6214474f8e9d17321784330888110a615b4762c59716f93a7e5d68ba30bc2198443e888110763a7a428cbab178221445d04ebfa52611845c68b9517162e5c740c5e10aa63a043304e93813a0214262848300460fec4c084e9019e066c0f081c89d1b2e9c5c88b731d1a3a4a73fce2f07a60eb473f8ebd841a072275bc743115220e4426851325f2047c0c981ca818f031c2414ea58812120a4e8cb9113a22dca213c085083e109c018819d025e072a750c8a91162) (q (ReplayFast.packedGroup 6 0x192c33f92930d7128065028a008d732a9c10581b31c7638bc1e180c709060fec74586b919ae28161d883b9140938561dc8e1499af19fc3a7870107a64e8c27491ba954f06cc1e1820b0366385c2f08e3b0cfe1ad4063808508c239fc24183fb1d6e1a2435c865b19ae21f445583d3019e13a48dd8aa7144a154c55391b91cc53ade0d98e8b8cfe3a2a73fc1b31c5f19fc7174a0199ae280271dc67f0416031c0428f2907a638bc1974e178d6a11845cc8bab171a2e942a9871d09b22dfa0d9c67f036533e61db83b9142526fe1d88ae090d30ec456c466396be0ecc55b41b7841e07320d9d2930366198c43481b709ca26fc67c869f1c2d33e6272890d13a308442eb49bf94562ae434f8f12836f082c0d9866310d2139467c89d109ca06dc5dc8a9f0d3e26fa0dbc4e508c21c6c0db809d0ba6150c75b49d1972229ec34f89d099f32eec550869f1cfd21a6331820b1d0211847968f3f10d23d5471d8cf89eab387c7a9486990d23cfa7a9c3b716313cfe58683b717213cb65dd83b7166d38ee70f899d876e2cd2434cbb91c3e2e72331c64f0c96082c43484e5036638ec33185d7076208444ce8a049c230ec47aa46639c7621a40d9820b22e2118427285d70ba6150c47384c50cc628bc79f8abc8cc73cb43318f5291cf031c0428483242e0074074874f28aa027c38083af040a3842331c71b0dda46bc454874f109a21ec33187010df61bf497c8193075e0ac411883e511ce4bf431e93b29ea72ac4511821707662d62796cabf1462085c7964f3f8766085c5b24e3b90d2082c2728e3b098a485c04e81b6835f06bc0db809d13020bac793c3fb1c31198e2f384f3109a21ec44e92f91e4e198a79ccf3916b5388e34e87230ea521a69ac820b08c23a0479f88691ea63d8c7b38f7d09e63dfc1db8e229eff178442983b7077a2b4419e87270df13df61db8b109ecf0edc5934f6388c21c6c7b18f6709e6387c1db8f7d0a922bea7bec5e1077a2b247bcc33d12a53d9e7b38f69876e2c227b3c5530e363d9678b87429ec73d8470f83b716293d861db8b0a9ea721a42308f53172a2e84723858b10a60ef446291a916a13d4e2308f531ec6387c55985551ec13d8e5c58ab10aa63d862f091af1152219c43d8605059e4bf27a9c461171a387c5cc48699ea621a47ab4f5f876e2cf2434c4611eb221a47adc3b7163d21a61db8869225a2c1a7acc3b716513d5e1db8b129ea72eb45d18f5310d321a44274f53972e11848968b889e7f3a0410584611e623d4c79f4f55876e2b9279fcf371e7e2d9470f8b5a9ea73d441d883b715b6387c5724f5187623d361db8ad89e7f3ce470f8f3b87662af279cc3b315653cde5ac83b315613cc67988f3587620edc5734f31957e3cb61d98b669e5306dc0d794249d0306dc0d78329284906ce79481b31d0139f62308b0d1cfa2c62794c1a9036d3c9e1588f2c83670ee40d9499d89ca26742eb83e51c25388e5888e4716392676241801d1c46512c04f41b38352082c230899d036e0eec1ef8abf0366394c3228ab6933b06a40db8f2907762afc20a8555133906ce1dd8ab1110206cc42985431dee3c9a796c1931e570cec1d74f29835206dc1dd935915693c9e5588e471565082e33f820a943f2ab41dd8a1e9e4b0ecc5b24f1b87662d72633cc6710d93c1e2c787529d3b0eec51447658776289a105c20b0eca3c1c48b83c31d3a2802783cf0704153bd62ef871d2291389619e872b0fed082e712820b0eca245c77a4e418bce1a747004e2587721d941058e2486472184423883f0e4a13c42c78e4084174d6410583230eca245c78d4f1f95ca0edc5b24f1b9e360edc9498a169e374a4c5174f0b876e2ee2477c3b1144d082e19187651e16082c48b8e1684170c8c23980851e363c7c27285d3122e150c78c84e50bae2934477820a9e3f3c2c1918765122e3c7c1db8a0d0aa63c6278fc9171c293c761db8adc9e370ec47854f198e8a3c5e4548f1590ce50da785c3231e16245c5154f1387662d82785c3231e2a13942e985431e2611847854f15922e3c4c2308a250aa63c2a789c917144d3c2e78594369e230ecc55a4f0b90ca21ac43888af25fa0ac43d191af14613af60498ebc8417512c1054f0986661bb2105c20b1e110c8e3b283b90645393627285d68647381c72685e108e611841dd8cd70e9e1bfc2bf81a30646196c43e886990d250da191c08511fe0c8c34486ed09d23c261df80ce866b0cd492b4a1d8e5e1d8a502c3b71409280650083b314393c1e3b283b90786335a77cc71d0e813bd67228a1e9d9f2bc41db8b729d7f0edc50b4e9d876e0ec45024e93843a1752746c54914113a061dc8e069cb3101ca294e538bce1a7432d4e4d87762ad266bc3b519ad392e1db8af09c8b0edc5034e37876238ce1db8ad49c4b0eec5564e17876e284a70ac3b7141d381e1dd8ab89af30edc5704d6b87662ae266bc3bb155533562788a4699a30ec45124c67907e14624ced35f1339318e1dc8a5e96d70ec452749f98a1206942bf49c399de151465949b1869e4dca48bc1a11abd1d960d787a3036d16f613382e6836f06bc3b280c7010a06dc27285d703c2270c4fc41b7835e1d946318957035e245c3b283d32526318c23081b70762319c4d841b78eca245c0658483005a00740a783fb07a64a4c0d78c6308c207840f383cd075e) (ReplayFast.packedGroup 6 0x21f441d89710aa2144a4b8ce3712e124d67c3820b0a2620f441b8879227a25d479a420b9906082c63d41b7a2ce06dc49a43918e1a1c141c88202a35711dc7e75197827602640e55195957e258c557497196f22dcc1058b7084070684827820303da25c28c6c1a10b06460c239917b83da16da4b8c58112db123c0e445ad87861c443a7867f266a469c2d6897112da0ec48cd496da66a1c443a791a70b5a25c478e83b1076e2b848c684d512da465c56b49718cfe25c47f151358aa210540a949719e3625c41d98ab9232a1354556896d232e2aba4b8cb6122f613544b689710a962d5a2d6c7110e9e068489a91630e1a160c8c18085091e161c2d683d1039251e410680cea3370edc571518d95c2463456a51978a9625c6436886710c2224c4b8519595722ac427990bd156946461d98aeea31f1354a39518d95b245e456e517d89aa50bc73a517b96c22d645ae8b5522f315448b8c41509e628128b1d13520263e0c1d78021060a0f4c75e80cea26b16ac2398580a233130c2d85113983e0ecc585511198220ecc57e5103898a396424150d9a5f2511432d50d78a2e3a24a1a5057a0ae4eb2869d3351e213c761d88f1ca1a30ec4557496d92da392a788d0d107623c42868cf1d16b9433e6bc88e6a19b0ec45584f4d9e9a2d6285fcd7916c142f62a88aa6a1770ec479b4e339c662d52120cf83075e00ac017850b048142b6744860aa1530d248ba839d22d525c636c89710b8941ce1a4839920e5429e39484f12811427684e8c50a14b0ecc851cb3d12c62c1284ec9631831426e38f9304a13310348e149718d12161c50e491392260ecc4b8509587120d82849c3490f85420e1cb8882930b26141d98926a1030d241ce93209f531a347d4507b8b161c6c2a9933ca0f3103424c5075963a0ecc6184c2587663092839d17506bd418e57b83b3181541861d98b0c9097165c425856ea0bb30b41d98b18a0b7312c1d98b3697fb2ff41d98aea981b30341d98af8a0af213c41d8152a0ab163c733504fa26a0eba826c8591121412e3458cf6a09302ec2db50478d1a1c9c3a9503b83261e8a81cc343068240de9428128a06b089c3b487e705653cae1588f2aa06713cc9f45031a73a1d02817ce1116c940ae71b8e179c2e2d52814c33d0e420dba813c55717fd409638e8bb4a04340845d0855116ed40862ab855516d9407e90f91a917c9407625e84730931405e03f8085016603049f54fff8b5e43f262acc550aa2155c7ff50018042091415f80ce98ab31542aa9000a02b083c0e393470315315662a854f18ed404e04080271f05401e47f9005876624ba800c54719513ffe2a58c5e9ffb2eec2c58b909fef155c2a58b869feb2e542a68b7a88e348cc2c484709fe3130c2628a1c9fdf1c8438f8b4290b70ecc55445718b8a216c2b84fed955e0ecc5ab4feb972216245c14fe99fce2e5c2c48b889fcf163c2c58b7a9fcb2e1490f8bbe9fc72aec1d98b629fab3f3c0188fd3833a3e0a7e8cb1124662c127e7c35106a600c27e5c08100fe072a7e4c7210e3e2f124b4c969093d3f1e25c84829f8b127c07684ec9f870bf41624fc18d1a4a1a7ddc3b716393ede2c4847122593ed614f86129f670edc5874faf8b1e30327d6c4ef0a3d3ea69cd92269f4f1a4c36c4f998cfa4d627cbc4d51c36489a7cac3b115c525d6105921f12ea32e27c9c68d10052b6e1db83b115b53e3e0c985729cfb1c943aa4e4b8abe3e4a4bac68d0cb61bbc3aa41b799c206da490c11f0f4707bc0e341b792ea3d4c72583b71af224840db81a10f4611cc8c383c1270506de1db8b371af211847c78b35252639f4247811f036d35be39881a10f4611dc239857f0462237c3848d6e9f1f0edc5788b0d1c3e2cda4bacf8f12e9381e21b88d092eb381c245897525262672703c9751c0e147c2af899c9c0f1c141db8d7910462cd2670c3c31af125d67b18f531f2a35e41e18975081a33841db8f9699c32c346698ce10aae381c8d7497592ea3d4a5fbc71b0e422fda4bac9750a4a0ee41db813f142525d63828503090613143b183b7161a25d459b4f979666483c59b4f958d064b72027c04f013d35e61d88d789f2704fc2934f9193022432703d4a3115133e667c8e0714553e3e13d8cf89f1b0edc57c46a78b161a9a5b2cf3b16c93e2e2cb858b19513a7674e8ab694630eec5184f87975a082c5d24f85827e149278dcf1b15693e0e1d78f81860a0b127bfc3b715bd3d9e2ab88eb0c093d8ea5680c69eab165c6504a2f87be28ba794c8750c353ade2068e809ca70edc50848eba28e1cfa35cc0e1297106ce38a8e68818f06cc0638b730d72392a063c64f018d082e34e8e5323a24f0a0d7c3b715ed031e0d783c3018e13141df88ea818f082c06380851cfe12e42748e8b877e4aea73fc67f1e1138ee1db8af49c5f13dc57446b58d024c6a0d7c1b31c5e06bc7458c090c9606cc1e78bc30d6a300c2f38721180238ec9ff8ad4835f192c73f84e5036638bc745867f076e06bc56a4e8b876238ba73fc1b31c5e082c73f4e81a75650d273fc46107622ff46058c0917fe1c6c5fd84d98a9a1362717c1b316aa1ae470bc3b315591ae63408e80836706cc71d86b90786239c6bc81b307861ae471d8cd78762239e7898ab88d73082c35c84e5036619fc71d85d71c5e239a553c415140b50dca03886c8d73)))) (q (q (ReplayFast.packedGroup 6 0x31c7088f3a802b463c8548f1f0aa6424c99a8015079e465c2a9892f1fde2d5c5ac84d908c219fc12781930491093e2c484712132415a124d2bd0e0219fc1d78f8307a6006c0178ebd270613842158498802b0f3c2a98015076e2b5c570871f181a0d647f340158aa62aac4968b6116c63fbc5ab8b5909e2162426c8fe70e7e119423382cf049e092416988a9115e229c426887b0eea0cdc2b789350dbe14fc34884db0029463e8548f1f21260f3c2a9918f232f0edc56b8ae115821c7c27885e11ef1463e1e78b611fde2d5c2f084f10e7e458e454889d0676412a78fd093018e3c7a8a3c71f229142a6849902aa0e70ec470b504b8342458a7f3c73f1fa7451c9fe4d6f90ce20e49fe8d6f0a253ebe1d98b04981b154c3a188a91072279c28984f318192b361d98acc9e73435c289840d107a126c43c846125f916b60d0850122c6160c2f991aa818f3ebc2d680c7266a2c5473685ad018e4cd46648f3920e632841e181931ec233c27d7c0c7266a16b479c8b15034241cc736c3b7173138fe58a83b31851332ea0288908b5b031c2d68b1919960edc5ce4ccb8b5a031c71f9073194a064c0d08ccb07863d8467d4e3f8b5a031c82e49a3876e2e7a2d6c9a31e720f0c1de80c726d6469c7d785e11ed216b45598b7d173e3f4c2cb868d059e38fc73645ad876e2bec56485ad16353f4e5be85971cda22fc433864913d22e6a7b4cf6917153ebe58f83b717453d8639284f70b2e4e543ab4f39818e469c56d4ec980563f4a2d6c72509ee165c2d64adb95b63ce2736cb471746411c5cf4c99834211dc8cb8fce934706842f080c719320ef41e1907326d6463427787090e1a461c80983af1f060f041df82b10462008406784730fa2161c26584c713463924764893517da32ac5d18b3b10f93926724904b19fd326664c80c715b538fe8e889349933068406390a91e712f7e3248cdc96770cf4396887e9643064c0e346e7904e11a22d6c33d2375082e2a8918e818f031c1de85ad266a082c8d3875917be1b9c3538997041e1d5c45f8839109a2cec1db8b2315fa2b2c27b833d113a179c3248b2096772dfc9198193038e047c09f89e716dd265e7b08b8c8dcf4cd406383bd17be16b438881a1231a1d3c27787050a020e94107874b07ce07240e385430dce123c08f87d10b0e1d5c45f88c51072218428985c509aa31fa3accb29076e2eb21c8c9970ead082e64c91a70b5a031c1de820b1e5a162c10791a3117e21341c883b716022b3439284f7067a22742ef864916550e465c192330326467c8cd420ba6d6082c64c91a70b5a16bc06383bd1676162c1d287591c7e0edc1c84e3f9f5e1d5c46187751cda2aec16786491c7d39b63468e6c8eb3162c2f083bd23860edc3ac8b03159e3f9c39284f7067a4f8a3acc68d236a1d628e1c58b077a3ebc7b987568723192405a8391220146ee9f190469ee748449fe4b3b841632648d385ad0b5e031c8dd8b3b10461c1479a4b3ba6d62cec2f083bd041e472c8e183b706ae0d647b951c397122de42a291c2a3970e941f3829f20dd470e8c78b789ee72c1c57b8ad313ce13dc3968f72a37716247f483b7160d468e90f91a917c13f9e90f91a917c532662d6820b234e3cfc64c936b1f652f7690f91a917b932668d18fe70d1a32648dac8c30eea39b27d9cfb317253f9e7f283b71fcd468e58989c5876e2e5a105c0c70b5a06848c684ef0e121c342809013075e3e0c01083c104620ac40d09073077a461c9b5938308e61f442c392b9098e268c4e28e3f23360edc5808acd04162cac392833d117e177c44e519b97062dcc4b1c9cb1242258a71fcec90d1a1a7471f83b716593b2649a91d10eb1271659d89c51e592cee5df83b7167527162f08ec9076e2cc4569872b0d160cf44e289349d932afc5da868b05963b2449a501da62a19727c3c3b31e9935be08f824706c9274e78e8ab4932322fc3ac49758b163e1a165c5e10db60b2c16989911269031e6b7819326d6031c8d38975203a274a868c3b11fc540768d383b3219a40748684c99a43e3e1c64c49d393a63a6e8cd8b6293a7274c8d18ad715b23a6c57051a393a6434c1db8fed11ce3a6e39292330d1a3a6a869c3b716b1407691988531e57231490f4e4b8b16163c64d4d6f9ade469c8694bdf8e4a1c9c5ef4d6f818e4dac3888d6f0b5a031c4ba8e4b26d60ec47954fe58b1649b2795d19b1af2274c2f0868d0eb222fc460887b126a0ac41d7833b076e2b0456b8ad90e4e13dc43f4e4ba34e4dac3888fe91e560d3c39982411c96239c206943510ca44f47f28f878d1a1d62795d1a71fd24dac4738f8707663caa7d7c7250e4e2d0a795c5e115622aa455d8f2b155d3e1e2f08b59167e2d8c5ab8f2b8e4e46a434684f7117e21ec44e8f2b126925d68d389749e6b04fc2af85209adf0d3c3998393075e45d412083cb046204fc8d18339070a071c0b482ae98f70d2478849d38b163eba4bac5ad1e6125c64e989358bc219721c8c69d2401082e90f8b0322162bfa0dbd3dd1f05031e0d085ad266a4634382870d0a02141c7c183af003608c421580c703da16dc827901d07260e441c2816d02ce071a063c1a10b5a46343868f830a02469c75e83af0562008427793350b0211840638d6f08e60fdc2769431038e047c0db8971126a154410549718342160408f846125fa) (q (ReplayFast.packedGroup 6 0x213409f8b2124653d7e27b91af115222c441c884d26be218428992330832171c0808129104249ea78ad2bd15752f06085827b049e1f0c5e0813f041e071c0c98f150b1637fc7858f579e2e2e1278ac20f027e071c0c983c31e2e2e22728c2b110f624d25e0c10b041e09ec0d7824f0f863c2c2c58dff0e3627cc5c24b8f83264c12085c24f02161f0c473c54d1fd9042e3e1810b11cd1efe38d933c8ee33c545aa410b84f6093c3e18b8f079e0da42f085651fd23cc438d8fed09ee06a47b0921f032622fc4608f83113a2114111810b0a7e1dc43df8194971f09ec12787c3171e2f046fdcaaf1552162489d8f171162064c43091a10b8d2f0638a8fef07662d5c2c492bd0ef22d8a5c7c27b0aca093c3e181a9035e385c1a18fef076627cc5ab46dd8dba1812490cd5d238a3ecc34e8647171d1dee95e8b9284f709ec12787c3018e1dec0db892117822f742a68f8c97bb1c6c1db89f315f12f0606387c3049e09ec3bd81b712423d5c1e1827a92433fd41e18fe9172e2e444908fc1295a2e4a490c8c1115637ea3bdc27b049e1f0c4e981af12421dec1de8f3f178217841db89cb95d62b1c57c84f108c91dee7f483bd17821c6c3bd8bdc9243093c0d787c303420ebc49089cb076e26b24e5c3b713962c0490f8e511181272e15881a105a70b4c8d7492183420ac42ab871b23361d0c169c8a9114e21ec89e92fd236e11842c3858084f7093c4e5871b04f606dc1698fe515f2153499e427b9396248413d4bc18a9a154c6294921849e0edc49089ad8a9a154c57449218e360ec44f98ad685a70edc13dc7c304f60b4c3e18f370ea2093c3e181a117822abc556854d135a24848ca4bc183420ecc7f6896316a9272e16981af0f8606dc434d03b10d10b4e0d787c304f706dc79b424f9ece0ef413d8243018e1f0c16989cb0326093c7b08b869397162c1d782b1203e23045e083b7166a2b4458285e109ee272a5e0cbb916a2178482394ad17790b4e7b380c70f862f02127c2d30aca13dc1274bc187863d7c5e04f67818e1f0c7088f2d818e2d9213dc243018e1f0c0db8fd3162106de0d087150a0209ec8c6875f036d3c5e2a6909a98333ebc60c4bd184b209a401844d98e3606848ba8365023e1d0c45488a7107244f42899057236d06be12189d309b206bc5e88f17077a3cb42a985e11e4a0edc8bc8b969e4b2c4c2798c3a9e2f2f444e981af1e5a274c8c684ef217930ee55f846515a52f4684184d892eb24bc8a441af89b2274c84181af16f124be123916e89b3090c4e98f3120c6136482d90630aa630941238ebc89b3416c2a984d907662b4c3d1cf17227513662f08bd30e4246441238f668487031c99a8243164e13641a48baa89b34cd40638243164e136461d9083175513661d98b268487031c1218b1d17a21362121cbd1018e24bc4e98f2504862af459a85e1018e2cf43d18b1109e6162c4ba49cb867a1c9c43f4975877a2b4419e872727c646a23d1c0c703422cf48518b05023e1e8c4e54243925e2f444e98243069e1c0419d870d018e3de41db80c717722d442f08727231a2e54279887f118225d495e8bbc9e170e8499c42439e4a24bc5e880c713a6090c1de80c71ef20edc0638b51172a162c8d488bf107244d2121cf791e1617841db81a1075e08c47c19175202606841de8b51075e090c15883c1230e400423985830fa21bfc2c392bd208e2ef27bcc3b717813c960638bd11e4a3de284ec9d320eb1c348c64f25818e2f447088f2497a309240638bd120e9426633f84a097a309243ea8bd0984b0e248b54bd1869224bc4e980c721322f4459e8b1115a242740c9917523212f4606389d3125e30941d98bd0984b42641a4919722ea064c9d38c25213b162c8199225235142661a481a122ea0d9408f90a5213924be0638af5125e092484c50478d1a411c8e8865ca2c745d48b75099818e4e9282bc58709de460a4e9d335002a274c58a8e6d069238fe84193351c7d274e1e189d29bfb0edc5bf4b0b876e2dba4e9d163002a4cd48c78dfd13a64cd41e78553159644ec4548839109a415c585909915f9415e1a481a122ea415c57e4dfda2c64cd400a918f1bfa0ecc8cf51a387622d228cfc3b716b937f61d99335079e0d242a98bc90e4237f460f9301109e465c8ba8193246630428cbc349232304f41b24dfd8692154c0d0917518220d9408f8dfca31f46446005163802a031c99a90a9964e42a45d5c3b7175542a61a49083266a031c59383b3187542661a489e72466047c0c9917506c9415e1b2811f13cd40de49a86d90db603943f248fd95c22b6456085e109e611921a1c55315622ae448088fd155213cc2f08721227622a441c889d02a6144c1a083430826106481b503b8766434a7e9c3b717293de67088abc9e7720243c446dd90d61b72671d2bd19c50b3e0a3826906c90b2e165889310ce21ec9fe82cf12693c7e1d98e329d7b3f4c3a24c0d81ca1b5c17a87ee925f0edc5bb401587860052496cb1d09b30edc5d04467876e2db2232c7211ef10b4e1db8b04849f093c2f0899c849f0edc7e88ad11676213a124c349210500568498adb002a0ec484990a9002a09241e78fef049e154c1d98ab115522abc89d8589181a22a4458811f109a2184919903b0b8d093e1d8855311ce0f3c7f785e107662aa4557913b09e2458a124c0152126) (ReplayFast.packedGroup 6 0x31240dd8c42828f001c0a340c7a096031c1e18f36818f0f0c8258717037e244c06341bf8e5e1cd466f8ce31622336c0ddc68b0595031e00a90131d92412c38b80c700464e7c0a3c7170e1e066c8259013002a0f44478810b0e2e051c0de85d70b4e3a9494e81ae8047066c382850b004647ac20381b787a206be085849b037e024c2eb85a7019d042e27384df019d031e38b82410e5e4e7a00ac015266a031c58a810b069239b2085c015018e4cd458a8e6d002a38fc063c015018e4cd40858d0d035e153465741afa66a00540858b23035e005499a810b036e2c8c1a481bb276906de99a80c7002a042c68689d31a1e31f40db9335018e00540858d0d13a6343c63e8b23035e0d2426c41b7a0f6334a0d7c3b7174d042e99a81af036e0d2419d870d02160054169824307860d0c4cb8759125a1c6c353874309ee22a4453884d10f6227489e83232259090e00a9335036e1c340d782d302160f0c1a487590d4e162c4cb833b048624b4278871b0e86387c45488a710f6227489e83238cb2195480e41b791f24cd419181af036e042c00a893b0a9a24b249dc997125a1c7c1e18589267a1d62496cdfd15f90c8e00a93350646042c4e9858b11f21d6435387be91f3420c0d74323a66a0054085858b13a6068419187590e3623e41db89f315f923e65b7896316fd0c8e0d09163035f005499a8c7b035d090e5858aee835f005499a8f11048606ba159c14b212906be0d7810b002a4cd4159832322260ecc577907b16510ace99a801505663c42121c1b70216005499a814b06ca45d40c982428b1715542a68c568647300461e907b183d0ace0d7810b002a4cd488882b30a9a2bbc26c8b288567005499a91110766153460084d9187906be0d79335002a31ea0d7d335002a3c7400a93351e3606bc4e94243a2263c5c888410ba66a005406390a8802b00541a4810b04863d4c5ce42438646162c159824302160edc58f8f93295a2c6a191c3230b17042c00a834907862b6a159c0c7021600541a4892c8487162c12189d3021600541a7833b056617841db8aed15922c2458f872109e62274473c8a9244d162e4e98323821600541a4870115662e8c5e092bd1345042e00a870d0646042c1a1c5432645042e00a810b0b16239c47c834f12762fdc1a1493b821633842c548f98e1a33848c648e78b16042c063899c8b170c8c08580150692031c5dc8ab90b160ecc5b0834917220d3c5a68721170604fc1078b8f038d162e00a9075021600541a48ab907863c4a191c10b002a0d2412183230aa63b3a191c015069e090c08589d317ee0c8c1598343876e2c3459b858b26790c8e00a834f0486042c4e9834917760acc7fe933f11f10ace84e80148217042c00a834f06921c3419182d307860d0c1db88e70aae17841598b0709ee30ea473caf9162615345ee477b9e4a2bda1a1c01506921c3419182d307863fa41a1834f02163fbc2f0833b018e1dec7fb933d1fde35e45c4477b9fd23fbc7fa933d172d16b61078f0a86870054386832305a6042c1a783490e020cec4e985571fd20d0c55f8dff1e290d0e2f083430b5a2f0495e877a90d313cc4a9477b9fde3d5c5ba8b85032613cc10781c70df2047c49d45ad9fde2e245bc84f112a50d0e5cb8bc10ef50c8e19185ad0216178400a834f069221a2191c01506920d3c08585ad06460d0c7f785e1067640ec4738fed09ee254a434c869076e155c7b3434395622abc2a68dfa86470c8c2d6810b0bc200541a7834910d20edc4d68f668647274c2d6810b0bc200541a78349067606a42ab8e171e620d0c7f7903b076613cc5ab83230df116b600a909d0e1a463456893f5076e0ec448185ac95a30054386918d002a0d2484e93f5200e16b243fc68d09aa4602085c2430bc200541a7833b0e1a031c08582d31e5a2b445828b110e5a13dc43f884f17da3f42796c0c7002a0cec1a4834f0bc2090c085870d05a60edc5a88b870e5a2e546bcc4f710fe213c9198bed832604fc91542d387864632085c0c71c2200541a48f2c802b042c00a8f5317da042c1698d79036e00541de85e1076e2bec5848ac909ee11942a1813f074240525f6c0150216031c7dd42558bee0952169c01502163d4c16980c718a90b4e1698243002a042c5f6871b0e860d541db8f6919f62bea5f6c9d3002a042c7ad42d393a635e48c684ef0486042c0d083bd075e0ac42f0801508ca0b4c5f64015821600545ce90830216417400ac01502161f0c5598d79041e2f047858b9e9af3042c3e18ada99f7165c99f424f881a3eb200ac015049e042c3e182e38a9e2df200ac10b05c62e7467d81af00290b8e08582e31af206ec1e18ba28377052c0dd4d7985c6042c0d78ada8fcf44cc36ec41d0a490b8e2f0824f0216274c5d18b1f076630cc8b782470db9093e08580c7049e2e8213dd2230a7d093e12181af82960b8a085c24f0aae09ec12782b3035e042c6bc83b707862cda0d7c27b049e06bc159c58b0f7d09462f0865b25fa0be4814822d05661f9c3ed8769203209444f441af835e042c13d824f0f8604fc7bc820f038e064c1db83c31e2e2c1a7bcc5e1076e3d9c1e78f309ecf3d8427b846507622b027b0c3b115ad3d7e7858b7497831a34165410b82161f0c0638ff68217042c13d824f0f862f042b281a917063fac1e18bbb041e46bc7af88a916e6))) (q (ReplayFast.packedGroup 6 0xedc5c98d5d172d0b4e2f082d315e63e4c3bd42d3876e0d0c5ba41b787860082063c39526710316841802081332c3c6ae8b12804300841a490cf013200841a783490676008c0db80c5076217841d98ab1155213cc06340c580421c340628014836f0264010834f06920cec3868023002a06dc062c50b018906de32c90d309e60edc2f08b3f018f1c844a9409989b2008616980210b16433a010c09905a6008c0db80c70a2a00542c58021219a1394798871b0e8619fc454933f1072161c0a98f6320f114561d980c785a606dc01080c700460b4c04c858b1e621c6c3a183b70ee222a20dbc2d30b1640aa04cc2d30046162c0db90cf079e162c1e9904b2026178428a86f907663d9c04c80148df317841d989cb156114561e7904b0a2a196647e8aaa8a2b0f4c8259013002a0edc04cd007013106de169858b0a2a412c16980230b16178432c8aeb036e2ab232cc2d30b163c7a04cd2bd0cfe1bec1e880988b171c5c95e45159c6e2dca1a1cbc116f10b4e16987c3068641cc66b83b1076645c455841b7836e11941e78ac28687008c16987c3068642fc06383b722e22d621a1cb55180a2b541268ebc85a71f0c011904b05a6434474d42d386860b4c1d88d6a868742fc169cd5d1e6108e65e8835e84673d740e44023804608cc1a783490e020cec38680150b16085c3a785151c760f0c2fc899d002a085c2f0823906863df416987f70df220dc4298513023e07340e3849503264fcc34f45f9834225b42c1451596ee2ee45c38b510bc214522c5c349205d03161a7870d002a06848c185830b4a02141ec80c5193110669358194846708cc20c8349219d106620c8233875608ca20cc701002a4af41a78349067613642fc865922e217842c583b715f22b1c5878b1309e2106232cd2930cab1c340d08583091e4f922fcc015069e0d2419d870d0a1645c42f08f8715f21454563458b8bc22dec5a2851589e21cb48ea94368a17168c8c144d9869240aa20ccb3b0d1a230471044098d16380218ad22f09b906be4338e74828f105418a40c7a2e22b62011c023002a031c0a38217020606bc27285d703da16e4265801509ca39fa0d7c147035e2cd41db9083177106be0a3823908120b4c0d78aa718bd06be3929083035e1a3459c83b7177910260818b1121063f4a1a2c72504f61d4a11cccc7047232520a3d3af028e0c8e33f934f205d008633f801503420c8c0108f82828f4ea40a3939f27621a3460c8725035d051e9d2801503420ebc1588305028e169410291830fa2071c2778461023e4bf443e883b082a14521a1c7250e4e2f92191c1a1122e0ebc8c485a10b4a4e0a0ddc3cb079a051a063c015018e15940dd82170466066c165c88f0ac2090e2dc824189be176a119c015042e4a4c0e484950ac2176a0ddc0c703764dac9d082330e321cc482d824116662c0459584150b2e1a4c9af8990848313cc20a8511076620dc72a940484674e8427985650e2209040c9905b048608cc580424389e6105428883b3106e212c60a42338b2e1054718856e8377031c8b8936b227208cc38c873104861a340d78ae9037631620d7c597035e1d4c0c988bf1ca20eba121caf703763222119c5650e2209040c990630d1a06bc1658ae8835f1c942cb84f7272a1d4a063d36b018e040c1de8015035e3cfc10b839923920d7a0dfc0bb0b7106be2f081af158e2bac5898af9161e1c9c34684f1234e2ac459d88c10ea906be0d781bf193613c47d9839906c2047c20a90d6837f06ec5e08bde835f31a40dd864918c9040e1df83c1028d031e9b580c7037e0da41e583cd028e06bc83085e10766244448a8b1315f22c3c346872509e21d5445f883910f622742888513126a0ec420c8413020608cc1a2876a847313c455341bfa6d64a4c10181af07624dac0d783b3234e2ac20d7cc27184630845e08ad8818f4a4c06383cb079a2ff40a3d013002a06847c191890042033c23985a10fa1031e1018bfc8133139404c85a7019e024ca214099a6561d8a011c0c700460f0c3978e1080470f0c06381471c220edc01183b11205008e00a936b0e220f3c8098ec920960904011870f0bba066c1e883b7036e3e5412180990bfe26fc11181ae836f13cc71741af87622b0456f8ad716761a2c43e8895206d051e063904b1ea1031e0638147036e0f0c0d741b78df61cbc39a92bd17722af45d981bb177906be063814716ca412c00a8ec920261c449b582410326066c011870f07a217740db8ab9155a23fc55d84f30486026455b868b140a06bc86c41b7802a1c448098ec92096090401183d10e1e4dac80281b71fc506be2068461035d06de0cd80150e22412c809824301320ecc5b081bb16bd026600a819b021617e47ea8099036e169c9948ea5039a015c0d741b78ec6175c3629328828f0f0c38b92bd028e1cbc39a82d3036e27d449389fb037627aa0dbc2390336064c39a872f002a1c5c95e9013037e2bd459a8b39165e17843458a0521b2103423081b685a713cc27b8c5e837f1cd43978717257a06fa11cc7350e5e005438b92bd202645d47c183af06ca0f441e9875f00420ac408f810b0bae070c0df8af5166a13cc79c41bf876606fc6264147802a1c5c8258ec9202609040118147130a005438b90131d92412c120802307a20b3c387819b04863f5411c9190848747ac20481ae837f) (q (ReplayFast.packedGroup 6 0x19e45424935968a2a1c49a864f151128e61ca8b4e92eb1a145bb493593d221ac457922691db21dc46147ed8d26177c435887706271dd430188d1088a1b6216cc935114e44f416c86491506193c8858a8685b32a2416c8a81126a229c89e871b06261d5237ac32501110c4e3258a870d26190c54142d994962a2438d8935114e44f45c3875515121c6c5bd8a87141a0edc51286f5072a24d445387ff227a22bc3ba88a90fda219c47686890d1a1a6434d8693150a2a0c2fa866f056245ac12386050bca1d5c1de8a3906de0dc40ed88b506261b7c06c82d88deb1bd419d8974970f292c5bd8a87151224d4453913d115e22a44338325171e2e1c3468878971f1c6c123860527fa17745428aeb0d121d525bdca890e36191c54185df16f6091c8a44b7b926a22a44338b7b141a0ccca56808914b650dc5424b8781122a124f5c39513d52dee1db934f14492dde1358b4f14192d961268b51a2d628925a7c3b714492d168858b3ba42227a249ac9351502489c544864915061c8c2ef8a690c9e2a1c8858693086e3ca446049358c9a489c5444387870e4b4243cc5e110d621e449a86048cb739dc32d4b3380b22482160c2c105720052595c1dd010203dc8f9476b87da011c3b54b298382069a58ec1db0a5e244a58dc10103a2065a588c66b11bd2c3e2f7866e961b1abc3374b0b8abe456a40ec83910392c262fa8aea89f703fc27d853e960b13c429e48c98aa62322580c3a1031d2be69cc874095eb39ec30c8ea895e70cec3fb4935926a091c15882e695d719ec98848cd85ea233256cc09d25cd2b4634191bc84fb07b413e48cb81ae232a421c0d510852b26399839313e502c60ea80b0958f01f4a0147f580be1fd2561c1d312252af63ee878300de00141414ab380f24f42555c72f06161d8a554c43721d927ee34486d893eb1cbc4f9c5610e950d360b0834d06c116a62d485d693d7098c8b5421f843e27224e9c55d0a41272e51f83b5179927261e483c7019d27162ae8e92937f168c2eb49ad812238324d1c0b901761b3a4cec0c901961b3a4c8c07f010a127a4c2c081010a160a4b6c7b90efd18de31b870e90a340843d1c3b10f45159e7c58851199d0db61b6856692c723c437649538d6619ba101c555040524ee09f9422884310842818524925b020404183ae9243021449042d1925a42ac79e82d120c924b649682c905aa3cca496cf21059a417a493c5b70b010bf617e83010cdd2236020888c92430fec018491381fe055a488c32d05d906fe05b81be8da70c2c36949038a6e4f4247fd0771cad23f61a5834d006123e658e855115e923c605c80bb0da521a6030911490a3163c64e484b813a12723f3c13d06cd1e8e3bd8c090aa230c23bdc555204d1dc610885d88df331d42a38ca68cb30444089870e8cab083442845f9812207222b3c71d197513663a0922720490cae4e4928685971c4c99d410381220cac17440998042150c081809885671a348c04103802a085c2ea81ed0bb6137c1e185b90342040c0e487010fe102660108543002a026427282110bb502660108099056619543ea85f3076e17e2159c02101320b2c1e78655056613648a0871b0a86159a32ac0210a86026432a943b205d136626c83b70a9e2e1226cc3b71782136232ac2cb01320ace1a782b2859702643ea90cf004202643ea83cf0caa0b2c32c8549076e2e245e08b848cb319642a78c5c8cb317845e08b7918c209348a34655804202643ea902f0a8650ea2fcc54f160117ce2a78b828acf04fc75b852689b3153c5c44099813200842a180150a2a1c543a7813f042213642934515859615541d9820288cb0ec45b442cb8aaa153c57442058aaa153c62d42038a9e2fea062c5550a9e314a04cd093205e026400a80c5111e08440f682ca818b0054949865504050266849902f0042150c397932c8043005401080c50aba005438a874f042e176c2ea8491092a07b428f81c90a020f0c04c40c5840a03140108465027e149c3a2840d1152219ca1a90ce89ff4d1c0e344658042157400a434385621192121c1a10b0508160628205205d0266121809884a31b5c3b9420584a20d0c0108715002a4a4c102870d06a20d4c290851f0be610749de849122d2174c2ed81ed037a13f62c185b8840b0944a1d820489b312442ed4205802a008494982510e2a0d0c10280990342066c2dc80cd07b111962308660846702e405b83d8840b005482781ed040a08ca04cc099037a17521a1c02104a20d0c386932286870f4c1e880152026001c08585d30bb6169c99442d387f210fa167c4e309d64e8a128c0c5004200542ad902e836f178432d40c580420d240a583651d92404c167800704b21f9c5e840998a4e12442e94023842e3c2a010c021077a026401180c5036e3b3c5fb8e8f0e7d031612480208133031438092bd002a008406287010e9e0d3c1a4833b0e1a178410b80230bf20f0c16982510ef6026438d886884a345c41a140c58bc2008401180c5020613641e183bd0a2a1dec38d8f650e361784575890712162ab4561846509fa13fc3a188a9114e219c43d913d0ffe09442b387568a2b005408183c30a2a45c44e283b71241145636a8217076e3d7a285c3b716f1136601080c50206008c0db83bd05a613648b8809889b3040c1de82d30f4613645e083b7169d13661db8b528687) (ReplayFast.packedGroup 6 0x3c4e14b8ee482df3b940b781731bee3c3e2278eee9e1b3c340b58eda9e1b07449a38ed89e1747ac0184f03855a3b92780c16f1dc93bfe30c83eb096a10e277ec0e509561b5c26e4ecd8c4a4fc275dcecd1d7611348874ecd888a112476647d38fa63daa0fcc0db03f13bee0b98d389d9f074c298815a931f263c6f74ec980ae053a71fce3f05d53af60eb87b10f7a1f340ab92d7032d31ee0298c7a9d6f079c1d74ea58412176274dc24701113a4e2da8927019d3a3e0f685b89cff2f441b14e7d803639de017842a9ceb052c7e54e6d87160d1c9904e55810a020c9524e5189e215242894bbd8d063942170c2e11779394621189909c7f005c0138e3e8fcb03943f24e3f865209da493c0c1017a021404089269c7744f473e4e3780fe020410781c89c634adc3384e2f895a504270fc683202d2e1e7818b869c2f021404087050b05215642a8e11904a11a2706c1ad03f5380628e842a9bff04146ee4dfd8b96455a6fdc08301024d8a6eec82f24a622826bcd31924ce12723f3c2630fcd23ae47594349adb0b7417f83af03ce033a250c4a1093a1034230935a8b4311cc2d0857c9ad71a149ac4d5d8e261bf437d87110ca20a4c31e4d2d898a4a32686d2350fbd338e2268d9299bf11d43364c9d8e261c441438650993718f43284a8b89aa2e124c7c44d1bc5262e06f80dd1b7d1f5e91f831882b303fc0ac442f842e175216cd1d50c0507c616c8a8a83130aac1f3412183e201c40908c7b0e2a1c4c21583fb055a0fa40c487110ca20a9414c82ab0c2a363c6cf8db71b92372c11282f3095a0a0c8ff8438824307c41568711031207c43898651054a0a641558d8f0c2a371c02187130e2a1d3438b850f18ae263c5b4898b0822092c1268d9f1b6e2ba417982ed013a0a0c52c87d902421d9a0f8cc9b085e32740c487130e22337c22a86510c5a189c15182a90c2a36846ee8d911b7251a43eb81f099c30bec1798dc499bf326c2178c9d18a5336e1128cd785e60a0a64ec189193a103466d8cdf02d645649668cd70efa113c3d58d6d163a379266fc493081a113c9668cd71b0e354c3bf878b02f9336e22b8cdb089e378266dc74d18f6014c8b3849c99a70754052442f9936062464e8cd3085d335e0378457089e034c6f08dd50926354a217c7130e22371c328842f089e3722217c61518f6189c316805300b2374c6cf8d511b1e51a4069842e99a7115464dcccf193634e469d8d3103121c4c38886510c2a32741c78297055234cc69b806105e6089414187d90f1611446a08cd31196349a669c4891a7e01f41f6876701fe040469593471a59326e6678d3103121c4c38886510c2a1c5469c8297055234cc69b82f3044a0a0c3ec878b1196349c0298c9a999f0a8c69c4c9d8e261c540198037007a011469d8d27193747ec2498d3d0896350264cc5df1c4911962328bfa83131e8c0c48c81843a3c2a4a9c6fd0e9a254a275c55518c106260c480070a861e8c27184eb0e021d3449683cb059e033c2e984c3099632045f241898a861e8c27185cf000e06222e7c7011259138e104832183da17520c4c7a309d6150c08f874d0642138c95c81890dda0aa4155818c8313173c0c444e38f4613ac2a186fd0e9a1c5c2e984e3019e4e0c185866f0c8e2f047b18c9886431e8c27585430df61c0419085d3243a1d8c9a3904e86431e8c27592b90642191c9558c9886434ae43a684c325960c849104c998f4613ac2a18c5319031d34272849d0bb61bb402982110652027a629cc531baa371c22782ad1a75314e22384551b920ab469e47a38e221c5462a418983120ab40c544eb8a861e8c2758c5293871c5c388871520421c4c47c824d1386320263ec55518f91e8e38b87110e2a40843d182191e1531f62ab8c6e98f71c4c38a91fa98cb0ec45d94c538436176a626cf73137530ee33d85f50cdd30c62f3868b206115de1868878880f101c2bb8482984f037491e4c238846147a610c47b0fa1306692f8a1c97fb1c7c2c4917e84f71c9413d875697ef13c4392921f0b1e151413d4bdf8aba149a5bdd4370aaa23aa420d17709e221025bbc68d0cb91b3e26586ce8fa72f7c5bb8b7a84a71f643ed87d30fe6094a5f6c6930e4646025f2c4e509312f7e0da8b7a97bb06d40d58efa978312ec22041b1978206c40d58f0e97833c040da8ffa970f2e1c7744bbd9dde3dc40d68f7a971f3db40d68f74970f3ddc0d68f6e96f73c340d58efe96ef06c47fc4af995f21b7a02dc03f05aa016c46546cf86161b3a21ac063086a218a5b2c10502ad205640a820096a315940d34b4f8c222832587c07b00f23bf2544c7b90f911f9611382c90fc9002e0058011802222d2540c4b709561712525c677161d0dce02f806106e528e623d85828aff168c2bf46998d32164c3a949bd8b4226f42be4a25861a1b7a506c05904ed25d647e803102620d8249ad3e30ead239e2cd81970f7221523f6c679252519f636c94170c050b664ba82d91512193c5438a832216230c3f6864d15010b664ba8a8314960b6449a867d150e1a4c401467d8d0219f433a8a0d15022a1451c8a2511cd25d63238a4b05b224d44ba4a2590ce2d949fe497592ea0e5451283b70d0e28324baca870c922a2438d9227114e44f44ba8a0d0cf626ec5424975876e2d4249ac24712ea2a0449a8a830c922a2438d91490bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fa1bbc1151de602bc76b81d700f205bc77480a701fa007c0128185060204641b580cf01f23bb42538ee512061fd4778836910310dae08a8ef302de0dac77442f7822a3bcc0b78ee905ee0dae25f8f7485ef064c0168019003e009416d816f1dd202bc76b8185032604547798ee305360ddc7788537004a007c0678f7103ae029c03c805f06d61e7c42b87970f7203f401682f70ea2167c2b285691dd619ac24142f791e219ac17b4377804a007c067802d0032517c7e7837d075d0dae14d81151de6064c0b78ee9005a006400f8025030a128c25984ad019e3bc4775945f0cd60b6e7e783ae853704541858ef2822b3c4c76f80af1dae075c0b78ee9014e186425a836b02de3ba47898edf0c3202bc76b80fd003e00940c2811501a23dbc0678eed097a12e47788ddd1dd504560b78ee9096a3c4c76f80af1dae075c03c805f014e1e748e9829b1dc604540048df7054300148ec429b815e3b5c7898edf1dca05bc77484b503ae029c03c805f0f3a474c30c829b28d23b72145c4bd0b9616c20b7c28b02de18b476f416f815e3b5c016816f03b64a7c778416f805a00940578ed702de029c145861505420dac1b481851dca0ddc77183e111363bb47b783d900be08dc77083ad1db201e445a879d044a202c76e82db08750dde1bb84c925650dde0538f7105420a2c30a82371dc23bcc1bb86a500f23c721bbcef3005a1b5c8a68eec86d70bfc1828ee31dc23dc411b42a1805a128c21d4295803e009492f4291875a3b82145c02d087d05be95984c71de202bc76b84a303b612ec7768f6f01fa029c2608eeb00fa1fd208acf710c3252e415040af815e03340168114815f00b4057811582de10ec77440af815e3dbc77684bb1dd23c0c6fb80db1db605b478740af815e3c3477240af815e130425c8ee91dda11342258f251bed02be08a8ed900f2029c25180af1dbe01843cd87bd01fa3bac4508ef1098e05bc7744119803e00940c280d11ede033c25f8eec8023004421c40af86f6046408b802b1a920a240578ee90c6618ec38740af8232045c0158289022a3b64053836b052a37dc14580af03b23bc425e8f3e8517037414840af9a9202bc14a8df71de612d4031807905150dae7b38025003e061406780d11a92046408b802b051202bc77984b500c6045476c8079014e0dac145c28b23b10dae012801f030a033c0e88edb089a4e4a053c2ef06d63bcc01580a706ee18a4144437786ee029a1b5c0a705ea0a4217bc8a11dd502be3188636814f028c17780fd005a006400f80250056061476f82fb05e60bdc7798ee31dc23cdc77680a7019e01946fb8fcf075a3b6405782c506d60cbc76e93710d9a3bc4237850909063bac91e896d114111be6a4862f089a3ba2057cedf05ee3b841d680a705f63bcc0c280af1de20df63b0837d0a1216e2057cedf05ee3b8417d8ef30cd63bac32983ad1db202bc07e802d0ad222843e0882d08de0fbc11d8ee8814f3b7c17d8ef3098a3bac2648ee907de132c778801f1e6e3bb417b8ee105e63b8c05780a9014e03f40168019004a3f3c1d68ed90ad222843dd87c1105a11bc329836b1dba08943b480391e5237da79bc2fb1de6061425f8f369ef31d8c381866c9e1b0de47864f7785063cf68f4877d24791d7e25584b509623bb47748eeb010a226a0c2c18503da3bc20c2c18503d63b5a0c2c1e71eee37dc7898edf030a0bcc3af41859db23cf477684a91eee37dc7b78ab30a5e06127bbcf3d1dda3ddc77480cb1ebf114c7af4f6f81be038c7b74f779e7a3dd67768f73889a3dca79ecf3d1ee73c0c6fb4f3d9e263b7c03081cf03c2079c0f68edb1db23bc406d80791ee63ba479e8ee505524b347718ee705e600ec8ec4f3d896e12bc79e4f7383ce3b6403c81e11db6036c0f68ef103d63b5c9be8f131dbe073c259853702ba21a43d88ee30f0648f414f8edc9e433c847754f7181c203747b7cedb02fe37da7b6d2971dd13dae14b8ede9ed34b7c7744f67852a37da148cee305223b927b2c28b23f13d7e94b8ee69ebb07ac0b0428b80720a2a7adc4a51eaf0fb42354295852a3b927a9cee31ea30aa47724f1b8dae03941778309060a3b7c7708f1b1dba40648b685789e7f1134776481987c2201a27ec2f127210df60f687610cd613f2145cee505163b72150c2a11db9003640b88190f62474c0ab800d0505019603280f1019d0dd61ba8f3906fa05ac7724f3d9dd63bcc31393189e7305cc772437582e20dd279bc2f305ee3b8c9268ee086eb05a478083751dd93c0625384a51e2a3ba21becdf71dde0dd422b8eec86eb3bbc6a48f011bee06441be8375089e3ba4799c40522991006200914c9e5b47ac9ba4f2988960612792c1711ddd3c2e0b08ed682ff05fc772475f9dc60a9c77246a3889a112c6fb81811ddd15e6164831686f70dec77244078986101a1bbc3771dc90b6e1d4875101760c1416d836b0672194c36086d50d463bca11bc07b216d019e02c8d49039e07540e981d11de23b5c76c84bd0b96019c04081150b6e16c49a3875f0af20e0411b8f0a80030a1445691e90002443278dc44d1e35061677781851dc93c862428ee691170b244454f1f80f601e47708f1d875a3b62352c2f300c222d43ce87ef044608b440582c71dc21a941d6865307523e0a78dcdf705430a847724f17a2ce3ba278ad1671dd5) (ReplayFast.packedGroup 6 0x69a27ec10f03ba069a260c405087d12e61ca949e88df30cc1d88ba287c32a2c5be43c78ace34021c5c67911a90df637d914286f717f40c24197808203540d69389032d0de633d82bd05d50dde43387fb287218121bac6ad16110dae35986b086c7109429242f7868e0e2c0a0836285b7098c61242a78d0e0bb2150c58919890a6e6668e4b19c90a560f4911885233aec2298ec2850b177c33e426f8d161b6211bc6850c2508b633c866c837f10342308ad8833f13fc0c341998cf60af4339418588f64b220a6c26f029a0d920b7c6871095046e18593be822b043c59440af81c2046a056c3010dc60ce2033c0e3259d00361f6938a801702d436884c50ce5001633c92ec80030454772800105e60aa47714001800200140058f012725002e0028f03015a000407d800b1dd6019c78b400b80163b5c78184b1095e0032056c0ad000a000405c818501f21d7c7768ef309523bc440c8ee4815b0014056800b1dae00040688f031bee0da405791dd1dbd02be0338ee9015e494477640af80ce3ba425484ab1de23bcc31c92aa80cf002c76b80011e06129c25a84b31dda4e4c006cef3001a3bc2002c067000a3b7c78f800101a23c0c7b28df6800b3c7c00280678002002c76b81d31db64e4c0ed8ef11e0637dc2298ee70d464a84774400580ce3b8c0058ed70002034405d8f031bee01743cc91d910d21f6c0028283086e3da2033cf1f00163b5c00080f51db6074c07c8eed01a202ec7818df700ba476401d8ee7089a3db2005cf39001606140b080011e06019c9c983790321019e7778f0308ae37da000c0011dd2019c05784c702de3bc2057c0af1dda00047748f031ebe37da033c0af1dda3c0c6fb806708a63b9a033c0011dd20fe40008ee90876000477484c11dd601f421f861500cd02be05780011dd2067c0cc8eeb1de6000477484bb030a01ac9c18ee10cae3c4c76f822d1ea60bcc45c9018833f18545e0406780ce3d4c7898edf05e63c0c6fb8f7100ba067a0ccc0011e2d019e0008ee900ce3bcc2588f1480cf0004774801f8c4e4eda000c00b030a0004056819906ea0582000c00b030a019c1b48f0b00023c0c6fb844f1dde074c00f8eda80cf3c4c76f8f731dda06fc7818df71ea60bcc14287e1100a00047b880af1de61124773844f1dde4b4c76e80671db605b476b81db1de212f48ac92730daa1d4435440019e263b7c7b98eed037e3d4c1798f031bee3dc40058185033205841b48000837f18640df41999ee63bb40cc81bf815e3bca0ccc1990c2a3d4c7898edf1dae3dcc77682f31ee2061425a829b000e08dc29b8ee11de212f49c141999ea63c4c76f82f31e0637dc7b8805d03323bcc30c84b5026a067e15088b483333dcc0578eec82df05bc772417f85e215e20b7cf0d03b63b5a08ec80b0d51046e17a8798823317bc30940af9dca3dac7a88ee31dca02bc76d8f710dc2018417982ad054637dc76e8225247a1df43f191e9050618543fc84fd1de23b8400883f71dd502be07e80af1ddd03f607b86e1097e49da057c17f1bee12fc22a844f1dce3ba431385b2814f0fe411d401f83063b92008c1d5279d003625181850ec216dc0a8889e801706146a48025003e00b40b78ee900223b6408d811d0016128c25a84b3095a129c7798ef11dd63bb42bd84830cd21c3c3ad822f0616042a005c0111db202bc76b80a701fa007c0128185001a3bc40cf829100163bcc0cc84cb019e0464776939324ca3b6c3d38ee282330a440068ef100163bcc0cc8119033e02bc76b80a701fa06fc76d81d323e106fe0b786a31dd1002e0b78ee9037e3b7c30c800d1de20a4408c819f015e3b5c053801f004a002c0e98edb02fe497479f8df68523067c0df8edf02de3ba41858ef30c320bfc1828ee31dc23c6c80c8eed0fc2206c9e98eff1e41067e0068ef1033e3dbc7b88eed052a3b8a0cfc16f1dd202bc76b85311dde003477880111db2007c012829103a63b6c0bf8df7033e497479f419f8b9a02e4066927322be0f1c0cf8924852305bc7748437037e3b7c0088ed9014e08dc14841bf86123d9c0b78ee9089a0034778811900223b640b78ee9015e3b5c02f80a7003e00940c28eed24ba12f476d80cf03a603cc6fb81bf0a623bbc2e585b10aca15ec775807d07de38443cb41bf82de3ba40578ed7014e03f48f8807d08923c8208cc01f004a06140688f6f019e12f4776400d801a04567898ede801b003476d81bf1dc605bc77481191de618640578ed7014e3b9408a80db054d04560ed8537001500360df8ee305fe05bc77481191de618640578ed703b614dc0088ed9014e007c08a8f6f1dda2cac775800d105d04660df8ee3015e3b5c0ed816f1dd214dc05380fd060204648f8819980223b640168198854f0a9c6fb429b8c32002a0dfcf71022b02bc76b81db02de3ba429b80111db2029c016800b0c323bcc08a819980f601f47708eeb098a19ac0d28482822b02bc76b80a703b605bc774853701fa47c2005d2f7001610e2008c16f1dd202bc76b805f014e01e40eb8f131dbe0ddc77182f71ee2185408a8ef10a6e12cc3cf881b00210456012801f06d60454779819302de3ba401680190ec2066425684a71dd63bb43708b1105b5066608a8ef30ec200941bb8ee30536007c0c28f7106d6033c0578ed703ae01e402f80a701fa1e5c3dc81990aca)) (q (ReplayFast.packedGroup 6 0x1ba0f9c45f03e63d1a22fc22500120bec2268eaf04a60aac86241f3888a438c0f9848d21e907ce11280090fc2186426d87db0fe620d43ec82fb096a018c1f7844d08be3abc86280e5119a3bf426988b503e6410a26dc07700fa3d1c87a848921ee111424690e289a705d40b48fa11fba010c07f876688bf11341558eae8867035c73943e383ce4e0a148c2911d76113c22584471d710a4614883e308aa114476043e3a20a115c75a42918522441a187d4ab21d5082e381870b098107de7b187d083eb07d45b98697174e1efc574853f177107d60fa8bb70e2a27d20fac1f70866082c18781f484170f8c5ce820b16c207cc34a845e88672ba45dc83e3173a238c5b9855309a61a542e2858d1705105e1ee8e0a83ef2ba45dc83e3173a238c5b9855304162d8426d81f70d2a1722187c3e304162d8418786970d0a2ba45dc83e3173a238c5b985530e8a10cc45484cd082d1a5e389936511711a565748bb907c62e744718b730aa638220fac94712961e7440581f488bf2ba45dc83e3173a238c5b985530ad9105e5d38ae917720f8c5ce88e316e6154c105935f1d2a24320fac1f5175e2ba45dc83e3173a238c5b984170c862e9a20bc553285e45f445491af0d5507d61058b6107c62e7459081f503e6105c0fb845e882f0f8c5ce820b16c22ba45dc88e316e6154c8dc88af0eea1a5a0fac3e3173a082c5b08ae91772238c5b98553164207d451591b911622184457877510ee1c742698695082e44c42e28ab90966027430d86f31d412c865748bb907c62e744718b730aa62e448dc445f928e252c3cc87a51642117a5ddc4f11d412c862068ae917720f8c5ce820b16c2238c5b98553237222bc3ba8bbb03ea28ac34283dd1642260222fcae917720f8c5ce820b16c2238c5b98553237222a441c8e0f0a2213d44588861115e207c26a845f0b9200dc0fa812897770f8c5ce820b16c22ba45dc88e316e6154c8dc88b110c2172426683b31f222ae234bc30f0d2e1b6a471c8e317052e4645888610ad92d361ee86de91c72ba45dc871f07c62e742a688e314562ba45dc873f11622184457877507c62e741058b61169a44c42e48ab903de04fc9844b4d87c613545ce48e38416238a594c30d1643133436f4ae987c6082c4868711117926362c79482917b450c00a47bf917a2e0a105c7bf176e0f0c5dd820b17720f8c5ce8b830b1e1c943bc420b97060f0c5dd83e3173a163c3df820b176d2326198821307cd1efe5c188bd07c61a145ce83c31776163c90f88c510c21efc2e38bb903de0e94a52453fa85a263227dc4f10e3e154c3a188c91152229c4588839066e218472891770a7e13ec2e2804503a604a407187a524fd27d61f18e690d0922f61f1854b1739082e1f18b9d09aa22f44629055175e2354320855f174e082c5b948bd87c62e742a588bc91731a141f1cb8311722ee41f18bbb0be70e9c4fa43e391722ee432488b917720f8c2c385f3176e2ebc21b87fb0c9a2e9a555c55b0a4128965648160914322846c2494d8ab62b24a2892b50a4125262ae932291732e0c38f88b90e2a1c4c5b98ba70a921d0c492c8a91072361245cc74f11721a0c3438099174d245e9cd8740920713cc9fb856f023e2c8220bc68722622ae21f1cb83082e17cc5db83e3177624945b089030a8615845dc87bf0866165c1888b9115721a1c48b890c9207240c492c3e317761c9420b821d0baa150c2b08bb90e7e22bc3ba83a10be62edc51283e69207240c2ea48d58e62464a45cca2b07761d3c3438ab887c725244a683e317722aac45c83d3021522e649283e317722e0c50e86890ab62dcc45c85d707c62ee455588d491731c443518baf0e5210dc93e8ba70bbe105445c89db0c0523564a4894d043e511c48643e387c6105e26685d7042223521f1c3e3079e2d321f1c92507c61a2439085f3176e150c70d873e87c71c842f98bb7124a150c4a3894b287a2e0c5d791b9115e229c40f8775066e15745b98437224e13c422e853d07c6105c0ed86d90dbe0bd434a80dd23b124962ea8925043a2d82545c4bf023524962ea83db1207084448648d5843a2432450ce890c0517ce450864f0be62ee2450c64f1772228445488670c96191c5d38baf0bbe180c20a94ad16e522e62ef861a914322245c142918522445a342cab90776005451545bd8d0a0c942de489f824a146242bc0591cee09da425c42b00a61272417d0b51e960b3486448239046346c34e8d2090471a343498d189033347c692868b1a45204603b805d01a64282402c4bf25c909fe069803500de1df43d5881100ee01740ed84b302ba14dc8ec800f02b609fc21c4253844a0b5406b803f04a51fee2ef8e6711da23420d7c68d035e50d23e2c6730cda0c1c36847c199961b62142c69305090b0e02b8e00848b0b0c12247bd855e1ee618482888f37079c1ec439987321d7e1af87070e951d6e39788228d5b091c77a421984321ab208cc67702311b8e2a8854b15d11b160c2870914711ac693c92a48d5b0cc41f346a983da1d840e484cb034216e2352c1d303f51a8e39a85a70d8a1d8a006c4b1001919f6202843a8c77015c94e4639896614dc21c459b895e16fc2cd4637895e4e32319c07d1c5d18c602e82f323b118be1cd81450a421c3428185051cfd16c633d92928b3f0e743e245798be209c411b44ff821e) (q (ReplayFast.packedGroup 6 0xcd600383348d63001c358462f800e18ba2bcc0070af10956003825486d7001c1b54eff800e47d277ec0071e592cce0038b328237001c08d4d6d800e35b22f8c0070be13a4e0038e929de7001c92c4c19800e30624bac00712e9195600386549243001c4904e8b800e3a2a47ec00711f9042e003810a859f001c1674bd1800e2f42778c0071f9d3bbe00394309ddb001c9c14eeb800e4e8a443c007110d1aae00386aa865f001c1974ee9800e4bc2773c007265121ce00388729dcb001c95c4ee3800e497a067c007019d00c600380309dc3001c8994edf8e2222f276ece7f15d53b6e1cd949e9657450c92d809890171abc70d86690e0a202c1d6857e8397001c04e930913022b6459581ca9db30ac418694249daf04f49844ec5813a2b640e584611f1d3b06343809d05d515de3ba85770db53aee0ba83e69393001ca1e86a30d120c2c7419446843f001c4e48331043d3ae6389925a9473001c51c81a5269611ec33a83ad0d6219c495c84e9011f023c24e4185830a0eb451c4eb5899616da0c2c67908f6061433885f50ff13a869a587091d293a6e0d08a389d2b11ec0c283ad0b0119a62d187090e0615f43348e1a9d131c3c73fc00724f139de00385a327f60e4c70d4e73826208e2717c6bb1611386e2d187628473001c11c4e13812230ca708c5a30ba92ee60ce8bb89c1f1aeca1e4e0d883a147a204c5e70811382e341934e9c1343b4846861921fd380610783e69bef161c2174bfd8a9a2ff26a4c14b264a1c3429243659cae3ac42e08eac8403163c87e41fd9a920d92050c201014207f26eec44920a1228620a85df1141352638685209a47098c99249178e3a1a2c48b4d21813a0a9a68dc83d0bbe4b123bbc7771ca133362ef84370c06276c46845f9899a2be2109c2130bf1217e33d885f26991d9670a8765156930c650a83b915752b1638f8721158a0eec51b421987420862606c28f19351a3e1cb919889a31a3c26886d8971745840244b3b9fd230345c54ae9895612dc25891209497209400649f58e3e27d2470d1330a4923662968fd890b31c3c284c5090a0e00c232ed0ff0dae4312309cae90f890e4e2ea894b0ba50c761f88ec90c250bf61c9873328250b263a088a910f6245c164865c84cf1c74618411984ce0bf42fa811913be1abc52542fd84ce280415e8aeb10161aec42c426794020af447088d9063a066417e8eb706a6099c194808908f2095a133ca01057a0c745758b3b0cf6099a17eca01063a2bac59d82fd07b12cee35f86b310b304644ef431d85fa280415e867b0e1617d475b811907b2277c185831d0ce230cc24486ec85fb280415e867b11c223641e683cb10b202241bc80eb019e28a42fa811913be0dac17e8670945306642628aea90b3280415e834f07960f3433d88d91452066457584c527462164133c2670015216650088e111b20cbc42c4a29848e280415e89cf0cf617bc2fa8a2714521c8c66686710d122cec3aa4d0190ce27a2666c5f50232277c3348a4b8c9e28a44cc811913be280415e867b11c223643388a4b15d6289c3858eb70d5a0bf60448475065d04665148a01057a19ec47088d90daa046438585ef1d6e289c17e8999199a1a243498671139e0f4477a824701120de40758475019d33364cc8a010e3a245c77a830d1d350bf636a811914020af43858eb7145219ec46c82fd0d121a4c33889cf1fe20f449d1832710b3025461942fd94020af438585ef144e3adc2ee8a2911c20bf436d830d0112091c5a289e9139e21941e7885914361cac30d8a29086e288217eca01057a19ec46c88931122219c89e89e92786091c4e7808907a20c9c0678ff10d8219c208cca0103322bac2628689145219ec4ef88e111b204645138ccd0db6224c43389e9048e02241bc82fd22a203ac1e980ce999b28041868089048e3bd42d8899884cf280458486bb139e1a242d8880313310466500826706f2123408c4ccb99da32c42c78d1292db22e44b68b9098670af493746cb81061b2a612c0b7019613b2606cec517452f9e7aa8cf097cb44ec89f8e2091f323e4371c5550dc52ee609781c4976f168ca1e4baf8a8e331a5d3d1670c792e761dc8a08972300dc06d806e970703e427641f3a1fe41b487b90ed03e64232371c6e315d920664118818843f087c1f34b73857a292a034c49d00d212624b4c09d0d0e25a25b2cc230e122b425b0c54b09ee162491d4b2181ae47c258dc41528112c462a993f6961f12fc2764b0d805a00740a74ae98d7e4bb255cc05923f9095e12b82650061227e2e491a5113d2a2e08b8f5c80d70d440354a2b89ee165c29e49f58e421c6c5f34363876207d2035c43b00d6030409980c10e1a0d8c7e741438ace339a099c133028600c226dc1d109b5252e07b8a8a917b496c45e494783a6056a488c7251e0d07e60e981f88133180404c40218c020082471c4ad2969082e37e820a900b03e440240ad81f202b23f3c39b0fcd1b3e3b086ce91af19fc5f248cd898a2c4245cc1ab1635202e33a8b0c86db1cf41b647f38d02244227ec1bd09f91f4603b8b0e8f7f0d44800479d895630323c3c0d723ed1aae2ae92fe8d2f12d446b436d8e360db234ac67f1c251a161fc84030a4915068b392cd093914fe33686730992150214ac57b0529015602a91ac89b7035470644d383ae2d9222fc81b0f0e) (ReplayFast.packedGroup 6 0x7363908741115221ec41c8867023e04f44ba8e510bc250d49fe89eb122d071e0a587210e8222a4433884d032621ec60082031ad9064e1088949027e1574a1184ef039a071c2938193081a50d460f856f0b0e124c3b8414b82961dec390873f115220e442685e306e62ffc60784f11f3245dc728840d023e00549848ec513022b641068c1d08e613b21b9c5e30e42052c3bd873f1162218445387ff115e1dd40d48b230d063e644b4809d1e0a1bdc278837312de305c26884d50db21b7c34885c901c22722591c1a917f625ac4b38f991d82301a4b4c26b11c1178e390814b12d21c843bd873f115221ec43385e3185125a63bd80150e7e22a443d8b23013a1a1c6008c1109e23c120a5d129027e2ff46a484210846052c9ae896915b535266a48c2897fb04fc5fe84210846052c9ae896911c13b0626884d50ef21b6436f85c90b221a448f04bfd8e421cfc4588861027e35246088015036630e426a87790b922ff42c381ef183e07349ae848d265d3526390813f1fce3a04123840d1f0a35249ae850312d23e2a5eacbd5178538e61da8a3699a30ed46684d6f8e8222a443d85e11d0227ac8a44b6d87622db24e4c5c922fe07548ef41498b46272209bc149026e17c2594cb291a412bc65788d6e94b7286c71c8b3e90b7216c52d8b3e9d7b10349af4e7589aa09ba739c0b521fd35b6591809897ab0ed451a485b8762216a591cfe70bc227ac4754afd876a0ecc5034af1876a0ecc5014a1b87620ed450d4a478772291a48bcad7076e2d5a2bcc2671db2245a0a6cb5716be10245b14139827215e411b870b02992b1621f84030a3d2b061a48e7294571c94515414b9cea052a545c4e521310e061c08a8a8dbb140c36e425385e6094a319c0630c6518c606e8630951f041475e481581b62052537c07f1ad929766fd8e8a91cf076447347bf804e1efa2cdc1d50b35019e0ea80668ed701f43b54579a82a15e2204c7290811296e1db8ac093d7103412383428bc71784a1a93fd081a091c01083439d820d0c56c44118822178c3014275975a2d2413a8ba8849320fc1de8248872b296c2a9854d14b109261248543107e1a3c1ca873d18aa3c54580829d22d5092641f8249107e1a3c1ca834913d645aca4f91c1158a091c08f873f115220e452e8fe714dd297652e8f911ca20eec57e4a6f907229bc54783bb285a2bc2547cb2307762a3a41fc83f289a467428a483fa89a0e6c1a4919d22d6527c3e19321048e047c5288a4d27fa3f9c43686f10e3e1c6c390883f14ae144c1e78bd49adf28cc1dd8ac095e717845794a6f94c239445374af389e22bcc6b74ae195aa0eec5224a519fa22b841dd8a509fa30ecc1da8a1292371a1c04a891a8bf30c342fc4f7f9d6e0f62219c077086513ae2a784ea9ecb13b424d4eeb869218ee38b929d0c7609a49a94d75917e26ea577c3d307a23baa130c39b11fa0982331cf651efe198a52ecaef077629725f2d3f71aea49ec819497598223944600419f8742083c0cf42758d1a2f92130c975005608e20a5c14b1a92149413a82609f9f0684827421f8d46087a086c18f021a3d72739c39b1ce6527a580c39b043a103c0f58b009f8309a49e54ce5998a13dc6724e778e6a39da7ddd17714e13ece5a3855316813ebe10e81909f5b0ee45384f95864a3c527c8ca5d1ca229aa731c68d1a112dae73183b916d504360c8810d031d3c861dc8a748437086c60b4be796fe0ec460846a78d4e2f9a4b6c56912d923be79088ee9ebf068c7af4f8f834607b42c04ae79ec6160252bcae714ad2b7e56f8a110766293a56fc3b515bd3e361db81f49f1700847884ee187661b8a573c3b51dc1295e52b83bb15cd3b861d98a188f370d248b5879b22e939161dc8e4484c309847704f758d0e4b72135c26b232d2b4e5a983b715a53dbe6188f751edd3e1e8d18bc89efb168c70d850925f615f27bdc0bb0671195632a81cc9eeb0d541db8c309ee714147b64f71876e0ee400a8a109edf0eec5164f6d84da096c0184b0f868e051484a49a393462c3a52dc55514b53dae27484e1019d3da605d80cb04413d9e8c58658949b283c5264f658762198a507c3b50766283a7afc5090b0933261d88b8095bf0eec56f4be797ce33227aac55d24513d4e05b90489ea31c54280870e9e7f0aec1734f3987960f340674f379e6e148428f841d02653cde2818ee1026610942934f2d8b6e07a42c14add9ec615f2526ca4d07762b72794c1ed019d13ee2c784fa933f267c5ba421b87622e1208dc21b02353c9e7908a4c9e4b0ec44ae4007826e001a477c8ef14993c861da83b916b90e460f7839085ef09a417b4f1f89ca34840b78f2713013c761db90208cbb197487b46f5848e1bd278dc7e50db138061d08e009e2f0e842174f158742502a789c21d1e1f13942ed49f1813a07222bbc68d0aed10be10b93f913e210ba6fbcdf727bd1af635e86bf019d2e9e5d392ec8c5f1574317431b86360c9c0674f0d8e2a1c3c881851b09313c2e05c91549e0f04fc108855d039a176c249852696532ca44c04f038e2a2caa691c3491a450e4e1c98a1c9e03027c24d4ef386623bca470c0151401001e00388e08d97001c3654859800e2162284c0070a110e4e003839280ab001c02a4257800e095a099c007026514fe003853e9297001c4a543e3800e0f8a4f8c00713e1)))) (q (q (ReplayFast.packedGroup 6 0x15762a8854b18b9153687f8eaf218a42347a382fb01ba1f5c96145178b1e2a9214dcca719fe165c14d42a19c960a8414d439f872e0e7c8b58179239110a6a4d84451d4d109e229903c83fb07f40fa434386021b3211bc8191ce507f60fe868f046e0d0c1cacc8d0a8e32fa1a1c5430d1e0e5c8c9838d07321c1c1b0842116020d0c2a8854719490d0e4a18c72846f0d0c54f944d046d0d0e34783430729107e871841f1c5510860ba93ec883f0a945e084179d5e11248764395872e464c383836102820e6410c859f053e0a3c1528259013e43148468eaf1e8e47bc7c090b2868742041cf83970c92158408f817907ce0c3414f835f25a20cec1a18bf5197a345c6858c8b0e5a177c20a84f105b10d0e1a18ca518e633cc4508cea86c710548568d848687135436f8893112220e489e834313ce487c1e18c8e8687316ca178cae84d72a7c11bc3bb166907f662483490b3e29420a4ce6f1cc104e609c81491396052409c826b179a08dc0fe8acc84d7052409c8be1029204e45f4854d0e3e1cfc11b80150d0e02746918bbb17b108de0a49397027309ac1a18139072a05245788bd5046e38e438f8362846f3f2420b8237178909ae1a1826b07290d0e1ca81491ad6216a09cc395068605240e38138882f2f0c2a48bc4872b0e541a18149082e2f241da83b3147607f45654417872a1c5c1a18149082e450c578441783fa02621cac1491f0e296c42d8d6f1f920ec47f74271a6aa5054138931d06be050420f434386860524a26801515e10d0e1a18421029223841ca8683084e0ec47f78416884f109c5e244178852286c1d88f99082d109e59f8bc3077213c42138a32884305241a184230272238409f8ad9130210849ae8fc686870d0c0a4855707290d0e0a48745115221ec4338f8711c21784a1a93fd081a091c1a18a5a88530e547d9855307622f0a1cacbc707622d1a09ccaf10272296a106c56321190526106814914a2424c1068149219d0836a26820c86c7152411bc8bb046d097643388390c061bcc28b420d829224343f3820d02920d8a106c1490e4230541068c2d04224c2408f813f0e821ddc602420d82921c842a6873f0d0e02745dd8c050292083462387210e7e22c4430813f261207bc2b6420d8d02052460a820d04224d6404e84e515164c24787816f07f60b0a106c68102921c84616854d0e7e02740d98bbb180907365ac83b91491064e340808300fe38fc174414b89e638920a4c14b029210a42a181cd03265134135855c839b052c0a48429039a51342bc855c83fb084476b41cd839a150c39081450a4e1034740820d0a861484282870d0e0a149c38b81fd04ba3bf42a789aa839b150c39e81cd18aa064e0a28192839b07347708721039a31f42f09149048e3a042068741115221ec1a183b5072907362a18721028a07322aec3b507663a3457e4139828a04e2214c4291c160522214c55d0af210a40a4856f029515e68498148846f09c411b456f941e1c843a088a711520ecc1da8afd15e6282211bc23722ed1576a268148836f4c4c0db92fd05f240d2106c20d141d10a68ce814884eb155413a42e38aae0b8a0a4d3350291105e34184170af2190c3b88b9a882f2e7c5c28b7509e2109a0a6c71326ca28020a4c14b029a05241d8841716fe15245b744178e421d04454887b0bc23a048a49313081a011c12382750a9215741a18fec84eb153c5b44149829a052c0a483b10add05263bd814d0852105c3908741115e1dd445488391f162dbc4a082110c5e2ea413a93090af2047c5d293f702922e32317c3291e3d105e0a6814b082e1dec2b7c95d0e421d04454887b0bc223ac7f39313008e15763908741115220e445383b512ae23742ae8a20882f0534390814b0e8222a441c84290ade1dec5d48b9916fe2dbc20b91771d3e3e2a2b7c429029a1dec5bf8b6f173213c400a8681084d157627884131ca240e43fb44298e421d044548fe7048e23ac206887b0bc20d0c7c5414d829605342148f071e4a052c0a684291e0e150c39087411152219c4538e81049e103419d851f0a4e199c281856e885310a42a18721027e0736293840d1d0218ba0a6c55d1e2215740a6814b1e4a04fc0e6455d829a157439087411152219c45388eb049e103419d851f0a4e199c281813f0adf280409f892d026715bc099414d91c205340a586f70ef62e645d487210ee11dee1d8814a8def1c841d886f713be33443b8c4d5082f105c57c46f78e423f9c1238741115223ac20685e110f60d0a0a6c14d0366280219ac3350dd918be2a78557194110a61d883b519a21534510414d9e0e1dc20a5c62f1c16052c31786f70c861c843a088af10ee053452383b914a6102452742379ca2103408f8429046d1bde325862f907e1dec0a587210e8222a44338f270bc21bdc317943716a918be390862f0e811bde41c87210dee2d5c7288b548ef7052c3bd424f8bc2180c12787f68ef73dd450044298e164d5a09cd41504e204e49ab8421085223f23b8c1b311c11bde19e83b9113a33544ab462f9152219c1ac93fc8bc70ee4522456f86a20aec277c3af1d6e13fa268c02f0652095c3408f3e883f107c47e43738af607a48f3420da7ce18ba0e6c2112611052e99a814a838f04fc2ae81938846149a0a5c7210e8222a44268867029608440c981c7039a080c9848edb1f15) (ReplayFast.packedGroup 6 0x19438b81390cee1d3a202cf6b09310e261b5866e86db00a42158990868f15e472a42f780621204358428789ca158a098c3892332019428a856f0faa04c212ad3fb1ef904c62b783470712019438b82f71bf6527c5608131079e0db439c828704aa101431e8689238a295a27ec4cb0f890db62b7838922d601941e7824706da13f439f45798e1226122b7c0650add0e2603283890adf098c09c456d8b4619a474a45678bf61cd435d8405051e3a1a061ca810b26030a2aecf83097213fa2a6ce711f7a114c6ee44b981920b1475b4417882e0ecc25c45198fca1b6a27ec8a9149a340456f44b994aa0eec57241478736051a243c0cd051111f607c92da883f1d3c2e584870af9105e50b83b515c9102e7b49274870f05840c34147828e0d24441435f8342141c2408582860303344a742a18bbe186c4ed860484d70d7c6438c8484c31c14381840a8493189c3284237817202ec36841a786020ce20a3c1470a9a0194a2682611bf62b040a383490e2e101428c80c90f3607fc31a93b6828f09846fd8ac1005a0d2421380650b16105c0d381610a0e15f420f880703fe01948b59199028e1924152818f0fd209ac124823706be151c66282a119810d7e6498e05191d08de11b8c850a8e32dc3498cbc84d709ac1af844b08ae3b1a1afced1089e446a135d125223e113476a414780ca04e4705865100ca161c6fd8ac10a0e45ac123802f1c164664a2685f70852102c38c840d054a0a7c25c818f117e1fa40a3826b03fa11f41c3868d175d09ae13583870d1a314459e831106bd107e20f82611bf62b04032802d0692105c0d385070afa161c2c5916b048e382c8cc944d084e1c5c2b085cb24b604e43cd80b9013e126c2068eeb04d61c6425c88bf028e0e1c3468a56828f1d4c0a344b990ce13f220bc065289a105a0a3cd2518a2345459e8c950622051a20fc2611bf62b048b5944d00ca146420f82a5097114660168349034e141c2be85b7019a132c0ff879a883f527c2a18261023e45ac1238dfb158200bc7059199289a109c03280c903da3d7c3cd81ff0bf61a242ae87050e32102c206841f0a3220f441b886b227a295c3a9860b0d4d15766fd8ac1289a09848cc8349293e471c38b91eb0936158c3278c2484c337ec560802d289a0d24213806504c211dc3cd80c9034d15361a487171bf62b042028403005a0194315855d178211042a689bd034d15762b0873a8a9b07b475244fd8c16293225cc1e1021911f6648868d1929109e13493c8883f2bf457044178e2e032492d879a879303347bd434d869a395a05bc0c9016e0ce20d3c1a7209d0f1e9188cd88733076c808439788f24b221cac68b1cc50e1e20f8aa28287159c1e381430b12331a1b3c679001502ce03f8085016603047b2413d8c5a0aba032c4b9027a01921afcea321b6113486a4283a8d20a0c17990dc80cb1a3c032435d8c520aba1a5c399049108161028e7a84c3021423c826086333ee410f406580ca098e33c934e849343b48848eae840b421c226908a8017002c33740c78cde19c40428e7e80cb0e5c03280c7054a0d9c0ba9338818f0e5c0328c81018e0ccc323864f0ac6081c1248205070e0d7c1a587bc840b0194063816306ba04c47e0821904c6027c8b9828f04b2193c640856318aa191c32583330daa0f6c38b8395010213f45e883c3077a297423e873b0c76105c18c8291040a1b8425e8ea31c7a3b0c7658ed51d2e3b4c0ed8696872b0d741319174849346cc1244205a1960bcc102803507910d36213904086331534742427f84fe43f2102c0dd063248fc03741fd840a0e52032c3db06aa01940fe4249869a06320fec24903f9153684b8449213d10a638b8dfb06922162032c24907b60192210c4bb1705105e20291690cf90f2601d8f4e878b1a343e0430f861e10a4a3a8eac873f43ec879865721610e661cc8ead08963aa21ccc44f21710cee862830d844a094c66b430389224b72150c68d0d1632ea14dc2a1053509c62c790ee84bb4aac9db8a1c846f1a34643869d0a8e32e210fc41721c5050620a8c67286d01960a0833b072e502c11b8065043e382c186839f04ba151c6598cc7286e1a34181421f872e019411b8cc319223494a4f84f10a8e1c9408f8513107a21ac1384065872e502c17f821d078a0f24580829d06be1c1c6fd821f00ca169c2ec92eb0ec50cee0a083c30676150c11b839728160e64321825d861a0e7ca4f811f04ba2a9c2898cb31a2a20dc3468e3a84bb1bc42788cb3198e105412e8d74873f317c64a868d0e4a225a1ccce0b0ca10cee2a18237072e330c648949f09e2047c289883d10d60f0c692872504e309c47058d1084e310541cc8609067624ba11bc39728162b242b0875f053a2c020a0c397028208dc1e18c5504e231dc65484f1154e190c677427184e2158c62a84d521ee268c87f868d0c863254663839f1a2909c667e8aa3198632441cf8d1104e2107e1dd8b38873f13c485e43998bc22c6a11bc3970ac631541e1823682830e5c1cf91930732456c46a8707016a0d8421081411c9243fc7598455089e439c16990f082830e5c1cf839923261c1c1b0842122b6235405a81410732091c8ad84d5083e15442a58c5918c22d147058944883f107c87b8491252505061cb839923261c1c1b0842102820e5c2ae821904c60a7c147809f0a99)) (q (ReplayFast.packedGroup 6 0x20e41608147017202ec0499187066201cc2cf8bb9023e04ec1d680c706ce0d740db80c2828f061416080210e8a229c0098e370656051c34486bd0592200c5698b131662052c57b42c180421d144578775115220e40098e37065619e41db82c1017202ec0499187066201cc2cf8bb901f6047c09d83ad099a0e6c4fd80c685831d144548679028e1a2435e8e8b1a5a200c25f850b1d7a12620a3c679270219b4160814686ef19e42da921b19bd0cae23d838b18423e3c75a42c9957e2adc5328aba830b16b400940238aba378a010c3c31f2a004c01085430aaa008c1db8df715ed008e2a18df716f1008600980210046004c10b867922960b243a288a9107221341db832b0b0e06149ef8af712062c4a195d3f90d3e512c26f8e8a8593004c33c914b0046085c484873f115222bc41c884d0eea0b242c393df030a2de44818b968593004c33c914b230a008c10b869f28964d2c26684df0bfe1b6434493810cda0f8c24481c88047008c009410382063a2a0dbc24706ed004e08a8013027206dc5008e2f047e1ab45b5423f8cf20af41bc809b012a0e5c03f8ef11d6e2bbc0a084750ce106de0098139036e08fa150c2bd01120de41cb807f01363bc4180856e847f273c539880314021a243498b0916d506de0098139036e08fc15e92c707a60f4423a82a0847f004c09c81b7057a39a44a987011efd06de0098a0081872ab412a8ab08027045400987152286030a093c3b91469004e1e18127036e004c7324127878606dc09380130772290c3908b7a836f004c0db83c316f106de0938fef16f5049e061868725ba030c0db812700260ee41e18aa083f30ee452141b7818607d4093c68725521d3c37e86028187004c1e18274802704541648f7500260b2491388af0d0e15dc06188a910ce4ff4123823f024e0ee45ba412780261c6c5bd40c385921a1c96e871b244e229c00985e1059222bc34385771152219c9fe8247047e2904516833d0fee092c47b8e81008e21ec98982c711622184426883903f22a1c53185530826049c06184f50ed21b9c0db423f8d0e4fbc19687f310f2025434486b509c23a2a0fcc71b00260b2491388af0d0e15dc0fc8b7b14c507e6343832d09ca1422009c115082e07d41dc841703ea28fc1958a9d0ace004c54241278e36154c27990331622391c5f281530fee040409383ed0f7617943b44013867a23d44799227115e1dd4454886707b610447cb801309aa1b7c34d855709aa489c453913d0e361a644588861115e207c3bc85c90b2a0384431879f047e1f1c40d81f90c7211722b3cf9505910cae20b922711520cac54294ad0c0a2982195c2c9082e489c454883909ca451435a86890656161c7b18ef7295a235c2be854314c210340a98a7a859304541ed8567059218d491388a910ce4ff42f088af0eea21ec3178c308c6b105c67c42c987760f6c20b8567022a489c4578775115221ec43382c9142628542f093fd0c5f1a347d48f1b16ed0b2691388a910ce1c6c1db81f5145a17849fe868d0591159e08a8566882f045420b46098d122c22302c5572859159e30094ad0acd164e23d81990e12164a20bc67925ba4aa492d86fd082e180e15e8a2926de3a2a2ffcb9304aa2dd22fec2bd16121afc7bf4255882a095208cc3b5023109161a882448027489c457877510ee177c0098fa7088a23422fbc5df1c0d177655783bb144117661dc8aa4848b17f412244d1804e13421cbc5fb072d16de2818e0c8b4f3d44786459f9f9619522c9ca39030b0614750458b8e4a26320cbc1d1032d15e61e7918c8adf03ac5374427884e0edc1dc8a0a84eb09d41db8a3084eb09d450c4567882e1d922aec4491bb1153633d8379135a01fc04b8e8b14521c2c73f819d2699142635a868910f113be38a933a897319ec15e8aeb1d6e1af40054417a44e22a420b942d0691094617a825085b71cf416d449b810202142c0414b8bbe052a240c73d10a104de38481370a4910a62268eae84cf0ac41334263876e2b3a101c2630405109e55883bb1445105e2aa8348873b3a3c2ea439b96ea4fdc5c943499c8a287a16dcf1d11f109d61dc8abe84d30aac78a4263876209d20efcd0d258506460c8818d03be058212cc115140109562aa8152847317d45d3414788ea033a0a0c6c30d82033a098c67527c104560328131022a050416d87d50c92105a0a0c147022a1cd41a48dfb0e2e0e6ca268ac10f86109c8b5949f005e17dc2b384290ab9045624091a7090204541e78733073a45ac13482590692167ca4f8dfb0e2e0504131917509721574087858b0a1211dc77e856f0af905062408ac9022b12041ce949f023e45ac1348259048e0d242cf8dfb2102019438b814707a2193c8ad872f07a60974152854304c645d498b810f04723bf472c8115117a13bc28384290afa17742c3919d02f2095424d8c0718720504623449b8936293212ac88522d6091c526860510da219c4308893237e095418784cd1699126e302886d10c246fc61685790d1630aa12ac54d0766133458c826f162d04560858255022a126a2c5c48121021c5c12c82690a1217fc47e870e8af3303c6158729036115be7a992e11e0112061a487c309011456049849e8903513424042a18cfe1abc4598f6b066906c621b82a0800306c45c78000890304c40328416826351340988e6d0262) (q (ReplayFast.packedGroup 6 0xb3616a81de831f367c28f87050e1a3cca01fd02d1f9a074c06a818f054a0aac82c907f007e232c16a878d116e1ebc17884d3059a41f211ac4d3200503de0788303211a111c84240f18a3a05ec033941d097651745e040ef9b3e1d3a073cd9f250503461d4907c80cf03dc84580bb00ce4234228844b210a4a5c843406780ce007c03380bb2122034494b908481a308d484780f7211612ac06884531cf603c407380ef20fe3c8c81686d705ae170418a423581ee422c255806701a24a848b390852112114c03e8e7b030203c40738171205a41fc7918fcd05ae0bd402f81d32409019e07b908b01a2081484380f101ce03bc03184a7088a41fc791902d210a01dc16b878b00ce424417a8797011b074c203406781e241fc03180f72116129c0738f2305ae1e243c9883510120344046908f00ce42241f788e308d6159432983f30d9e16ec36a915c80cf03c483f80ef205a039c7918d9f07f60fdc83e80670469101e0b88fcc811b03c483f80e71e4603dc84580ef205a0b5c3c98835094e03442e081d509ba1b5404643f78cd60ea42038ecd28bd019e01f87e300ee03dc84580bb05e20ad445280670ca6400c847857b09050b5e4658235854a4162046c0f72116129c0318235211201340738f2300ee03c483f80d1054a416401f82d505ae1e2404642d781ee03446cf886305e241f433583f709160ea431286210c86169c94e4235809a039c79180f120fe03dc84584a700c6034405d80b91b3e0fbc1529059007e232c16a8789116e2024178846b20fa194c46f86cd07521d743218ecd23d6067a07bc0ed01e63c8c73d92c30942424407980f7205a03b479180f920fe03443bf878b05ae08d47c442cd875a400a11ace7b006a007ca0e80571196023482c82c7059a184411a907c8bc34214950908685af1dfc3c582d71085128607984a1283a03e483f82f501e639ec02e80ed1e4600d407b902d22ce422425888a520064b0c3bf878b01f241fc0798e7b01da3c8c01a80d1011a0b342dac3ad20f912860798e7b259a421c25084b5889e4232250d2cd210e12d407c907f05ea03cc73d80ed1e4600d403b80d123f203dc81681d503a2074c84790031f9a172c9a383cf1ea506be2f0809d094213340d7436d9ed61272158c1a110bd002e32a835506da04545d985b50b5a002a12bc2b905d1002e334800b1ad6341a005c3c3077e19a44f782b10cf60af4005870b075e095c08a85b517650ac61e18d1f077a2fcc3938115176619a468c882312e20ac419294250b6914664dd88c30eea25c4626851907890bde0d282f68cd32cbc1db8655822a2eca2dac3b91531167e2c79481122115e61d8811503e90d363c783b710850cc61f686371e76022a18fc4bd1e51067e28d842a8143083c1d0831f0caa028414f829305560d3447f90231cae16d481640a1855619a41de83a106660c7c198820f0caa0a4c102834b0af20c3c0f681a907b638dc0cf8ef31dca061c25186751aba04fc17d927d0e9e0b0c24b859f039201dc06a83ab23d6454c3a3873b0ac618542dd80a1251e1f340e98abd1c6919d687d8eb3089a43c232ac1ed0caa3b8a334ce370cd119be772807f0d5119a62638668833f4ad40cf41958f6e0652334c1ed1de5196e2b285ae8cab020406088728c7b04042b488e6837f06fc517463b875a072231cc1ed1dd918d63888b2a8c5f0e9c5854273879e04e212fc27304be00c215bc0ff056d181630c84b528d5180e031807d095a1e622ffc2f3292d17ee01081388bd33aac75885691c850f1e1e386a7196908d611a811504ed17969a6870b033116de09f8bde8b6b410406f8225014e411417d82d30c2a3dda1e3c6a7078d16867e785b88b3f3d0c701844d1e8915e602e80631d5115de25b84b521dd15be4028c188acf4aac9db87628abb12fc36840198056006413b4541a10e12cc84742e189aa51c2000c00105c2111c5c3450b8b1e142a13ac01504e9142e3928e2311da3902284c5b716ca3dcc61144fd8b1e13d62e2897d1ccd13461fc8f6c893f3dac84c43df95260f7c5d6445d8d26343a1efc125190506fe1ef8ebe835f06bc0df865a883b025407d43cd912617a21c4c34f06521a04619934d057a02441e6825707110f2e1a783cf269a0f2c12b84b9064e384a12bc5fb033a39fc12b809706f106c612681b0873310541cc44178e5250dc4ed8e40882714042bc44118a8e429a204c4f10a8e2a9a1cdc4d50b1508de11b8e748733154439184370b1e21021c5d1670a82127a1b6cc65188508de8268408834f08dc0d3432b8cfe3dac19588f11e110cae33f8f6b019e1a5403442db89a200c20dbc679269611ec0db42c989aa0a12160c6e90939005e00b836c82631abc098876303da3daa0ecc9850b42033a0c2c679083a11e424c414b809a10aa063c0210272004c063809d0309031e0638021022a052c2aa902a8297004c0a5809d0042061409c414b804204e433c92dd004204540a541b789fa19b20c2cc33053e0de20a5c745115250b481541478cf2452c74d4021822a008209dc67908ea12fc24c40218042031e38a8b2b0025030e06183991f7d030e0eb81d91fbd024e07280dd1d5900861e18013041e004c010809d03920eb419294248043024c01080150025024e009820f0cf246141e0802105b60e8400980210656061433c87451152) (ReplayFast.packedGroup 6 0xc7c4803d00ce22941778f288253129c02f80d9007a01dc1f7808b0a721e343c487a50f5e1da4404812915860cfc23585350a7617aca044197832a060481681711f9a074c84580031f124a8484785c10149065684580031f1200f48428453111a39ec3c687a508a242340ca82a502520d6482c419580063e2407f840680d70fe42b1851b00d61c3a0c7c0031f1206d401e84cd1f9a03fc0e98163032a1e94095850d02fa02943c485bb0a8a2024846856308e2238c843818f250106560018f890f1a05f20b1c0031f1203fc0da803d15861eb43d891d7069a04a2088c461090a122408890851e461e343c7878b00ee03543d787cd032a400c2008162832b000c7c48543099a040426d81971f6e134c203416382c607a42bd828a82c7421c03180031f12019c847854103aa013c3cb891305de3f340f28efe8227000c5c88f888223000c7c4848902fa3c8a02dc06701063b9484780031f12252c25f902d07c603840ea9003035615a40fd8a891171013e2968537080e4232020c04107f2013c026842b0c860b4a027d08b22ce422473d80df00063e2401b85bb009e45749038832809f010484583f904764244169843b098e033403386d50dae41fc027838b0d0e175c10e8338809f0fe40298e288097422c02d8e7a8083422c84280410096055c0e790850b76422c0018f8922ce422403e84a5030240b40b880e3014a3f34791805f171606a4352928f0b521f243e78825106a3d6c26e86530d221b544ce909080970104842908b0096114c0c08e7a80970104842908b205a055c8b38407210a422c84484a500fa038c2dd80031f12019c02f81d3014a3c8c03f8b8b03521a9494787c90f9e0bbc4128835019e3d6c26e84c90d224242020d085211600fe228908c8007000c0898111005a058c843803f210a01048468d9f08a2013a001c163210e00fc8428041211a000c2288455211639ec0258115029e147c281914c82c700fc842804101ef111c846403f81ee421c0ca9089095a058c84584931e46018c020908d089e39ec0b281751f9a14c401f419582c61214845416381ee421c02080f081ef010484680f71cf605947e692cd07e6422a07bc0f7259a422a07bc04100b7115c846404fa11612ec21e40418082013c02d908500ae14748fd86830715016e013817b1cf6013c791803501a603dc84585d10b9640b4847805b211212bc1f68163200606b40ca8826835b422400184690aca079c27f41958f024b0a0b1c1ad0661055e2298e7a80b7459c020404f80ce000c6cf9143009d01060bd8205210e009c0bd85d10b9640b48478041210a059c7e6853700b501060bd941b1cf5000e0ab80031e46070c01385db008242140ab80f72115055e001813f9e46043e6cf87f08083000c7918493008208148458041210e05ec078c44b211901060018f230386009c0208e7b02f6176a020c0031e46070c81681c12006074401385bb0352422c07181fb0f9a115c846851d0605000e0138041210a000c078810f0082041c842410f8bae4a8410240f1800606a40de900301e2058c7e640f1832a39ec0698789271d000e0138041210a03c40bd908d035216ec0b281751f9a04fc81686a50f961ebc001908707f2043c1fb8234800705947e681a9004e16ec0788175205a1a943e4878b0f961ebc0e9817b211a14c40ab8003011504be84882f520fd03c606a82112059010602080d301aa39ec0ba902c8083009c097908d041a3f340bd8041035216ec73d845321161744078420d825e059c846412f825e3f3422a8314825f01040d480270b7604bc0de80f0825f400c02081a90832022a078d02d255e1a92058c6d50dd61b8483f909105ea480a013c0b102f603c4013908501ee5074097908b031f19145e040f1816203c42b1412f8162009c842806701ee50748a7908a816303c48468c55211a193c0139085088e421c058810988aa39ea058c027210a4a04228908a804f03c42068027210e02c48468c5522b60424847852d089e112c73d8175205a1924326864f0b7e328437c8ca3050a32aa084c0b101e2423462a8027210e019c16b864f22ad02c60588107892203ba058c17b004e081202dce7b09263c8c2429089095a0fbc069846300b610e496181d30efa10d43d588091132056c235810702121cac2f386a10c39016e73d80d3006a117a013c05701e2367c8fd802700b60b4c2f686590e623154106405b822a3b22013c0f100ae0fe48fd805b004e009470f863f28c5016e09780f100ae47ec1fc8d6b031e400c03c8031063a4234053909100b605d40b282ab205a1934325929f1f9a41fc47c9281211e017c17a80b12115016e268908d0446180473d805b0c9610841d4405b9cf6416483f805b1e46124c1d4c45721150c7607881a9031e400c950817b02ce05e48478e7b1f9a40b406d8a8f06072ae43c180db247a41620c7c0f1021f015c8fd8081021e17c41fc8683031e07043218d78831f015c8fd8683022a0c72078c0f12116063c8468303210e0ea41f98fcc87ef14bc94f908e87e7017c2288457210a39ec15282ab014e05d482c907f212240b407284ab05ea1b5c2e181d308663c8c246877300fa42221d4c18f211a03c48458457062b059473d4303831e423407882d78896422a0c7c0f12116147484280f788a605ec73d40f181e203dc8438303031d))))) (q (q (q (ReplayFast.packedGroup 6 0x194c30a805b011b132c3b086d280b7421c077908907de12b47e6804f087200f43d6882508d6179c32988e323ae00a40018f8901fe018c03e90912832185c345869d054a41640218767044608a41d690030ad6023402d81a925a9023644e8801002240b40338eef060a0ef41b784bd058a0f0c35a8bf880b7004481681e300ce08843f485cd01e2422a01ec0ef2112421c7e683ef095a00a40018f8901fe018c03e815d09a6423c80182a520b2010c01e846b104e1da411385b4807b019c0408ee501de00f2027c0031f1203fc077908907de12b40338813102e20943d8846b02ba134c847900301023b9401ec3ad283100a601480031f1239ec01b8fcd01fe03bc844908707de12b40318011205a01f4102844f211a03f4848803d211e076c0ae929b0f5a1ed41118825103611ac21c865328321a848f880dd01a641fc79182dd1f8500f6008902d1b3e13e2014cfcd01de422484384ad002240b429b8531211e42340f185cd040a10dc8ac879525c21b542b2875101fa04a44719091023a20aa008c011007a3c8c01480e7210900a6008808d2116170407180ef211212bc0ea807d08a639ec2288445211a421c0b882ab1f9a41fc02f8251021100460278029011a0754077908900063e2402d810f1e4603540be80a50f1a1e242c487af00222b0c02e81971f99016e0779089022242140018f89011a12bc09f83ed02fa3cec234404f822242146cf908d08aa39ec2239087009e4a64940404fa11a044484280ef2112000c7c4850f011a013c801807d095e075401484551cf602ac02d85650cbe149c0d485bf1b3e10bc94c82ab20fe2b64070928f1336259c188890680b742340018f8901de42240468111210a013c80184af07da02ac02d88550b35016e6cf852d268e421c25d914d0882100c4d8404f820206ac2b49289104222e2014c111210a02342c380ef2112000c7c4806705de016c0548e7b009e421c25d914d088200a420180cf0146423405594650c92143c0f290030b0a15a40628c6a814702a473d80ef2112367c0b880a3031e03463f88f22814702a473d808d02e23f3405180ef2112044484283ed00063e240d58a8f105218da027c04f011902a603681111b3e507425d84410c4e18ac848867d05f2034202dc11100b63f34054941d05de019c25d914d00524b2a054c05b1f9a044c83f82ef022242140018f8901520404801808103ca04ba054c05b1f9a044c83f829d20b202a40518111210a02340ea80ef2112000c7c4806702c641f417c822721221dac90e88050f9a020403f85bb17ba07ea0b1c05b1f9a044c83f82ef0222421404181eb025f226c843844702e24232089c06705e20bd483e90910106487202dc0a905de03bc8448111210a0fb40018f89008a023425781d500fa03fc561929b0f5a20940898e7b02c63c8c097907f0252016a097c22301de422414e9059044e41f416e82c50ca611aa02dc0ef2112019c17882f520fa424402d84bf0b7613b2089c7b10f06044a094c6eb0dc204ba088c1111f9a02340948163032904a629b8128822303bc844808d095e075403e80031f12044473d803701b606b480181e523f206d6040806705de033c25f909105f216d20d6ce7b00063e24077908912da0232088c11101de422404684af00063e240b8908d0b7e06b40da863d200506d60408129011a05c484685bf022203bc84484af03aa01f40338063055641fc070928f05ea487484841ad8a5a04a20cbc1711cf504460018f89036a0652046c0ef2112023425690870962042600f90908157000c0f7818a811b023484680ab210a04240018f89011a423405590850a1e423c0338111212209f47728f23010214e408090028223000c7c480ab210a011484781ed00ce044425e8eed20fa07bc17c81971dc6020403f9003038a1f4c79188c71149065e077908920fa195c842907f054a416415a87eb105a00320cac4931e4502ae0018f890222124c79181b501550446847908b011a4234228844b0bc1023684780ef211201f40018f890222421c03184ad07de0654845803d040a038c791808d05560a940b8907f20b23f3402180ff04fa424417a86d70fea1e9c8f2872d086e14d41a0822b126a2b1a0cad08f097a172c03384ed1b3e4a6201ec0031f1206d401e412b9e5a16ba088d2ab098e10ec033800302221b7402086490ac5044626385cb09da10ec955868501ef19142b140efa2ce03bc7918195205a000c7c481b5007a04ac07b81112839065609580f70302459ca0e412b81ee000c7c4848d1e46459c242803d036a40b40c0820481ef03dc79180ef891e03ba07bd16701ee4214242812a81ef03dc843412b80063e240dc803c82534b3484340d981a6406a055c107007b04ac152812b20b2000c7c481290202400c04080ff1f9a422c06c803d00ce0aac83f817102d20b54934908d205a1e442e188d30ede02ac0ea8317211e3b940cb412b9cf6000c7c4908b01b200f480d4129a11604a4846812b0896459c843412b825242340ca908b01b2000c7c4803d2112022c3c687930f4a20d409584571cf6112c2a8908722ba0aac053907f032f1b5c8484129a11603640018f89007a04a480d8e7a8253150c0ca840d2116000c7c48181205a05c47e68197210e129c0949089035a074c05241ad810a422c2dd85c1211e130c14a900300be) (ReplayFast.packedGroup 6 0x15607e8ba316b603c45cf8067173603a449e8cd11ad62e6405881f50bea17f415e8b090542066438687010e0e0d4c1a883970d7e2ccc02a81ca81fb2e8c5ad80f1173e03a407e81f519a235ac0588b9881fb03c45ad80e9127a0f2c66840f181d2019c5cd837503ea4dac5d080f1007e408478c8f99173103de03386431735019e30a8067174603dc5d084d9114e44f407e8b471c421a24074813916e6031c5cc40fd81d203f45cf868101ee019c5d08ba316b604040fa88030d1203a449e834f057a2dcc575934d17321c2437e87031dea091c1758cd1033a025c74441018d3a200a07ec61501ee019c5d084d9114e44f48858ba281ef019c5d1864f173e442c0338ba30c9e2e7c3268b9901df177c34988bf1182230c43388750625019e03380ef26d62e7a033cba10e3a1d04454886701de2e7c0748681127a26bc6b5809d17320ca417685df018e091c03340f1836603a2033c3d50e6e181c9fe840d03ea04c403383d708ea0cba077cb5b01d203ac5cc80ef03ea03c4a1b8f75007d03c607781f501d2219443388711126509c1378461099a05bc71640ef81d208fc12389e910d622bc77c9361174103ae6b580e995b603a45d0864d173203bc5cf80eb173603a45d08b7d086e03c43ad855f174633343fd840d0cce2cea078c8a1007d03be074864f174103ae0748649174103a699a8b99011e2b6a073c125007d00a6a538865227a442a008c5a30022383c1e1827301d2045401483c3133100a607380110e6a4fec351802928f9039e2d18011176e1b1c73b93fb02f226fc07580e70b0103ae0088e7702f226fc07586ff1f5503ae0088bb70d8e4fec2bf80e783ce042a008c56d01ce26fc70885a31c9a137c00887050df6107a008c0110d9a386a074c5a327f615841c940e781ce03a407580e681d3045440585a301d2386a075d3fb0d6e046a074c70515b9039e07380eb017202ec10a80e901de386c983868707860962077c3c3022a1b346198a0081d74cd49fd85a301d6252c2e985610ca103ae0f083d101d5039e1e193fb01ea4b6c0f0888705fe039c075ce1b0e0a0762073c5a3098a45142be40d18d1a167a062c1411db9026e34985f7209a1b6204ad25b03e9023e1de802080d3492492586ec808b192c04a80450cfe11ec1a386c506f619c417b81a30d660dac7b5808e808b19fc022809501ce026c3238069295a0ccc7c7801707860efc1954069812a026c0348139018901a61e786470cfe0114073806909ca138427489271e7101a633f849d01a201a2073c1a1192d03460758962818b011432783228137025433f934f1ec615ec64b4095812a11ec33f809b1abe11cc04180450e9e1c047c181ed057e3dac06287610669031633f809508f6011404d874f1abe11cc3808f83057e020c0f68f6b0cfe243c19a409b8af61d3c38b8f62812b19fc3a786ff075a160a022c67f013601147c78f99289a064c19480c505da0b9c04a82b90d963dac37640c5808a19fc3a786ff04863e64a2681930b263e3c04d936b018a0ae416f836c818b0ca40c9867f05d2025477286ed09c23ce474581391331011604d867f0af611cc022874f0e020ca40f683af1dda025427480d0808b026c23b84730af6021433f835303da0ebc776832f05720254176849f1f32011204dc49b018a27e424d857d0dfe141c073809b05b5039e7c7867f093a0b0412b8f6a81a319fc17482ed21320aec59940c58b2604547b140b18d1a1a1c0d740ab8d1a1462054c3b903e1029631d82e8814712540e4406ba66a2ea45c2806b16ea1524492888880d74cd45d48f030e2a450c7b7406787aa19fc1eb840480b7165c60f404f805e007413b404b94821a4c51e4045a95a3862020caf51d6500fe01f804117fe193c324864d18de0f0c01e403f98ee012c01f8c6f0042011201fc03f1ad62bb2025c3bd008b2ffc020c11516d900f663c8c75007e00f4576403f822a119a01ecc710d260f6c3918325168a091c28c808918e500a677380118616386a001c045211600a4020843b0806110401f9085007a39ec008902d0006019c22a908d0ba213b429280f6808b00fc842803d02ad010601f9085007a39ec01484bb08a6422a01fc03f020e422c014803d1cf6367c169862b0c46115c846864900d500fe083802907f200f46cf82d3008210ec025862b0c46109428d80c11de21c3a01ec045211a00a401f83f9002240b403381691f9a0fdc0018f8901fe03bc844803d2116129403e80a7054a0aac848905920fe0bd407286d723e248540ed907d211e131c777403fa10a00f4845803f008b00440c0902c807b0044816818100524b34008902d007a05a47e6403da11a42146cf82a520b203440018f8901fe017c077908907da0114008902d00fa013c3b687670ede1eb401e404f81de42241f680031f12143c022805b083603fc008902d049604b43d0804f0f51016e0018f89002240b4407880d009f1dbc3d5803d963a423c058915880530044816802902da00f473d84b5210d00f6008902d02d200a68438011205a3f34014803d0a620604846403d80523f340779089210e00f43d6882511c6013c84785692006004481681dd03b6000c7c480ff01de4224256807d03024234223844b210a422c1558493036a41fc5908f22809f421c077908907de12b47e6804f087200f43d6882508d6)) (q (ReplayFast.packedGroup 6 0x4a46768ccb0a16447468581b722c904a6217811f1d91049e658854b0a8e33b408f8c7e8237009c1c6811b0c9e4d84131411b800210341db833d0156177c013874b0e321c148ad83b905b2529c432886f227a1ffc3fe835b048e0dc408d864f154a3394217918c8237009c055874b0e321d543ab869d0a66193c5818a710a9a32f2013c02701561a4c08d840d0e961c643268127055638043aa88bf10ce529c9b08e14824f046c32482d30e221d3c248834a804f009c025874b0e0a456c0938cab0a8e00fc79a8e78824f009c36a80ab0e961c148ad854b0aa204bc79a8f20804f0e34093810d024e012c08d82070c920e34388864d004a06440b0802725260a4c147838d0c9244bc36a80ab0e961c0c8ad830906ce4d8424b82d1163e2c1c11b8b36804f0b4c36a874f07ca125c248802721da3abc7ee865d1e8e1fe413f4127800206240ba8fa08237046c1aa80010c920e3418c843f1782110472780cb081e083c2ce8b0c823b10fc220802f090d046e3a5870500020aac0938129023a046a094c001003e0f9c0ba8f9b1f42111c7ce41279d76148a08ec0ab0d261934155915b07720f9c1078a671526228453a411b9d763e92055c64d023a046c324915b0c9e0edc0558cbb1a1233dc5988d1d0a96247c26a81ef0b922174a178f75191102ae8ad86490e961c0c38c811b023a193c1db87070252049c05581331959049e65c8b2d0b1e152c1c8891e8157456c324874b0e0e1c0c38c811b023a193c1db81290e961c64381864907b6049c05584d50f821a240998aeb196d04ce2a5839a82530f6c4e68ce9162e33d41dc8a83015623241df84b919e5049e08e811b0c921fb47b8411f8e961c1428f871113c63d5208ec11b0e96192421783b9076e0df4508411b822a192408d874b085e0df474e411b822a019c08d915b0c922ed42c7874b0e321fb49b581f510fe2ec208dc64901cf04545c0404b843a0e3408e40018252012c3a58707023e0d84324813300022dc408d864d174a10241b181f50dea3a72000c1330096047c3a587190e0a19248ad838d0252051409380e71e260874a068faf06fa48a41209347009213345e0839d0b0611ec2428001152e0f1454a4127a2b619240258133025205142dd8126828b2a6c0928c8881cf039c5414127823e04a408d804b0e961c0c382864922b6163c3278145024a13c42a28a97024e1a3454a81b71ffd0516324804b026604a4631411b80961d2c08f87050c92046c2908c58827f0ee4536411b8e961c1c08f83610c92012c5c08125025229b2025c64f0096046c3a5811f0e0a456c290812f98c2193462e80ef18ad012e08d811f0c9e1934025874b0e0e0d84382864922b610dc04d8aab1a96148c03385af16760b4c2a5911c813710dc5bc8b7516de043c3fd809b00aa161c26685d280971934327811b0096047c3a587030e0a19248ad833d025e1484098c03f0262324c64182370bbe323c5b081b718d904c6087850b191631fc0db85df16c231a2097c11f02361d2c1be87050a4210bc327864922b60e3410e940d1f5e48a412085d5268e01cc1558049073a16943e98e170b0611ec776921d140e09ac417411b823604bc092813122b604a453a413182361d2c383811f06c2456c32681290a1a22841ef412f82361d2c383811f06c2456c5c4864d11422eb208dc11b023e09a47d7411b8e961c1c08f8361023604c4033864f0c9a2e140978b7e8263046c092864f0c9a04a45348a6b14e204be20a82c88237046c09781250c9e19340948a8707322a42097c74b0e0e047c1b080670b1e15143a5811f0e322fdc0a883910315049e2c781271221046e278874b0e0e047c1b086930236019c2a2858f20aa049e1a288c502a221844f6818a8237456c092812907b6043c0f8404b825e193c1c681290262049c0928a370c92012c09f874b0e0e047c1b081450c9a046a0a2c71906fa06c45014127825204cc098838d024d04fe09981310c920e345eb8125025228f2099c74b0e0a047c29041318e96047c3828521071a1d2c383811f06c22d041c686490e961c1c1b08b4b168622843268b48825f456c3a58707023e0d841c68b5303f204a61c6820f023b0624086411b9692049451d40bd82360e84094811d023627147aa83c30d5602f49fa924a823704e41e7854f025204e4587811d0a86046c38d92271152229c433812f266a2f9c740824f27fa10341ab86670a3e16dc29389371fda140c099411b8252306c1d8811b171104a62a781150252080a097c1f507623052094c11d0252150c78b4129825a04747ca855512ad047608e81150e7a40840948c7d1ad60edc37141298252047408a848082530ef42fd411d8a9e04742fd81150a86155c02a8ca1134e0edc1dc8afb14d204a4991412d8bba0edc5ce41298a0a140c12f8b64823b0ef408a82e3076244a208dc1450d1e50cc09c411397e210dc5f1411187620152087c54b0201042608a8b70804b00ac0128f3724c5041e01781ff1f8503be077910a8203135427e40fd87fa067a07bcbbd0a1103c6112828281d70e942b0842e80ab019c02a40e981d2015602a8ba101e200840758b9881e30ef402a40e981e207d42d880e881e301541de805501d203c45cc80f71742190c2de8267173503de078864d1731015602a83cf01ee2e64078c067018e2e82033d36101d1) (q (ReplayFast.packedGroup 6 0x178c5aa41a3833e051c0dd419f877a280205ec3cf0e8a489c2758115244e1d0438f8b89076e2c1c3a284ef017906662ab803e832f1bf43898c9a8023004494d4195802218120c9c0110d7106460088630815f0044057418f802247e20c5c01123c90626008879c82f30044a5c416f802221a20b1c0110ee50576008946a82af00448f8414580221d9a09dc0110f2d04d60088798826700443b44131802222d2097c011115904a600887ee824f0044451411f8022473208dc0b50aba12fc242861280b7016c61e410f860245ea052c55f000101e63a8807926c201f61ed8115217501ee08a902a80f34d8408a8f4d0786014203ac3b1039901460288ce700ea193466c407580a2339c3248cdd022a2e5c748805119ce00042af8c9f114231b2028c115172e3a4408a8b97077a00841db8cd91ad62c4a008c011079e014403a88a90e821c7c91389b4802301ec008811500f101ee03a88a91cba014203cc3b1125501d608a80a500ea13bc08740778cf211d409d866c80eb046c093884d021e01e403e807700f64be403a8115023e0ee415e88e9013a50941548f2e80eb043c03a8592824f049c00883b3026201f403c884d25f2245408783b9028e236a093c90b076e04ba08dc011076204ba087c10f00a2049c08d9312824f15e4008410f80220f6c08789dd024e35ac491410f80a2043c08dc87d115604ca087c11b025204d40a2810f0c8627920a2c145266a27820a2c051023604a409a81450dde1d04454884d0c8601e403e89e5008a26e42ba89a8828b01f403d8660825301f403d85e70cc1046e028801107b609ca052c12900230144008874100a21c7c39080a512b50046008814502ae057402288a9109a014403c807d295a0ef4010811b13710576028808f13c1055e08a864b12a235ac307411f80f201f408f4145802202941e188a9028a055c0288021114e44f40ae896113ba279439082bd0eaa442c3448c3b026905766b5814482af0144010887b00fa01ec98f83c31ad627920a2c051004222a443d807d00f6051498f9335078627920a2c145124604547c6414580a200840a28eb9123905161db811500a2008499a893e823f24cc97c8938814b0ef4008c0a500221b22087c05100fa01ec4ca40118022260c028807d00f6051445488a710f644f408f8989263e25fc401910b021d047e1e7811e828b01443a0871f12dd047e05286c900a204e408f82cb12f1047e02889590e4204e403c807d00261d04454884d056225cc2b984f712dd00460288f9912f2031c08a8931023e239403a8011076e0e244824011822a24c40a28f9912f216ec028807900fa25fc1db9313120a21f444081b31156214c4b5922725f200420a2c051028a192c4bc80c701d2241408f88e500ea0e220a2c97f028a22a443d931312f2047c4728d6b002905160288133817a1d12098c115120104be08a8932823f0ee4052410f8c1204d2028c11f021e014408f83b1130d04a61d883b31201049e1d9897e82374be44c94113a69a0d4c1e980c4814b0454498405180a20294081c5610001029608980a511f60ee49a78954814b01d408d80a513ee4cec37e8a290cf60af408140a58236014410b807d00f60f0c1e083bd077e27fc4b2872713ae27f47348681065a1c0405282cf0122175c33786ec80a30f0c08f89ff1366049c028811f025e01f403c89c10252268497c884f108a20ec2a291770ae21114515412f80a2049c08f89c10b1226ca094c68f099e4b72093c05113aa26dc1e189d9077a257c4d287270002150c03c807d09ee165c2ba884f107621142af853d007e10dc6c281350c82271a028c051023f4a4c089c115099d014602889f7022a044c47d83c313fe01e403e801503420ef41df821312ca1c9c08f89fd1cd22b9c6bd81ed09863a4a08fc9ff00fa01ec4eb4051822a255408988fb00ea0d7c0d083b712520af42a6934d0fa20144778411b822a25541db892882270ee4087c11512a900464b98989002225da041d3ef010504261d8810881d3031c1de810f01d20b1c08a8f3081d3023c0748115021e044c08d83b716764f7a08dc5012319044e08a810f011e0b1c798808f07760edc02a82c707663fb427d902a821f0f3c06340e9822a0b1c50040ab8cfe4882041c083010a02fc0608e308137266400988ee80cf356c3a7404b876e015201ec0b9246d00061d18000804f10ac02982a68003193c08a8001004e02ac01e804b01de19345bf404b807a009c0558001021e012c074403d8c9a02ac000915b171210dc013874b0e061c14324803d00ce13542a5823703ea06dc59d85af223a2f04891403d8002456c5d68b890156047c450809a804f0454000864d17521fb40fa915b177e009c05584170a16015408f8b74804f000408a8b848003193c0138001076e4d8458140018236193c013864922b6193400081270a8e152c01e40018c9e1934000833d023602ac3a587030e0a19248ad8113009604c201ec04b0079044e055843700020cf408990ed004e193c326915b1a2602ac324843f276e012c0ff8ced0a16342a089c5df082a1042000c11b0c9e000401380ab0e961c0c324915b071a2fe45f18bdb0c9a2fbc0898547082a105c8838bf526324edc116411b8b3a0006327811b004e0d5405580010e961c0c382864922b619341698cb11a2610dc01281271f62) (ReplayFast.packedGroup 6 0x3c438a8453089a033c6d08da318f62ae40538d4f1b1636b417a86d70f0d033e2268453019e0a8c6e3871515723722067c12705e6115c22980f1001a00743898711055e19440b780cf1b22365c63d80a7254205cc6a68d9b1b32358c25581db102105be30a801d1316057679e8cda820f1d340834127801a00746df8d37003a114c6dc874d089a36ec083cc7b071503c60c8862d001a071414b8112819f338c6ca40b98cd608c2006c107003a1c4c38880b90ca218540788d371a8634c40678d3b088e34f425d86270c5a351c6998cdb035e0c343ec8d27104a01fc07684891a7e003469a83051dde0c7c2ea40cf9a62350c00e8d370e261c543a68493002e0bb469381991196137c273878d09c61f6c0678cdb061234ca078c7130e22041c05c86510c2a049c25d81b70e261c4408380b90ca2185409384bb252e02e43898711020e194430a81270c4e18b40788455036607646d040f18976017400e8dc11be636a406e82f501e20c343ec87db1aaa2094076848918f637a46ec800d096236cc09a813d839e3bb2093c01d037206ec0de40b98e261c44328816f0172161c0e481c3020e007430a81271b1e360c6db813d1ba600e406d81d505ea15dc0c741278386007414b817302ba36346c08dc51b3a359c25b8ce1024d057602e80dd039a35f46cd8d8b03aa12dc057922d02b907360e684b7095e36b46f6830d091235620e6c0dd039a35fc6b081db02f1073606e81d502f236b46b282f5024d05be0e680b90392041c00e84bf251a0d7425f928d0e221c5404f86290ac60e3c0b984bf251a185418581c3003a1c0478a83d91efe0eb40e788cd03a205bc6c98d871b46377c257819282df0374259816f1ac605e46b2416f896614dc0b78da51bfe35ca0e8c01d1b76359c6bb8dff1b79073605c85870df61d8c25f87010e221c542b184e715dd02e60e481070e221c5c0e880b9039a02440ee84bd0b9613b410c891b205d077600e87130df61c446cc87631b86194404f86290c2a37946d58449061a376c2498d568173041c00e87130e2202e4066830b060a0c2427685cb0ca236646e18dab1bea36d430a830d1116355c32b84891bd50746083801d193a0e3c15741cd838600743898711039a07446cc8dc30ca20a5c30a8dab03b3336c8f4877d184d07460f683a107b1073600e83e71ba2072e0f683d88393070c69786e50b9635140e281d50e261c443288615020e34c400e8d371a660c340c98d27095e122469f41c5852e34e20e1c7110e2a17442b141bd9b82378c2248dd9092635546e7830d052e36a20ddc01d08aa113c6ea8dbb09260b346a941b99a62364c2278d96836f365c22a92971b2106ce00e8d3708aa36e20d7c01d09da246c07681991b8236a41868d5483331c540cc89c283231c4c388865081371c5c04d41078546041c6e38d390e261c5438b8e19015a013c0a0c2c703bd041e69c803b020e374c00e8db70e221c541478003028211546e791670ac6372c2e585d1096237446c181d50321050638986fd0df61c446064107813e34e42248dc8813f1c4c3888248803b06cc04f874d22ce0e2c63d8499003a173c25d831b0e020b7475b401d813e1d348b3838b18f612648a687130e2e013c00e409f85523724154844d1b9a1124154809f03be02b66e384931aa1027e14f82c702820aac056914d22ce4b345e08615003a34c469d8d3f0526007c6998d47020e51a469a8a4b0fb1007605692cd035e453400e80f90e9a0aa437584210716027c0d485bb036e11f410b8d82836f20541ed847c835f00ec01c8d90815b03e42e786eb1aba02b425f8e8a828305041548dcc82830aac389871105520a4c0d781410ca106d66e885371ad106ce15482ab1a7106c638987110286031c1e341af8c2a34e40018d8f01be113491e8dc90efa189c8f494691ba506ae07a82208337066c34e868b1a25067668183951a09066e22e8d0a82830aa43a68d390dd63734229844d1b8e372498c8c7b093904fe2588810822737342268dc8818b459c29f85f50415001e568842304da096c0038f6c812302441e1827281231cf41e18091018a0f0c048811505962802062c115079e026a04bc679028219ac28a4091879e031c0d5813f01030af433d809105d630cc193826501021794042811281030af433d809105d60994619832701020312048c07f0122025c08980c5833a066c06241998aaa06620d6cfed076e3d820d5c13f1d720f0c08a8f10827f0f0c09c40e78b120b82058cd1b22ed028633b8fb4804f3864013409d81423802044c1db02ad002e0058c13022a3322005c115170202740058711064a02c465b808905ca30ca058c00b0c9e32e43268cad078632ec08a8b81016204fa04ec3b715fd002e073800b195a0edc6b58afe8017023c005407b822a06bc0da807b035a302405e88a910ce06bc4ab809d035610343059435048e0de460241ab8362301c03d81ad181202f445787751152219c0d781ab1806260459484cd048e1b649fe81b28357045481581ab036b35ac60041ab8356302c1e7807a835706c40778c0680f706ac03d8c01036a18d4604407b9ad601ea0dac13900f6031c1658c0083671a245848c048363192c60081b1022a2d541268ad50652091c6908956836306c43278c088363191c77a8c02835f045471941ad822a4d8481541ab822a)))) (q (q (ReplayFast.packedGroup 6 0x3bc53e4047804e109c0098a77008e0b2c53d4047804e004c53b864b14fa288c03a83c31f260142013c02714460ef403a402787720ed41de8b58803b04545d6400d811a011c013800d003a374c6db82f5013637340248dc9088e01a415286d51b1e1e1c0564049801a026c6e680f3003a36dc0138dd3008e1bec38887150e9a12ec15282991b1e000c5e091670472315430a8dcb03fa0c3425886571aa236bc04f820904223ba415c8048813f00746db8d83027a064a04dc047089611446e481071b8d011e023800d055a05c46e74047808e027a033c0f31bf9011e0338047004e007438887150e9a01a405586ec80d3009c0534067808e1d3437292a122ce172c24c4047801a0a941568067008e363a033c00d02f6373a023c00d055a011c0c08dce808f01a400680b909260a64156801d07ce026c0d480dd004e1d346e98d691ba2371c03380031b060bd402f81db096e011c07f822501c202bc09d81450f4a4a2a04dc00d0e261c4438086fb055a0a641c2809a81731c4c00687110172194436a8299055a03740678d5081bb00746db40cf804e00743c382f519c236b205cc615001a0a94013801d055a0a646e78d8f1ba635a46e88db70006060425b81db0326360a034c0690172009c00e874d0dda1bec3b186ff1be637042e98df11bde378c36b829b22ce15f2034c00d0e221c540348562817310b4013801d0e9a1bb4053c00d0df61c4414c8196813f00341568dce804f009c046c2ad0019009e013800d008a023400f8dc8811b373438887150896044a022c0f3097e503a013c01d1b6e01146e680e5004e003438987110ca20a6415286150c4e000c6c78dc905e60894253844b0262373c0c081711b06074c6b44045801a009c00e8db70e261c44152809f0ca2363c6e482990c2a000c1868cdb1aa202b43f0848907d6111c40d8dcb1b9e12b42e58171036a10e2013c4e5001a009c0228dc90c4e4aac034c1810bad011600680271b9a1c4c38a874d088a371c0c0804d0856175c1fd827d0939009e6e68dcf004e112c6e44027814e11446e3402383822c32006c0dd008a008c013844f08ae00342728de0808b1e8c0114027804e008c00687110e2a05e2013c023001a00743a686ed1a82112c2288d3d014e34ea011c0231a86033c38a871100d234f40138d3b088a02ac6a040278046350c0138efb1a55009e38987150046350c0348d3d00c6007469b800d0e9a03a4013849300a612343768d410856049c667815d1a7e129400e8d37019e1bf43a680b9008a19cc0464045805e033c265800d0daa1bf4183804503da0b1477486af06ee34bc2dd81d302c502e6067800d0daa00743a682c712360b9c09481cf0d95009e011801d1a6e003436a8d27004e351c17a8787199e34c2013cd270e261c5400e8d37001a1b543a686e1093a0fec70c80271a621e1c17982f11a6602e469a40e98c8e0032034c0cf001a00743a686e50b9601a2011c02301bb00340678647255501a600f86ec8047033c388871500d2008c06e8453089202ac6f040dd80461c54067871102de02ae2e5856280d3007438987150e2e02ac6f18dbb00d2124c6a981df058e0b5442b8d9280d31c543888563001a00743a686ed0e2a1c4c00b80cf0b9a01a407d8dde80d3033c2dd8de1001a00743a686ed1b76037438987150daa1184252915d109620c41f4882508d215943b081ed00d102ae38987150e9a005c067800d003a113407480f109ca173405581211096379c01783e9095a04fc0958d94827f00bc00e80cf0e261c5c506841d1dc904ae00e8dbf1316033c00686d5184e1df43c288090ede3b94185846b02fe107432982c51b61048600e80cf01f7123407d8ee481e31c54226866501d3033c00686ff1bde12f427284850256003427480cf097a1c0457740cf801a1c4c37d87110e2a1bfc07880cf024205ac09f8023081a121424984e50afa31546f18de91aaa12cc1f786e10ec606c41e3814301d202f43ef88a90f12219c404943508d5008e6298022827f03c400686471781048609080cf01e2003409f8d7102ee05cc6f84177803a370c06780f10e2a11542278ddb1bca124c55c81771aad04fe3888715027e37c40bcc4e518a904fe0c18d8903a600746e186e11bea0bd406e813f1bb600ec224818f1bca12c46f58647263104fe00e8dc305ea12142498deb027e355a0bbc2cd1b310486078800d0e221c542728c55001a03c427287110e2a044e2b18dce819f1c4438a8d45022634ac0b58d430a5e04846948c55019e17520b5c0f10e2a00343888286822734e4388871502e605ac6a185d518a903c6078800d003a1d34376801f02f2044c4c787110e2a05da0bcc0f10e221c546a18d3902ef158c0c185d682df37546eb844d1a75057617981c51a65049e00e898b01ca34da078c5430ba61e8a067c1771a71003609380f1001a1c4c37d8711019e350469980e505e6057469d816f1a621944112861519ae0c343ec87e10fb6349c412881b18f6123469e81971a7e129c1f7860311c611ac21c85990ca61b3c6a2416f819e333a0aec0cf199e00340678d41088a34f438987110ca2189c6a384ab0c2a11446a1812701ca03c4699801d055e34c40b981791a56074c0c18d2e819f0034067815d054637320aec7130e220034328861501e2369c00e898b024e05746ca40cf824e) (q (ReplayFast.packedGroup 6 0x25c0a18001007e0ee40ae4001800e193403e8095028602a47d680070152051c05c81ef00fa02540a180010a8613c4092858f0b8e217441c91771bf210545484125800e0ef404b8121028600042a1812519da2fac67a8513193220da054c0a9000e058c9b0812c82c7001c20a936102dd051e0038001012e0f0c2a1933502c605dc0a38173082a4d840b54147812e0f0c6558147196905ce8bb8173107905de04b8121078633dc0a38d0882e7207c43594a7224e1354678416380fa0f0c04a85d9028504b600380b903de050c000854309aa227c09640b9800e02e40b18415123e19340b7c0951c2a050a0b5c3c302864cd47ac4163923e029408a8095069102e6052891f022a025405c834882bb001c03e80a502420f0c04a80010a86298c5338a5f0202296205cc0b9015104b604a811509aa04b40038121012a050c0008543020e394a05cc1430772001c326807d014a04841e180950002150c0b18a9702ba02e20b1c0070c9a04841e180950002150c26a8147151a2a4c27e8a6a82bb20f441b886b103e0cdc0ae84f10e5210dc22c853d09aa145a0aed4a714d502a60a183c3012a0f6c04b80a8816310540584125812e0f0c04a8143014a0f6c01f812503e1054e7cf8fa325560502047c08f1f890536395868b0bce10dc92741038e461c940054095800e040c04a4143800e19241e1807d000e050c0008543022a025c02a933516fe2ea45d281011759050e003864f000e04541d2810300aa050c0a38007022a02945b484d50002150c1e1858b16f1051e00384d50002150c20a935f10ba0f320a1c0070c92001c08a810300aa02945ba84150002150c5c284f10a2220f443b881f10d62ec439484370bbe210422c845b0c36187c303858d0b22135c01c82fb031d050670e844d1f3904fe26a84f4814b0294003413d8ade001a09dcb510bd104e68ab92ab061d04de1d88bb0826307841ec412b80063824a43852f11b104a673e830e824f3094205838682431924003411f8a9643b200ac0150155046606491b0800f009c0034113864203aa083d177103a449a07dc0990f8903c60a48e5f0896396a067c0cf0bd21134877900b0ad243a202cc34f0c22016439982fd011903be5c180f9019a050419c40dd81ba3e6a003c115000d011e8708ead089243aa003c047000d03ae2ea8241014d033e06790f281d3507c87340dd9c3a11247ce40978206025c08a8f95000d025e0758047804e025c02340cfa1f215a480640c78a96167a05ec233060213b2056c0150a41024625e92e2811f1b04048808f1ef1029e2b285b88027160c00940a18b0a004a04cc47b0025024623f8012811f16ac0094083834a004a03cc1a10025014649d805080eb0ec408c406b8be63b7a008c05f0021019681f874920a5016e03c87b8800f001c0df4049800e1562023c00701324cd40534007800e011c08a808f029a23ba003c047022a023c00380271e2100860cd819c802b14040094007802a011c08a8d6b0c863e64010800711c100860e38014803b0d3c03b4015804235ac08a808f003a0084048805b0cf600540418048802b016c00a83b10042023c4bd804980920e241e5405b802a0ec40488115011e031c61e8c370e36489c453913d18224f7c4dd858700b607dc61c4047818e35ac010d3350092045404783bd1e21007605e8048802b0074010808f008e0ef400a4047822a023c47740219ad600740328115033d0076050811500ea01ac048801d1ad600840568f3116a61c8402340a1822a02440108b79003a35ac13a811500aa154c6b585ef1e620ef45a987210e8622a441c81470026054c20680a11c01008600e80751d72033a00ec0750122031c08a808f003a033c4a08b5d1e220f2c01040cf822a01ac7c981f480eb01d40478f99022a3c44063c3bd009102f61de88ee81733eec53140ad877a3cc2047c027011d02ae2be8012811f023c08a8601009202f44548839015640ac0568255002502b61a781a2815702ac08a8f07140102ae0638115140202ac20980128157045406383cf1e62489c67d81ac814f009c59381151755028e1da809c813f1244034409d822a2d5c1db802715ad00360068f66813700342604097801a496a04ac00d11790236006929c80fb003495e4079801a08f203bc00d0e1d001e2118bbd026e01dc3418007030a11e40ff8397184a025c3e24065a66a01260638015801a005408a813926763c42010c015022a3c4400a811511de04548d189f5002a045409c8741114e44f41d88be705622eb40098597235100560328021004e1d940138021078601943ac8027002a1c6c2d6802107b60edc48c8b25008e012458a4069801a1d3a00ac00d00ca00540108ba907862eb47c98094802b01940108075156a0054006806507862eb41dd8a270e9e085c1e083bf27be161c2eb82cf0756028a00acab500d20eec00a8a2680eb00347344069801a4da2009d335001a01d40348c1f1656004a03ac00d002601948a18b2b266a265a034c00d228601f2028c55f0422223c1208e8e80931c6c91388a7227a1a6445888610aae13547cb877915f2172434d859501c2047a023c3a1241602742fc89d0804f00348a14013822a011c1dc8427002635ac5c64013808e0ee40098b9526c2109a009c0270025011e0238a7f0c9a29dc024864914f1012603c80510c9e) (ReplayFast.packedGroup 6 0x5a40c18025043d018e03181211fba076c29b800b08620222053c07d22b243f499a811502ea087c01284851d9243d400a856916a2403a044cfdd031a3e84152829901fe244c83680030f5a08940218144805f048400480f1054a0a640178441024201f40bf928d03e500be090800901e20a640018061054a05d40b48071266a05fc228844b011208240cf84410e0a437c7ec8f9d20d2274c01280ff00860894017814b12420fa487481330ba6129441380a708d10226225812101e20a6400182ab02ea05a40bf80c50e0a110493885211fb23e7486090ef024e03fc07282f309520222078c0f11d5e114c22690e30b6643b2078c45108ae112c75385b31d5100be017844301e20a4415293350532091414882ad00120a6403e80b5034e07cc22590de834f02d42228451015a447a0d2d043089640fa093c5470a9600fa078d3351cf9001e0788457089a001a02bc05724c601ac0a740018002072a077c001024d02f600080bc80cb0004077400780ca001a078c0f1000d068e00081aa80a301440034075800201d2087c001021d0686000840a80d701ac003419f93e6001a05bc001016d067600092da83370004180419984ba001a0cbc00117cd0656000821a832700044cf419180023da20c5c0011e1506164a6800683072894003417fa2b6001a0bcc001046505de79a800682e72874003416fa876001a0b5c88f000d05962b0800682c71d1c003415d8e66001a0acc72f000d05260008c2a828f000461b4143800230fa04ec001013901ee000807a827f00045294131800230e2096c001185104960008338824700045b1410580022d7207dc00116cd03de0008c3481eb000462040db80022f2a06cc001179103360008bce818b1d2c00340c180022b8a05dc001185d02560008bd2810f00046274085800230f2040c001189501fe0008c4480e7157c003405b80020f2202cc09514c501361d38006808f075c2698105010d00ee00083010b4100e633c80fa803f000461a8415140a198c5b58081187d0076000854b00aa30bc61480a9178e30ac3fd87270d260cf42ef8529249d0026003800900b6007c00e8059008d0076003801d00b61ccc02681712951007e004801f054a3ab200fc00700fe430c00f801d00060bcc004804d0abe192455c84412556438425190f90076063c02681db03aa00e202dc009054a001c0398009009a157c08a86490c9a110402d407f853e0022039c001000e0024026855f022a0c04397864d0c920a942b3805b861e39f40138b4e80733f6c0b69040803f013404980e10302410200ec28f0013001c3278007000201342af801d04f201cc03f82af0c921934004801f08820b4c87d80c1019a02ec0424009800e000400e827900fe1924026906b1d5a00e4157805b044a1584004830e80ff0aac03f40858196438419c80ad0cf6031203fc007009a05c47ed817b1f3e03fc8358043030241040e9805b21e60074112806121860bcc07086490c6643ac9db92ab087e43ec57483e9031501ce003805b21e641ac00e8225009a1cbc324856721d601cc0b8817b03020aac7ed8f9f2082430c0e9804301fe0384179863280e7001c000872f009a19242b3805b20d6007411282790ac23ab4157830f00720026004904101ea078406c82208013000475690f321d60fbc25680db00de1df48f48809001211ac87d8653068602ec01392da80b7001c835801d044a09e4026808522ce016c3268ff100e63ab4157830f110e12341fd90411e8a0b0c0688f9e80e701348b390eb010a05c40bd818100e60aac7ed8f9f2082430c07f81d301c20bcc0ca90fb1dca43e425985370111016e026916721d641ac00e822504f2048402d90c3055e05c40c08fdb2082074c07081951a5a43ea02dc00122ce43ac1558ead061e12347a281df25860b1c3be81a723d2002487d401d80060a64003906b009a157c75687470526192432690c3184e1dfc3c580f7061e498c73e88cb1e8a01fc029803101fa0ffc00e805a81ef04741bf809a809b001c3248007009a02948ad864f01ee049487d82d321c2193409180ac824b1324368412383fe10fa07bc0cd088102b6010841504d5013600390f721d6113c2238ead21c20aac86180f70c9a0a64152848d000641ac879804d06160c1487d90b1073e1864445404d800e00048ad804d06d204c40038001009a0da425690f7089e3ab415590c300060bcc8ad904101c202b47ed853115660f640f3900c815b0004091404d8002001c87b844f1d5a111c87082ab2186000c179804d22b617fc3ee87db0f62049482085db01c23b3c3018fdb03aa059409190f90e660d3c32d80ad011904960b481751fb63e7c298815881ef001c87b844f1d5a456c32782ab1e8a430c152906b0532000c179822504a6525c00490fb061600041b483010da103660c08ead0352031c06c8f4481a3036c30640c7892e01a205cc0070a861d240328149089240f2054c115000211ba052c2d31589028e003825d086e0192002c0070c5e00044e780070c9e000405180070002001432481030ab603dc1da8b6316be2d7434984370bbe186c3fd88750b0e225474185d2800b015405294ad076a00042a5858f16c6135409f80c70b8a03445af868910ba07d4002884d08c244ac04c40a58002028a04bc00108c9025600083b500f5000600383a3014a))) (q (ReplayFast.packedGroup 6 0x5840278c251c320c3a00dc001000a0484006801102ca01cc05b805b02c22e0c931830e803304840028001023a05940398011266a00640b080c9184a04a41444019a66a000408e816500e600440159263051200f41874017822a4cd400c82ae802b033c0504011800a05c4000400d887e110401680cb02c1001699a811502420014006807d0022002c0ca8197082a00a2008c017000a01f40068121020604540088111002200042a1858f002a10dc58288471e5500560008543002a0e6c68240158002150c08a8415003a0ec400a40118002150c00d8011005e03dc20a801c8023163c0808437002204c200dc149007604b2008c4151081003603e8005001a005c01f8121000204542a18097002204040c94005800a00360398000800b003408a8017000a00e403e801f0242011c0048c25007a01ac0488173097e01d4366400d802e00e403e804b00120004022803d0242056408a806b004e0684018818700ae010c006814f07e2006c3de404b800a007c00b804780fa04541d883e0800b00e40908199000a10dc03e801f002e00042a1811500e6011c051804b008a061c02b80b3027a0142022c07d00ce01140b9404b800a10dc01c8121033200042a180470146007c02582ab00a30f74860404b800201cc01c8115030e015c1874047800201cc0c080390242066400284371d52078403e8017022a01ac0d0818b0322068c1878ee91cfa3d0c3dc81df055e0b1c5064039803e0ec400280010a8604545d6807316f202c45c44005803e048400b807d076200042a1811500aa2ec45d2801500e62dc420a935f10ba00142e4401f813a04840008543022a00e400f807f01f6021419e85df00e601ec20a90a6803f04840008543022a011c039807b09e2007a023c017000201cc03e80010a86045403d84f1007604b4098810501ce135419e8009020e1034021814d028d010e03e86790132023a01dc0010a8602c201cc54301b6036403980b100f500c607c8124803b4d148bb401782ca0002008c10900f500060b78000800b154420a935f07ba50aa000c001002e0024090807d02fe02740088c2525c200140a4807f0a960802002c017001201f40088c25000202740908bc1000a4cd40bf8115086e00e4349803101e613b425f801d223d00e60bf8011002e0024000809d02422f0408f80a8802300441908001013a0484008817f007205440c2807b0a8e13c4021807f007609ea021c001013a00e40c2807b0a8e005c004812117822aa201cc001013a00e421b80428073005c06287190e0600040028011024201f40bf807f00760acc0a1819b0071010e0188299002e00240628703000202740908bc1000a004403e817f022a010c04a80fb067a011c01c84bf097a04aa01cc0eb0071011e05a80810d16053488f852b1fe5010e5f6803b8b0e1752018c011081d0006021817f002201f40bc80170012066c05e85d500620dcc24480c50e0a4cd404f851f0e0e07b401d8121251a1c0c31c9381004e2f0400092b507661f4c0248a09086e2842000c017001205fc0bc819b054a004403e80bd0baa00c41b98489018a1c14089809f0a3e009c090928d0e0618e49c08001061206745e09335024201f40bf80030092011c704906d06763d1a024d0f1015a437a023c4471fae40242988046806301f40bf8179002e00240cd80bd018a1c140088113013e17540008309017e07b4090870317820984009808300860a943df80710061010e008810c800b05fc03e8005002e02f400440058086048403e8115026e01f408a804900fa005c004812117820014062870702fe045487681950a8e01640b581ed0075012621b8194800b0314382807d022a01240bb8005145901261d88043802e0024090807d02fe045407a812300862f0404e843721da151c03d8051077204fa021c17f00fa021c066812101ea005c0048c250176010c052809d25c210dc138404380fa02ec0bf8087024203d499a81310bbe1c9c08a8123067a004403d83b70aa210541dc80c1281204fc279807913e100be07a84d50291009608c9342802f05bc2668011024201f40bf8115005e176c16981a5002e112c22b85c31d520aac14c90c10006018408790ef03aa00940cd928d21e100960258188803b007404e4017824200bc169816f099a01f40bf90ed002e0a9414c81f3004a4a32017c16f024205fc02190e3088a00bc876404382de04840bf84510896437c017c19b088100460b78010804b05fc0cd401182fe066c0084017889610a200ac05509aa2ec2008d335024201f408a802f24ea456410882090882018c0448049089e00440c68e27004a1214764813b00290046024933500c602240cf87030e0a0824108807d22b204840bf82a502ea0aac14c89d3000600440128491090a124c00b811b0156042c5a882ef0186010c7a490c7290e0c3483740438a5a12cc00586191f4a43247f08f4b01fe035c0ab4011888e3e6c8338fd721ca03fc11280430a5e076c00884310015012699a80630112067c3828209042216ec03e91591fb243bc29781db014e0a940388175053241a44e98f9d0006089402180ff163a00443da83e9109210ac024850f21bd029e8779335022a0634754845521be00942428ec921d200542b48b51201502261048169030600947dc40638412084403e9159266a43f487680a700c6) (q (ReplayFast.packedGroup 5 0x113408a80150b0e196c00b8033006e00d421580fd1242054c7a180230025005e001800500024cd4003800b001a0b4c00a865b001212ac039844d1fb2037c229807d06d2150c03791370efa402c404822f21d211b4234865307ea0084502826a802b00242558005000211347ec80df00e60da487781db002244dc0c7900b05f20eb48574011a4c639f4004844d00da000408a8033006e00d421580fd124205047a1802300290036002806d02ba0074187400b800e000c03e8bc1007a3094970855d013e03a4006801f001500362bb805d00da0004032803501a64b0c3be877f0f021eac3c5808b0352068405c800d1fb243bc86081db015d00360028369089243947eb8537128d002e7a084491e85001e003809f000e001403e8001007a15740af92e1178205b40b3800300da4cd403980b901ba2e443be877f10121e2c0be800b001a012486f8f430ca612247ab90e8801b112400f8f408017128c2bb84ed01da3d2a003c00300da00140ae8007061e0e0404d400780060004004844d02da059c002806d266a01cc0ae82d3000e05040688f4300a60d3c046400380fa0004001865b1ea64aac8bd84c300223aa409c8eab11c620b43c9800b02ce05b470e8e5702fa031c701400b800a0574a5480c7051e0a4c7018e6b11963a62001c07d0002000c0088eb1266a002c0b38e1d000205b49db8073000a05749468381097e0c3c04680530019002e9db80051d5212cc03e80b50ca60da471a81db0a6e056c00587ad08622094696846b1d55000e002815d0002005c0018171051a52a2001c0171d623acc99a828f053e3a6400c800500060bcc0ae8eb31d6212dc000836902da395c07081d5025e00740204017800a00041b4801b055639ac7588eb3052612dc0018061044a0bec14087db002e05b472b81d5026a038c06a80091c06007e24a806880370014000836900363acc864910120e205c40bd8fe11f4a0adc3d991d30bfe0a64001401ba66a00140088eb1055e3a641c18019800a057403e800100e638d400c8ea7015a194c00d801d869e026a00dc0051d4e076c02f84b706d20c3c75483eb0a6e056c3d687af104a233c2358e0309123aaa00cc1db00be0bd425b800506d20b4c754853702b61ebc46781351c06124c0494017800a0574a544011800205c4002815d069e0a641c2400d8012001c006844d1d620d946698e02801b43bc7a185c119a5001603e800102c60014090801102ca05b40b39347266a005c984800d184a03bca28811700ee4d348c5400d800a4cd4000807302420034008830f24c63d7200bd33500364cd400280010242003400c816500e6004408a8017055e) (ReplayFast.packedGroup 2 0x9a00041e78004800300040b28121000a0da4000807300fa000c99a80070016002422680df001a0b4c7ec801321e2009405a90ef0022194c25481db00de063c3be82ef0f5620243688155098a003c23590e880270004001806d266a01cc003800b001a498c73e82d30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37693 : (runProg 6 (evenMask 217) (s37693,get4 s37693 0) p37693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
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
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h95 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7313,(R u1 Z4 1)⟩,⟨(R Z784 u12 12),Z4921,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1698 65),Z5611,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6720,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,Z7580,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),Z5036,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z5777,Z1914,Z1914⟩,⟨(R u126 Z2813 126),Z6812,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4191,(R Z7767 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5281 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z5852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6924,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4458,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u95 Z1379 95),(R Z5385 u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6306,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3658,Z7400,(R u65 Z26 65)⟩,⟨Z808,(R Z4943 u107 107),Z808,Z808⟩,⟨Z1746,Z5628,Z1746,Z1746⟩,⟨(R u116 Z2640 116),Z6741,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3839,Z7615,(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),Z5053,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5796 u107 107),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2838,Z6834,Z2838,Z2838⟩⟩,⟨⟨Z446,Z4238,Z7834,Z446⟩,⟨(R u84 Z1215 84),Z5298,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2185 u110 110),Z5869,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3022 57),Z6955,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4583,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5401,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2429,Z6418,Z2429,Z2429⟩,⟨Z3412,(R Z7133 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7448 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z4963,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5644,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 Z2694 116),Z6764,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3883,(R Z7690 u28 28),(R u71 Z326 71)⟩,⟨(R u93 Z1064 93),Z5209,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2016 71),(R Z5813 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,Z6864,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z480 76),Z4292,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1250 57),Z5317,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,Z6010,Z2213,Z2213⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6993 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4643,Z683,Z683⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5417,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2463,Z6518,Z2463,Z2463⟩,⟨Z3449,Z7181,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,Z7515,(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z5017,Z899,Z899⟩,⟨Z1871,(R Z5760 u107 107),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z6789,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4060,(R Z7743 u28 28),(R u7 Z342 7)⟩,⟨Z1114,Z5243,Z1114,Z1114⟩,⟨(R u102 Z2059 102),Z5834,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2910 116),Z6889,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4347,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1337 u94 94),Z5348,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u76 Z2287 76),Z6174,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u95 Z3257 95),Z7040,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4683,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1637 95),(R Z5477 u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2512 57),Z6634,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7256 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R Z7354 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),(R Z4928 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6725,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3821,(R Z7591 u28 28),Z268⟩,⟨Z969,Z5040,Z969,Z969⟩,⟨(R u102 Z1954 102),Z5782,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2825,Z6817,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),Z4214,Z7800,(R u1 Z402 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5285,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2128 121),Z5856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z6933,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4467,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 Z1422 84),(R Z5389 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,Z6338,Z2402,Z2402⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,Z7406,(R u65 Z30 65)⟩,⟨(R u1 Z819 1),Z4947,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z6745,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3859,Z7636,(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5193,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5800 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,(R Z6841 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z461 u12 12),Z4247,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1221 84),Z5302,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2190,Z5958,Z2190,Z2190⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,(R Z4599 u107 107),Z652,Z652⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5405,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2437,Z6434,Z2437,Z2437⟩,⟨Z3418,Z7147,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,Z7463,(R u65 Z62 65)⟩,⟨Z871,Z4983,Z871,Z871⟩,⟨(R u36 Z1822 36),Z5648,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6773,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3915,(R Z7696 u28 28),(R u71 Z330 71)⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2872,Z6869,Z2872,Z2872⟩⟩,⟨⟨Z484,Z4298,Z484,Z484⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5321,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,⟨(R u116 Z3117 116),(R Z6998 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4654,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 Z1589 95),Z5437,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6542 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,Z7208,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),(R Z5022 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u38 38),Z5765,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2757,Z6794,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z362 71),Z4091,(R Z7748 u28 28),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),(R Z5268 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z2072 102),Z5838,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2920,Z6894,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z577 76),Z4430,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1341,(R Z5373 u107 107),Z1341,Z1341⟩,⟨Z2310,(R Z6194 u28 28),Z2310,Z2310⟩,⟨Z3321,Z7048,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4699,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5490,Z1659,Z1659⟩,⟨(R u57 Z2524 57),Z6658,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,Z7269,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z7359 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z4932,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1715 36),(R Z5619 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 Z2602 116),Z6730,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z287,Z3826,(R Z7596 u28 28),Z287⟩,⟨(R u84 Z1001 84),Z5044,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1962 102),Z5786,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2829,Z6822,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),Z4221,Z7809,(R u65 Z421 65)⟩,⟨Z1197,Z5290,Z1197,Z1197⟩,⟨(R (R Z2157 u46 46) u58 58),Z5860,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6939,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4562,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1429 84),Z5393,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2408,Z6370,Z2408,Z2408⟩,⟨Z3378,Z7106,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7416,(R u65 Z34 65)⟩,⟨(R u1 Z827 1),Z4951,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1768 36),Z5636,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R Z7647 u28 28),(R u7 Z317 7)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5804 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,(R Z6845 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z469 76),Z4263,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1225 84),Z5306,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z6975,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4614 u107 107),Z657,Z657⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5409,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2449 u107 107),Z6474,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,Z7154,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z7469,(R u65 Z67 65)⟩,⟨Z884,Z4987,Z884,Z884⟩,⟨(R u36 Z1829 36),Z5652,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6780,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z334,Z3955,Z7709,Z334⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨(R u36 Z2036 36),Z5822,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2876,Z6877,Z2876,Z2876⟩⟩,⟨⟨Z493,Z4303,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5325,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u36 Z2253 36),(R Z6062 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3211,Z7016,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z707 7),Z4662,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5441,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2498,(R Z6558 u28 28),Z2498,Z2498⟩,⟨Z3488,Z7222,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3784,(R Z7530 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z908,(R Z5026 u107 107),Z908,Z908⟩,⟨(R u102 Z1898 102),Z5769,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2769 u125 125),Z6801,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4103,(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5842,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4438,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5377,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6222,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3327,Z7064,Z3327,Z3327⟩⟩,⟨⟨Z761,Z4707,Z761,Z761⟩,⟨(R u1 Z1674 1),Z5500,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6690,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7379,(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z4936,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1732,(R Z5623 u107 107),Z1732,Z1732⟩,⟨Z2632,Z6735,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z291 102),Z3830,Z7609,(R u102 Z291 102)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5049,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5792 u107 107),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2833,(R Z6829 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z428 65),Z4229,Z7824,(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5294,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5864,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3018,Z6943,Z3018,Z3018⟩⟩,⟨⟨(R Z625 u29 29),Z4574,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1433,Z5397,Z1433,Z1433⟩,⟨Z2414,Z6390,Z2414,Z2414⟩,⟨Z3385,Z7123,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7437,(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4959,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z5640,Z1791,Z1791⟩,⟨Z2658,Z6757,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3875,Z7663,(R u71 Z321 71)⟩,⟨(R u93 Z1051 93),Z5204,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),(R Z5808 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2860,Z6858,Z2860,Z2860⟩⟩,⟨⟨Z476,Z4283,Z476,Z476⟩,⟨Z1232,Z5310,Z1232,Z1232⟩,⟨Z2208,(R Z5990 u28 28),Z2208,Z2208⟩,⟨(R u121 Z3059 121),Z6985,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4627,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5413,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2453 u107 107),Z6502,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,Z7163,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z5012 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5756 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2738,Z6785,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z338 7),Z4054,Z7718,(R u7 Z338 7)⟩,⟨(R Z1099 u54 54),Z5239,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u36 Z2049 36),Z5827,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6885,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4319,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u30 Z1305 30),Z5344,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2265 u12 12),Z6098,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7028,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4671,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1604 95),Z5469,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R Z2505 u128 128),Z6614,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,Z7549,(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z5031,Z917,Z917⟩,⟨(R u102 Z1903 102),Z5773,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6807,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R Z7760 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5277 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5848,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6912,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z585 76),Z4447,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u95 Z1373 95),Z5381,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2334,Z6266,Z2334,Z2334⟩,⟨Z3339,Z7077,Z3339,Z3339⟩⟩,⟨⟨(R Z779 u12 12),Z4718,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z5507,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3560,(R Z7297 u28 28),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),Z4922,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z5612,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6721 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3809,Z7583,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),Z5037,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,Z5778,Z1923,Z1923⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6813,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4202,Z7797,(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5282 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5853,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6925,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4459,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u95 Z1384 95),(R Z5386 u107 107),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6310 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7401 u28 28),(R u65 Z27 65)⟩,⟨Z811,Z4944,Z811,Z811⟩,⟨(R u102 Z1755 102),Z5629,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2642 116),Z6742,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3840,Z7618,(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5054,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1977,(R Z5797 u107 107),Z1977,Z1977⟩,⟨Z2847,Z6835,Z2847,Z2847⟩⟩,⟨⟨Z450,Z4239,Z7843,Z450⟩,⟨Z1217,Z5299,Z1217,Z1217⟩,⟨Z2186,Z5871,Z2186,Z2186⟩,⟨(R u57 Z3029 57),(R Z6961 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4594 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1438 84),Z5402,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2430,Z6422,Z2430,Z2430⟩,⟨Z3413,(R Z7134 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7449 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z4965,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5645,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6769 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3884,(R Z7692 u28 28),(R u71 Z327 71)⟩,⟨(R u93 Z1067 93),Z5212,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2018 71),(R Z5814 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2866,Z6865,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z481 76),Z4294,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1251 57),(R Z5318 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5433,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2472,Z6522,Z2472,Z2472⟩,⟨Z3452,Z7194,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,Z7517,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z5018,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1883,Z5762,Z1883,Z1883⟩,⟨(R Z2745 u61 61),Z6790,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4070,(R Z7744 u28 28),(R u7 Z343 7)⟩,⟨Z1115,Z5244,Z1115,Z1115⟩,⟨Z2064,Z5835,Z2064,Z2064⟩,⟨Z2914,Z6890,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z573 76),Z4351,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1338,Z5349,Z1338,Z1338⟩,⟨(R (R Z2289 u100 100) u107 107),Z6178,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7042,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4686,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1638 95),(R Z5478 u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u57 Z2515 57),Z6638,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3627,(R Z7355 u28 28),(R u1 Z14 1)⟩,⟨Z794,Z4929,Z794,Z794⟩,⟨Z1706,Z5616,Z1706,Z1706⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6726,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z7592 u28 28),(R Z269 u38 38)⟩,⟨(R u84 Z998 84),Z5041,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1956 102),Z5783,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2826,Z6818,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z404 1),Z4215,Z7802,(R u1 Z404 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5286,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2131 u107 107),Z5857,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2962 121),Z6935,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4553 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1423 76),Z5390,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2404,Z6350,Z2404,Z2404⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,Z7412,(R u65 Z31 65)⟩,⟨(R u1 Z821 1),Z4948,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1762 u100 100),Z5633,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2647 116),Z6747,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3860,Z7639,(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5195,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1987 7),(R Z5801 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R Z6842 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R Z462 u12 12),Z4255,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,Z5303,Z1222,Z1222⟩,⟨Z2193,Z5962,Z2193,Z2193⟩,⟨(R u57 Z3033 57),Z6966,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,(R Z4600 u107 107),Z653,Z653⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5406,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2441,Z6438,Z2441,Z2441⟩,⟨Z3422,Z7149,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7464,(R u65 Z63 65)⟩,⟨Z873,Z4984,Z873,Z873⟩,⟨(R u36 Z1823 36),Z5649,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6774,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3939 u107 107),Z7705,(R u71 Z331 71)⟩,⟨(R u30 Z1078 30),Z5216,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2023 71),Z5819,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2873,Z6870,Z2873,Z2873⟩⟩,⟨⟨Z485,Z4299,Z485,Z485⟩,⟨(R u121 Z1270 121),Z5322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),Z6038,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3120 u128 128),(R Z7000 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4655,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5438,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2485,(R Z6546 u28 28),Z2485,Z2485⟩,⟨Z3471,Z7210,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R Z7526 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),(R Z5023 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1894 u38 38),Z5766,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2761,(R Z6796 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4094,(R Z7749 u28 28),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),Z5269,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,Z5839,Z2076,Z2076⟩,⟨(R u116 Z2923 116),Z6895,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z578 76),Z4431,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1355,Z5374,Z1355,Z1355⟩,⟨Z2313,Z6202,Z2313,Z2313⟩,⟨Z3323,(R Z7058 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4702,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u1 Z1663 1),Z5491,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),Z6662,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3525,Z7272,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7370,(R u1 Z18 1)⟩,⟨Z798,Z4933,Z798,Z798⟩,⟨Z1720,(R Z5620 u107 107),Z1720,Z1720⟩,⟨Z2611,Z6731,Z2611,Z2611⟩⟩,⟨⟨(R u102 Z288 102),Z3827,Z7605,(R u102 Z288 102)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5046,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1963 102),Z5787,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2830,Z6823,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),Z4222,Z7812,(R u65 Z422 65)⟩,⟨Z1198,Z5291,Z1198,Z1198⟩,⟨(R (R Z2159 u46 46) u58 58),Z5861,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6940,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,Z4567,Z599,Z599⟩,⟨(R u76 Z1430 76),Z5394,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2409,Z6374,Z2409,Z2409⟩,⟨Z3380,Z7120,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z7418,Z35⟩,⟨(R u1 Z828 1),Z4953,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1770 36),Z5637,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2655,Z6753,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R Z7648 u28 28),(R u71 Z318 71)⟩,⟨(R Z1044 u29 29),Z5201,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R Z5805 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,(R Z6847 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z470 76),Z4275,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1226 84),Z5307,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2202,Z5978,Z2202,Z2202⟩,⟨(R u121 Z3048 121),Z6978,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4615 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5410,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2450 u107 107),Z6478,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3428,Z7155,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7470,(R u65 Z68 65)⟩,⟨(R Z885 u20 20),Z4988,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1831 36),(R Z5753 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2719,Z6781,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z3959,Z7713,(R u7 Z335 7)⟩,⟨(R u30 Z1087 30),Z5221,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2038,Z5824,Z2038,Z2038⟩,⟨Z2877,Z6878,Z2877,Z2877⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5326,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),Z7017,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5442,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6566 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3786,Z7541,(R u84 (R u76 Z184 76) 84)⟩,⟨Z909,(R Z5027 u107 107),Z909,Z909⟩,⟨(R u102 Z1899 102),Z5770,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2770 u125 125),Z6802,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4105,(R Z7754 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z5274,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5843,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4439,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1365 u28 28),Z5378,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6242,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3328,(R Z7072 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z768,Z4710,Z768,Z768⟩,⟨(R u1 Z1675 1),Z5501,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z6698,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7277,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7380,(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z4937,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1737 u38 38),(R Z5624 u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2634 u52 52),Z6737,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3833,Z7611,(R u102 Z292 102)⟩,⟨(R u84 Z1007 84),Z5050,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5793 u107 107),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2834,Z6831,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z430 65),Z4230,Z7826,(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5295,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2164,Z5866,Z2164,Z2164⟩,⟨(R u57 Z3019 57),Z6946,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4577,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5398,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2423,Z6398,Z2423,Z2423⟩,⟨Z3386,(R Z7129 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7439,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5641,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2659,Z6759,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z3880,Z7668,(R u71 Z322 71)⟩,⟨(R u93 Z1054 93),Z5205,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2010 71),(R Z5810 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2862,Z6859,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z477 76),Z4286,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5311,Z1235,Z1235⟩,⟨Z2209,Z5998,Z2209,Z2209⟩,⟨(R Z3069 u107 107),Z6987,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z674 u46 46),Z4631,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5414,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,Z6506,Z2454,Z2454⟩,⟨Z3445,Z7164,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7494,Z88⟩,⟨(R u84 Z894 84),Z5014,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5757 u107 107),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6786,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4055,Z7723,(R u7 Z339 7)⟩,⟨Z1103,Z5240,Z1103,Z1103⟩,⟨Z2050,Z5830,Z2050,Z2050⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6886,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4335 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5345,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2280,(R Z6130 u28 28),Z2280,Z2280⟩,⟨Z3254,Z7030,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),Z4675,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5470,Z1606,Z1606⟩,⟨(R (R Z2506 u110 110) u128 128),Z6618,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3501,(R Z7252 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,Z7557,(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,Z5032,Z928,Z928⟩,⟨(R u102 Z1905 102),Z5774,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2807 126),(R Z6808 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z386,Z4115,(R Z7762 u28 28),Z386⟩,⟨(R u7 Z1148 7),(R Z5278 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5849,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4448,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1375,(R Z5382 u107 107),Z1375,Z1375⟩,⟨Z2336,Z6270,Z2336,Z2336⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩,⟨⟨(R Z780 u12 12),Z4722,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5608 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z7299,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7325,(R u1 Z6 1)⟩,⟨Z788,Z4924,Z788,Z788⟩,⟨(R u65 Z1701 65),Z5613,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6723,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),Z5038,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1951 102),Z5779,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2816 126),Z6814,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4203,Z7798,(R u1 Z398 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5283 u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2119 121),Z5854,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z6928,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4462,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1391,(R Z5387 u107 107),Z1391,Z1391⟩,⟨(R Z2347 u125 125),Z6318,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7090,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,Z7403,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4945,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1756 102),Z5630,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2644 116),Z6743,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3854,Z7623,(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5055,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1981 7),(R Z5798 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z6838,Z2848,Z2848⟩⟩,⟨⟨Z459,Z4243,Z7845,Z459⟩,⟨(R u84 Z1219 84),Z5300,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u110 110),Z5872,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3030 57),Z6963,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4595 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1439 76),Z5403,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2431,Z6426,Z2431,Z2431⟩,⟨Z3415,(R Z7136 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7452 u28 28),(R u1 Z44 1)⟩,⟨Z859,Z4981,Z859,Z859⟩,⟨(R u36 Z1819 36),Z5646,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2697 116),Z6771,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3885,(R Z7693 u28 28),(R u71 Z328 71)⟩,⟨Z1072,(R Z5213 u107 107),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R Z5815 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z6866,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z482 76),Z4295,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1256 u29 29),Z5319,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2243,Z6018,Z2243,Z2243⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6996 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4650,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1586 95),(R Z5434 u107 107),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6530,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3458,Z7195,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,Z7518,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z5019,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,Z5763,Z1885,Z1885⟩,⟨Z2748,Z6792,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z4071,(R Z7745 u28 28),(R u7 Z344 7)⟩,⟨Z1121,Z5245,Z1121,Z1121⟩,⟨(R u102 Z2070 102),Z5836,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z2916 116),(R Z6891 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z574 76),Z4363,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1339 u94 94),Z5350,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨Z3317,Z7045,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),Z4691,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1640 95),(R Z5479 u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2516 57),Z6642,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7357 u28 28),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4930,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,(R Z5617 u107 107),Z1712,Z1712⟩,⟨(R u116 Z2589 116),Z6727,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3824,(R Z7593 u28 28),(R Z270 u38 38)⟩,⟨(R u84 Z999 84),Z5042,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1957 102),Z5784,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2827,(R Z6819 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),(R Z4218 u107 107),Z7804,(R u65 Z415 65)⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4554 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1427,Z5391,Z1427,Z1427⟩,⟨Z2406,Z6358,Z2406,Z2406⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R Z7413 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4949,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5634,Z1765,Z1765⟩,⟨(R u116 Z2649 116),Z6749,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R Z7644 u28 28),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5198,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5802 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,(R Z6843 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R Z464 u12 12),Z4261,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1223,Z5304,Z1223,Z1223⟩,⟨Z2194,Z5966,Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z6968,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,(R Z4603 u107 107),Z654,Z654⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5407,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2443,Z6446,Z2443,Z2443⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7465,(R u65 Z65 65)⟩,⟨Z882,Z4985,Z882,Z882⟩,⟨(R u36 Z1825 36),Z5650,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6775,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3947,Z7707,(R u71 Z332 71)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨Z2030,Z5820,Z2030,Z2030⟩,⟨Z2874,Z6874,Z2874,Z2874⟩⟩,⟨⟨Z486,Z4300,Z486,Z486⟩,⟨(R u121 Z1271 121),Z5323,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨(R u126 Z3204 126),Z7009,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4656,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5439,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2487,(R Z6550 u28 28),Z2487,Z2487⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3782,(R Z7527 u28 28),Z141⟩,⟨(R u84 Z906 84),(R Z5024 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1895 u38 38),Z5767,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2766 u125 125),Z6798,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4095,(R Z7750 u28 28),(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),Z5270,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u100 100),Z5840,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2928 u128 128),Z6896,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4434 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1361,Z5375,Z1361,Z1361⟩,⟨(R (R Z2316 u46 46) u61 61),Z6206,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3325,Z7060,Z3325,Z3325⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4703,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1666 1),Z5493,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6670,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z7273,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7377,(R u65 Z19 65)⟩,⟨Z799,Z4934,Z799,Z799⟩,⟨(R u36 Z1726 36),(R Z5621 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z3828,Z7607,(R u102 Z289 102)⟩,⟨(R u84 Z1004 84),Z5047,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1966 102),Z5788,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2831,Z6824,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),Z4223,Z7819,(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5292,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2160 u58 58),Z5862,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6941,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4570,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1431 84),Z5395,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2411,Z6382,Z2411,Z2411⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z7427,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4956,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1771 36),Z5638,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2656,(R Z6754 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R Z7651 u28 28),(R u71 Z319 71)⟩,⟨Z1046,Z5202,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5806 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2856,Z6856,Z2856,Z2856⟩⟩,⟨⟨Z472,(R Z4278 u107 107),Z472,Z472⟩,⟨(R u84 Z1227 84),Z5308,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2204,Z5982,Z2204,Z2204⟩,⟨(R u121 Z3055 121),(R Z6982 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z663,(R Z4619 u107 107),Z663,Z663⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5411,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2451,Z6482,Z2451,Z2451⟩,⟨Z3430,Z7157,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,Z7471,(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4989,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1833 36),(R Z5754 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2731,Z6782,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z3963,Z7714,(R u7 Z336 7)⟩,⟨Z1088,Z5237,Z1088,Z1088⟩,⟨(R u36 Z2047 36),Z5825,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2878,Z6880,Z2878,Z2878⟩⟩,⟨⟨(R Z514 u12 12),Z4307,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1288,Z5342,Z1288,Z1288⟩,⟨(R u36 Z2256 36),Z6086,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7018,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4667,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1597 95),(R Z5464 u107 107),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6602,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3491,Z7243,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3787,Z7547,Z194⟩,⟨Z910,(R Z5028 u107 107),Z910,Z910⟩,⟨(R u102 Z1900 102),Z5771,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2800 126),Z6805,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4107,(R Z7755 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5844,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4442,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1370,Z5379,Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z6246,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3335,Z7074,Z3335,Z3335⟩⟩,⟨⟨Z774,Z4714,Z774,Z774⟩,⟨(R u1 Z1677 1),Z5503,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2544 121),Z6706,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,Z7283,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,Z7398,(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z4939,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1743 102),Z5625,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2635 u52 52),(R Z6738 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z293 102),Z3835,Z7613,(R u102 Z293 102)⟩,⟨(R u84 Z1008 84),Z5051,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5794 u107 107),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2836,Z6832,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),Z4231,Z7827,(R u65 Z431 65)⟩,⟨Z1212,Z5296,Z1212,Z1212⟩,⟨Z2177,Z5867,Z2177,Z2177⟩,⟨(R u57 Z3020 57),Z6952,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4578,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1435 84),Z5399,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2426,Z6406,Z2426,Z2426⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R Z7445 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z4961,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),Z5642,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z6760,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),Z3881,Z7669,(R u71 Z324 71)⟩,⟨(R u93 Z1058 93),Z5206,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2012 71),(R Z5811 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,Z6860,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z478 76),Z4288,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),Z5312,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6002,Z2210,Z2210⟩,⟨Z3071,Z6988,Z3071,Z3071⟩⟩,⟨⟨Z679,Z4634,Z679,Z679⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5415,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2459,Z6510,Z2459,Z2459⟩,⟨Z3446,Z7166,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,Z7505,(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z5015,Z895,Z895⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5758 u107 107),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6787,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4057,Z7729,(R u7 Z340 7)⟩,⟨Z1105,Z5241,Z1105,Z1105⟩,⟨(R Z2054 u38 38),Z5831,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6887,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨Z1322,Z5346,Z1322,Z1322⟩,⟨(R u76 Z2281 76),Z6138,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u95 Z3255 95),Z7038,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u71 Z733 71),Z4679,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u30 Z1620 30),(R Z5473 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2507,Z6626,Z2507,Z2507⟩,⟨Z3503,(R Z7253 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z932,Z5033,Z932,Z932⟩,⟨Z1908,Z5775,Z1908,Z1908⟩,⟨(R u126 Z2809 126),Z6810,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,Z4189,(R Z7763 u28 28),Z387⟩,⟨(R u71 Z1158 71),(R Z5279 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z5850,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4451,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1377,(R Z5383 u107 107),Z1377,Z1377⟩,⟨(R (R Z2342 u110 110) u125 125),Z6294,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3351,Z7079,Z3351,Z3351⟩⟩,⟨⟨(R Z781 u12 12),Z4723,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6716,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z7300,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7346,(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z4927,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),Z5614,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6724,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z247,Z3820,(R Z7590 u28 28),Z247⟩,⟨(R u84 Z952 84),Z5039,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1953 102),Z5780,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6815,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4213,Z7799,(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),(R Z5284 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z6932,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4463,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1421,(R Z5388 u107 107),Z1421,Z1421⟩,⟨Z2401,Z6322,Z2401,Z2401⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z7404,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4946,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1757 102),Z5631,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2645 116),Z6744,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3858,Z7624,(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),Z5056,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),(R Z5799 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2849,(R Z6840 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z460,Z4246,Z460,Z460⟩,⟨(R u84 Z1220 84),Z5301,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u110 110),Z5954,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3031 57),Z6964,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z647,(R Z4596 u107 107),Z647,Z647⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5404,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2435,Z6430,Z2435,Z2435⟩,⟨Z3417,Z7145,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7461,(R u1 Z45 1)⟩,⟨Z864,(R Z4982 u107 107),Z864,Z864⟩,⟨(R u36 Z1820 36),Z5647,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6772,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3898,(R Z7694 u28 28),(R u71 Z329 71)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5816 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,Z6868,Z2869,Z2869⟩⟩,⟨⟨Z483,Z4297,Z483,Z483⟩,⟨(R u121 Z1265 121),Z5320,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),Z6026,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u116 Z3105 116),(R Z6997 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4651,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u95 Z1588 95),Z5436,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6538 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,Z7197,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R Z7523 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z5020,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,Z5764,Z1888,Z1888⟩,⟨Z2755,Z6793,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z361 71),(R Z4086 u107 107),(R Z7747 u28 28),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),Z5246,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2071 102),Z5837,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 Z2917 116),Z6893,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u76 Z576 76),Z4429,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1340 u94 94),Z5351,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2306,Z6190,Z2306,Z2306⟩,⟨Z3319,Z7046,Z3319,Z3319⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4695,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5480 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6654,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z7268,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z7358 u28 28),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z4931,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1714 36),(R Z5618 u107 107),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 Z2598 116),Z6728,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3825,(R Z7594 u28 28),(R u102 Z286 102)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5043,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1960 102),Z5785,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2828,Z6821,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R Z4219 u107 107),Z7808,(R u65 Z418 65)⟩,⟨Z1191,Z5289,Z1191,Z1191⟩,⟨Z2151,Z5859,Z2151,Z2151⟩,⟨(R (R u121 Z2964 121) u125 125),Z6938,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4555 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5392,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2407,(R Z6362 u28 28),Z2407,Z2407⟩,⟨Z3376,Z7102,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7415,(R u65 Z33 65)⟩,⟨(R u1 Z825 1),Z4950,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1767 36),Z5635,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2651,Z6750,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R Z7645 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1017 84),(R Z5199 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R Z5803 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2853,(R Z6844 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z467 76),Z4262,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1224,Z5305,Z1224,Z1224⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,⟨(R u121 Z3045 121),(R Z6972 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4610 u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5408,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R Z6454 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3425,Z7153,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7468,(R u65 Z66 65)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨(R u36 Z1827 36),Z5651,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6779,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3951,Z7708,(R u71 Z333 71)⟩,⟨(R u30 Z1081 30),Z5219,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2035 36),Z5821,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2875,Z6875,Z2875,Z2875⟩⟩,⟨⟨Z491,Z4302,Z491,Z491⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5324,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2250 36),Z6050,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7012,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z705,Z4658,Z705,Z705⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5440,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2489,(R Z6554 u28 28),Z2489,Z2489⟩,⟨Z3475,Z7220,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3783,(R Z7528 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z907,(R Z5025 u107 107),Z907,Z907⟩,⟨Z1897,Z5768,Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z6799,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4098,(R Z7751 u28 28),(R u71 Z365 71)⟩,⟨Z1129,Z5271,Z1129,Z1129⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6897,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4435 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5376,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6218,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6674,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7274,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7378,(R u65 Z20 65)⟩,⟨Z800,Z4935,Z800,Z800⟩,⟨(R u36 Z1727 36),(R Z5622 u107 107),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2630,Z6734,Z2630,Z2630⟩⟩,⟨⟨Z290,Z3829,Z7608,Z290⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5048,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1969 102),(R Z5790 u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2832,Z6825,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z427 65),Z4227,Z7823,(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5293,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5863,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6942,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,Z4571,Z621,Z621⟩,⟨(R u76 Z1432 76),Z5396,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2413,Z6386,Z2413,Z2413⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7436,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z4957 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1773 36),Z5639,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2657,Z6756,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3868,Z7660,(R u71 Z320 71)⟩,⟨(R Z1049 u29 29),Z5203,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),(R Z5807 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩⟩,⟨⟨Z473,(R Z4280 u107 107),Z473,Z473⟩,⟨Z1228,Z5309,Z1228,Z1228⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨(R u121 Z3057 121),Z6984,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4623,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5412,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2452 u107 107),(R Z6494 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3441,Z7158,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7474,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z4990,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1836 36),(R Z5755 u107 107),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2735,(R Z6783 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z3967,Z7715,(R u7 Z337 7)⟩,⟨(R u30 Z1090 30),(R Z5238 u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2048 36),Z5826,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2888,Z6884,Z2888,Z2888⟩⟩,⟨⟨(R Z515 u12 12),Z4311,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1293 30),(R Z5343 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u36 Z2259 36),Z6090,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7019,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4670,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1598 95),Z5468,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6610,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3498,(R Z7249 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7548,(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z5030,Z915,Z915⟩,⟨(R u102 Z1902 102),Z5772,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2803 126),Z6806,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4109,(R Z7759 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5276,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4443,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 Z1372 95),Z5380,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2332,Z6250,Z2332,Z2332⟩,⟨Z3337,Z7075,Z3337,Z3337⟩⟩,⟨⟨Z778,Z4715,Z778,Z778⟩,⟨Z1680,Z5505,Z1680,Z1680⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3559,Z7293,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7399,(R u65 Z25 65)⟩,⟨Z804,Z4942,Z804,Z804⟩,⟨(R u102 Z1744 102),Z5626,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2637 u52 52),Z6740,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z294,Z3837,Z7614,Z294⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5052,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5795 u107 107),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2837,Z6833,Z2837,Z2837⟩⟩,⟨⟨Z440,Z4235,Z7829,Z440⟩,⟨(R u84 Z1213 84),Z5297,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2183 u110 110),Z5868,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3021 57),Z6954,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,Z4582,Z632,Z632⟩,⟨(R u76 Z1436 76),Z5400,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2427,(R Z6410 u28 28),Z2427,Z2427⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7446 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4962,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5643,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2693 116),Z6761,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3882,(R Z7689 u28 28),(R u71 Z325 71)⟩,⟨(R u93 Z1060 93),Z5207,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),(R Z5812 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,Z6863,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z479 76),Z4291,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),Z5314,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6989,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4642,Z680,Z680⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5416,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2461,Z6514,Z2461,Z2461⟩,⟨Z3447,(R Z7178 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,Z7508,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5759 u107 107),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6788,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4058,(R Z7741 u28 28),(R u7 Z341 7)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨(R u102 Z2058 102),Z5833,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6888,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4343,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1336 u94 94),Z5347,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u76 Z2284 76),Z6142,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u95 Z3256 95),Z7039,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u71 Z736 71),Z4682,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5475 u107 107),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),Z6630,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7254 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z5034,Z935,Z935⟩,⟨Z1911,Z5776,Z1911,Z1911⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6811,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R Z7765 u28 28),(R u1 Z389 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5280 u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u57 Z2102 57),Z5851,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4455,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u95 Z1378 95),(R Z5384 u107 107),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6298,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩,⟨⟨(R Z783 u12 12),Z4731,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),Z5610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6718,Z2556,Z2556⟩,⟨Z3572,Z7303,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37693 ok37693)
