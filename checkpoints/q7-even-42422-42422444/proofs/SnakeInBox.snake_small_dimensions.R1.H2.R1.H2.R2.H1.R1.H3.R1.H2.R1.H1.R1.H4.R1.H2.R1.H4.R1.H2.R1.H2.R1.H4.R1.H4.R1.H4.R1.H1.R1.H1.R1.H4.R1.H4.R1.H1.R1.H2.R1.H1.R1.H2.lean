import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810731499300257799) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 7527091336166825705524) (lf 15100813465) (lf 15100813465)) (node (lf 14564253833) (lf 1103490770692259866) (lf 14564253833) (lf 14564253833)) (node (lf 62129856929871) (lf 7969930279830390702118) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 1026920779659116598) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 7527109351664846848054) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 1103490773510832196) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264484952) (lf 8781623067663315697738) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161207443) (lf 6641602569237720039448) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 8265096220299510841420) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549291054346960920) (lf 8781343810401557757964) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3277089)) (node (node (lf 6789122479188201341064) (lf 1116976278525526040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564831) (lf 9150666049822886068324) (lf 1564831) (lf 1564831)) (node (lf 7181492323) (lf 101165136936982) (lf 7181492323) (lf 7181492323)) (lf 3424597))) (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 8486340042399976734772) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 134701180649508) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 909820589526040618) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 1116994970222805003) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 8855392018564662329398) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 134704133898320) (lf 1728595) (lf 1728595)) (lf 1949886)) (node (node (lf 12147925125) (lf 8412526029114077249560) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 1117010369560117332) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 891813890684928012) (lf 15101272217) (lf 15101272217)) (lf 3391789)) (node (node (lf 10805797013) (lf 963870387358580780) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 1103500665089097736) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 765696606027989018) (lf 130307497435301) (lf 130307497435301)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 819754091852234759) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 8412670159695316156468) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323595) (lf 1103500667102363686) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 1071975465952673840) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 116555346771979) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 8265060181606887161914) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 828753600028393480) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 7896026202252887867526) (lf 8855274908481676066840) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515703) (lf 1117012568717590618) (lf 1515703) (lf 1515703)) (node (lf 1810651) (lf 828753600833699860) (lf 1810651) (lf 1810651)) (lf 3391803)) (node (node (lf 4228128799) (lf 963882481986666540) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702276) (lf 134699570495500) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 127008828350631) (lf 972865487422292000) (lf 127008828350631) (lf 127008828350631)) (lf 3359083))) (node (node (node (lf 581639) (lf 1026919680147488820) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 9150566944242804670516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 134704670638128) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 972881980096708670) (lf 2007221) (lf 2007221))) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 9150566947541339553850) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 828743704692031500) (lf 119311441649815) (lf 119311441649815)) (lf 3178773)) (node (node (lf 84122774184073) (lf 1035945572240769048) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454634) (lf 8412724223781565628506) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332689952801) (lf 7674566193072293806102) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 1297054836638023696) (lf 1117010366875762732) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1468229558381068294) (lf 1103466581167652886) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1621361843598311524) (lf 7969759143044550311974) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473779)))) (node (node (node (node (lf 548869) (lf 117657944915975) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8264961099116549947444) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 1103472079396962336) (lf 14564335753) (lf 14564335753)) (node (lf 110620845065368920025317422) (lf 93465468076074) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797105876965343236) (lf 918836583665713163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102266259734699) (lf 8412553067204515938358) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448525) (lf 1103512763743715396) (lf 14027448525) (lf 14027448525)) (node (lf 136905708437720) (lf 1071975465952804952) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 963864888458182680) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 8265123241897275113548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384981) (lf 7969732107153134878732) (lf 14564384981) (lf 14564384981)) (lf 3162407)) (node (node (lf 1269787) (lf 7822230229749414133804) (lf 1269787) (lf 1269787)) (node (lf 12752191648) (lf 1103464381204840456) (lf 12752191648) (lf 12752191648)) (node (lf 15369789603) (lf 7674737329858134196246) (lf 15369789603) (lf 15369789603)) (lf 3227993))) (node (node (node (lf 1335443) (lf 954857688062918700) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 7822338320538517733428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593524939) (lf 1103492970386636836) (lf 119860593524939) (lf 119860593524939)) (node (lf 1657386792259289136) (lf 8781623050071129653290) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647179) (lf 1035940071326973963) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 1080981570527821878) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1103512765085892696) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 1237015) (lf 9150395792063801491480) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1008922871877861460) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 7453376395475658784780) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 10805747853) (lf 9150404810258172526636) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 1103463281961631756) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 7453376403172240179226) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 837768490630152203) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9150539922645040398388) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 134701583302698) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 936857586492899398) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 119861129830490) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 9150503897146556252218) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 882780300735184904) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765)) (node (node (lf 18143619768341) (lf 8412634115505134338072) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515701) (lf 1080987070233444448) (lf 1515701) (lf 1515701)) (node (lf 14832804045) (lf 891813891221798932) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 6375596059) (lf 963886880033243180) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 1103472078591655956) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 765702103586127908) (lf 135805189808295) (lf 135805189808295)) (lf 3506539))) (node (node (node (lf 1630343) (lf 98965107064884) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 8855446060660679245876) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 134703329247300) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7969903275824812474438) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1035951066443415563) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9150593969139103825978) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 7453151215494289850380) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227927)) (node (node (lf 101715631349911) (lf 8265123213309972791320) (lf 101715631349911) (lf 101715631349911)) (node (lf 855786745484361882) (lf 1117012562409242714) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401054597152) (lf 7969732112650693017622) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260747)) (node (node (lf 1297089471455625232) (lf 8412724198492798189612) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14430036163) (lf 1103475377260806166) (lf 14430036163) (lf 14430036163)) (node (lf 1630363545429098538) (lf 855785095410728998) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 1008889888475185176) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8855256909476329340980) (lf 15235063971) (lf 15235063971)) (node (lf 118761216065672) (lf 1103490771094913056) (lf 118761216065672) (lf 118761216065672)) (node (lf 16175194319) (lf 101166479114282) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611021453) (lf 981886979388424203) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 7822338321638029361206) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 134703462727750) (lf 15101206733) (lf 15101206733)) (lf 2007277)) (node (node (lf 10182836929063844724740) (lf 9150359763266782461976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 9150611993433217990732) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 7453232280287582666764) (lf 123709622509721) (lf 123709622509721)) (lf 3309863)) (node (node (lf 12550660251) (lf 8412526040109193527340) (lf 12550660251) (lf 12550660251)) (node (lf 1507488) (lf 1103475376321282056) (lf 1507488) (lf 1507488)) (node (lf 1876069) (lf 909809594409762838) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1089541) (lf 1008900883591462956) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 8412634130898297126964) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 134701181108260) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990160) (lf 972881979022753840) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1187975) (lf 117661972357204) (lf 1187975) (lf 1187975)) (node (lf 129753983254668) (lf 8486511180285328752694) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698602707) (lf 7231754255613330292744) (lf 14698602707) (lf 14698602707)) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 8486322012608304431128) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 8855464092651374805076) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 909804097522712588) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 87971266199692) (lf 8043618180232095678508) (lf 87971266199692) (lf 87971266199692)) (node (lf 15235375299) (lf 1103475376589717516) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 954862086109429812) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1035945574119817268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132676) (lf 1103500667370799146) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 972891881070067792) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 126458199326731) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 8855392020763685584954) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1071931485487693832) (lf 119311307415701) (lf 119311307415701)) (lf 3293453)) (node (node (lf 48930482233367) (lf 8265096191712208519192) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515673) (lf 1080989269256700004) (lf 1515673) (lf 1515673)) (node (lf 1576312652513886286) (lf 7969849205141493235732) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3260741)) (node (node (lf 10805829787) (lf 8855392013067104190508) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 1103486372243030036) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 936849888569327652) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408241))) (node (node (node (lf 1188959098322862084) (lf 1116991671687872523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12349390984) (lf 8855464075059188760628) (lf 12349390984) (lf 12349390984)) (node (lf 7449862223) (lf 134704671424600) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 8781587036667273412678) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1035953265466703883) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 9150611983537613340730) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270018969750) (lf 666609717644263436) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3490073)) (node (node (lf 88520954912905) (lf 8855446045267516456984) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 8855464099248444571744) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 7674611229068567592982) (lf 123709823844560) (lf 123709823844560)) (lf 3457357)) (node (node (lf 123705863954585) (lf 9150611975841031946284) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044291) (lf 1103490770423824406) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177933) (lf 936849888703545382) (lf 16175177933) (lf 16175177933)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279532273688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 963872586918740020) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 134700912590880) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 7969885246033140170794) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13758472325) (lf 1035930177937129530) (lf 13758472325) (lf 13758472325)) (node (lf 24741897609229) (lf 918834386655871030) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 1103500669518282826) (lf 15101206673) (lf 15101206673)) (lf 16577847487)) (node (node (lf 14295408787) (lf 7822230218754297856024) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 1008923978503028820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 765688909446594572) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 14698373275) (lf 9150395803058917769260) (lf 14698373275) (lf 14698373275)) (node (lf 5570601027) (lf 1103489669972656136) (lf 5570601027) (lf 5570601027)) (node (lf 1603336999258325028) (lf 972859989864153110) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211615))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 9150503893848021368884) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920104516) (lf 1103486373450989606) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974931) (lf 972888576092618800) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1026937272333533268) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 9150666024534118629430) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 7674521149379438624776) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 118209782161559) (lf 963872585039691800) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 9150666041026793046100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 7674521155976508391444) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 120957017686156) (lf 837764095804915756) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042086981) (lf 1103490769752735756) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 7453376406470775062560) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 117659824193547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 8265123228703135580212) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 134703328297008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108019663920054450) (lf 12348883038) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 1008926169741606923) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1026938375267713082) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834291348) (lf 6051198665889813790732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244303)) (node (node (lf 48929945329673) (lf 9150539907251877609496) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959775259) (lf 1117019165787357286) (lf 3959775259) (lf 3959775259)) (node (lf 1576312102422429726) (lf 7969903248337021779988) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211591)) (node (node (lf 12819095707) (lf 1026938374328188972) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1103500665894404116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 7969930278730879074340) (lf 66527500755045) (lf 66527500755045)) (lf 3506545))) (node (node (node (lf 1187977) (lf 918834384642424843) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 9150620987438333214772) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1103490773108179006) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 936859779476357194) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 126450951569419) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 1080966172667363386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287332377) (lf 7969669056758351577100) (lf 53332287332377) (lf 53332287332377)) (lf 3277083)) (node (node (lf 119307280490633) (lf 8855464059666025971736) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325087) (lf 9150666047623862812768) (lf 12819325087) (lf 12819325087)) (node (lf 1013430876934635680) (lf 972859988790083606) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244369)) (node (node (lf 1319057) (lf 1080958476085968940) (lf 1319057) (lf 1319057)) (node (lf 14564253893) (lf 134700241502230) (lf 14564253893) (lf 14564253893)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 819738704125280280) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 7822239241346715402292) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 1103500666297057306) (lf 14564335813) (lf 14564335813)) (node (lf 62129856929839) (lf 972868785957175334) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 1035927978913873974) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 7822257256844736544822) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 1103500669115629636) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 972891875701358672) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 6862963498122637312024) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1026938376475672652) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248956297240) (lf 7231844329804901122060) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326241)) (node (node (lf 7969714099905612644488) (lf 9150666008041444212760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325111) (lf 1080990361923174502) (lf 12819325111) (lf 12819325111)) (node (lf 7181459491) (lf 7674728322658879438870) (lf 7181459491) (lf 7181459491)) (lf 3473749))) (node (node (node (lf 1204359) (lf 837764092583575563) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 837768493851426868) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 134702523777060) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 909820590197129258) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 117661435486284) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1008923976489762870) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1103512764549021776) (lf 6107603027) (lf 6107603027)) (lf 16510730430)) (node (node (lf 14295408773) (lf 8486313005409049673752) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 8265123246295321624660) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711884953) (lf 972878683977744396) (lf 16711884953) (lf 16711884953)) (lf 3506477)) (node (node (lf 10805797005) (lf 8264961094718503436332) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 134699301978120) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 84669375053850) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 819754097288069172) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 8486457135990288580660) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 134701315244070) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 936856486981271620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 927837191354318982) (lf 1080980466318344203) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 8412634134196832010298) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 747672311913824264) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 7896026205551489900678) (lf 9150422813661565763608) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 1026943874704900192) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 7969741118750436147220) (lf 15101305045) (lf 15101305045)) (lf 3522875)) (node (node (lf 6375612447) (lf 8043699245025388494892) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 1103512759985618956) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941383) (lf 828753601907441700) (lf 135805726941383) (lf 135805726941383)) (lf 3391851))) (node (node (node (lf 1122439) (lf 1026919677798285323) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 8412724202890844700724) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 16442441776) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7453376426261984362564) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1117012562409111563) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 8412724206189379584058) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 7010429357724455305228) (lf 135804250415255) (lf 135804250415255)) (lf 3195157)) (node (node (lf 101715094462613) (lf 117657945587736) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454618) (lf 8486529214475047567450) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287299617) (lf 720658410730946582) (lf 53332287299617) (lf 53332287299617)) (lf 3162443)) (node (node (lf 10625756950164884619280) (lf 981879283881033772) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1468229558850871302) (lf 1103469879702585366) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621361844068098150) (lf 101166210220070) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3506547)))) (node (node (node (node (lf 155655) (lf 117657945825304) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 8412535051706494795828) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065732) (lf 1103473178908606496) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175194343) (lf 891813892698193962) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 954865384644313146) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266125508770) (lf 8486340043499488362550) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085573325) (lf 1103492972668338246) (lf 123709085573325) (lf 123709085573325)) (lf 136905708437688)) (node (node (lf 46732801122323) (lf 8264916047727113371672) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098977826827436180) (lf 8412724216084984234060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 738667311682322444) (lf 136903762043093) (lf 136903762043093)) (lf 3211559)) (node (node (lf 10404224882845061103626) (lf 963869287846936620) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1556664) (lf 1103469878763061256) (lf 1556664) (lf 1556664)) (node (lf 15504007363) (lf 8781541974282720559126) (lf 15504007363) (lf 15504007363)) (lf 3277145))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 963882482523537460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860459299010) (lf 1103496268921569316) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192107217) (lf 108863999754288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647199) (lf 112157300195339) (lf 647199) (lf 647199)) (node (lf 95119165653132) (lf 1117010367546851382) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 16442523742) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 30238650343447) (lf 7527091320773662916632) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 8855446078252865290324) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 7969885229540465754124) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 14832378005) (lf 7527109346167288709164) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 1103464381473275916) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 7674737332057157451802) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 918833285130780679) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 981902378591273012) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 134702523826218) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 108864000032838) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 119861129461771) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 963886880972767290) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 891787499989942280) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195149)) (node (node (lf 13745439023113) (lf 8486421091800106762264) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1117015867252473952) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 909828289731313684) (lf 1810645) (lf 1810645)) (lf 3178821)) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 1103473178103300116) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846534) (lf 972867685371478052) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539307))) (node (node (node (lf 1122313) (lf 98963160465419) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 9150593965840568942644) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731147) (lf 134703463465030) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 909835982688829510) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 123152416636939) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 8486529196882861523002) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 7674512144379207122956) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277079)) (node (node (lf 119307817394327) (lf 9150566928849641881624) (lf 119307817394327) (lf 119307817394327)) (node (lf 483381) (lf 9150666044325327929434) (lf 483381) (lf 483381)) (node (lf 123709890961617) (lf 828753600967917590) (lf 123709890961617) (lf 123709890961617)) (lf 3342667)) (node (node (lf 10805829785) (lf 9150593961442522431532) (lf 10805829785) (lf 10805829785)) (node (lf 15503777987) (lf 134700241125398) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545428901930) (lf 882806693175001126) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 1008889885857349643) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 9150404814656219037748) (lf 11476983971) (lf 11476983971)) (node (lf 118761216049288) (lf 1103492970118201376) (lf 118761216049288) (lf 118761216049288)) (node (lf 16175194287) (lf 7305793452179133595690) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758505101) (lf 1008908577555300363) (lf 13758505101) (lf 13758505101)) (node (lf 3288703019) (lf 8043699250522946633782) (lf 3288703019) (lf 3288703019)) (node (lf 16174948557) (lf 134703462809670) (lf 16174948557) (lf 16174948557)) (lf 2007261)) (node (node (lf 10182981044251920580612) (lf 6715425574329711493144) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437260579116744491030) (lf 8855473095452583051340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885015) (lf 7305676342096147333132) (lf 16711885015) (lf 16711885015)) (lf 3326247)) (node (node (lf 14698143899) (lf 8486313016404165951532) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 134699301601288) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 7969930271034297679894) (lf 57731139018789) (lf 57731139018789)) (lf 3473755))) (node (node (node (lf 872488965) (lf 1008900880973791243) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 8486421107193269551156) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1103512761596231716) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186128) (lf 909835981346619440) (lf 16175186128) (lf 16175186128))) (node (node (lf 1302673) (lf 117661971939339) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (lf 3326211)) (node (node (lf 10256632915856606773254) (lf 9150404799263056248856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 9150611997831264501844) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960977617098) (lf 8781559983183671934988) (lf 120960977617098) (lf 120960977617098)) (lf 3391797)) (node (node (lf 120957017735316) (lf 8264979109117012951084) (lf 120957017735316) (lf 120957017735316)) (node (lf 8338874188302428700867) (lf 134699570036748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 7453250305681208459296) (lf 57731273252903) (lf 57731273252903)) (lf 3506533))) (node (node (node (lf 11074183301) (lf 954862082686615563) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 117659824635956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8117504253868195217548) (lf 134701583761450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 114361558171728) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 14362402922) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 5534689831825006821388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326221)) (node (node (lf 48929945346057) (lf 8412670144302153367576) (lf 48929945346057) (lf 48929945346057)) (node (lf 2039993) (lf 1117018066275729508) (lf 2039993) (lf 2039993)) (node (lf 12913153249393756454942) (lf 7453376399873705295892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293509)) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1103489670777962516) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 7453376408669798318116) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441009))) (node (node (node (lf 1188963496369373188) (lf 837769590141796359) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12349374600) (lf 9150611980239078457396) (lf 12349374600) (lf 12349374600)) (node (lf 14027448523) (lf 16443179112) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 8781623065464292442182) (lf 2023655) (lf 2023655))) (node (node (lf 5570224147) (lf 125351439925259) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1035930175990972474) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 8781316788803793485836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162395)) (node (node (lf 101715631349909) (lf 9150593950447406153752) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732412989545260630046) (lf 9150612004428334268512) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709823844512) (lf 7969759134248457289750) (lf 123709823844512) (lf 123709823844512)) (lf 3490125)) (node (node (lf 10805780625) (lf 1035922479409578028) (lf 10805780625) (lf 10805780625)) (node (lf 127008023109831) (lf 1103492969447112726) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177901) (lf 972878685722574886) (lf 16175177901) (lf 16175177901)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 1116976278524854283) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 8043618184630142189620) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 134700912672800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 8781541985277836836906) (lf 1974385) (lf 1974385))) (node (node (lf 13758734477) (lf 1035930175722176523) (lf 13758734477) (lf 13758734477)) (node (lf 3020251149) (lf 8855355989767643299894) (lf 3020251149) (lf 3020251149)) (node (lf 16174948497) (lf 134703731245130) (lf 16174948497) (lf 16174948497)) (lf 2015470)) (node (node (lf 12147957909) (lf 963869286504759320) (lf 12147957909) (lf 12147957909)) (node (lf 11437512784544503480342) (lf 1026938377012543572) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885013) (lf 909804095509233676) (lf 16711885013) (lf 16711885013)) (lf 3260715)) (node (node (lf 102815008776339) (lf 6863008545114027376684) (lf 102815008776339) (lf 102815008776339)) (node (lf 6644342851) (lf 1103490769484300296) (lf 6644342851) (lf 6644342851)) (node (lf 1603338648727093284) (lf 8781623039076013375510) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 1080958476085461003) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 963886880570114100) (lf 15369347237) (lf 15369347237)) (node (lf 1495239061920104460) (lf 1103489671985922086) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974899) (lf 111057654333488) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1026937269984591883) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 7822338323837052616762) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 675614717875765256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3547567)) (node (node (lf 118209782210711) (lf 8264979098121896673304) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1008926177660502106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 7969669061156398088212) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 1302559) (lf 8855274919476792344620) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 1103492968776024076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798886) (lf 7674737335355692335136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3228009))) (node (node (node (lf 73735) (lf 981883680853491723) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 8412697181293080428596) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898083468) (lf 134703462531120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 7453376422963449479230) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 1026940568519524363) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660497424) (lf 1080981570796257338) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441748167) (lf 6124985642184786214924) (lf 119311441748167) (lf 119311441748167)) (lf 3260687)) (node (node (lf 48930482233353) (lf 981902376712224792) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 131955757547626) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 7969930269934786052116) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 12819095703) (lf 1035945573582946348) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 134700107284500) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 972867686445547556) (lf 66528037642343) (lf 66528037642343)) (lf 3359091))) (node (node (node (lf 1253513) (lf 954863185621057590) (lf 1253513) (lf 1253513)) (node (lf 90067113590792198824411146) (lf 1080962874132480052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1103500668712976446) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 8781587038866296668234) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1080990361923141643) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 1116994970223198266) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 6125012663782550487052) (lf 66526426865689) (lf 66526426865689)) (lf 3293467)) (node (node (lf 119309428007061) (lf 9150611964845915668504) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564859) (lf 8855473108646722584676) (lf 1564859) (lf 1564859)) (node (lf 1859683) (lf 936849887629803542) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 15100813457) (lf 1116987273641803820) (lf 15100813457) (lf 15100813457)) (node (lf 13356277897) (lf 134700241584150) (lf 13356277897) (lf 13356277897)) (node (lf 1080994217999302828) (lf 7453376409769309945894) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 837753102634795032) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 963870387895451700) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 134700509937690) (lf 14027366537) (lf 14027366537)) (node (lf 62129856897071) (lf 891806189405732906) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 8043618185729653817398) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396716465226540220432) (lf 134703328510020) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 206716307161176) (lf 8781623070961850581072) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 7527046284777389129752) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 117661435248716) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987481624) (lf 7969714092754625363980) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3178789)) (node (node (lf 7969822190145161576584) (lf 6715425585324827770924) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 1103458883646619656) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 882787997316579350) (lf 15504023779) (lf 15504023779)) (lf 3490133))) (node (node (node (lf 1335431) (lf 918828887084204039) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 8855274923874838855732) (lf 55528357404677) (lf 55528357404677)) (node (lf 981897982156300482) (lf 1103489671851704356) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1657386792662138960) (lf 7969930282029413957674) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647185) (lf 117661435002891) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 1026938374999277622) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586627) (lf 134704670687320) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 14295670933) (lf 810731502924365848) (lf 14295670933) (lf 14295670933)) (node (lf 101717107859607) (lf 8412724220483030745172) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843240088) (lf 101164465848332) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3522861)) (node (node (lf 14832378011) (lf 8412535047308448284716) (lf 14832378011) (lf 14832378011)) (node (lf 14161584323) (lf 134699302060040) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 972878684917268506) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 819754091852234763) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 954862084163272756) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886871749) (lf 134701315325990) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 107764488405060) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 1117009264881107028) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 918836585679126586) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 765686710423339016) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293449)) (node (node (lf 7896026205551422750854) (lf 963882480644489240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 1035951073959657568) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 7969759133148945661972) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 2080595991) (lf 918828889097732140) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 1103464382010146836) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 7453250307880231714852) (lf 135805726941351) (lf 135805726941351)) (lf 3441003))) (node (node (node (lf 1237127) (lf 1035926879402246196) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 8486511179185817124916) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 16442523696) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674755369545411149892) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 1026943869403299936) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 1008908578226700346) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 7231790286609372577804) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 119307280507029) (lf 1080981568514555928) (lf 119307280507029) (lf 119307280507029)) (node (lf 104466155389082) (lf 1026940568922259546) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457315920) (lf 7305649325995941199894) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)) (node (node (lf 1297089471455674384) (lf 8855419034664868462636) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736546106338197510) (lf 1103472078725873686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 891803990382477350) (lf 61030076604459) (lf 61030076604459)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 117657944915979) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 8486322028001467220020) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 134700912214048) (lf 114362498449544) (lf 114362498449544)) (node (lf 132507192058063) (lf 936849888971980842) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797121270329483274) (lf 954865381221548043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102266259726498) (lf 837769593363054646) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101206735) (lf 1103496271203270726) (lf 15101206735) (lf 15101206735)) (lf 1121531563521802424)) (node (node (lf 46732801155093) (lf 8486276976612030644248) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 8486529206778466173004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441764505) (lf 828753600296828940) (lf 119311441764505) (lf 119311441764505)) (lf 3227943)) (node (node (lf 10404368998033136959498) (lf 8043591158634331406380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752191648) (lf 1103472077786349576) (lf 12752191648) (lf 12752191648)) (node (lf 15504007331) (lf 7674755344256643710998) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 1597603) (lf 117659287257099) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 8043699249423435006004) (lf 11611185315) (lf 11611185315)) (node (lf 119860593516738) (lf 1103500666968145956) (lf 119860593516738) (lf 119860593516738)) (node (lf 132507124990160) (lf 118759604551728) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 647215) (lf 1080976068271767563) (lf 647215) (lf 647215)) (node (lf 129753983303844) (lf 9150566945342316298294) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916739) (lf 134706147213416) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 963870386016403480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 8781541968785162420236) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 14832377997) (lf 7822257251347178405932) (lf 14832377997) (lf 14832377997)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7969903251635556663322) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 918833285130780683) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1008923976355545140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 1103490771766001706) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 123159664713824) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8265096210403906191418) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 972852293282758664) (lf 119311307530389) (lf 119311307530389)) (lf 3244301)) (node (node (lf 48929945346069) (lf 9150503878454858579992) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 1035953272982913124) (lf 12416622745) (lf 12416622745)) (node (lf 1810637) (lf 972878684514615316) (lf 1810637) (lf 1810637)) (lf 3195205)) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 134700106907668) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 90166933192740) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 1080962874132037643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12349391012) (lf 8486529193584326639668) (lf 12349391012) (lf 12349391012)) (node (lf 6375989319) (lf 134703731900490) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 8781560015069509140550) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1026922976736215098) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 7969660049559096819724) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293463)) (node (node (lf 101715094462601) (lf 8412724187497681911832) (lf 101715094462601) (lf 101715094462601)) (node (lf 483373) (lf 8486529217773582450784) (lf 483373) (lf 483373)) (node (lf 123709890896033) (lf 7674593214670058078230) (lf 123709890896033) (lf 123709890896033)) (lf 3375437)) (node (node (lf 1319071) (lf 8486529189186280128556) (lf 1319071) (lf 1319071)) (node (lf 14430101703) (lf 1103486372377247766) (lf 14430101703) (lf 14430101703)) (node (lf 1630361895557480490) (lf 891813892429758502) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 1026904286984699928) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 7527109350565335220276) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1103496268653133856) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7969876238833885413418) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 1026922978682372154) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8265060179407863906358) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 1103512763877933126) (lf 14027432081) (lf 14027432081)) (lf 1941725)) (node (node (lf 117108257235091) (lf 6862999526919656341528) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 9150621000632472748108) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384921) (lf 7453250294686092181516) (lf 14564384921) (lf 14564384921)) (lf 3162411)) (node (node (lf 12550627475) (lf 810742498040643628) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 936831192845123606) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 1026915279751708683) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 918833287144243252) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 134701314867238) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175169744) (lf 972886377069330480) (lf 16175169744) (lf 16175169744))) (node (node (lf 1433745) (lf 1008922871206674439) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8855464076158700388406) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 630578721601978376) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 100615582834835) (lf 7527109335172172431384) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 8855473099850629562452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960977617050) (lf 7969930265536739541004) (lf 120960977617050) (lf 120960977617050)) (lf 3473717)) (node (node (lf 120957017735308) (lf 8412553061706957799468) (lf 120957017735308) (lf 120957017735308)) (node (lf 1613893) (lf 134702523580428) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 7969759139746015428640) (lf 65428391780423) (lf 65428391780423)) (lf 3539301))) (node (node (node (lf 13221666949) (lf 117659824193543) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1080981570393604148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 16443179056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 1071971072872398928) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 14362165259) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 981902378993926202) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 5682263784414951669772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162383)) (node (node (lf 18143619751945) (lf 8486457120597125791768) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 126458199359590) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 7674737328758622568468) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342661)) (node (node (lf 12819112095) (lf 981902378054402092) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 1103490770289606676) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 7969885242734605287460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393))) (node (node (node (lf 1188963496839159814) (lf 837769590141796363) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1400875) (lf 1035926877456089140) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 134706147819630) (lf 14027448519) (lf 14027448519)) (node (lf 2023639) (lf 1071965570348073030) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8855473085556978401338) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 7305586270103599759372) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 119307817394325) (lf 8486529178191163850776) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325111) (lf 8855473106447699329120) (lf 12819325111) (lf 12819325111)) (node (lf 123709823778976) (lf 891795194289455126) (lf 123709823778976) (lf 123709823778976)) (lf 3178833)) (node (node (lf 1319065) (lf 8855473077860397006892) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 1103496267982045206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 101166210596902) (lf 15906676941) (lf 15906676941)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8264979113515059462196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1103473179177041956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 7674755355251759988778) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891648401540) (lf 102261695397899) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288703013) (lf 8265096208204882935862) (lf 3288703013) (lf 3288703013)) (node (lf 132506252353681) (lf 1103512764146368586) (lf 132506252353681) (lf 132506252353681)) (lf 16510730430)) (node (node (lf 14295441557) (lf 8043591147639215128600) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 1035945576267300948) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 972854491231944716) (lf 14564368537) (lf 14564368537)) (lf 3309867)) (node (node (lf 120409073868947) (lf 7527091331768779194412) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681061) (lf 828753601236353050) (lf 130307497681061) (lf 130307497681061)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1116987274648551468) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 8043735278220454035508) (lf 12148056197) (lf 12148056197)) (node (lf 1495237412451287052) (lf 1103490771497566246) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 972891874627551280) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1035944471588290644) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 963882482926190650) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7674566185375712411656) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 8412553050711841521688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1026940576170016858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 828747003763834900) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 2214846491) (lf 9150422824656682041388) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512599404548) (lf 1103496267310956556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 7969903254934091546656) (lf 131407143526599) (lf 131407143526599)) (lf 3309929))) (node (node (node (lf 188423) (lf 1008905281637974068) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 981883681927544884) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 134703730999344) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7969903271426765963326) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 1035947767908483083) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660481040) (lf 1117010367815286842) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 119311441748119) (lf 6272559594774731063308) (lf 119311441748119) (lf 119311441748119)) (lf 3293455)) (node (node (lf 10330573015638421454856) (lf 1008923974476496920) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11584834533905444192282) (lf 136353804124266) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690018385) (lf 972858889681436692) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 1318945) (lf 117659287765036) (lf 1318945) (lf 1318945)) (node (lf 1468216364241534982) (lf 134700107366420) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 66528037642341) (lf 828755801064947750) (lf 66528037642341) (lf 66528037642341)) (lf 3391859))) (node (node (node (lf 106507) (lf 117659959091254) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1116991671688314932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 134702925856830) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 972888576495386698) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 131948912394251) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 9150666026733141884986) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 7305604284502109274124) (lf 66526963769369) (lf 66526963769369)) (lf 3178785)) (node (node (lf 119309428072601) (lf 8855473066865280729112) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564855) (lf 1080989262411546724) (lf 1564855) (lf 1564855)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 1843361) (lf 9150666019036560490540) (lf 1843361) (lf 1843361)) (node (lf 14564335815) (lf 134700509560858) (lf 14564335815) (lf 14564335815)) (node (lf 1957999) (lf 7674755353052736733222) (lf 1957999) (lf 1957999)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 918817895927611416) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8043600170231632674868) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 134700510019610) (lf 14564237449) (lf 14564237449)) (node (lf 61030076833839) (lf 972870983906361386) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652990688889487364) (lf 1116992772206690358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95669055742114) (lf 8264979114614571089974) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396716473473078771728) (lf 134703328591940) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 206716307046488) (lf 118754235891800) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 1117010369023246412) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622509781) (lf 7453223273088327909388) (lf 123709622509781) (lf 123709622509781)) (lf 3195173)) (node (node (lf 7969822190145161560200) (lf 7527082324569524437036) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819308705) (lf 1103463281693196296) (lf 12819308705) (lf 12819308705)) (node (lf 15369789635) (lf 7453376400973216923670) (lf 15369789635) (lf 15369789635)) (lf 3178841))) (node (node (node (lf 1597575) (lf 918828887084204043) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 9150422829054728552500) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263389532354) (lf 1103490771363348516) (lf 113263389532354) (lf 113263389532354)) (node (lf 1657386792662138928) (lf 972870984980430890) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 385035) (lf 1026932871938015243) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 1035945574254034998) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586579) (lf 134704670769240) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 8855247886883911794712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 8486511196778003169364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 7305793435686459179020) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 10403094669) (lf 819749697295401004) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 1103512759717183496) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 101165405290522) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 837768495797583924) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8855392017465150701620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 1103512761730449446) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 909835988728627270) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 1117009263874179083) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8855355991966666555450) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 74773770403848) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326217)) (node (node (lf 1253401) (lf 8265060162915189489688) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 123159664476256) (lf 12416639129) (lf 12416639129)) (node (lf 1843421) (lf 972858889278455828) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 4228112411) (lf 8855355984270085161004) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 1103469879568367636) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 7969759141945038684196) (lf 131407143297191) (lf 131407143297191)) (lf 3457387))) (node (node (node (lf 1368199) (lf 1035926877187244043) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 1008905279691817012) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 134706147213360) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7674755370644922777670) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155217544) (lf 1035951068658057312) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12282405043) (lf 8855446063959214129210) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 7305577262904345001996) (lf 135804116066455) (lf 135804116066455)) (lf 3162391)) (node (node (lf 88520954929289) (lf 1117010365533585432) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816283967642) (lf 8855464095949909688410) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457315872) (lf 7674584207470803320854) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244363)) (node (node (lf 10625756950164884619280) (lf 9150566939844758159404) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893165251) (lf 1103473178237517846) (lf 13893165251) (lf 13893165251)) (node (lf 1630363545429098570) (lf 972868784883105830) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 981868290710913048) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 819754095341912116) (lf 12013838499) (lf 12013838499)) (node (lf 118760544960648) (lf 1103489671583268896) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507192058031) (lf 972878685991010346) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940485) (lf 117660227526714) (lf 9731940485) (lf 9731940485)) (node (lf 1417261) (lf 8855274924974350483510) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1103500669249847366) (lf 16174948559) (lf 16174948559)) (lf 136905573990584)) (node (node (lf 46732801122309) (lf 774702705905336344) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 8855464088253328293964) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 7305658327697637818380) (lf 15101272279) (lf 15101272279)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 8264952087519248678956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1556640) (lf 1103473177297993736) (lf 1556640) (lf 1556640)) (node (lf 1035953273856082082) (lf 7969903249436533407766) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835))) (node (node (node (lf 873787397950718084) (lf 981879282806915083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 8265060178308352278580) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 134701181026340) (lf 1679437) (lf 1679437)) (node (lf 16175186156) (lf 12348882992) (lf 16175186156) (lf 16175186156))) (node (node (lf 81605370723245044590002182) (lf 1117004865827602443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129753983303820) (lf 8412724203990356328502) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (lf 3293443)) (node (node (lf 10256524826167014998022) (lf 8412535036313332006936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 8486529211176512684116) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 7969903243938975268876) (lf 121510733373595) (lf 121510733373595)) (lf 3326257)) (node (node (lf 14832279693) (lf 963872586381869100) (lf 14832279693) (lf 14832279693)) (node (lf 14161633475) (lf 1103473177566429196) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 7969930273233320935450) (lf 61029942616135) (lf 61029942616135)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 954862082686615559) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1026938374865059892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1103496269324222506) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 123159664394251) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8412670162993851039802) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 74773770780680) (lf 117112149942421) (lf 117112149942421)) (lf 3260685)) (node (node (lf 18143619768329) (lf 963886878691065880) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 125358687731812) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 101165002637332) (lf 53332690034719) (lf 53332690034719)) (lf 3227973)) (node (node (lf 6375858207) (lf 954857686116761644) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 134702523645972) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 891813892295540772) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342703))) (node (node (node (lf 9739988966106397196292) (lf 1116991672695062580) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11141415048) (lf 1026919678201331764) (lf 11141415048) (lf 11141415048)) (node (lf 7449731143) (lf 134704134553680) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 7969930297422576746566) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 1117015860944044043) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 8855464078357723643962) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 666609716973174796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326231)) (node (node (lf 119309428007063) (lf 8486511163792654336024) (lf 119309428007063) (lf 119309428007063)) (node (lf 434221) (lf 1026943867457142880) (lf 434221) (lf 434221)) (node (lf 123709622460577) (lf 7305676347593705472022) (lf 123709622460577) (lf 123709622460577)) (lf 3391821)) (node (node (lf 15100813471) (lf 8855464070661142249516) (lf 15100813471) (lf 15100813471)) (node (lf 15503909063) (lf 1103489670912180246) (lf 15503909063) (lf 15503909063)) (node (lf 16175177957) (lf 909828290939273254) (lf 16175177957) (lf 16175177957)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 1035911486239457304) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 7822257255745224917044) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1103500666699710496) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 7453376411968333201450) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 1026922976333217803) (lf 11610988677) (lf 11610988677)) (node (lf 3020251173) (lf 8486421108292781178934) (lf 3020251173) (lf 3020251173)) (node (lf 16175079633) (lf 1103496271471706186) (lf 16175079633) (lf 16175079633)) (lf 16376496348)) (node (node (lf 12147925139) (lf 7527082313574408159256) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578646) (lf 9150666036628746534988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043033) (lf 7969759128750899150860) (lf 136903762043033) (lf 136903762043033)) (lf 3195179)) (node (node (lf 14698111123) (lf 8855247897879028072492) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 1103486371437723656) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 8781587010278994346006) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162463))) (node (node (node (lf 2483101701) (lf 1035922479140667403) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 8855355988668131672116) (lf 12148121765) (lf 12148121765)) (node (lf 44535388872717) (lf 134702523793446) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 1071965570347876400) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 1008922873824018516) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855473083357955145782) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7674512142180183867400) (lf 14698569923) (lf 14698569923)) (lf 3482023)) (node (node (lf 100615985504407) (lf 7822257240352062128152) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 9150621005030519259220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960977551514) (lf 8781623033578455236620) (lf 120960977551514) (lf 120960977551514)) (lf 3506485)) (node (node (lf 120956615032972) (lf 8486340038001930223660) (lf 120956615032972) (lf 120956615032972)) (node (lf 55530505150531) (lf 1103486371706159116) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 882793494874718240) (lf 61029808136231) (lf 61029808136231)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 117659824873524) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 1117010367412633652) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132620) (lf 134702925594672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 118759604682840) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 136353804247160) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 1008923976758198330) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 5903624713299868942348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535)) (node (node (lf 48930482233365) (lf 8855392002071987912728) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 1080990368768327782) (lf 1531963) (lf 1531963)) (node (lf 1576312652513787934) (lf 7674755343157132083220) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162439)) (node (node (lf 10671579287) (lf 1008923975818674220) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1103496267847827476) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 7969903257133114802212) (lf 62129454243941) (lf 62129454243941)) (lf 3482023))) (node (node (node (lf 1122437) (lf 918834388602028086) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 8855473082258443518004) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 1103489673596534846) (lf 16040730831) (lf 16040730831)) (node (lf 2023607) (lf 7969930299621600002122) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9150620990736868098106) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 7674521151578461880332) (lf 66526963769429) (lf 66526963769429)) (lf 3244315)) (node (node (lf 101715094446217) (lf 1026904285038542872) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325103) (lf 1080987063388291168) (lf 12819325103) (lf 12819325103)) (node (lf 123709555343520) (lf 936831191234248726) (lf 123709555343520) (lf 123709555343520)) (lf 3211601)) (node (node (lf 15100813465) (lf 9150620983040286703660) (lf 15100813465) (lf 15100813465)) (node (lf 14027382981) (lf 1103500666028621846) (lf 14027382981) (lf 14027382981)) (node (lf 15906676909) (lf 101166210678822) (lf 15906676909) (lf 15906676909)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 819749699241558060) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8412553066105004310580) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1103475378200330276) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 7969903260431649685546) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139275) (lf 1080966172666970123) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 8486457137089800208438) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966672) (lf 1103500669920936016) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2015422)) (node (node (lf 117108257235077) (lf 8264952076524132401176) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 1080981572541087828) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 76972793659404) (lf 16711950553) (lf 16711950553)) (lf 3375405)) (node (node (lf 981886983952621714) (lf 7822239236948668891180) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5570617411) (lf 1103496267042521096) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 7969759136447480545306) (lf 125909316706469) (lf 125909316706469)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 8265096207105371308084) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082885) (lf 1103496269055787046) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 118754235842608) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 1035944469373550603) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8043699252721969889338) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 720650714149552136) (lf 48933972369429) (lf 48933972369429)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 8486340027006813945880) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 1080983771698561114) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 7674566191972782178324) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 2214846487) (lf 7822338316140471222316) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 1103500665357533196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 7969930276531855818784) (lf 131407143526567) (lf 131407143526567)) (lf 3342697))) (node (node (node (lf 319495) (lf 1008905279020367883) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 8855419039062914973748) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 134704133701680) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 7969930293024530235454) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 119853881704459) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8412697184591615311930) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 666609713886167052) (lf 135804250415303) (lf 135804250415303)) (lf 3326223)) (node (node (lf 88520954929301) (lf 1026938372986011672) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911211163) (lf 1117024663345496176) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 828747003898052630) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 53328528744465) (lf 1080981569856733228) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106338197510) (lf 1103512760522489876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 7305676356389798494246) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424627))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 9150666023434607001652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 134702925938750) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 972888577166475338) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1117024657037197319) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 8043735291414593568844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1549304248956297300) (lf 7453178237092054122508) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3244321)) (node (node (lf 119309428007049) (lf 9150620972045170425880) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 1117018059967381604) (lf 1564847) (lf 1564847)) (node (lf 7181475939) (lf 101165136855062) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 10805780625) (lf 6863008549512073887796) (lf 10805780625) (lf 10805780625)) (node (lf 14027382921) (lf 1103489671180615706) (lf 14027382921) (lf 14027382921)) (node (lf 62129856929895) (lf 7969903258232626429990) (lf 62129856929895) (lf 62129856929895)) (lf 774702707851493400))))))
set_option maxRecDepth 524288 in
private def p28272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1e33083068d17196c345468d8cb61a327b3c1631ecd3ae63308eb89d17019c7454fc785a63d2a7dcc5f50d2d3e9e0ad81e29ebf01940e98169027901b67b2806c9e0f074c032815f1e0d3cae03f8fb89de7158c7d34eaf889a3aba3a2c06503a6059c09e47178572035416a47119e561c5a386c1c700be0c447af407581a201d21fac06907e90dce161805f038e0dcc3868ef28df71bec388470d8e1a1f943a2476b8e8e1daa379c7f50de53b0677982771d813f1603e80cb053e00f404346af80321abc3884fc380560f627e0c06703a60c9409e4fbf83a6030a7dec02d07b13eee1f784ee8db7188c243424f80be093a057c6db015d3ee6076818a9f6f14842bc4fb588ea030a7d9c47d01853ec631084849f5f1d5c35e4fad8dea1d627d5c62105b53e261ce8f889e4b3c940574fa9857a3bca7bcc7590ecb1fdc3b2475b80fe0b0c36ac05b015e1b543fa86bd00e2001c77b46d9815e1b5436c87f50fca1af43ad8f7907b93e9e03a8fa59e8a079a7d1c1c700fe3e8a782c3111e093e8e07883111e353e8624a80c29f273e4c2164f9f8136116a7cec03301153e6e06884670d593e6622f805b1e610f7e02d83de9f2f034423685b30d593e5605786d50fea1dd42424f93804e030a7c8c46d0d593e3e166828c9f1b016c004806e8dbf1b7c0574f7d80b63df27c5c05b029e04ba7c4c5e508393e1e2b08eb09f0b3d0c3bc46ad80b61ab235ac6b507c53e0e0ee838e9f031b5405746c18d821f947bfc72b05b53df605786d50fea1af40384ef79dee093a7bdc28f05113de600480708fbb1fe43ee86429edf016c7b7437386b60dca7bbcf430e553dd60a78f73819e3dc602d80749edf00dc0364f6d829e033c15b8f049ed7016c01c806e9e5f15842434f0580b63cbc3ce8711049a004c0038f049e5f016c36286ed1e5d3c9679282529ed31ba437b474f8fca1d3a7b3c0f51e911d863a387608df71e7437d4f239e4602ba36bc6d7015d3c3e1ad80af1e1e062a758c0af090e3ac436a4f659e8a07827b1c05b018e021c0378f619e861b327afc0f1025909ee1ad827a9ebb020413d47418ff21d027adc6e90dfd1c763bd87470da51b4638e879d0da13d6610982c905191abe3ce86ae9eaf0fbc2794ee7894613ec773478f8ff21e3a3f5c7ed0fd51b7636e80ae8eff1fe43bf4f5586820e2a7a9c1fd071d3d462ec8ea09e9f112c04e46e38dc61fdc35f4f4d81ca3d2e23b80c29e9301940ed832302791c563fa87149e8f1f943864f458dfe3d0e3f286c09e4f053c0f04f1b80ba02bc79381328d4f09f438a86a71e353d0638b8f2b05ad3cfe30f82da8d971fdc3654efd8b2e190c77e87aa9e7b1fdc38b4f259e4a1c3279dc1fd07213cce02f8f329e471b543fa86c88e13014404e46b58ec202bc35a86de8d631c2438886a70d621af43af8f229e731b6405746ad815e1b5436c86a70d5a1af43ad8f239e4601c279bc7e50eb53cd6388879d0ebd3cce104824e9e630e741f24f2f80da001409642d985b202ba796c08705aa1b2c795c7f70e513ca623980c28dd31f943744f278dd23c963f286d885b31b7416c872d8d621cb2791c00907bd1b9e3fa86e69e1701747854f2180da1f5605787d50d791be63e686f89d833b0416a4f1f851e0b52780cf010e113c760e2812c9e371c9c16a4f198fea1c2237ac7f70de93c5e1588f15841a0a323abc7f50ead3c4e05786d90d5a1d6c1ee4f11815e3c3e37a87f70dad3c3606a81e1015e1f5437e4f0b81e23c2605786d90d5a1ba40974f0781ea04f2375c6eb0f9a1c3a782c12d00da3c0e3738f018fea1af277fc7f70dc53bf63fd87da9df71ac43884ef983fa15d23e1c7f90f853bde38880af0d621b7277ac2cb05113bce104824c9de303f40cf4eef85aa02bc39387d58fea1b5235bc6b70fa93bb611f8b0e9dd7182c34e473f8cbe0f242a484d28d771aec39f4ee9842a085c32c4ed18a9a3b42773c4c70d731e1434286b90fe13b963f487338ff21cca771c20f005d3b863c084c68e771fec39d450d8cbe12a4286854b023a135276fc66f0a261a223efc7df0c851e063f687809dbb041408186588de31ae43784edb8efa1e363fd878c9db31e343fd87e68d13196c3444ed786c60d9417a82869dab00a4015858e9da7086c16682869da307e404981b49d9f191c7544ecd85960a12765c2c9050d3b2625184a71d8f0eec00c874b0fea1a92762c36306ce3ace1068b1785960a1a58ac37b06c52c4e23086231d6513c61d484f0962311e41d4842c961f19841a48306961b2c3458785d70bba2c52587cb170bb22c4a586cb11161e176c5864001800e000415b824f1d870b5c760c7090fea1c9a75fc009000a000423083dd025e3af63ae8ebb8f9a1baa75cc2e9060d084605d802e841f083c1088658897703ec25d4eb3801200041ee8eb309091e5e3fa87968d1f151422d451f8a3e1a3a75bc5f90d2d3ad632d868e9d671d5c758c7f50ee913c623c842489d713c432784ea9d5f15b434b4ead88e6109211ac245046a00ba755c66709fa1a12754c54d0d2d3a9e16682889d4b084c1424ea3882e17aa750c6830b2e3a7e3f487ad8ff21eb274ec6490bf23a6e2a286969d33105c2964e978b8e3a2a74ac0fb020a06ca749c48d0932030a748cb4909ee2c7a747c6670d093a3625684af005d3a2e10982c904c1) (q (ReplayFast.packedGroup 6 0x184c30880c303f612742ba48f18c26030a44dc65f106d07ee0fd81ef018520de833874311d2219c34b88f10be6237441b853506da066444d506d85a61862833c74311d223c446e90671cf22342833d06708f61864169906d0d3d419e836869a91f310ec30e85ea91e31d0c474886700fe020c831852d117e128446886750a0e13a42b888a987ee134a433c07f010614ec2a188dd20c622fa3a1c8a900fe020c47c87430d2e198432f864b0cba219c45f88f106d641dc44d87c9162a1e540cc906311b91d0e836807f0106020483d87cb0f921d0c3ca854111ba14b4320869f06e2419a83dc8f920da020c04085eb20e317f434d506786ba41ea47dc2e906c122a6836808300fa41c447d90670be217bc2f987c9115223c43b9843d077222fc41b836d06de226c43382e906f6049434e8361061641fe1669079841a0a1a838d06d20e241e283ec08300fa41ba83cc083010241e447885f7106e23e42f585fd0d3a0db483dc37b113541e647c9077810602048325071a0da020c03e87c90ee641c42fc883706da226c83ac37b0d3d41ce3f587c4a0e322a4837c481087541b633a88d0a0d7150434b50698fd61a12833c083010217bc47888f920cb15fc2f65063894614b2351c6750d45418602f875f1e6e3bec79c800f049d417e041846b0ec5417606e80c29da33b44061505b8d961d6282cc39d20af0f9482acfaf00e1414e01c905181a201c2827c5470371413601c83e520973ebc03750499a6616dc694504781fa1d12822c4b10a6511662fc8458a087075c0b1813ca0830704036503f868e051281ec1cb062204b273cc4b10a7614ca6c8c0cd007e10dc045427d8522081c13e4d879b1e364423683fd1b0d399e73c846308da399a73cce7908c239aa81dc02b01f203ec1fa90398b7a170c32c50378a961a5a81ac31f06520eb61d683ab0cb140ce3b083dc9e1f020415f8f0ea0633c04127470d86221c34375824ca05f184434d502d9e02093279acf3504a140ae1738306a053118c3b1502780ca076c06150258cea1a7a811c033086e4086037901f9ec2022280ec6c70ef6121a382c70504513efe0328fbea037031c019806ea033149c0c750178be21a5a80ac5490d2d404e1ad81c7031540461bc80c2a01f1424254873ea01b0e541ee500b81ea05127e3c1db00ca3f1a804c24f200f005c1f24609856e16c430f86089e6b3cd41f14e81807201b273ece8108e239f2802c4370111400e088836f010d40062b181e29fff0aa434b4ffd8c461b0636080709ff71b047b84f5b8abe078c7ad812e9d870adc2d8861f1d86093a7fcc029048d3fde26181129feb188c16d4ff38ac625c27f8c3a107e93fbe1ab818a9fdb083c1234feb80e23fa67808fa89fcf00dc0384fe59df61b147b84fe38b663f861ca83e49fbf076c7eec0f502793a862be8ea09fb7125c31a4fb385a63eca7a0c4930c6909f615a8f4104f93b3e1e585f51d9e168a7ecc6e71e393f5e7a1806e9fab1af47b84f4f81be3d3a7e9cf431ee13f460de8155006a01b2353c0810522081c3534fcf9e0601ba1d2c3a7074a19627e6c04f0552113c04e4fcb83921d8a7e0c6750d353ec606882b5006e0a44103827d1e5a1c627d1c2b7019600f414f8f249f3b021c79686cc9f370b547cbcf2d0e553e2e0a78f1c9f13094c7c0cefb0d8a01c27b6c1471ee10cee33e8336866b0cd4328833a9ec7094c79a83e49e5b3d0c038407580b601d2760c05f1d813bce02d8ef28d4f0ad43534f2580fa3cb277bc05f1ded3b2602f8f24894b12947644f3181b23ec2797c0831f352c4e15b8f968d630184358427b810209ea3fdc0d309051fe62318f2e8fef0ae416d47f581063e223f6c2c31f451f962348f308fc701f47b147e181b22c4a3efc1bf1f151f5e0df8f6c87bf11841ef47cf80fa3e7228fc65b0a3d01c602d807080e7016c039406f80b601ba0c5c07f0315093602f824c811701f4045427d810209f20c6c07f0319063e03f818e87c301841f0408780fa021a1eec06107b90f9603083e487c701841f1425180be094212ac05f04a9094e02f825282670174099412f80ba04ba098c05d026104b602e812c8837020c20d408980fa0222046c07d01191f36240843884ff020413f441d810610723e3c1691f811eee3f687de8f5f1fb43d7476f8ff21dba390c7f90e411aae3f286aa8f531f943dd47898fca1e22372c7e50dc91d8e3fa8f808d4b1fd435247498fea1d8a3a1c7490e851ce63a487388e4b1d2439247a78f521e9a3cac7a90f291e163d487848ee71ea43b947c18fae1f1a3dbc7d70f6d1dc63eb87708f631f5c3d846b38ff61aca3dfc7fb0f811d1e3a387ce8f7b1d1c3df479f8e8e1e7a3bdc7470ef51d563a387548f3b1e743de479b8f9a1e6a3c5c7cd0f151c063e687008d531fdc354474d8fee1d32383c7f70e0d190e3f186428fb71f8432146b38fb6190a00cc6b300311aae35580188d531aa400c46a58d4a0062036c0cf00b601b27e4c05b037a03440aa803500d93ea602f8fa89e3b03c402e8f1c8b4b19742d2430b8cc20c2a74bc0671d2d0986033826089ab197c26a413d80ca04f20a1c065028505160328144828301940a0413f80ca04fa2d1c65d0b4516ae32e85aa8b4f19742d345a98cba16a226cc65f09b1134e32f84d289af197c26b43098cc20c22186c6610619) (ReplayFast.packedGroup 6 0x127438f87c30fa2189c47cc5fd22711c8e38f886b010617fc8f091228e3f21ac041807d010244b443185f70bea2074426871f05420db410f88490e46127489185db0f9221c43b9835320fa147c42f47238bea2134041807d010216142d383b5087a1db43df85eb0bfa479238fc08300fa020438f87230f7e1dcc47c512d8bae177424e88710cdb19b489651e58ce6478e1bd869ca3c31f0c3e88626a3bf41cc34251dd8caa174286dc62921b61a1a8edc155006a41028ecc2e906c5475e1ca83e0a017050c8058186a3ab0a4438b51d388f60b3430c46b1a0ae1ac28e8c675096213a28e7c5dd0bb62baa8e6c3b90b311f8e01987e2a3970814161824ca39312ac29a51c78cb20e948e2c58d005d470e1b58af088370e5c218841a9d97084c76551c1a1e20a328dfc0fd1e9146f610582609d630ae406c86231d6146ee79b83dca27b19942be913d0d0546368c68682a2bf16dc8af51b9817602e42f88618a36f15340dc51b58c9219142794e9b8bea197474d51b389461312688c07d010634422b5c56b0d2d46c60e6812e9faf3f5c37f46a98102082435451af8a9642128d6c03b022546ae21a8088a353194c26b51a78b660adc06a906107ca004400b9166a34b01a403386790ba1468e2a684d6a3433e94037519f8d7a01ba8cec29f0115466e3f78686a3330814126519780d20194329864d09e546561048ef69e670af479951938e0e1ca28c8c1bf03cd463e1b5837b111d463635987e6a3171d7479b8ebb1e72003409751898b0a16922e9c2c31e09173e2e9864d0b9d461e00883e4a30b382c14a8e2a9f3f17e47cf5183840a459a8c0c39d08353c2e0e28f0aa0af005c0039056a2ff0ef48bec74d0d7d45ee2be85948d171af43ab83dc8ce3416c04443458ce20d1434551798bee1a5a8bbc10d099545d60348063082141361ca904ca2e73ddc16b4cb980d2019425484ee8dd709543758132996f32e40a48cb6a2e30d4c8b7c06700c609c28b6c01b004a17d42fc8246a2d715040cc81b29117053c0aa8d38908f0dec1c748059116211c0868804a2d316142e84f8d8d861d747c683dca2cf0adc77b46b18d62093a8b2c10301f206ca8b1c28d05de0d8a8b0c20522bf0b141274f2d89063cb43bc476788360eec3a78766a2bb111c8adc3a308494566076818ca2af14a40c75155876219628a9c15f027d454602a83d909a210428a7c10109ca05128a6c53f084241128a5c6611d6d4526287857121ae3a4a8a3c1b5209e451607b819e915311ec1d884268a0f141c2b884a9115213a28a1c1fb226145063e08792a27f0d041c6513d8fd21eb42ca513b8c1644e6339869aa26f199434051358cfa196231fc63f05fd44ce2bf8594a263151c2ba4ee58cee0df434f463b8bba18ec3d885970c6e18fc34187359dca0bfa31dc7350fde0bfc31d8682a25f0754862512d86a61a2a895c695225306d40d9804d0139449e2c285a2a24b19f427450998afe42642f351238bfe16042f351218bf2026c157511f878e0f440174fc3803a3f0a3e9c7af0fa5447611b82aaa23708dc1865031a06201c288cce111a4a0a547174eeb8ce63baa88bc66b0d1544561008390a22717f435051118c86443e3c284c488af153422b510d8bfa1a72885c51909a5442634a82ae9f7719e47dd51078afe165a882c6671dcd440e20b85e6a20313e487fc4a3098d43f620b85eca1f71a540da50f982520c5a87bc03320b3119c82c46bb862e1aec34147f38cce0c5c34286bb8d761fca87ac1f5071943ce337868c8a2f19bc28b868c825b3c0c09650f18432086c32c50ef80be081435250ed884e10b429f90a2a1d7020c2348762a1d30b0c0e78f38875713941d583f48aaf15742ab50e783aa030a872ce9f0d05435e03290d6a1c712c477045998afe1662870c4330862339286fd0730bd1437631390db8d6e1fba825d04b07b94366676815319a5435e03484eaa1ab11f434d431b81ca03746754313862618ec18d46898cde1a22869c2911eb943462f2827ca19f00cc2198088a19b14a420d50cb80a6049a864c5c704c11b3e37c86cf0111431e7c284849fef010c7fb50c58596030a861c6c300dd430626185008dc7130c371806ea17f03ac0788cd48dc71b8c08950bd889a02742f9849ea177040c0cf50b98d521afa7b4c03500dd3c2602e8f08831707140c58f69025d42de02b802e812b17e404a82ae8e230ad416a87111eb942d623785af07c942ce0eb80fd028942c61af8ecca15f0dd41778360a15b153404d81b8a15715f42cb4efd8afa3bf2854c3531d69429e11b8306a14b046c1a58308a14712c429a50a18796168a84fc6530b45427625584d2a13707f42b950998b2a1ebc3e250978bde18d284ac0df0139424e3c98771087942463bf87ad0b2a18f4262508f8956135a846c351030d422e11f830ca11301ec0c35087892e15e2842c4a909a9420e1e985a8a103198434b507b8a823b82833c7bf0ed93b860cc853491d301fc041906309462376770879091a31fa434248bf8b12161c017489b89ee131c2628109076a06e422d81dd10cf11fc2b44837895614ca24ec49d0f261f0483d47fd810602042f547438c8a1a5a24ec07f0106127425087430a5a23723a1c49d0962234224ec07f0106226c45f906311ba419c3a188e910ce1ff429a8193093a1a6c3228836893b))) (q (q (ReplayFast.packedGroup 6 0xac0108126913713dc44d8686a3eb00a40cf51f385c20bfa8f8c09b200947a601391e8a3df12cc0174ee7821a3b9a8f6c1eb018547ae0f98126a3d302ec21651e7876210b244dc54d0fd21fc43bf87a71135479607281b4a3c311fc312518d8b0219948c651df8f0a1eca8d6c21b041a16928cec66523be448a8abc5db226d454e329864d09d1451e1e59126a27b13141da85a28c83190426346278bba189a896c7e90d0d3e9e1bd8fa68fa31f0c3e88624a21712d432c50e981b23e52871c6b90995402e8058184a117066484550c98f761f142f650bd892a039a845c5350c921a5a824c1d10185410e3a1869ea07708ec2d550238fd21a02802c23b05613eae16686329f4f1a8434f867323a53e7e1b58adc9f1b0fec1374f5b89ee295a7a0d0730bd93cb627b84f912513c960698f2c9e1f151c8a34ef983863d6a779c1c71e1d3b860698ef29d4b032c7924e2388f643b2710c5d9227938760698f8c9b8b03647d54db380be43a2699c0cf1f4d155e23185568e1b0b0c3864d3188fa40ea68dc4651e61345607691ac9a2300f48ce46a980be1aa2683c1c922ad34060e6813299ff037c85e4cfd819a40120c5c0f1031533ee2f88f4099670334811427b857e09ea3fcc0d70ff1237e06a87f68feb119c3fa47e580c21f9246ac5432215224e2a08dc490d714f4435441b88be106a42fc54d1f3d20ae0e991528a0f19d4283482185a243223e7c54121c51db607e90428e4b0d248454517818e1f3a1aac3550a2d18361648ea487b7224c452809c854b013c123409f8eda1c7c410882b10be027c41d807d0102020c68a87250bee0a9447a8d0720ee1f243b9843d0b2634c204fc82b00fe01f4041885f19fe020468a85f31d96344404f80c105120d7c350808300fa183423e8d31093a16cc694409f9056217c03e8081010634542f98ecb1a221c7c04f800f11aa0f6c3158d331a62346c1b78ec291ab01f404080831a2a17cc03f8cff016a0a241af889f83f20e3a1edc07d01060f6c694806911aa18ca1edc07d0102020c68a85f31d960f6c688808300fa227c659806311aa41242e7849c91ab17cc03f807d010633fc0408d151d4e0b341af80c303a20e3a44fc09f0152029c041807d0d6216cc698485f8e3e1db444f883b10be230e239847b0c65217e41586950e3e1c94217876d113e217c461842890bf01fc03e8ecb11aa030423d8479050e0a24016821b0856066429a8cfb1a0233f4327885e91ab10a4213802d075e3b8414548a5803e0084419c2870182109a417c5b70d6120ae38f876d11aa20ac06f869501ba15d441088df010602044178e211c3a36cc2b08832905f02d442382889057208446f883b0e4a10bc04e804d0e121a5403f80830bde0dbc45288351b8a41dc41787c90f2a14b483184a109ae20aa6e2c1990a6d237e39286950d22020c03e80810bee17cc7ff82a711ea371483b87c90ee610f42c98e2291ab1c7c3b68725085e235405b84290122224c46148d58e4a10bc44f809d003e0084215842701820a1c461c8a511831a54457c1990a6a195c1b3489f90421c942178695010601f42fb85f311ea41dc3e48773087a0ee4461836b113e21ac214847b06f61a82410c36f1041224e05a80b7050e00b4213485f8b6e175424e482191fa17cc41c47a5890215923b6c71f10421c9442f88eb20fa1db43c688af0f4a1a5403f80831182418c46f90e311a91e96410872520fa1dc445787a50902224a457c36b113922961b5836f1045224e34a837b108e1a7c0ee864f0ca215a458a84f503421352444c65106c1217e38f86952136208428788d4907f20e42fb88f290670dbc419482186d60dbc41085f710460dec04180810d421a7c2fe86630ce619ac2f5849d107e1f142ed87eb0d0520861b58725010601f404088210bda1f243b9907d087611fc42f889306f61a7c33a88ce90f307f4898486b8332472242fc6951df120b63288b14904316042bf849d112e1efe33990748e4b1c942fb85f510411c9639288a70bf20dbc41a47258e4a1efc41685f110770dbc41d482d8f7e20861b788268f7f17cc2fc88ac8e4b0dbc3df85f9115641dc3e287eb104222bc2ee836b0d06199c3928f5510f1208676f88a48f7f20e483b87c50fd61efc41f85dd06d61a0c41186630cce1994410849d06f60d0412f87cb85de0cda3dfcedf10591c961bd88888e3f1c94436871f23c2218c3df884d0bf2207443590770afe1f1489691e68f7f217c8f08863010601f421d876d0f7e1f2a42fd1e110c61c9443691e9109a12048f2885ea3d31c7c392886d0c4617e440e886b20ee15fc3e291e7853a1ebc2cb51e588fe1a548f251e18e4a21b434a808300fa17d4435884d23c21f243b9907d0876217c23f91e58ae2143c42c51e18e4a21b471dc083010217ac89185fd227212726d1d1251e0d1f2e83b886a8e4b1a5403f808300fa17c42f7886b109a218c83b87c90ee61e5421e83b50772214c3e5885b0a5a128439248f98a12134a3e5c69510d617bc43190770f921dcc041807d0be2213421e83b910a60ed4255872589a6142442c472386a6445a38fc07f010601f4040871f10da17cc2f885ef103a21ac426886320ee1f2c3e487250ee60a841b6843b087a212423f85930c6638ec6d1847b033210a238fc083010221ac391849d0e3e23e42f5471f8e46) (ReplayFast.packedGroup 6 0x234692d88d1253a48e291fc36f147d23460c88827033248fc94f84f7253a2344923857f2482128c91a836f134148d6333923491a313dc0c8882703320dec93b8a53149615fc25188d105bf1f0c3ee82df06c24a8635082750bfa17a294fd27f253a4a669408a56a47f4a7494c8a3a83230dec33b8191068648fa94ec37b05d223ec4e2820d161d4a6e24d8632a5330dbc4e452978d023a7e74f9106a52b13ec4ae529389fa253a947c4f709f224ca944c89f01854a1e1b78a62a47f0bbc91f87caa47348e452641958052065293dc6b30f56441a93ac189036549be527836f13b13fe60298ff8a4d7490452551178afe17a21a7c34f222d497e2108536a49f0fb42754fa189123e82914d0632282179a8efc3ed0c3144f626491df226510e620b8438875b0eb41fa510d877246cc8ef859aa20306cc0da9069809a049a7c1c5ef249e100c31a49c586f623ec76b82868217271493f810a9ebb12cc11a4ed7859a1a8252cc10102812776339869c93ab3b7c52649c585d23bb24d3c23f0b4d268e20a83b508a1267677f8758905b0d4c1c847d98f4e1f623c9d26d0ee301440db452d84c617421eac41722450a6e1e885a6821749d408581990a820f5429b410b9d9e49d4085829b145a28f452c8a6109ee0dec7728827140e20b47478a5f0fe212043d38f830ad10a6e93a810b133a29242518a7d1d9e28e420b899914d60dec29680b90f2629fc3b887c10902448c21d8a79053619cc8868ea2933b3b3c085927513463b944d389c5094613dc4ea84170a5a1e443c9878f0fd61e043b887a1098e46cc08483b5133a49bc240843b0ad202140ee81b90d2a41d4326913c93ab13dc2518a01104e199c0c486850fd21e3c92d926a938b496c51d49a7a4b6294a4d1d275145e28fc53384170946209c29687930f8220b453491230f7e2992416c37b1059267e086910081730dec2f7899d07a20f1c05c8888933b0dec2f79251251248a2416d28924a1209e4168ed68c5b1844247862c8e3319e4947410b82160dbc38c482587de104238cd25b13c11aae12c85d08217042c1b7925b13a9106610386ab0e323d72087c265081d042e7678591133e268c27b836f1dca042c08787910f2641a43e086370cc6199c4d3841706f6497a087c4a3021e105c296410f86de41d433a89dc82170dbc251899d104a271441382e10cce41a434287910fd214b43bf87dd0832131426385830216043c352874b0779487e2c285a693470dbc1bd8ee51346199c7739259121548462f79188933f49d493d92871dca487c20b836f06f6267c90887e91d564964483521186f61e3c3e1852d13921a8c31e9210a52317bc2d5528f87de1742943d27506de26fa93dd275250d14b693d852ca51b1dc43c1526d836649b40db528b89463a62944c1a5071d437e86f8682953f199c3328a9ea50f0dbc4e6528585c2199c18a52838b6e459a05cd1ad01713a1e7418dc10ac23a1a461c2f506c102e605c88c2a5030dbc4f05275879a49d293fc66b20e949d6929854b09ae0dec93a927d8ca241d293dc18924c149e62c085ff0bd149de3338a04a4eb0d8c0d0838e817302e41435273949a49c627e891aa4df3a3c508526d83f20272935ca35145a3a64515526985ea0d8a933c54b24cb494c26a526386f649660fa838e91870bd40178195832a230a0c8d21d032a487492c8191027d0bd617a82f7005d4986416907492c7258c20b8944a4bf44342f34ed786f63b5c1b2925d859a1a72551c6671545496e33a9074a4b30bbc1c18677247e0cf292bc36124ab3b4c32c52538c9e41d2928c65d0bde1a5a927c5ef0b4549361d1842691f312a42a588f8a49712a447c52498a96047428e84d8a463047491852298b4648a42d547358e6a1a12912c4a109a5451e2fa9146915f0624296489b86ea42bc33e922487b7128c44d43d58a8222bc1ed85f507a9471e33991c6a48f0dbc4ee5217874610aa7d3cfa7242d491609e84f2a48717cc34b524186de275291fcecb06c148f60d384d691870d9c58b8362918348f446088c3202b197c2f89014a47b21ac460523b9d3e1a02887c53d0956015c02984d686d30bbc1b450e5a1ca44ca3d9d10f0f6548e61b789d6a46307d40dc48c1918248c42f888c3918610a291bc10d098d48c64609230a46b0b843ee88d0a4670ee4848523199f648aa917c4f5082148b632286470b9548ae31884289183422c2f985f11181485e1bd8888a42b1e743af51eba42e1eca291c5232151230634a83db11813d462be86651ea13b1617086690d650f5629f92150842066445785350ca6195c76283630b520b2c22383d5050e06d48f58025225d48a632a8ec4a44f19ec19c51eb812606d48f581b6a44b3b2c1a087caa44719e4910c3ef09d148462fe85e6a2ab199490848af8a8222ba452c3af22a920ce27b8b4287b720cc45283db033206d40db81f5024d487e1b789cea43b0bbc1ba8362a437193c29a4833805200ac41952198bb244da90bc785099518c6239847b0c61485625c819d0a69484e2398426a4231764341520f87723882906c3831ea9482e33c85caa4130ea423c8426a40f195c1b1508b8a82422a902c23b05592226444869ea40700fc7524da39b4613aa900c6750cb13b6676c852ca3ff0a8c13551fd83fa3c3a8fdc36b15c947e60fe849122612bee1b58afaa3ef)) (q (ReplayFast.packedGroup 6 0x1f463e885e6a5a7015c9564e7b88d2118c2388e7aa5a307440728f28a59f06b434b40198ec2006292fc0d905ae12143bd872ea40f073494c51c988da40328dcc467234b0e741ee5021886a40828c7c55f038634ca371c0350dc53d9626183ba9d4714f48e4485790fe1a7c8c7885691cf3aec09748d3a0f6066490348cd843e09ba464c24b0b75207e1b7881e914706fc447cf651ee121fe466873510fe19d4472888f09fa202a447c6630ce61a143f488e70f86191440588c906d63b9c44788b106f622242a586970d4209d42fe91b911a63a8c45148ed8c9e41ea473c64f20f60dac44748e586a245ba466c67510ad22de14e8eee90ff19d48b888d6830b0d440c2485d8cea01a40328831896213ca39ac73510fe019c0318811868209c239ac06900ce018c8b78735081e09bc1da834910ba4694473925f11da0dbc71088310476239239ad16f24be23b48d288e70cca2334033806309ea14542848811116e09bc10f834910ba04341708734a34b23348cb91a4961f0b9c58750b9a17201c292fc8cd0a26435a90cc5f30c5d472e2fb91a90b51462e16690f122c51abe10286af2395371615d8dc4a0970524825509d81364862841c53f24bd3b062fa90829a23032c68841978a82065a2c4c5f70b1120ae29e909c8a8703d441545078a86141a13cc2791d81115602e918a88a7115434a8452a09706fc94c4e1d829e387475d87df002a00148254f0b80fe3c2a966c53b0ae94b2e33986170d394b2612e85cca58f0bb418448f18c2223c2962c4210a654b0e1c0837f01854b0604882b0a57f193c3288106a57b036c04e52bb836242cc0c052b98b8a1962827c1fd209d132625184c8a56f12ac257819e8b13162411985a4a35b46b414651f583a2067a8a0c1b9036a03dc865510b80aa049a6e3c5891b8d091625983b2822f091408b4e0789fa2c026e5c6792215371e2f785a49a3b47d41424d179c1e38b414a8d229a1334247038d1d0532372a684cd0905220a7c68b4d099a120a546e34197832e450289ac4b122694ad60eb813e99fb00fc67e52b3841a0a2a958c1d701fa04f2957c1d9033d3ede5a08fb716b94ab61d1802e8c630e8c318842493670dbc1b589b2a55704bc0068762a53303ac097493789ee24da733c4691ccd0ebe23e84f286730ebc212433786720cdc0ed813e9ebb1974955865d25323d72955c2e722694aa625c8541238e14d4213819704210e161c28b40a54f064c29a4117846a49fc08b8308a54b12ac8e352a386724a7e0808658a53319f48855287822e00ba93fc2eb05da00ba937c2f124dd3d3e0288f4ea4fb0c7c32c527b89c6137432c52718962471a937c2f3005d3b860ad8ee0a4d7152c746802f0232135222bc09b08ad499e08d830ca4bb13dc541524783ee15da91cc2f90cb1489607c80fb0cb147b60f991eca433153422c51c78a8214ca171c2e305c22a1a8e2c0f703693c3e0fd80c301223c3a8a0c4b90a6940461bb9010a27f151c34b50ef81220aba872c01b004e018c03483d9081d27264e484fb1211426e2a3909aa14b42cc0d94a778bb2177453b50858afe179a7c9c47b1f253ede20b8b069e83125c43c4b3f89462cfa775c375227d2abe1da8e20940b27f41118a7e905b07f441647658eca1dda4edc57f04460b8493d49a1821624360fe8846913712447db486b894627221c2c4a31641086e1c2925d06c106468a08e98821749f410d90ef155e042c0c8926e90ab13f44a9482789fa257a351c833163506560fa89c4832349f410d865f0d4606444eb836f03291aae33c86590b17162c8e2458d8b1a1aaa3d8c3ef0b16174216fc3b5244908967108a64832b499c0c8821b104e29320c8d0a5032213f427a8225032a086c32f854b06de0b7c84284a90a1a048c26987ff238e0ed4710890c85bf498c48441918322089410d865f0d46491a0c8c21b0cbe1a8c931821b0afe089443590a506de197c1bd819106c224244d082751dae48d4755828709421fa487887c30ce617b42f489db082e17fc4e0901513bd08968528225155e086c32f86a309ea48e49384225955e08949338a52844b499c1128aaf13150896931822511360642112c21b0cbe1a8c5578a05155e429493b821b0afe21ac1bd822506c2405477582751456294420b8f412431089655790a510d6086c2a5865f0afe042c1bd869706c2215442c891b14aa17ec76b8eab0bba10bc14387e90f62439410182df044a12923d8c7b10b2d21ae4359267a1de086a92bc50909d921ae557821b10d649aa91cc11d24cd441627b89c8a14b086c85290ef8cbe1a8e25486a2a14b49fc55792988d470dec33a92570d45279e87789e6955f086c413c125104d27a62849084938b0d441c848fb8be2116a468c3b923d64732413c34906110c2e250907a8437042c4689239043627a4592928702160ba4413837b214a066447d896d16c227141068eb906160cfc0849105155d086e91c88d10216209c0cc929f04364a8c92d89d8a547496c1b78a4e843713dc1bd866105d223ec4e2820d04360c2c08492a30f0a1fc4342866320e94a8e26384a10946480459e529f8216234492d8b1aa53b3b2c137523991a248e2920c36f14e548e6085927f24b62d4a8cdc71d090543be1b78a608e931d2436447b18f62466a382d0ef040a1c1214bd107052e445a74fce9f0d0d) (ReplayFast.packedGroup 6 0x239e0e288e6988f323c0f58bd4987b30f42d885b3192930f662385af18794e160f58b86a70705ec5ca471d8e3a12129c0c44324114dfe784845511bb00541ee452b894623742955211a42240fe130826e8307061c81f8182a6fb12042b4537b879a492a802c5f720093aa62fc8ea8a6f300cc7d7931ca6ef194432a85caa6eb19542d35185a30a34829b9c2670ba1477632891dca6e333642c98ce49f5b0c446d047e58fca3eb4683536f805a00ac17c536d8bea168a9b5c23724cd4d8e2a59250a35315241e991a91d8148ee91d9132a1131454844495592aa29229a7c65b0cbe198453f934f167116ee12485baa51f17644be4b4988f614ca536c65d0cc225fe53b8a6d0bb629c24aac3b914710ebe1d7869a9163034c0688c5e9017081412844bf8eae1e1a0f9c199243907ae0f584f50d2619743228649169222c426184bf12aa04344bf84f703e6257c4b684e9252615c20f9c8b103d62d2426184bf12aa04344bf84f709ea1a4c32281f312ba202c750c5730ae21a7c34d81ef05a63a4a0f9c4f50d26191432484e903e64a4c2b88ea112dd25fe4aa84f50cb6259c9b181f312fe0dac4a1865b0cba25ec2be85950f563b14906928ea6d301cc9b3cfaf23714d9604d894ca6c7196c27a896710324d4c4b94f2d86de388606c82d492ab13d432d86611e5a25544378a5726a629aa4aac66109ea197427d891b1c422482458cb4909ea196c32f86611162255448c8a3b149213f49a98a3e92ab2d240f584f50cba196c32f9363129e254c4ac81f31d4225529b1c1eb02b231cc0f58ba504d20bf461848b18cbe183c4584ea185fa3a829a9c693204a3f042b8857305a64d4c7a65361a04a3f042b8857326bf0dfc1c08f4c9c43198432d892903e63884491535d840a4d6615b824ea6af3ebc0394539a5f214e29a6c44707b14a4e1fb8c868ce303348dc84330ce148860698f6aa10f10cc79241f183e215ca0f5c4f503d6197432d8661169207cc42a9087229248849a651498cba196c32f8b36a10f421c05e80b509ea183c34888f10c5d421e27a81f310aa421c94984f5106645249a986450c9202fc2769027071d4d4e322864903a613b28a4c60f26a6030a843c4f50d26421c0f79148a10f1a4c2b9485589ea197442a84fb26b24d5c843897526b7176c4bc535989f613dc96485d912d9215627a865d0cbe2c749ab8b270bb221545924b27964e13f44aa5221a44229cc2eb8a7ea5cf24a4111897aa59313dc27d896ea527197432d865f166e196c33092211e5a29aa843cb1d0bba1764843497189ee13ec4b84b3796662ce42eb8b36a443197432d934d021a260c2eb897aa10f13ec4be4b4980f62d22309c6130c5d2d2608484f5166b0d440fa8186963b197432f8b1d0bb617745974b1d8cba197c4e2cb310bb22cd2419c69126a1183e322864900ca01a427741f38c8a192491041eb89ea042432d865f0cc207ac52b8b21021a259c03d81f5163907ae08489c509f613d4349865d03d607cc03d860f030e060c1a390a48c1f19744e284fb03e613dc30785dd03ee20ca307c1f7169107ce4af85dd12c907ae4e284fb09ee13d484381eb26ae25720f5c69325ce1974323864516861cd42ec81eb03e62d149a5848f0c1e4b24061508789ee13d40848693210e4a5403d8b1da642061c0c183472165271627a865d0cbe1a4458d85dd0bb22c7c58e935716324a4c31a865f1162198451d836b1596271432586910c5e183c0ea81d106c54d5e34992e6a6ab13ec4af53538c8a19241f684e8a6a3126c31a534f821a260a9a6c65b0cc225fc0868a788c1f183c7a6534b8d2218d29a4c60f0c5d437e2c085ff0bb6437a9a3c34907154d160e89260a5bb17fc96e9122a06f197c81b5343a44a00ba9a0c37b07154cfe8788286a1234244811533d8bee0ac299dc23b267317dc2d253378a920f4c269533589620ce2999c993144209dc53a530181a2188c98041e58ac20792998c05b01a20ad4057532f805a009400f88c29eef3ddc7b752db8a964b6a95ec04725794cb60279094a657015426953298bea16aa993c0f701f614d2992c54b09ad4c8e1668f4ca6431a4c0d9531f8586094a7b1c5b320c136862d982c31ec51ec6040807f1b41163633c858d0f6200ba417c46f105d45fe01c8397086a45fc98ec0c700e14c6e961869ea633168434b531781e204ba98ac6ff1faf3cdc8dc41e99fae07a2989c295056a0b52114c36b04513dde7bb82d4a62316cc358530f873a119c1f2530d88e64932985c99726130dac4dd5307840e0a4438846a799be33643538cdca60b00b401582f907494c0e04082b505223bba980c2b505b54bfe3aa86d2a003035c80052fd83a606ca95ac0fd25694bee0248126a5f311e41d483f4a2c316c48b087130f7a177a830d06107ca004400b8ef68acb11c423285648633017402f8318a5ef17cc15652f58a7614d2979c16325e303d40a052ef83b6050a976d01107153a863328ea0a5d703448b98070a5d3015c7de8246a5cf125c2b852e588be1212971c36b13554b86254850909d1242e02b8246920f4b8448584f7120d27ae4e989eb09f22442970c4fd09f6273296fc9c913c11e662a9818d0dea1e623e9c6250fa6165296ec4310c494b6e74684d2a5b312d4277466d8b8e103a1a2c66d06a60d1496bce8b04d94b5606c84631ddd)))) (q (q (q (ReplayFast.packedGroup 6 0x33b47858caf03763ecc66b815119a633840eb826704d2335466d8cdf19b201fc02f82c301aa22da785cced21b2056c0e98cd68e1f3dec6788f0b19b60b142d893e919a6053c66b81d103aa42fc6778ce30622094c3878ebb1a014fa616281bb03a6335c06793869e17016c0dd8f0b0dd6334c0eb81d319aa335c03f80cf22cf1d8c3939166a7cf11bc2328ce727c70ff46754f0ba7c6075466b8f0b029e4f963768caea7c71bb465793e300fe33540e88cd7029e4f729f1ccaf19c60b1c0dd8ce104c6337c66c8cef01a200dc2388f7ca7c3034466f4f0b8dda33bc23881d919aa32bc06786eb1e154f7e7c58cd4a7bb02f466f8f77995e338c15c80cf273e33647bb828f052233749edc213050d459e79f8cde8dd70aec66f460980d2030c86282cf19ba336c66f808104121bac068860922cd4e562e3937188fa0fd28ccc0ad01460acc1ce91990b5a46f466c80370d1601c290ac1db028946660519059006e4f2a8c9c2d108fa18628b0cce5072a48527d9c2510ddb099c67042518dda33b41288fad8802339a128c6ed19da33bc2038ce522c2336c67880e100c616cc1ca846d07ca1d7c79b8efb0ef23ccc66e82cd04a2334c0e98fbf1e9a11ec6758ce919be3ac606c86231f79094666d8cf10b661bb4676840719ca0e54677846d07ca1d7c77d8f3319ba1d7475d916104a20c446708ce304d2075466c8fb319bd094612880131a011bb68b08cdb19e20384031919919ca1bb467584771d62339c1ca919319ba44bc1668ce31f7e33bc669846d1f59464e66d8cf11d62339c2d9919919ca3ccc389876123ad3ac637683ff19d51bb68cc916119b633c47588ce70dda337466d8cf119be036431193a304120af46728cd926e2011414893af232608aa8b0d1612333101c6768cf1080a0fec6758eb119cd45866788cdb19e646649d19160a3334e54678516199b24dc48b046ed88fa0384031912f059a338c0618fbf058607446698cef062242fc68086ed1df646649e453bd880233b27d9c2cd01c2018c9918ceb277a030a375c5b30b62339c7d98cf284ab072c02e83110dd63ce478d8f4700260952375c00d001e1baa9ecc0810412459a874c62121d14f5e0df81c127ab334c1978ce2a53f03fc94f53d3828e053c09e8cd2a08f0ad41488f768d8307340e481c319a6335466b90470d8232ba9e8c757233e3a5c7458ce70b5a0f8a7c3c4631f0d4f3e0628ceb0636038c1fe8cd7195e33b40ad8f70a79b119467553cb99c2098c66c53c9a7463362955c7790eea1ba495553c799de1d5c09a8147018a0f74008800919c201bc19283231e86336c6d98ce28307020415f8f38826b060c9cb8135278b05a4670539782de338298fcf0104a53f9615b8cde830742dc67583ff026f4edc6734135830e0c9466d8caf0272051c18780a508ba2ea40c38329063e0c8c671813519d611846738f71075a1af42d6931e826b04e409a81371fca038c0c14fe5827204dc0328147061e029422e8ba9272e32bc0c3832506520c7c66d8fe519ce0eb42d683f719ca3dac35e931f9e324c7a7f2c0a5015a11742378cf301860b3466e82091fca093285bc46319dd0e961d290b6a787019c5d48f6f00de3364018820b007200bc1d28ce4a78333841928cd2a77b081415b846101b211ec6778ce901064ef466b81c322ce4efe2d98cf0a77b020c230806123721d7c79b8efb1e7209340e681c9061e334c8238cd48d83337c06c803700e21af43ab86c119e611ec8dc8ce8a777038418d8caf277300dc9da53b788da33ba9dac0d300e14ece15c8ce29d630384031846100c24ed4008839d19d24edc9d9847b277216cc66d82d1018606ec0ea8cef19c615747588cdea77311841f153b799e6371466f53b588c20f749d9cf370ef21184677855d19be1b6e06c86daa76337146784429859a11ec8e98427085200b42979243050d4ebe14882d6a75b0c9467053ab88de0f8a90ac5af26e242d490a85dea33f0c84670519581024652764c2531d923c64001919ea61b005c8af482f858a20ba798cce50e8f10fc9864609814216c479987130e8e18242f28f3119d118263048f7b88e233ba77bc61f0b622c5c040807f001e337466a8ec306be0b2c7bd4b17856e017c77b82d9040608241478b1719b94e1e2d89031270d3cc60dd8f3108fe4eac18d8cd7038633ba9d5c47900d216c48628cdd04123ccc7618f1905221af466c9209087e33948298caf274709a46704f318b6202ac0dd8ceb1b8a339c034847907524ea467193a3218a337479987130ef63cc42178426a753073c67753a399d63714673847900d24e8c9d3ccd5274b072467753a399de07340e18cd319ae02d48f691bf19c140c6001800f20614e867b88cae9e0b334c86c8f049b8b37142d784610e563cdc1f146c199be0aec06c882f19b61b049cfc26319c11b0666f82bb0c42036466c80370d814e6e9cd8cd71ebe03f466a81c7273b0e1c671539b837a33549ccc35125614e5e0b68ce0a72b187c66f5393812206e29c8d02f0185495e2549256a71f13ec27e8b24a71b0ab404e4f2789be136c32c49eb819e3c9a483c90713d54a9e2a092a69aaf4e346ab843519d54e3621b843119d14e2e1ca90b4a71332b464985b718894d3602b83d8a5cb014432e865f07464d327dec43125c9007e32e865f003e3ef29c3c2c50da9) (ReplayFast.packedGroup 6 0x1da613f871b01fa33540e385c919b6017c03f832f0046004c36180af08ba030c677846308da4f3c673471b8046004c0628557018611dc675427f81fa33540e3837101fe03a40118029002633cc13f80c50aae030c675847508e6339c6778ce90a521c6c3b487f51e3b3c7466e471b8aae33ac677847319d214a437c818c84ff33cc2e48cdb04fe1b5e2d88cf084ff03f466a81c706e2172466d805f01fe0cbc0148f1d19ba08241ad86d704fe179467491950056008c009845d08ca109c7d08cea8daf01fc19780e90e363cf437c86d7031e11bc235852719ce2c446744f1d86c60a322e4d3ad0b91355e01b8f7c8b93040407f8029175209846ab8ce70b8317042e486589aaf040407f802904c203f466a832f0dda32bc9f093a51aad3c2e68383570519355e5d485bf0dda32bc679846f0b5a01fc35647e5a36233ba375cd0119dd1ad6675831b01c6335c657814f1ee10da601180e31f690cbe19786eb19e50cce1998132865f3cd415980e900520da423e847b19ce33bc67487e504c20c3c1978cd31a020cce75e91b8865f00a479a82b30fca09845d480fd02020ccc1978ce323161ad23f2c61506d30acc0148369051a337415a8cde86d30acc0118f35005600740148ba905ea0da42df826107064ecc66f45bf8b7e4ae21b4c02b06ae3cd415980e9005212e4082842d19aa33a41b485ad0b8e339c3f28cee86d309841c1916306d122de676815b19c21fb61c38cd68eb7073c9cd832319c51c5e36d8cf08e1f070c7c3470d829e06fc002806c8d6b0afc66e44558f3e1d84672845519ce1556230900c88ab158c2ab8cef08c6070c241842f09e2149c2a942518aae11fc6748d5708be120a125c0cf03a3056c03740a788aa0f72009c01319d642dc0098ceb0aae074466b8251195e029c67181db03b2334c85f8cef0496155477c8cec8aab094465785551f59092e2aa8ce702a24ef2053c01319d6155c1258251195e029c0e88cd70aaa339c3878cdb00be06ec16180af0e0233bc2b081e7080222da12ac15119d9029e0098ceb0aae1c3c66d807f014e33540eb81d919a60954671425183a2335c0098ceb0aae1c3c66d825100fe000c0068cd503ae07646698ce3029e3f3c81e4251802633ac2ab824b0e1e336c0dd93ef0da907460098ceb0aae092c3878cdb037609440e881d5195e33543ad8ce28aaf034c06b93da849716b42aa8ce7002633ac3878cdb049632bc7d98cd707f610046788ce519da16c42b18cf30aae1554673801319d61c3c66d805f03761ad497c870d015e1d8c3cd8775090610bc27885270aa633ba386c55519ce0ea43878cdb0586338c0ec8e228d6b004c675870f19b6017c0dd8d5709061dd47f2876284971ad43878cdb0586092c671938727da4f7a35ac5ad0d6a3c2c87680030e2d1ad62aa8ce703760fe467280391efa155e041807f19d2335497c81d9204915560098ceb0d6a334c0e98cd701ae11840eb8cd500fe06ec3878cdb00be076c67182c30ec61dd467785610aae32bc241842f015e1e6c05f85550a4e14a46748f7d22b600e46724557802633ac23086b519a6075c66a807f03761c3c66d805f03a6335c06b81db19c60b0c057879b1e723cdc677870d0aae33b2386c40719e23f8c67246b5802633ac3868cd701ae11843878cdb00be06ec3f68ce303b2335403f8f1d0d6a1c3c79acfe519b53c7638793bf19b51fb60098ceb0e1a335c23080d70e1e336c16193bf04a91c360098ceb08c21c3c66d825103a207546578cd519c6034c3f6401399be33c40098caf1f66335c3878cdb03760adc06a83ff19ce16cc9db9060802733c43878cdb2032033c66b81d303a207546698cd519c60c440098f1d0e1a3aec0038da18d8601ca009c70f19b6004c80c80cf19ae074c66981d519c636847cb8ce69b430c442d98da1002e3cd280cc0130e1e336c0dd901919ce16cc83093ef8586338c9c393f127db3c0c7b8538783aa076c66b814f19a543b63878cdb19de3dc435e8f430dce36cc9f88ce2a0331c3c66d801307fa0fdc67280391fca1c5e785870f19b6017c0dd8f2100fe33540eb81d90e2d0b16162938680270294677846d19ce004c35e8f711f2f0ff478547179e0a338a009cf190de61b9c056870f19b61c5c2d68f33049e094c66e820300263e5c669831119c607543ef8cd69f2f06ec05f80bd03ae3354677846919d20ea47c8c28d085a0d5c80c47178dce3e44671871719dd3e460ea81db03b2335c66990bf0fbd1c5e05280ad0e1e336c0dd80bf08d233a41d492f907fa3c140eb90ec8e1f06ec38b870f19ae3ecc0e981d103aa32bc86c8cd519de338c03f8ce104c6337c66c80d1057200dc9f58f908e1f1c3c9f24f9199d60ff4673846d1ef91c3e38b814f19a63384192826319b200dc0eb8cd500fe337c0ed8ce3057233bc3878cf3019e06ec7cb91d519ba3a2c74b85ad1f22339a38bc71719bd4f7606a80d127b7335c7d98cae8e2f02f4670826704c632bc66c93ed0d8a1cb49f98ce327ba334c0e98cd723aa1c5c66e828f27b54f76670826727e633bc9f786e727ba335c0e890bf23614fce9f786e727e306ec0ed81d919a642fc09753ef8d7a4fb49f24f3f85763cfa9f6c07519bd3c760e981d119a63c7466a53df83aa076c0ec8cd727be334a9f5c4631ef94fa6377876107c5475e8eb8ce4916f)) (q (ReplayFast.packedGroup 6 0x10747be87610b5a461a057ccdf031e334c0e6813319ce02bc6578fb319ae469c67840afa7ba063c66981cd0266339c0578cd5065e00ac01490610b6e33cc08380810106337467482cd08f60a340ce842c820f063c669832f039a33840748f091e36053c188939d19ad02be0578cf3031e334c0e2807f0266339c02e832f19be4f7409b86df0ec2041c23d91a519d1041e0c78cd319be33bc9ee81c5065e01fc02e81370dbe1e7c01585590a4e14a47cb40af84fe04cc673846f015e336c2db818f19a6071403f805d065e1b7436f8efb0ec21722057c27f026e063c66981c500fe04cc673832f015e33cc670826719e232bc2d786ac815f01fc0c78cd3038a0cbc02e8107026e02bc75d80e900520b44130830f0dd504de0998136820f06240c78133020e0da46758251059e09fc0c78cd301d2008c00984771e9a030c66b86b501c61af465786e7029e1f921b4ccdf04fe063c66981c500fe04cc673805d065e118436e872d1fea33c213fd3dd19bd09460c4813319ce063c66980230026041c168825108ba11840618ceb0636038c66b8cdf195e053c7bb4251831e04cc0c4810705a21c6c2d6818f19a6071403f813319ce0cbc67082670d5a32ba083d2bf26ee172c32981068267063c669805d065e2ea4128827f0266336c2e38cf319e20da466a807f038a459c128813319b609740118013018a155c061847519d50da608181050b8104ce099818f19a60c441b48ce319c206fc3f6436999be0da4657827f04a216b419793dd20621b521b4c133031e334c37d86ed0026094413f818f19a63ecc66b81bf0cde0da467585570b5a2ea4670826919be336467891831dee01fc6798cd50b8616f476e466f8b5a09741658cdf19b633749ee93d884ff09fc6578133031e334c33786fb99c60c44376c6ed19b519be13f8caf08ba008c009807901860b4c67983ff279909fe099830f031e334c014827f21b2053c9f38ce119ae33cc41086fa84ff09fc0528f7084ff03a4055818f19a61af4373812e84a3094467583ff195e0fdc672803907fa063c86c8cd301d233bc0e6812f1d763682128c25119dd09569f6812e84a3155c23f802b04a20fd425a818f19a6017419780e9039a118c13f8caf1f66100412a8cd719e233b427685771e124aac3fc855f0cde12742ed88ee84ff063c669832f01d21c2c097827f1e111c2e099830f031e334c86c814f07f2338466b8ce50072107437dccdb06224e7220ec32f1d1633740408f7c84a304cc187818f19a60cbc07480290182117423c847508fa09846778ce919d633cc66d81cd0106155c7848cd304aa0b146574133831e04cc75d86c304a232bc66f841d21b20fe422ad05319c910769ee8f7084a304cc377877b1f660ffc1fd840119ae33ac6728ced0ac6115412843e5a0a2001c1264133831e334c09981cd19dd04ce0c78cd301d204ca12acfb30802095466b427f9d76000c86141c7862209320c7c32f01d200ac07e8cd500fe09fc1f2841d19e60b4c16682d119be338c66e8cdb27ba0d6c02f81c7031e339c67787f519d2341c2348f10831f09fc20e8cf305a2336c0c782cd19ba082419793bf049d063e13f841d19e60b4466d805f01fa33541698ce3059a33741ad8cdf27ba0f94060807f065e03a4015870b1e8e1bd40c78f38838f09fc20e8cf305a2336c1668cdd0412337c9ee82d319c6030407e8cd5020203fc1978ba90b5a40e467381c70df6093a20eccdf083a32bc02d80fd19aa4f741f2807f065e3dec36e872d27ba1be679f8cf0883b03f466a827f083a336c1678ce3059233741ad93dd260e099466c441da7ba0f9407e8cd500fe33bc238841d195e1b5c9ee918327911726803915e883b0f94162c2c519e10f9607e93a684ff03f466a93a50046004c1f280c30df2335c18d841d19e6337c3108465018a09fc67185c919b603f466a807f0ed62c5a37cc41d19e63dec07e8cd5037a1dac3b48ce90046004c1f280c3018a172466d805f00fe0cbc074802b005202bc37c91951f2233723b5c41d19e6172436b8cda8ed31074679846b0046004c1f280c3018a172466d805f01fa335403f832f19de072429480af0f36156220ec02300260f9406180c50b92336c02f80fd19aa01fc080832f01d200ac0148cef03923cd4674846921d602bc39386f91a0e0d5c1468cdd232a16b430c861b05b6337a1f2c5c919b61da41f28cdd08ba09fc671805f01fa335403f832f116e339c23c847d19de33a467981c90a52417c2f286df0d7a1dac20e48b78b92336c3b483e519ba117402f80fd19aa01fc19780e9116e33cc23d8cef19d2072405786f906b2341a45bc45d01fa335419785b7274a46523b4c0fd0ed24f8465747699f6606c21f2c27f19c60f94670832327350f9622e85c919b6017c07e8cd500fe0cbc05786dd1e721be477d8f371e1633cc3b4847919ce16dc986845d07c91da607e8cd500fe0cbc22e85c919b6017c05786f901d200a43b4441d88ba10741ce839719ce33941fd83f9195e22dc7b84f0b81d200a423d876999de3c2c674427f81fa335407f80e900520dc413f87690df23cf423d8f1d19dd071e0e3832f01d200ac1ad9195031f063c23385271f2f10b46744f3d81fa335401580ff02021da437c837101d200a46778f351e3b33a4683835b1e393cd621684270a7e14d23face2326e1) (ReplayFast.packedGroup 6 0x4f7402d8013065a3ce40418ce908f2030c1668cf308aa16b4818445582da336c36b849c87e7085c66f816d19b60adc0548caf27ba016c0408f39065b02a46578cdf02da336c1968ceb1e860ccc672827d19ce0fe4128433380724ed2196c21704fa339c0348cdf02da336c15b80a9195e4f7402d801308ea0cb406182cd19ba02041f98f391e860cca1f9c32d04fa339c03484750026030c16993a919c50cb6679827d19ce337c0b68cdb015232bc9ee83fd04a233c43958f3e842f33bc66f816d19b60adc9ee80a9195e0cb41f9821719c609f467380690026118c238846919d633cc67482d31e510fce13e8ce719de118c9f1432d84fa339c03480a9195e337c0b68cdb015e004c196813d061e33bc231847108d233ac6798ce91e520b3466e8fa91e321af4199d05307ee3392196c0ab04fa339c0548caf19be05b466d93dd015e004c0a38135028a13846768cef04a21bfc6708169031e335a13ec32d015609f2196c16d19b64efc66f82b7015232bc9ee86b082d705ac09f427d99be05b466d82b7015232bc9ee827d0b5a4edc358427d99be05b466d80a9195e33c42d9849d162633ba0cec05b0db105b60ce82d119e6337c13e8ceb0c4211941648cdd01020b3c67182b300ce4f740548caf058a336410593b119ce33bc0548caf00b602bc0e793eb0ec600c43ba816c858b00dc1488f9a84fb06741648cdd05a233cc66f93dd015232bc678861f273e336413e85b70bca1cac6748f430e8e11520cec067002606746758f2919d20cb41628ce6865b0674675806700263ed2162ccef033a33ac0338cf119be02a46578013018611dc67985af05763cbc108c55919c106760338cdf015232bc0098cf1018606741628ce71b8a33cc196847b04c233bc674830f04224f0419991b9000a1d8436393b4833b02a46578cf119be4f7405780130b82339c2e3847907e633cc6778ce904be09640a28557033917062d680a9195e337c31193dd1b8a33cc23d8ce91f321d7c396930105ba33741478eca8b6f0ad49d745598eb6155e0e68cd288df4f4c66b441d8aba40749da4279901600dc7c0416d805e0e841d48ce51f7a33a2054ccdf274605b46798063015233ac0718013083a11d40618cd90dda33c430f82b327ba3ecc66b85b1040a093c7618f4705221cac66e88df0596338a0b6c063015233ac0718013083a11d406193dd015e0b4416682d319b6337467193a319b209b4353930704f20c3c1888cd302da04f220ec0a919d6038c7d98cd700c6004c673841d08de33cc23b80c305a20b341698cdb19ba338c7998f470e5647549e4446f99ce02a46758cf10c3e4e8c2029160883b038c6788063002616cc2d78cdb19e60b447a540a98dda33c43118fb319ae02a4669841d0e5e1dec3fc8cee883b3ecc66b80af11be338c670816d1e910da615b84610b661b6c3bc8f371e8e4022054c2b727ba33c47d98cd7037e02a467384611ec502a61b480a91f66335c0df82b700be33c431193dd1f0e33ba054cfb319ae06fc15b805f27ba33c4054840119da054495586da86d33ecc66b856119dd0cbe2308fe0865b33cc23d8ce919de0e7404180610aae1174105821319b2337415a8f1304221b02162ccdf0c464f7423e847919e633a4162820b042633648688cdc858b11e46748cef08fa33cc9ee80af04c208440ce93e4842307340e793d4833b016c04182bb08ba43a47be90e100620e84108412d833a4f5c1878cdf27ba02bc6708325064e0c7466993c30e1a04b20cec14f278104c61318cd90d8a1cb405782c519c604c466983250f8e06740e08cd682631af41628ce304c63364362872d0dce072c0ce830f0261067606280b5033a3a2c85b8cdd0636475466b42c584c6336406283211d1609fe8238cdc84a703140384215842a0cb41304251856e4f7405780131e863d1c7b883e5028e4364187813c842f334c0e58f04841305bc09f813d09ba138c93e41e78b5a1d1c8eb419d80b63a2c8de8cdd19b2020415f80371e4104de1fb8ce5195e016c03480af0026336c7f2813719d206746798cdf04e2414c35e8f190412338c0f38cd7264633747d4830f06223d7c66941e7a7ba016c0f34209802601a466f93dd05a63d3466b81e799de070c875419d826e33a40348cdb1fca32bc1fb8ce508ea11fc009846b033a030c062831b04e20b1466b81c1037e06f46718cd319aa0c8c9cc419d99e2336c2d8846b195e004c05a860919c6337c13893dd20a60b1435e81cb1e32334c129830f273504de66d83f719ca04dc6798cdf19e232bc9ee90530d8a1cb479f413780d2004c09b8fa1241104de65783f719ca337c8298f4327ba0b4c1668ce319ba02046778db3195e02941fb8ce5007201c436187010d7a3c6405580ad07fa33b40578013175211c42348cf319d204dc9cf8cdb04e2067416982cd19c633747828fa9061e3d7c09e8cd7028e063a0cec01300d211c467980a507ee339401c80710d861c0405583fd19da3d3466b815b031f157c0f34137875201a41fb847504de016416885c7005e3e849b88217042a4cd490041338dfe3d0c12540af8266339c9db80af19dd041e1049282815f02bc0998ce701d2063c6698d010dde1d840e6832f19be0f749ee80111e3502be0578cdb031e334c0e6813319ce0cbc1878cdf19c24f741338263195e336401b80710d8e))) (q (q (ReplayFast.packedGroup 6 0x1da445b875b0ed61a1a405c6671015253e2f79350812b09d404a4713a4321c4c1f048b7916e294a492c20d1f1d14362868924916f1da43ad886924320f8423b849b0d9d1fd63fa8a7c906f126c2098ff108211f4e3e98a7a9017455c34087d314e91fd61aa89248fdb17e481b47e5a1ba1a0a3ebc10924e91dae53d824d0bba1daa3e9c5dd228e29ba3cdc82b0e8e20da3c3c65d22f11da63b488690a8e4d84529476b82da29ba3b4c50f14a51d6e4ca836d0216288a38dc5f724091c5e24b85248e2711dc1c5839101ca04da386c54909a51c2e6d88d6b029e330237dc2cf04c1064620b81910bcd0c9e1be83268df30b9c7ae434386860df487a46ed82364222375c36b137907fe0ff83908dc70b943ee46dd88c212122e2c03f07764bfc044415d80ba016c0ae45bf84be17142df8ee905f11b6653f836b15f91b5e2308e1c8dab055c7fb46cfa5864092360c6730d6b185434d46b187964ca2357c30521951ab622d853f085a114a353c5010f0e1e243ab86ff07ba02ac05281e2897f11b42af83dd097e1402347c6730d3d1a2e9798f67204919be8be83be826704cc8c7463f81da1b8a304c4692199174e9da84610d1517260da804d03651706029804f036d16de82a91b88b53016c15b8f208b2f0ee489e455981f647ba2abc6950c6911be23d915c88af191475b4455805a0a2a20ec03f01921b3c0c643f3869a499a1f8c4810c490f963d687330c7e165a1f0c5f30c690eb69ba8eec867f0ee42ca429b8b0a0a6a196c5f905610c9e19f838a84ff09fc27d84fd16310c769648b26815f02bc68f8d0b0522346213fc27f16950c6e248868e84ff13e4590427d92ce09f494a895084fb13dc4a7425380fa0ad414a82d884a3175c2be87d2849b29d42ed8a7a842f17dc2d442118be640da0f3c36d143907068528180831f17e408541878bf2115a0b6c5f70476462209cc463039e1d8a09bc2d321cd04d6031840724d504c62239216825b03ac18886ae815f02bc70482991b9902be14f82951b9102a622190950042484a00bc0d72051004e02892ac801f004c187813519b6005c66980a9195e04c466b814f001e02b40b680c519be039c15a812d19ba339c74591990b5a33a48268f30802704d466d801719a602a4657813119ae053c007816d018a02bc0098cdf056a0ae466e8ce304263dc409b86bd1fb2335209bc35f2162067c2a09392826b3f940074131801e337c15c8ce3056a337415d8cf3056e336c056813127a21af2098c16d19be003c15b8cdb27764f2a096c00f0572338c15a8cdd057633cc15b8cdb233e3a5a007c16d001e04b485b831a825b003c054816d01ce335c9db8ce7026e4f2c00b8cd3015232bc0a78cdf02da03147b7827f0d8a1cb466f812d001e4edc673816d018a3a5c37c8cf2825b003c187812d19b642dc00b8cd302da02a4657831b19ae1f5c66f412d82da02a465790b7063604b466b400f801e02a4657801719a604c4670814f0fd904c6007801719a602a465781310d8604d43808cd7037e27aa09ac38719c104c60b680c501524e82007ccdf02da03140548caf00b6005c6698ce3039604c479c8f470ec61af40078cdb06220f92007c00f002e334c67181cb015232bc02d816d018a04c43b186bd0272339409a8031006e3364105816d016a02c40548caf015e09842d6802f255a0e846748f2f19cd04d600b8cd319c6072c0548caf00b605b406281310ec61af409a4139815232bc01c816d018a02a465780af00260ccc037831b08dd04c60b68ce30262335c18d80a9195e000c0628ffd19e104c60548caf0006005c669814f2081003e671800f19b604c40068003061e005c66981350d7a1b9c3754135815232bc129816c8263005c66981cb02da03140548caf00b61d8c35e86fd026a04c41998ce4826b005c66981cb02da02a4657831b13d6335a098c01719a6072c0548caf02da031405880af1752338418e83270262355c66c413184160e92007c01719a6338c0e5816d018a02a465785d3061e005c6698ce3039605b406280a9195e43640a78cd70636337c0988ce507f2339c0ce8003001e40b4828413180720ccc7be86bd001e3c641264017826a005c6738cef09c233b40548caf19be04c466d82510dfe1de409c8ceb08c6157438b4139826a005c6738cef09c233b40548caf02da03140728cd702b6070c0c7401799be04c466d82b702721af43ab8f19277e093c00b83e0827302a4657816d018a02bc00981391eda04f209cccdf0262336c1878cef056e02a4657816d08da04e40e18cd706364ed41f2800920661c4a09cc16d018a4efc8304131815e004c09893ad027904c666f813502da031405a80b1015232bc0578ba9027204c467384e109ca139c6768ee919de098441083f119e600bc67884710062187c20e831b211904c60a3816d018a02a46578fd5028e337c0b680c5015232bc057875719c21f1c13180e7237233646748f6f03ce04c209ac13519ce02bc0098145027e051c0b680c5015232bc7b893c70d7904d60578013027e4e5c0578013028a04fc09a8147061e05b406280b7015232bc5d482110636335c0c38cdf064a0c8c194831f19b6338c1d682b7038216b47644211815211fc0578013027e05b49e280e682db05b41088cee82db0fcc66e821704fa339c0348cdf02da336c15b80a9195e) (ReplayFast.packedGroup 6 0x2224930853b0a6644fc7d385f1085101a63ec83f080cf47d40dc4065807a0a6410380870da209ea031c01b02424a1a013c0f5027d009694f813e803745c400d4023872a0eea00dc8e500ce018c13887f300ce018c1378341043e006c40c8887004600944628b2700c6019c137821f0046426a012c06900c6103c1da87f310de019c137821f097a04348f987370f0a0094778883c804b12f439a84f910b9008e40c87f310de01a403284f51dba231408691f30e6e1e1487f88e1004621fc41888568047143c46b401b8682018c033826f0fe6009c3ff8025004e124400d87f300463b7409380b1209e0274154856b0c8a13d4287887d0d0a1fa43d680270922125c00d87f300463b74093821f016201a4033904f0ad60274151864b0c8e19742e880bb10c2219453690aa81770dac6798894804b100c76e84f5043e0d0423f80bb01621cd442b87a3093e45b400d8023024e00943d0856903ba465c2d190ad048d1e8e42b887f0e6a3b7427a834100d2019c0328cfb0f4215a48cb84f31f06174425084b10fd61e8c4038815102e203c2ec910c8fd7214445c88bd10f62a7c17085d91df91e8e3d18eab0fd21dfc91b84c710c221942ec8efa8f4721dc440920f11051e863d087a30efe1fac34286390cce210c401923710f51ffe84d90d710ad18ee1a48f3a804f1fcc47b806900c6009c8b783411086199c78287e90efe45d41a884f51dba214443c887f0a4a18ec1da840c8c7701a403284c5094213ca013c8f7004e019c03188110ffe019c03191751dba21ec138806700c60d44401810d04de0f8410f823b110a18ec44047ffa2de0d0440f402780d2018c20888f70cce3c143f4873300d2019c03180270046006c0128edd0ffe1034137827107b2087c12383510d5e026c0c3854d06d647cc0db8805033247a23ffcedd11ee199c78287e90e66019c031826f04e2087c11d835123e60dbc414810d0ffd3c160348063245e1a1247bcf091e0a23da784c7f310de019c031826f047620f61b7883c9e0b1fcc8b7835100d2019c03180270046006c0128591082210341378edd12160f64093916d215a15341c390428fe7019c031834904e104ae09581cf0fe53c0e1748cf290bb23148d988d710ba238244cc53d211d225644a8f5111313bee03280630292055465d4ef988c20f723f2c5db0fc92c9e59388568fcb19943f24ef78bfe02523f2c5ff0fc90cb604d832c9de301a40338063082209bc248823b21c90286050806e9dd33c0c3b24ee38386078a76ec5090a32215a76bc125264a195c1844ec98bfe1892761c57d0bae16523b8c0550ee121f6333887c83ff0d440ff4105820a49b274bc54b09b1179e2f386249c7b44144eb4e1d8866145a704c61d0c463902703cf59055937963498570814f0dac4d64011a6fe00440534de1a7d204ba6efce8d09ad09f613f827c9b9b0fac9bb4dc9898612fa6e2c659097312e425b802e9b4317e418d4d91837e40026abc0810106387a6a2c4650c42121a68fc66521bd34767488b5e84ab054c12a4d19839a4b52687c47b084d342e2aa905b1b21341e03f8fca9a0303448b990528bcf10c42f34cf386f60d82678d15720e649e23e6c3b90f9933be0e181cd1ac533b60318049268533ae02583d899d3003c6a282951a8d339e742861f1c7927f66878de5052a377a4fbc9f713fa175c4f84ce5836206e42a092ae99c73af43b24ce1806a033c0aa806e99bf020415a8f3899bb403401c935694bb29747bc91b899a717dc6698589223d0cfe1dc91eb067d336e23d915a99b34cdc3298ec099af12043144cd589ee43fa0eac1d52049334e2d188bf048616aa65cc22d047200ba657c207040a37825d4c4fb1c0d2de65bc84f916710afe16182bf1bb92c9e43f8cb8963b22a42994b198ca2192c32b91c0962f03fc90a4b138caa194432b90f11eb23e3c2e64a7d949e29ee1b58ad88f3714f43cd43ad847e0eb253ac0390265071e16181c68c1f183c9a94a6f81964c4a533c081266121a6014886894bb119c8c04a538bf247c222bc54508ad29162e3919282d7074c0b54a358a764b12511c34d26d5283e58e914893d700cc98e49bd829a481a4cac5f3056122de33a902e9137075c77842f385e64a8a434c01d2551202e1bf8ed68feb034482c47d38a8a226a3b5c0531dc51d960e29316883711a4218856108361d943fd435f86be02cc05a92af1a3a03dc9c9476983b243123adc1511df11d061dc84f721211436754810a812b025452943dba0e20fc21aec1ed071d093633a869f244613a41bf91de812b093452280950ed2299c1ae8a7d09fa14321aec09509ea1a22126c0950ed2299c27b84f90fe9025645b876b1dbe29f404a87d30499025676f8a7d0ed61da44ca8679012a29743ad876914ce17e404d903707b6291204acedf14fa1dac2a688b714f61da443487cf0962453429a8a2326361a7c772818906e2283c40582e50fd21d041ae80950eb5265692d8edf14fa22dc53a91370fce1cec332876b14463b9450782e5132a0d44812837121f20dfc1c08387137a18647e049bd8cea15348a6869b08fa13cc25a84a9033e44024cac6750ed61da4434869f06fe0e044a880c3229a1a6c7c98477030e1d6a4a8c1f907211dae51a876b1dbe29f23b5c9510fde1adc45b8a7b0ed2299c33a869b0eb617f43b583f092a3)) (q (ReplayFast.packedGroup 6 0x211c1bd81d5115e4b2c43243598cf20fbc77285dd0cce254c4ec838306b20dac5678f5d1a790d6633c83ef1dca199c34287e9012a290450f83591eba296a1acc7c30f1e1dfc3338cd5094646cc08486e3076a15ac2bd8a312416105c74c85fd06b217aa4efc8b90bba1efc4ef4ad983ba211a4efcf7714f92766085899091730d74772867f0cc23dec1a488050a4a269c74888b90bba23d47b6802d05160d747078b5b15b609dc4ef49a79972042a45ccee5100a0d2433088b911eb2a7c8538b13072206a488e48b99eda00b41458e0f169e276413b8ad8900b0d247b683eb005619e42598804904f209c5a141c186a207d40e048058d3e0e04922472581663b422e4c1f5257607fc04e45a791fa41dc47a43d18e4a151c0fe8ecf003a09041e885c90b4e193458e869f06f622e2392c5470f0e197434b81fd1d9e1c941d68127005203dc89580b500f240fa1d6c1fd0a8e0eb482747258a8e1e1c0fe8ecf22820eb604e80df0ae90bb632a82eb05da1f644d341218e4a3bb41d6812110092d5e5a885d916ad3eae9478978830b402c0ed8184900b0f1c402429b84820a6a3e9c2010fa53ea658f84fb12c92dd65b885d916e91be62fa86f89f4f282427b8a02956f3b9455a85d9156d3e8627b8a4c94ef29dc5384b3f88ee1a6a262cb3f09893e6e812906d1f813e5e3338aa49f23199c5544e919d2217743514843856e4baa2abc3c908b50d762ab88430aae0f842ab848f1f2220f41ae4e078cce1994559484389360f823f5ce0704dd066e015801d10861fac140819b01853e462f988190c5d3e1e24786110c6526be2ec895e8c5b0e041ae4557935e17bc316894f107a494430985571f070e3c0f68e8c935f3d04772913b02163e0c4d7834913213e0e89d8ee50bb226bc1a48f3c935f26bc1c580791e9b3d341c08818954f19945534f7b8692049218ec31d0bb2254a7bcd2090e8e103a76bcb6d09fa25d24a9d38f12a526be1398271237a0b3c1c5499b86de0dac4d74125824a3b5c18483cf078a20124c2c99b06da0dac4c24f778cf20fbc9704f6d936a08f411780629ebb3a84258819724891bb61a686ec936b0c1c18681211009018e0318805061126464da89909e9b0e041bf8f4b9d1a18ca47bc2e511ed2a9e3338aa69e7f4a3421e4b1d8c9a2c724dbc36b06de26da79ecf0913253cc620b906e9e5f265c1b793089e532844595c36b151d265e595899693ff0bf4871499b93fe0dbc4cd4641821a13ec34286410fd2164c3bf9176936b0dac1b789b4963b194c58e869a821f043c8b44f21809e014c0dc4817902e06e278ec31d0bb625c246ac273064209ba256c3cd095912be1b789de895b146446a85ab095a12bc7824f1b8a964dea788c5f720753c3e08684fb0c813c2e2fb913e944313d484d499393260db40858a209e130dbc1b5810b136d26ee4dd899702162cae1b68a2492e325c459584fd12ad26ee1b7836b021626ea782c241046200ba320c6850fd21dfc399864105fd33ee07d910a8b57169c2d5865319f53bf605a80c1093d3bee7d582868b471f6443085a28df30f4c84f9336846b08d42c386f89de34d5458d495392da13dc4a94807878a201a76ec01d01390e0e1c18a6289e712a42794ed183da15040c991289d4312c49534e93a692030a26cc3cf0826012426c4e8d891e126c0614e4b8a661a4c32c4ddf8126030a26ad32b09a9371634a862e9a9f28ec27d891a9a97143c84d4d498ca6173269ec36b1dce2b7a51ac533146a21e4211921287070dac571433d85de48741c192b506792cd603d811d0a3a2cd230bc6170c2a030a4c8ca1f06da2642179c2f3066d33ee34a84d28d5712cc3554cd386a2445265cc2e90692429a593c09b0a9a06d254fc349223529b62a2914a8ad715342b54a5da1e20a2a47bc277219123c6108810a8b1719cc2c5865891cb3e3c15748e183a6050a46bce4b1a4a394c6858e44918b152c93281a124c1230e1bd82a7108e068c1b248bf9a96353c69e8d490a52297245ec2b51bb922e6957819f017a02fc45bc6190d4122be33a86b480cf019c0db489fa55e40920efc1df1ddd1b3e45b86ce912b0dec443c38f113e07b440c86a08037006c6ef488580364122441c01b1b8912e600d84b88ed7006c3b54881803632e243fc01b19a521f600d935e8ed3006c3b4471380361c4a2acc01b0ab1162e00d858a8d57006c35546cf80361b3a43dc01b1e51004e00d8012874b006c1d2487780364b4a09bc01b026d21be00d939090cb006c9444861803622fa42ec01b2635215e00d92da8b1b006c2c6485180364c8a421c01b118520f600d92c29063006c7a6482980364b4240fc01b25d9206600d88f0902f006c8f6481580364ab208bc01b022d1be600d86f8901f006c8084807803649aa402c01b24fd200e00d926e8fff006c78747f380363e8217ac01b05e91fae00d92688fb3006c88f47b3803644ba3d1c01b20b907ee00d81fa8f43006c7684235803608d2061c01b01851e1600d8e92805f006c017474180363a3239bceb7134118e619192ee84f7177413d463787721d0431b86390f66165239ad23320451b4627d827a85970a347c782cb0d3915ae04d909d036e10544574429803619cc89c86c10d3e17f416991e1228509ee919912c84a30ee412840bb80363a82058d0750c8a193c1bd868f0d42) (ReplayFast.packedGroup 6 0x2c3c18683070ca2195417588f519da0bb49a3826d0df6182c6e642ed8cc20d2418683070ca2195417588f519da01e417686571d721a7c1bf885d07220f9c0d581a92102239c2fd83c3083e0eca15ecdff1c3e36b46978e691b1e39dc15e81c5019a3d8a47ac34904e5239e8e082aa8f9f39fc3e78e2691933f0423b8f9a910336dc664814f1b0921be6e28181872221f41c5411b83ea046c0c04869907a0e3a19ad2b50669207e21180c285170a1c14580b50182207a432c529167520de41b85b10b66393241bcded0b5e37e21c6c2cd05090d2e6e08ccd029e36620c0c34b03020e32402cdc31a1a0a646ee47d986fe21ba0c2c18507191f3e2f28e8883030c241f981808f3300d4019800e86b30d64138410382063a2471f86211d050396072849e867f175c2be833e8f2715043c343d787ae048c44c47678f5a1f0c89989a321091cde8329117072e11ac3b346b386d6025208fc2d10d3904568d48ec1022a047c430462995062a1c54485a9150115965018a090b522802253c48107e24df43d286290aca0aec0e18f0c883349c490491d08583129c83b908520ca0b0420c45959f4228ea16fc57f0b2a0b7c35946d7816e20da27bc91909ee247a35cc12302322182355ca3f0e6a28ba320c16d047617dc96b82ac8c7f3b54900463b8576077a31bc5ff07e1181e04880c28bd7050c85992f125f917262c0860711910eb606383ac817719d405d45a989ee18da2c2c54d0e6d15ee06c8d4486cf194c1b341e581ae079226ac0cf0dad133e2678cfa899719d486a44ad805621a21f9c32b162d04b602f812c87d7016c85c42538196094a1e8c0d10b510f1e07888e6826b012c09a42c5856a0b120f4c0cf03d10eb601f9020870707243cc437782b218fa00bc1c3002d0d9e1d88f3483cb070c0f24117822e26d21aed2f1258e050214dc05507b1087630a885c83ab024c8db412189ea15e413e410fa6e6103207cca4706d62b4201ec195007a048408784ad06ba03e477283d0821f043c07c803d02420d7477289bb0b124cec5298f110b0e0ed41e687d91e3a21a40ea8f910d0a1fa43bf84c5163d075601e835d0242043c4dd8f11047603e4772871b1d1609bc1fd840722a64cea087c0f906ba00f4090810f1dca12b41e8410f8bb603e401e812106ba3b9479e823b0b124cec788871b0c9a0f347458f1d04de101c202810320ea3e3a081ce0919cd03e601e836701f20a6c0b691470242040c09383ac8207040c082d09510f1040e0fe8547238a413a07cc367007a0a6c0b681210cba3b9433f810b03aa487c893823101f200bc17c83eb0d561494339810e81f31a5401e9147020a040c07c926c820b00f48a385850cba19cc34a8659244a04120eac03d02da042c14d8585078e0ddc0178f0504b2075410e8f8d23b90dde01e83c7076a04840b683670216029c77289850cce451c33f886906ee195c328810301f203fc3c986952312087c7ab827d09950dde01e83c70242451c43483b502da0d9c08580a71dca261433385850cba0ddc6e5838306de0dac4ff83f289970e0c1b7836b07e73c3c48143838216029c77289850cce1ae48d98a4a814f029c4c4837986da285a053c36f014d0dde01e865d0cfe09f425a920086cf00f414d816d0b0a048432e8ee5079a12b42a5921f021608c43a0801b02320be4339865883ab3a9c7c685ce807b00f40ea863b1a9607f41b3838283ab00f448681d486cf3d4c1bb83790f0a44c20eac5dd03aa00f46a58a7c869b146484d41d58c7600f61ae803d06ce0d347728a1106d62a3c55b81d515510d3601e836706ba3b9455b834d100a2aa21b3c03d1dca17741b38a0b06d62a2477285dd0bb62acc0ea8aa486cf00f477285dd0bb62acc3308349134e2a241b688f513490d3603d811b14460d341f9823d03ea1bb40e0854d0b910c2e9be8a30807b0654333835d061617ac5ba8fab09fa3aac3f4877f007a17645c1857f099625fc79e836b246a190457a84a1138a2d5c17ac54b0a1227a492584d502320f1417a8881005e0a0c1b381a70555132e2ec835d1f562dd427e84cb134e2bd2265c5d90cfe0db44fa8f7b153e08dc4e28109065a132c1dc8b0c807b0d7418585eb1f562dd4432897f16a20d742bd8aef0f9e0dbc1ae8b7d16f6160475587e90f861dfc3b7873309fa19fc5b3899f138a152c807850913d2492c5868109076a485c20b91f3087a38e42f6803d12f30ad4752486586ba17ac185857b134e2bba2bdcee506da0dac4f7857b14ed17ae18585dd0bb62d34185835d0bd6473c2ee85db12ea3b5c74787e90efe2db4432897f12f21f3c5b149798bb617744cf8b2f0a1222e6462884690cb0d742f589a7239d17ae2ed85dd1dca0db41b589ed12fe15ee1a482371eda09b401683598df60e2a10dc21b10c90c2e45c830b06b21efc1c1c35d07060dac56d438386ba29521acc35906ba22e418583ef0cf23ddc4b881d50cce0d741c1836b15a219044a0438386ba199c34287e91dca02545128a470afe1b8c2518f5d14bd0d661ae88b906162dc44bc8a711d560dac3f4877f16a22bbc27e8f77166248dc4cf84a120f62d9a185c5dd06b2257c45c85dd13be0d6433389530d0a29f452787e90efe2d0c1c18b3d16360c2c91b43838bba267c58d4359917217741ac892106d6075449e43599172277c3df835883ab))))) (q (q (q (ReplayFast.packedGroup 6 0x254403c929b0bfa182c34c838b0dae13d4162438b93d212a4284868b09d90b1655386810fd21fbc3d687c30f6e266c04a857f220e445c10f93330b7609ba047c08f052f17cc7c383e10c26126c41e8f82811f3d0444a85911f0e0b141b8837f070220f474681f900f24a6c41980e70bfa1a640478985052e13d4209930507b10a5e33386810fd21f9c3d687c30e760a5c1b79285138a09244669106852f16a414b8094858b19fc44a819507160e3c81281ed04fa14940a18e61130a38fc6cc83111c06183413182671c4e376c1628ccc920b192429946278d7e01ca1f4c3e90bdf0dbc9394521975213f42f7420184020d4403d8521030915d6340923b0fde15d435b85ff0c4d23264e4836f1a9d079e4d981e6846f150411b45c98cd217221b3c47b06cd0bd625482f4914b017468c45bf80c616fa10ec673043904b60318fec80830104096470f81ae1c3a19ec677067910760de841c826b0f1409a42c581a20b12435c1b503721fae07b92ae8faf494c83d4735a4361a6a35cc6b70c072b8c57783f1158516ae2d58a368c033d444f945a9931e261c2d4898883bf120434390db0fde1fc435b87a7094e0fc43d2937d0c0618040e181de857b151c51a82bc8cfb0dac5604637928e3b9c58445ef947e1cd448f45ab94d216a4523457594660ee45214511a6de229207cc0f906fa3d5407c430d8cfa0c32257c54b24610de676e91fc85d715d404a428d83fa151c89442178fde1adc0858379137503e632e80f90a9645e425740f981f2018c01e8217051a12bc3c986371e5205b4288836b05d62a2a262c2751a3d0a366e384af051a4bda257c0f9042e018c0858984842f19742a3917901f2018c486898483830dac54340f9895e03e41e6821681f31ae42d584af0bee070438d85ef235a3bf416680f91e2217dc33f93390fd6194c326840700f60fec08184e904f903e601e86670d061fa43bf806301f23c442fb83b526721fac329864d080e01ec1fd84e912e2131235cc4af0c6f17dc32e8697056206b442345ab895e12b44f79338895f0704085866700c600f434187ef0d6e17bc25789bb06de0de42d689d6895f17bc0858063007a079c4da899713a20de61bc836b06de26cc78489b90c6e26aa1bcc09503ce26d431b899286130e9c2588fc10a2a09320e0ca210cba3c2c2d588f5007a199c34087e913c60c243f786b703fa12bc1bc86b90f1e1dfc0e08109108e0dac1b789b121fe26b20e0c1fd0a8e413c0d992bd03120704486836f0fae21ac74c89bf120a043487f47d7938627b44e546b986f2199c4f1836f0b56243a2bac36f13890de62d5806313c600f433386810fd21e3c3bf8378895f151c2ba842911910de62a381fd012a12bc4868507136a1f5c1bc450786da286a0e0c547038112be4c489870fae2632184c9e3007a199c34087e90f1e1dfc47a80630d720c2428384ae861307f42a3836f138d070618481c08d7307f43c7877f0a8e1ae42838a5493c707f447a803d0cce1a043f786b700c61c9496680b108fe3cbc31285fd0d42273e1bf8784921f278c4e78ee719a6243a35cca5f146e291c3eb8094842f152c10b86b9239527be2fb8861012e0ac24f6c7d713bf0dac4d849d7a5c626cc78489d18ce60f6a4e3c9f9138e27443eb89e4851b202c44a828c938b0dac4dc49b5930e0db450a47d7a5161f5c87f41e783ce263a288ca091422280450680950a22281a4d3c2bb01aa070c77747d18cea1f424d2c6650cce2ac22f7d2910bde371c3099097080a48422d5c3cd0a3216aa4d1c29f1a411cd627d8734927702448f249378bfe01a222dc7f308b5220e430888292330fa44f048f58bde3f6a473c96b082e253246bc4770d411a3e88c88d683ab19cc34d86150d1e21741c381d48b83170493643a78cea0e9c938488b86da27ca25ac4fd126d0bae5428a8105d612d454645118b02144240fd11307e1205635b87a7094d1f4687882ca8ddb0dfc96546bb89f624ea31fc66705ca1aea2accae7158e2bbc2d48ad08a2317fc20b84810fa109ee565827b157912ce2598ad6896b105c8ce44b389fa24e220fc3870d410fa64eb84fd121108be205840f08e608ba1f3c0bd017e0e0445b406980d24df211ec23d16fd0f0e23d869a874f48247ae43a5896a18fa1aec88b196d047e13086fb023d0d3e59984f916e50d267a4869e866b00bc2ac80f509d90c9e34087e90f5a4a5c8558b54861b0cd41b143098a2202ea175d25d150d0af695380c285173ea45af4277a29e40e211fc02b1e6908f6578827713e108de25c8534845f038c24f4125938a2ce208dc5d71305018e19383491e76018c03d81f50dda046a031c34905d608bc11e806306920a2c33a8673069e04944a88525047e0e2c11b837f07020c3211fcf4d071508de14583490ca20c241758237047e19842fd869703560e42145c34905d608bc11e806307d20d2434f82eb046e08bc1458f03047a0d3c330802b024a2544292885d08ba0f9c59f840b07860e9c40a83a50e120c0c672841f0df63e1c1a4895105d608dc1a781250a4a102c384827d06ba08bc145823f0cc217ec34b8541034a395c01e8fb70579107e10e85ca87d30d24175822f047a018c34f838100560fa42599244876707346d3430d87861fcc20592f907ce377c229430796f2260a176cea1103e49c2175c3490cc2) (q (ReplayFast.packedGroup 6 0x3bd413d81a103460b047e0847b02050b0633f85251192353468b8d231c1e38b401d897884f7024c0fc883d08ba023c095818f1dea0e1c34881f503da164413d8675115e132c59f82df09d613d416081d485bf04f407f82de85830b047088e2f0f62394c6c08e59056a0a4402e92d483ab1a1c3f487ad1d3e42ac0ea42c185820ecc6af42c1838a07246bf427b831e3bd433f852511924bbc6be8e0f1b4a38b402e81c501020ad41498eef01960364691844d1ca1088607b910a83ab222c5794103a4e222bc44f90bb0749024e1c7837b070204ac047854d0cfe0e440ca82cb04421a442f8827b0126113c2268449107a0754160867f0b220b8c0d9910123ee00a474a916513760b7c29282e50c2a040a172c67f0a4a26ec2c8858f0cb21a6408142e39dea19fc2c892af217600a40158e9505be1494171861502061f3c5ad42e38cfe149477a85910b1e196434c81030f9e3a1c5bb42df915e0e920eac093107a19fc8419271034e14948e3864f03aa12dc34d9371081509ee1bd854d032a0e048db81b501ee4bec885819f04f6089c41e427b8842114c8e3864f167d0886047854d071e0e44165838106fe04ac33f8221012620f413d82c189ea493c13e427b811e0e3c1bd854d0e860e041bf8221012620f459f86870fd21a6c2fe876705d508862a691b7036a03dc1104227812642f2112c4f709f613f451f4221a216116a0e0c507131904ae8fc808e81e7152c3438e9f0fd202543d683e50b3604241da889900cd023e04780f30256065427a909b044222e40e084fd044a1fa434191550cce24c47bb892c844b1eb41b589410c1612cc76183b511f1070611286830fd213d40e091fa844b2a8c7bb89a483830b8c2a587ad0382199c34182df0fcd08860ca84f521360dac11081df896a077a110c19509ea426c33f925b04f9077e35d8acc825703cc27a8195213649cc095854b044a12a427e84d3155e0e2a095cfa709ee199c29040f381e6023c34387e70e761fa43e187ad05ca04ac0ef84bd206e09ec1bd88c30582199c170831905ea2c142bf9107226641dc91a821f0442089c1558275094a1cda160c7c30f5a2a6c54c9107043e0aac13a91171a3e17f44ee8a9684f7152c2dd836b05c21a1c3f386670fd21eb456282df0a122af20efc1950cfe023c34387e90fce1cec079812b03be0dbc3f887a70efe09ec1bd884711a607740f682f70582199c1708319061215a42b387bf20ea496c9308889064e3a2c32285250342069417e86971aa2351c6a18d3b013e072c15b92d4861318dc58042c195222a54495899f152509ee34387e906f219f413d836b157509ee3bf836b126a267c13d83a7157d077e0fe884706d6352c55e412b85ca03cc04786870fde1adc3f487c30f5a48cc18a82c102560dec0ef881f05ea0dec5a3857f22664b742f385fd0d3a19cc5a241df8d0e1fa43e1837b108e4d0420f85fd05ea222413a911716b504ae34387e90fde1adc3f3873b24660c541b787f10f4e1dbc0ef866705c20c64184812b06d60d32095c7a519ae0fc49be907d02550d36333854b0fce1fa43d68ae505be142456b43098f5a0dac17086670a962be416f850915b5077e1b78b2b06d621d44398a8703be2a32160c08f0d0e1fa43d687ef0d6e1f9c39d80f324660c541b787c306120d5c1bd88d3069a199c17083190732207c5918b290afe441c8998417246a089c1db82c08733496c58f434d9542207c54e43098d0e1fa43f786b70fce1cec919831506de1fc43d3834d0cce0b8418c837906d62b34446830886f316441b58558869b16441b58628862b07f4423836b069a352c56542e581e60dbc172836b1356496c4e042e5811e164407982e50bf640da172c68705ca1fa2184c7a519ae0fc49be812b8256129a172d23306de0dac4d089ac81e7023c34387e90f861eb418490370a9e02542bf91072266087c1bc8a37140203cc1bd88c3055609d42f48d1f0bfa277451940f38cce0ed4022821f206e0a3c38f854b0cbe1f9c39d87e9142a0b9437184a10732135c2b2838f06e218fc18a80f30e0915960d482ab0fa228aa1bcc08f0d0e1fa43d68309206e153c04a9133076a441c10f857f051e1c7c3e188f924ee0d342b2837906f6230c95082aa86f31a1c14787e70e761fbc35b8a5506f20b9418c81df14991596508884103be28222a7c309206e023c2c885fa825711c4095863a86f328741ed867514310c2604786870fe21e9c3f786b70f6e1fa42d4828f0c1a15942d586670d56184c425884d06120dec42387bf24b2077404a8a330aea234c2b385690b920de42a792d48613023c34387e90fde1adc2d4860d0aca199c35585ab0fe21e9c14786131452285404a857f0dc628ac25183091459184e3b792330f4a41f466b83f126fa213c23889a68c1b18346a58a2a8c1b48cc6a58a3a8b53023c34387f10f4e1fa430685a90aca16ac1b686670d56184c0858a148c2748cc9be8ad9142d1836306898706da243450a460d83fa1a1c3f4923313120db44238a168c1712cc7bb893e8b770dac5404225966a0892209c7f10f4e1fbc35b87e90ede41f4253422589ea152c93984a909a63ddc1da8224871749cc7bb892286f3247451e86d114590bde958813d05ee0d8a165cf67237e06ca146c28d06f2067a162c20d0595023e44a808f0a9608447c38887107a) (ReplayFast.packedGroup 6 0xa546e190791bb9000e6fa80031bda036c686820f1b620384252847d1bdd12960708cc10066038c6f884631e4a0cc60718df1016e10bc21b924d1bd5083e03e806101c637c4107870f1bc6188c6fb420f841e038c6f884631bc60ad46ee84a50ef21ddc79b86cb066246e46f7433181c637c406280b5066234446e19079051e0232198c42f086e37ac1d18d0e841f37e46f1807d00c2038c6f88463018a02dc0598c37057618842bd870f0ef21ddc3ba8db11e861b2c3b181391a0e038425381cd1bd23674660847d1ad600cc80d8def01fa02240a3842f086e04f495a8deb06624cd4107887681b7036c13844a799824ee46e141d19a1e37e2001cdf503a2000a250cfa5203507460718df108c607443bc87771e861b2c6f180e31be20ae415a8de90942343467e8deb13d60fec66044a19bba038c6f880db19824ee46e182a31d6507460718df101bb12846f1400381c637c46fa846303a2343406d80dd1bc61284660805b1b62038c6f88463018a1dd40018d07028e056c3858d9d1be6138495a400380b61de43ba8f43002e000c03744a581c612846f841d181c637c46fa8463018a07446d880e11982378c01980710d8e1dec250c6db1bed11f6660803301c637c4231908683a301f40718df11bea118c0e8847d002d07460718df1018a1af43ba8483086e37ac1fc8df307f6330401981d088fb016c03c8cc088ab47246fa40e381c609c2229cf4320a511260e18df4884336c4660870b02aa3f746a040f394da03ca18acbdd0d2d03ce0fe809b0bf215143e9831501e5107e11d80f887d30cb449291208677200c19d43e587ca1a7c33a8b5887cb0f941bd8af687cb0dac0318a7887a7018c04a43cf872e10d4304874901110f0e268910a86430c847454221844229ca1dec821005a4e521dbc0cf111d0dd630e848480372ae400d8ab4861b21849b6427b83f2030a03bc37505de0c3403b4243847609ea119c243046600ba1d9c79900dd0ebe1e6889885ef11b417b43a580c2020c2338f388733175c1de438b837206d407b92fa86f313840a0434d9dca023a19bc20d0632125c77d432782a2054c65f431982164aca123c20d00c6091a18ac4910aad0c2601e868285f714ec2b942f781a20adc98842f588be10c43fd42f3806a4162175c0d905b23e54147842f25790b96373875708da23748d842e39ffe170216fcd3f197a052c6b042c58d6203e2160c0f907a64ca2144d2e71221085e10b8682844f193c113401d8052007412342839bda11b46fa427b865a03e211cc27524f1045608a80f8831f19ec0c741238256048c1e79324844f194c32b82f2844329fc2eb8a78843b08744cc836d144d08761b786ea83ab29ac7ad8a48833f014c123418fa44e03d419b405980b204aa0aec283265d025e3258ea880ef0dd43e54059812e08e403b83cf02460162095c80710ad040e04d854d215a08840da40f38a9a42b40da80f722163682077c20f005d02667b089ea811f018c00dc03d0035010633a84a9075d006e020808f0fda023c8fc8041011e403c020808f0cbe1614081801b0d3e193c0fa83e90d0e1fa43e181f903da0f248d1811903520bac079821f01de030c171854d09a6026420486a105a209ba077c8d70582026622981a92345006e08181f903ea07b4020865f0b2220f400d867509960b7c279401b820607e400d8673043a1a6a00dc0410cbe023c2c2810303da07e441e8ef5070e0dfc1e487f30036193c8d181a908a611e4347401b820607b4047837f00821fcc1e481f9107a0f0c229810303460104047810303f220f4553854d03ea0fa434387f10de21fa41c381dd206e12f421780990352113c22484d700361284101869b08fa22fc095857f1d3e03bc3ee815d05f62002095c09506de0bf430040ef8d0e1fa43e187ad0afe3a7c89990770fba01140778ec7072e0e547234103871e0104047900f011e010481b865f0b0a0e0408183e9031e19cc04780410cbe161481b838102060fa40c78381206e067c95b81d5025620f403c822683ab1534227923c833f0e041bf86b50f41063e020865f011e153480b86870fd21eb42c284bd085e063c8bd90ab008a15f455387ef0d6e1edc3f482eb033e17fc3f28d1f1d920a242dc82b501b2008c16a872d0ea5067e985836f14a9063e4db8a50825715348db81b502324adc0cf8421238d040e2a6811d095e06cc22792b723450106047854d008217e43a190750a9a024e2fc874322420b141964041811e153404981f903da01042f888190e861f6434e40418082023c2a6874301261a7c2a68697070e31ca020c103204a024c09581f5011e063c08188c90d0e1fa43f887c30f4e01040ea82eb03ce09ec171c4152226421213dc3b503ba219c22941d58f5a44cc1754041812607b40fc808f03ea04ac081818f0cfe149446481430d0e1fa43d6827b01861bb43f786b70f8606a4227844d0892102c1fa802d072611546ab86a103aa17f44108caf00820a244dd898b0c4a27141b580d90e22445a144c7c306de0a4488b8094808335e47188d470082379a13dc18f0182235c144827b03460b94160c0c108420b8a13dc27b031e030414488d721060b0417182e588a60ed42cd9133043e025468489c485c73e4c35042c1889e102a13dc47d0d41040e047812b031e1a4404981f903ea07b42c88387107a))) (q (q (ReplayFast.packedGroup 6 0x1d6497d91f70dea03a49938ead057e0632033c02f1be2051c20280671a8201241ff80631bda006497d80f51be613ac75a827e803300946d881a11b3a37ac1ca806103ca343401f807d025623e410185431bea35ac8e480f10031019e6f9802f1be210146f580251b62000c084814d098635ac0e98e9700ce15342a081a51b3a01dc6f7887b10de3bf203bc1e51a1a10d457f85291be9019e0178df1028e04246f9814d1ad607940db80fd25624ad403b806709620ffc89241e5805e37c40f2844d004a36c40d68c370d2d07960178df1004a36c40d48d4103ca33040ac8df307fa37b42018deb072a37dc0a58d6b0506068c6ce82e703a600d403f80ed1bc603441f58f7d20ae0acc418883683cb08dc0128db1035200bc6f881470006101495e84091d2e37cc6fb8de30e26127c0f284770c3e37e211bc0251b6206a40d681a3005e37c461b8eaf05c609b2017c2371bda1184030802f004a36c40d481a3035a35046ce82c719820b9c1538deb072a0ba2175c47b1bdd0ba601a85d285cf07246fa42a79982034c61b869700063f342278dc30e120a9c6f193031bb90b1e0178025046e055e6d88ded08c201840d181ad035209b46f180d91a8236740768c3705c610bc6fa81c902ad0afe2948dee84a737b48dc83e31bde11bc41b4237805e00946d88003028e09c420081a91a8237cc0a68d6b0346367403f83fb1d2e37ac2618df703fa3ad413e83ed1f7e37d41598de308c607242ae8623116a0baa09accc100660e8c1d08def0ce237b2025c0f5078500be6f1827104da012c6b580251b6200bc6f584071be605346a083fb1bda118403081471bee188c0318d0d034236740e282531bba083409a91f7046e33ac21787e1029108de03184cf0b3e4cec19b81e50a3e368c14541e592e23ad4183404b805e37ac13881471bc637dc311826d004a36c42038df30096018c23f813b03ca16842cf823126760f342d180fd046e3ad484b828592e20c1a11bc3cb0a8e49b20f2cd0d028e00946d8802f1bd6018c1388df70276350401d81d307f637b42308de30c46052421781e5027e00a409a8fc283cb34340178deb1bc609c46fb862307f637b42308d4100760524217826d080e19c46f783a3235e4d320a4c0cd0e3a022209dc3fb080e150c2678da2805f37dc6868437019a378c311802f090a118c6fa402f8eee1b2c67e4025828e0094660802f1ad605440a48df31a8210042038049081237b46f58df1072a118403180d71bee04ec6ce80f103ca343421b846519fa019420e85610da614ac10ccde30ef63ac20f2c02f1ad6051c0a48d41004a330402481511be6101c6f584091be210046f6839500c6035c09d8d9d01e201fc23081bf00ba055c0c7c003085e02746fb8de304da188c17582a31179055e03f8df71bc609b431182eb090a0ae415a87771bd2377437a820d05463fbc766413b81ee049c0d384bd1a1a019621b85c4805f0094660802f1a82055c6f984071bd637d420484011be237b42aa81e50eb900be61b8147004a330403180f525f600bc0ee813b080e133c03291251fbe0e2209dc0f5028e0094660806325f623e4032cee5028100be2a5840107f6134c47c822714b100960ee814700d605540ad870b1a8237cc07a8df5004a00bc2708379027e4ad40c780bf1b3a3fc497c8deb1bde0ff4294841b1be100be03581dd02b637cc1418ded02aa350438580f5019e051c03183c31bd600e482a900c804b01ac0ee815b1be637d40e181551a821c2c07a80cf00b6051c0018c370cae194432a80251a1a01f4019813b06560bbc17882e71bd20f0c6f580651bda0a0c11b802f1b3a226c0eb92b524e20bb443d82190ed637c44028d0a805f033c017423785663ce479b900c843301f41428f8f051e37e404382c71e45019607a8c3709c24ad46ce83cf1bde0ea497c876b0b9a370c7c780651bb904ee0128d0d00d607740ad8df302aa350438580f5019e051c2108fdf25620de405e8ded050604ea0c1c063024d04ee6ce802f9bd200bc6f5805509a2049c18182e91b86019458c8ddc805f0e549bc83dc804b01ac0ee815b1be637d40e181551a821c2c07a80cf00b6051c01281db03ae367409d8379050637b403f8de9009a060c10c802f07260f7479b8f390572378a0c1cded1bba3bcc0c18015237504ee0eb8d9d00fe076c6f480bd009a37d40e182ef05e2200c09d8393046e0cec6ee82bf06b62b542948def075237b41418f12867747fc1424025809a1954328870b028e30dc210802506560bbc178833b09c237a40d383931bda0a0c6ce807f07ba3cdc0c18f391bba0b1c7c78df8894b016c0e1846319be3d0c7b941e58e020792232c437233633f21bac0611bd90cc62008dec841f3dcc66040e38bbe0d342f140e187f637b206dc46506e9000e0718df1016e02cc05a8df508c6000c2b08db101c21e8c6608d0d1bc6036c0718df1018a37dc4f58623218d036e00180db1bda02cc05a80b701c637c46fa85611b621e8c686855d1be610dc1fc8dea81b702cc05a80b701c637c46fa85611b621e8c686820f1bde0cc405980b5016e038c6f885611b621e8c6868de301b602cc05a80b701c637c42b08db10f4634340708cc10132145a107c0e31be215846d88de3016602d405b87a31a1a0384660820f1c3a11f67eb86cc841f02d406dc28f053e) (ReplayFast.packedGroup 6 0x1400c812f085e012c2218d0d004a37ac01f813319820ffc6f6802302c235ac05280c9201a36c43ae81a11d7603ea099d01b018e407a097c005009611cc011812f1b6204cc6f98eb504e20ffc0b8827d266a368a099c40904e104be002804b08e6000c24f81351a1a00640978df3081233043f1828f1bc60a7c14a8dc3066e3772097c0251bd6008c002812f09ea103c75a816109d6008c099412f87fa0ffc6f9812f198105362ca81d4826b00140258473186e01340d78cff0d2d04ce03d827c809700946f580230096058466080391bde00640998d0d2036031c21a901e8267012c0998df301ea0594011806320d104ce09a81331a1904d6011804b02c200946608deb1bde00641d64133804a37ac011804b02c233040d48db1025f29d46fa40778566030a025cdef00ee012c6f94077804a37ac002801908120ff46608ded08ce3372025cd6b1bde00946f580050032012c1ff8ded23721d643ae86cb1d761d946ce81a1034e36c4686803f019246aa025cd6b1bde012c660406799820064039404b804a37ac01c8019075a34340d481a71b623674774824a804b001400c840507ee33046f680251ad61d1c6f78077237234343ae8ebb034e03ea012c0050e8e008c00280251b620fdc6f68def080a33042018df31bea4c548c7402581ea01540af8182800b37d40128df31be2008c0028d6b02c23304033804b1b61019e01180051ad6058407a80251be637c42ae80671bd6015400c8c37035206840d5815f1e0e150c6868d9d2146049c8158135046a25a41ec86970a5211146f7404b83863b82002cdf1004a37cc00c81cd009633040ba86e7029a04bc6d880050265012e0128df3025237c42ae80671bd600641fd8ded09d6012c4ae81711b6105d600c8174829b00643738765029905d60698fd480cf00946f98df1004637d40338db102ea35ac0b08a75198105d606b84630aba05d46ce80f10eb505d60d384651a19019e033814d83423672033cdf5004a37cc6f880671ad6118c2ae801903921d940a686ef1bda1e7c2a985270a522c446f74067804605840338cc082c303d40248161030500966f8802502ea05e40b28db1198235ac0f28ded07f237ac6fa801924421b0c38080d70ac246420f2c02502ea36c40b28d6b02f2330426a8df0822f330400c8fd2804b37c40118019022e36c40128cc1080237b403192fb01ea35ac0258df4829b338c2aa411d81ae00648c884650e0634343bd818f0905012e06b856105ca1bf48c840258032012c6f5806b1b6232cc68681a71b3a06f4012404b9b6204746b58063009504762038cc101ae006445141179be204746f5840707f237c466080d31bda00640d48d0d0066406c35e86bf0d960224867842f1bde0e8c8a88117009600bc6b5411d80ce33042008ded1bee0e5423081a91a1a00fc21b8cfd0292046c366832f0e9e0e62033c019035232cc686402580323a046604023823a00946fb802300323ad40a64025804643cc012806703ca0f346fb8df31be200641138411104a08349048def086634340d48db10ac625b44b785d912e5089e08c802321e6009403381e5078a0f3402a8df71be637c425e801907f616346f6820d044e37bc8e8842a844f00648dc84330eba34343c581a90a02158c6d8420d929225342ec894a83cb37cc6f880191bd620ac20584f11bde10c44a3812b8aba37d2033cdf7004637cc0128df1003230dc2a4873f201e0f2437c84d90c9e1d046f5868d00c6217c48c80671b8608346f18ddd0c460a5468681a91b62405c7f940678b26209c1444023897a00946f884cd09a237ac2848067085e008c66084011bee37b42aa811b9e6e1de46f180d90c461b7206dc0db26b625ea06dc5d90235008e00c8c3701a600e491086bf0d8e1d343bd802307760f046f68393072e37bc6fb92f901b6164c6fc8dc31a62170c3b54067804a37c403380190a3614744a6803d1bed019e2688deb00ce37b42308061086e34340d4804d1b62069c6ce807f037a04ac0c78cc0825706f400c8e8080cf146c28e84d11bd637dc0338437086234346f784f1034e3a8a033c019007a2532012c11d0256019c6f7822703ca20ac012801912c6256a113cdeb072e12f400c924b035e343401f843507761d2c3aa87570d8e46e480d8ded07fe33020f2c067004a147428d8df71bde006401e894d1302105c952896a80cf019c6f980191bee146c284851d029b00f44b34067804a11cc09584bd09ea20ac212833909e20e4c2698ded003206ac033412b8e8e101466083f71bda13446f984bd1bde37d41ce8019097e01dc6d881a91a1903ee3b28d9c80ef4d9c80d4025823a0092033cdb1097e37d2012c42f004a36c403383c9003230dc6f5870d0c9e194c25480fb044e05046b58077198201241ff830d1bee1a342e88961135e259a03bcdf3085e12f401c824b0d7a1afc373874d077600543ef4067897a10242688cc11bd6033c01c801907fa01bc6f686bf0e9a008a012c42f097a00641e4900f1bd6150c6b5802508120ff46608ded0072008c3a5802f85ca37d2012c48900061cfc327885c803309c40178df1081237cc0178df1080a37ac00c8d410986019c6fa855b07fe37dc6f691c90eba1e2c01e84fe803300bc6f880251b62019c6fa856d028e10146f5804903420ffc24880631b3a37b40e491c90032)) (q (ReplayFast.packedGroup 6 0x35c00c8df5038615840f1800d1bd6002c00c86ff1e8648846608331001a37ac03286fe8027000c6d880cb0015000e0028d41001a37ac021800b000630dc0098d0d002e11cc221856f07fa127c6f684091bee01746fc802f2715017631592ce805f330400c9356802f37c400b8270804703646f14017802634340068deb0016011c2008ded1bee01842aa84610236068c6ce807f05ce063a009c00b0026102400a4013802602140068deb0016006466080c7002e37d409d8ebb0d863daa00bccc1001a37ac00280191bda0ecc08e86bc80270014005800d1a82004c00a8409198237ac0218019026610bc0974013801a37ac00580051a82006400b8d6b01d637d4011802f1bda0a0c009402f87fa002a011c00b002e35ac6fa81cd000a3504075805d00fa00346f580430032000c6f880cd0046118c6f68479110a100415987d500cd008e2308013a3621bbc3b0900c801b003468680130029005e07e816a8027100c005400d8746002c0028d41003204c42238051001a330401a84031be2034c03786bf1dfe004c1ec84bd0a3a044c07580ed1ad64ad46ce40138006111c38485890026111c0cb9216801b101c005c00d002e002c1fd8dea8017005c0058d9d1bea07240028d4101da37cc00c8ff70dc21bcc0c685271621005e6fa8df31bda0a0c00680051a82002c6ce80ed0046343400c802f1bd604c422384051be215741c185271bee336c41b85cf12c2491c5a2400d9bea105466080e101a2378a005cdf502be37c40118d0d1be610540028d41003215740d18db10386032406b81e30dfe1bf438186e90f121dec4de8d6b03ae002c6f584470ff2109c23c83750221002e06b855d0032070c0f187030ef61bfc3c486e50dfa10540028d4100061b543fc800b001a044403b801682bf008c6868df5088611cc6f981a31b62109c064c55f000a350400c839307460ea46f58ded09861a9a011c0c91b62008c6fa40c9882a03240af8df4819303241ff8014819337b46f980051a82006400a84051bd6130c0648d6b02ce37d48e487591dfe34546ce8ee5256103266f680051a8237d44de8ebd2391008e20a815f1be6006406481c30abe00540f184050dfe37ac79b91c90045057e66080c701c303846f741118f2e1d5c231855d1bde006423c847b1bda37e430e93ab0b6a3be428186050d0615441cf8d071db1038607080dd998237cc6f880051a82006401a806f0d8e1dec2ae846301b903860028d41198200d400c811100de1af43ab874701c104460028d41006a0064217844302663432070cdeb239248246f6401584e200146a0801501d635ac0768d9d01d2075c03d8ee5027900560028d410076006400a8cc10222406a00ac01507f637c40af80e1002a0e8c0b2842f02e237dc0ba861d03a105d66f88ded08c203340028d410076006424387790eee1b94365900282e304ac6f941659be237b4230815f1be603340028d4100760224369877b0256120a070c015003200146a0803b1be237bc2198133198219c4070415f82be33046f880cd000a350401d808500320ecc088c1110fc5057e20380159be237ac00c8cb3198200146a080151be60cc467e86cd00cb3cdc2aa401599fa1b3437280cd09863fdc00a8064827700146a0801909c2481c6b5413182620fe409d4131800a46bc0018051088e0e8c1ec8709026217dc0cb823310c2169209dcded00a2111c0018709074600146a08019080e100c2848cc11be237dc1ec803501a611842c4806f00261af43ab819704a504d675d91b11be904be0028d411b3a330406380ed0032000c6f58cb306ee37c46f9847307fa15bc24f8ded072a406c6fb86bd0eae1bcc85a82e71bf2063431585272455044635f8eff06de0442065c0cb08123302065c12f0d861c0400c8449019504be0028ce11a8104763ab82832019032e6f180d503c100be8e4899d1fed00969108f8505e9008e1ff8dec802300e41254005800a156c00c80111a1a01340d481a71b62367403f81bd005e37ac0658df101ae078c37f8f43244233040118df3080200946f68d6b00c2118408e40cb805e37ac0088d0d035236c40d38d9d037a00142ad80190196330401c80cf2341032e1ff8ded005e37ac0088d0d035236c40d38d9d037a00142ad80191bc603540f186ff1e6e1152017c0111a1a06a46d881a71b3a06f4002802f07ee032c07dc4051981032e2ad8019019e078c37f87011e86032c7b78dc281973d3c1518de31bba0a0c533402f802234340d48db1034e36740de80050ab600646f880d703c61bfc7a1820f002234340d48005080e15da008c0050ab60044660802f1b62031c00c901b0d8637d43808ee28097100c6f9402f83fa0012008c02f1bd6001400c804b019637c407d8db103ee06846ce83fb1bee37b4230812f1ad6071407880111d7e37841598671106e0bac0fd412f80c604ea07dc0cb000a00bc6f5840703ba15da065c02f080a37aa025c0cd080a37c2017c02f0196378a017c0050ab6008c6f9804b1ad600bc20484011be237b42308464805f156c00c8cc1196637c42b78db1005e4642025c0231be600142ad80191bea00946608cb31be215bc6d881c3094100be37f8f432035009628c816080472884002c019004600140128deb009604bc21784431a1a00fc0998cc107fe05846f68d6b01f6022401786c881f7) (ReplayFast.packedGroup 6 0x13d403189d5119e142c1aa80151026043447441e386d60db440e41e180c621c20eac06303aa21c43eb836b11410756031809f0cb641aa0e8c36d143107261ae82de823b084428484a9023907161fd840725b1060e1a58327030506f62c3824483570dac17f80a7021a01920aec15d0215066e04789528327185c89c418f979e1a5a0c6c80f06c5061652c804b0cb1060e65d815b1ac505e61da8438826b0dac09a417183ea06120b3c2ab1eb209ba099ca2100b304cc031867f029a0164351816701f20dbc11d8e3c82cf294c1b78e3c80b3023c1a1805882672cd402cc05902e213d484d806309ea19fc413927302660dbc11d891880b3288433f817900c649cc047817109ea059c19e90af042601620bcc91900c617ba0b8c17102eb0d3477841718cfe018c1628d4f04760dbc96f416786d612ca0b2c36b149d049606d810900c6005c086803d024a05942a589e916bd05961f281250a9627a40afc5d716a504967728125166e023c2ed8b2e81b7036c4be897502af17741f2413b856a081c8694135826a01942898938826b42a4032c94300ca250c031801906de090c481413399b203e2098c5470f0d04be0198132819b0334867404b81fe012a095c02314fd04761268fc0823719744414117a71e0d3a083d21907c216242fb894f10fe045c0838786822f253c1f0921908ee20f2083c477071e066c0d688e481f7160488140c193aa29ac0838a6901f6090c53180c1011d041e04a8ee501f6041c531811714d605b438d84c514c9045e07d810714c6044638d823b0689041e526808f1dbe29aa07dc10b03cd03b696082ab0d2a0d7c87d40dd81ba2b8c772806303ce1904121835315d103761a68ae92152144c56b40c186821c4a05fc911133204344e9402583fa4b3424c802510d102c66678ccb198e334465a8cc5198633bc236807d020d009606e80b1018202dc05f81fd259a122c23b802481bb037443c8193139e3d4a06ec53b25ea14dc39a84b71d3a343a06bc47b2549032e77b8a7e8193146c28c85091696032c06b80c90a36018c28484f501ba152c3f6865f22f22c1c5a98b5d20ea19cc1f28b5f0bae24da06ec5090a362b741b580dc81af018c06b80dc81c3042c10e40dd8a12146c52b40d783ba142428d88471f3d032e06585190215032e28d806304390326108851b00c61464478821c81470dbc48840a18142244203bc51d0a3601dc284896680ef147403b80a30a122592033c36b00cd028e1a685090a3a4d8c4af40a186de019a03bc5190a1214744ae85090a3a13d405089450a9201da050c809101a00f434387ef102a1fc203bc51d0a12018c00c865f06de3adc484406780c60062032c34d1279006605189211d9e00640518920803301944938077125203e411d890101720062032c0a1007a019403380c90cce3b9448940c98d061fbc35b842880cf025433f89231a3e1f9414989011dca019a032c065044a245c48f8801007a104c34340a3869a028649480779dbe246a037c50b0d11019e494808f083e2482032cf1b1235017602e846908e239b202ece6b08d639d2025c31f0281010e4738980805f00bc29f85f10d2e1984460402f8be214fc34b853f1209009634d828d0c9e0af2011c025132e090c0114025a4b62952011c34d14e100661b68914802f25fc11040158e462cb47728015011e2c9200acb2d002a273420f801514a6273200ac063247d004e9588a590a6900367f489ea8017199401e8216800b058c35740039bea000c6f5801307ee37c400a8cc101a6005c06e4003800a350400a8cc1006a006431380051a82005c6f984c30032005466080031bde0e5c01a800d1b621d3477f83bb086a34340d1800b1fed005e00a8cc10026000c6f7801907fa0fe46f88df71bd6488410c86c6802b004c1fd80171be600546f880031bde00146a080191bd6010c1cb843109860eec3a8878b1bee00f40958504802f1004009401587fe004e0068db1000637bc0028d41003237b42338013002a005c2028deb081237cc80687591dfe3fdc77280e90e89005e66080051a8200d40018def1bda00649b440159be2008c0018def1bda46e43b086c7001a00546868df1000a350400c8f6902ae3302009cd6b000637bc6f691b9000a35040758019026a1d72008c043201a1d743b08ebb0d8e028494c400d9bea00346f8856101ae000c6f78469000a350400c80131bda00446f58043072e10c4012848319821de4200874f1eca37ca008c0131bda00346fa8df10ac2070c0028d4107f20fec6f980111981004e0068df51be2070c0018def00320e7400b8deb002637cc77c875d0e02400200bc0031bde0e746fa800d1be2158406b84690862120c3bc8f371df1004e0068df51be2158406b81c30032101c08b86ff03c500366fa81c3000637bc0028d410032004c6f58043002e003420483fd198237b4067806f1e860e92006cdf3000637bc04180131bd637d423481c3002e003466080051a82130c1cb801907fe12fc6f640178146005c66080051a82004c6f58043000637bc6fa8469003201bc35e86c30eae1e2c8068ded07fa37cc2af90c0802f000c6f780131bd60e5c6fa80051a8200641ff84091bda37246f94013809637d40e180051a82157c07d8011806a092c7a28d32801b016c06787d50021002e0768d9c8007000c6d880131be2)))) (q (q (q (ReplayFast.packedGroup 6 0x11b46c484691b1a365403580a5015a11741478651016604f46b081c9030e4be492b807f8a26145401e807e830f16b42e38d6d19c23c040c3413d806a0a3c09e81b38b5a171c6b68f81030d04f60be86551b2a4be41fc851316224824297936d026b04940d188fa8167195c1d48f34802711a4236846308e20a3c0098e511d0a39dc73783a9016613942738135036604f46ad41b3993e03d43b58dd90366196418f876d1c4506ce1478ed306ce389414c81a71a6904f62318c9f08d239dc2388e85014a00d409e8dbf03aa196476983671c4a03f495887c7061e3fac700413d806a02ac0aa806c826b118c72880ab026902ce23684631cde11a473b83a9193e11c47428e51014a02ac97c81b3272a16b42e185bd1cbe38040598135828e05a41db8dbe8167327c95a81851b5e0c3c1b982791c4a41fc6ec4013851e11b423181e3002639240b780b30c723d5495a81351b5502ce733816f08c611b4646845d09c6079c04b836724f603fc09e80b310b9079e1918f5483cb00e47f54135a5e623846aa8fd11b75004e0f1846908c6029405684e107f2004c7278e4307524be401c93950b5a000c03886bd1e32093c79982051c1a41fc6e8401387f213842348463014a02b422e816f026a16b42e185bd0b8e004c64b8e651bfa061401c830f1f11004e22e846308d204d42e384e102de2c44904853f002601ac40841e388d211b4231847108ba395473d8e7102de04d427083a9256a3cd4327865314b20c942e641db83b635cc14a829119f200ec6b441e183c235bc83f80a91aca0a7c67a41e1851e0a541488cf51aca00ee02781f6800b021468482951c2a20ac82986bd0de600ec67480f5000900ee2938c5122b2367c051814702d200ec6da41dba0fe4a720ebc28f1cd238d40eb8d2b053e0a546ea907f1c31075e14780a883ab0c7c07f8f5e83670c8c0ed83f304ed061e1278f33040a35c483f8d66826b13840b792f907ea325c015903506f1038e30d85ad01c500ee01d81c300d9028e95892b5063e44d2050c0fd03ae05bc10492b509c2316a04fc325012f05bc958408381b60a1418e81170bae0f92040cb490d41019e29f8fb880cb3bc45a940438086018c00c836f03c22442021c0a10086018c04d854d00fe105422c810303da006409a81870bf215341bd8743012e235c10d404380fe105402180671126019203fc07f1306018c00c836b112a019203fc981010609d4050807f12b225cc031801901021f143e487af0ee60dac032809f050240144bd80a30f9a2532051c54d0bf20cb48a0821f03da16641da845a813f01fc4b9808520de4d92040c98120ca49e4040897a8107028438d806300320dac0328959130225ec2bf837b19e60d9432881890d3a17f4914819912d501fe041809f014604244bd81fd0a8e01fc4a6898112b20ee40d98085036a06240ea896b09923b6c94541d580fe018c05191f712ce39e490988788367028c03f806323ee0a6c4bd894d12b20ee408481fd0ab606cc256906925f6049c6818cb1006207a20d9c94d12d6010c79f84c8814726044bd81fd0a8e01fc4a6904f036602140c480a303c225640f1896b008607520f1c1fd12ce143c17d41e1823a259a0eac3b921264a2a051c06300320dac4d0806480ff018c00c807f065a028a03fc0a100fe04240ea809b209d07560318019026a07543d5878d129a01fc08480a11302151c0fe904f036645ac154818912d640dc945895880ff087c031801900ce019403f81d50f6a1ce40fe8eeb23e624ca03fc0a100c615140fe807e83ab020c4bd8981043e25348e68959013f01dc84d408382620282040c16d07c901fe3f6809b228101f60ea807d06120754333807f1dca018c422407f83aa199424e866706d63b943df887480fb1fa43e1820d00fa169c03f80630102081c0ea81f3011d02060f2809f211501fe3f4878f03aa01fc04180630102078c906808f03c2236a040c7e90f1e1f0c03181d50102079c047408180fe020446d88f3202a229c74c863d21f9079e3e19077241a079a0f1c78f00fe020c10781e306d608420f1c78f111a0dac107407d80c6078c3f487c30ede075403e8243017101f6436883b0bee020c03e808114a622b447e843d0bda0ed42c091270939078e3f480630426078c031882306de2122109c5f700c61e3c03f8083206e1e4c107836b111a08468318890841f01fc041820e841b3b943f4821103aa023c47981d5011e083414787e9042220fc32e913f0fd21dbc041807d11d641bc52988aa84231f0c71d420d83aa023c3f487c30102083493c87fd093a17f4108883506da19cc8f1889684231f0c0409279093a451c0ea80f9043e018c3e187fd0bfa020493c849d04222074339836b0d3a0dec41142118f861ff43b78721010601f404082a10c420dbc21d884c841b083441c420f90a6418c42d420d86de0f4a103c7c320ee079a0fbc4432129079e359889c83cb225c1b5886283c3418c45d41d583aa20b4031887103c20dac1bd88a083c33d4c0eac1d503ca079c0fb881b03c2498c45041e183aa07940f3836b03c107de0f281d503ce238c0318871013e07dc81b88c683ef043427c88e883cf018c29181e703ee42a428d8513116507de0fb90a90a2621620fbc08300fe418c3c887812152267c289880c83cf42a428988ca83cb075447788d92152) (ReplayFast.packedGroup 6 0x18c1188ee51e0a027417c839304d2098c2c5811b010201041c38699018a22049528ea32412069c05880390cde01c2040c02501020e3c07281a10a72103205ec1150cba41ac2d09248813b12f4121865d0b220094767906b12a20f5c07c809d0b420c6401e84ad1e0a0e4c7088e451a4a00fc1df87530e5a29bc717404186820dec41e81970a820e1c1a882cb0702064c1bf808f0cfe018c27a80bd0082035c952841508463d2c01e86870fd21f0c07e8f05058903f60b280ef95de2bac8918aec817b0df40128525107a45341d340a3a46a0e6c01c80730d7a028c2c18976817303041ed89b4816b07fc0c9407d80fa2292059c07d07a102b603e819c815701f409c40a980fa1c3a052c07d1b65028e03e86a4813f01f436f409780fa1d8a01dc07d1e7100be03e82d8801b0034638402b805600bc01d872316d500ee015802f00761c8c2f9806313cd00ee015802f0e464d443678b40805f00bc01d8063020e02e401681c080db00cc421403b80c62254772808f14b60dac56f402f9dca023c5b3806314be0dbc12189e4805700bc015803a809702d405b87fe805700ac025824306d60d3456f406b8ca233cc405867306f622da025d075241a023c32886750ce633cc099827504862d946788b62807700ac3918b6900762b841bd890d02ba483455682e120ea193c32886630cea19cc67983e504ea160493c87c50f760e14064812280770dac015402f80562684016c36f13bd00ae391806314c200ac1a68a5a80573b940318a611d9e018c516803d140e199c34187ef0d6e00ac06083db0cea292a015c0630056263403181fd108e141a015c0631dca090c0478a5a8027004c14c829f1891004e60f8295184100360f58bce800b004c035802b000a11b422e846900960ff401d816f001a193c19484e3012e08fc0a0400d88da1174234804b07fa0a3c01d802d015200bc0b7800d05a2027c1928367030a137493d80ff042a16fc7a48364801b1174236846900960ff401d828f005a02a4017816f001a079c0c2927b01fe0d22027c619016a2172006c46d08ba11a402583fd051e00ec01680a913fa1d1c0528367012e0c3c036804f001a3812036cd1303ca349a027c45d08da11a402588a9085e0ff4147802d0e8e029401982951c26407c829402f9772313414a8c5a805b0ff476982cd1d4e0a1c765802d085a343c017804f23a500ee1478e2b007641fc05489a31b9d013e09a85d0807738ac1478e0b230a0a4401d8dce8097012c1fe8e46809705bc1fe8e33009603a407f810101fa03d46d48d53009e0ca427188e11fa236e2027cc8b051e19647698e17052a34a406f8f4f1f8e398c72d901308a61bda025c3fd1c66322c0b7828f1e92396c03680a3009e4ad4025816b028236a46dc830f064a0ca46fd8fc906e6354c70b86af1da6374c32c829f097634a40d78536809f0ff47198c8b09ba138c0558e17052a0a446948dd3009e03ba055c16f1e9201741c740a387fa0a3c284816f1e92396c64592b5009605ac0a08da91b720c3c19283291bf63f241b98d531c2e133492a406d82de3d2403685091eaa0502036c3fd051e01b426e84e30146385c76984030489028e0108c8b051e0a541488d291ba63d3c0de812c80db0084016816f1e92396c95a816b028236a46dc830f064a37ec7e483731aa6385c09391d907190016234828f000a326471c806d1a5e037c0558fc71ab239748ed8dbd00ba387c1488dd7265a06b405140ab851e01b46978c99009a06bc84a80a3889a1a5a036c28f053e0a546eb907f1c3d01760e98850800b11b423481d7015601746308c710c8e0a3c58880a90e8e2efc14f800520fe30b202ec46d08d2075c22e805d24124be4273849510b90176588828f015211741d480ab0b7a170c02e86571e6a02b468b8351014501763a392090b7a4db42e1842f16221e6c14780a90cb204042728531092a3f1c02e83631d4d01761478d171a12017403f813f03a606c202ec14702d2058c3cc806d025e3412015c47108da004c035846900ba0a3c054802b01660ff47148d37052a3902059c01300d600ac147847108da11a402e80a91a5a386c14a8e36805711c4236813d08ba11c4236846900ba02cc14781451c9a39cc0c3802d00560ec414380bd0411061e238846d015234b401980a500e21afc365845d084e10bc04441458e8e0a3c054920907564be422084e70636042c52e405d9cfa0ff402e40b3851e04d4059813d99520ff464a41358c9e19e433d90b31e6a00b40158287017a0512059c28f1d9635241478ecb026a02cc52e413587520ec42ea40b3a0f610b2035c01308da11c40358d9b07fa362a035c01308d2361c009846d00d635d414781e080d7004c035828f07fa076c6bc40ad859a4cfa03fc6af060a3fe2009c46908da118c23880a5015a117414780131af6364c6c68d971b1201fc69c80b3036600e41fc8d82816705ec1d48bf5051e4be41fc84df09b6142428980b3244a3c9c3b583011ace41a467b829f1aed02ce6c18d9517ea3b4c454836723ce35c401e80f70ed6359c9948593033208f203fc46308e2365c2368d8908d236346ca8bf5014a02b422e828f006a02cc03f8d6102fa06cc1d492f907f23c9c28988a906ce479c29f81350d6216740d186ac80ff36346ca8155030e4be4284807e8167042423184711b2e)) (q (ReplayFast.packedGroup 6 0x1a4349865d0cbe1a440169293174a319401c80d1014e0c541318c45056e4144362872d06a23c7c03f40b186a201a2053c02d07fa07ac653402d80d21a4c3488ba5081e31946438c9300720e540588315014e2fec0b78263005a1afc828402d98ca034464986930cbe1984622882f195a02d46298feb0d520c3c0748f5f005902d632d805d0016306c0aa804281633194068865d0cbe098c0bd807f188a1abc147905101d21afc35486cb18a6021c1518bc0814f324c0a58c6501a23da435e82e51955027632386450a59024e5e6830f064a02045e5406b8cba197c1d1843f07b101a60358b9518d209c463983f718d601a42d685af18ea024623b808585a21862034cc6907ee31ac62a80d10d26197432f86910cc201a49a683a318da0bcc987818f0ec247dc363814700e901a662a80d118d210fc03490f718d9020615b931f20a101f6322811e80d70604349865d0cbe1a443308c55172a31d415d803904e231cc105861f20a64bac35e828f0eae0a940cf938b176a063c635829508ea0ff46258c710592130c0ac881712ad01a6634844b1769019e01c80371849012e3518b5280830dbc4fb402da5624402012c16d0e3608e41f240238ce619d4335800b07ca012c033802302be2d7a011c02d00460094020866b0cee002c0258675070a198c0358043021a2d745a980690b2e115c583406b804619dc33a820080d32aac5ae8b5313b62782033cf4100450106335800b0081012e01188f50cd619d45af804b1d36008a025c067004619ac025813113f5012e3358023004a019c33a83850ce60f9403186770cc601a4025899880d31604012806905c21f6c3e08fb7224501a609889a880cf008c012866b0cea0e1433983e511ea018c33b86630ca20dbc5098a61019602542c08e9b1472105c0c888f703122c54513404b8c9a4cea016c66b0cea002c59040238016012c011866b0cea23b47cf4023809619ac33983e5005a19dc33a8663070a008c5908aab05c2018c03391110b022d72033cb07076a0ee45a98f1101c1008e3358675009619cc1f2802d0cee198c0118067070a2c845558b4105c23b1432191110efa1e541da84c7021215ac94040678afa16045bf40238c9a008a025c66b0083018c33a8a56805b19ac33a827d00f619dc27a835102e1009e0fa81fd0e46002c016925b004d00b692d87230016010c9a2837b03ba149413f8ee50d42222493087bf11c217f4428810b112a06840d2828f0f0e00b40928b4b160e01a45af402d9a76351c6a88d5b1aba0ae403e4027918a0324292400b8082090c0208ecf0015008e2fa90a08017010401680230702002c07c8027048204148fe40239ea6002e0ca800b0d36010407c802d04620904033837d00960e0410f8023129e2062025c65d00c640dc2a587410b42167426b92252471008e01e806300961a1c3f487ef0d6e01ac05c802280d71ccc33f81ab05c22612033c00b0d3d012e112836b03bd00b683a800b8096010401680f9001623d433980270a8e243479083e7020a019a025c1fd001500b60208e9b001719d4020800b26c619dc339802700c6042c4c28f3d014e00b40e8898a805b00f4016836b05c20dbc251918d1371002e33980631e7a0104767800a808318b40208ee5011e018c02589d880cf06d48a281b88097012c013806b01021a7c59f806703f220f2033cb3f06fe030c048886b0d2a019c9604081a0ea01ae025808106f6225446b806a81033b940318675011e29f2033c37f167e3c54877883c80973b94020804b010207d403381f903ba00f404780270d3e027432286750ce61a1c75487e90fe21f0c3d3808516c22dc45858b6f07aa2db2042cb5126fa2c0a040c38f00973b94020804b03ea019c01e806306f607e40ee808f004e027434387f10f4e020404981651f820fa41b580c10616008a040c0631dca023c08e8a7c80cf04cc08e819a80970dec0208ee5011e009c031804b016e019c042809b013a00f405888af1f82381c2fe86830fd21fbc3b786b701020dac30140b19f2e04cc34287e90ede29ec040409d903218ca040c0810181024e5448a1f15be2b3c49e86671dcd020652d8023012a3cc451840779e2a4422033c02706f621ac34a837b06fe3c5c884404b804e20f41c8809101ce09a4076404190f20104033802703fa211c025848d10d1019e1c08f5280833b9404780631ea60dec4c8402780821f5c03380271dca023c01e80770c9e191433186750ce604cc34087e90f8615048e39243082a0dac077407780821f5c0338077007a3b9404780270d3e1a6c2fe8541010217f401e80250d8211ec82286111c0e04cc34087ef06d61ae2040c541011e1f5c0138025107a07e4048939302120dac06e8a891586199c17086830fd21fbc39986b705fe0fc410f899515dd010603387d7008201de29f809280833b940478063004e293c02085150831019e3eb80271dca023c0318990804f019c013824300ee1c9405a407780ce03e403b8231004e01ec1a8835880ef0d0c013c0770cba41ac2d080270cfe15040128ecf008214949288241046212e401291c7241208ba033c65d00cd01de32e806701f1009e160853d0f0e0094085853d0cba009c98c882a804f009c1d740419dca0e9a013c0bd09564a9c284802700ee0464767853d0f0e1344959803d221e4d8c25e865d0b22) (ReplayFast.packedGroup 6 0xaec0288263009e22c42d687b90f7a1d5c36380711fce00240208c3307be171c6134051808a0aec2d6802d0042097c637805118ea1ee43de85c70eae1b1c63593b500120f7a022c5ad005a008412f804480a316b4027404591620114027c5e3011e177a022c7a91efd0106615826318dd00b60108b9f0c4616b4016800b174200845cf86230cba196c34886610bc62e043dc8757172a098c5c680bd140a0fe41588b9b25ca4c3c5ce402d80421a4c32d865f09ea20942b88d1c80431974016804f016e01442078021172602f413780410cda0fbc5d3861f16a10106016804f00a200845c980bd04de197432d803d1702187c0488ba6804302dc0278051081e00b4022865d0cb6197c0208c61184231642c980730d8a1e74139826f00d20084307835101050086610859308ea197432d865f0d224be41fa804b18ba0084248849922fe2ecc02a938c80d3103c349865d0cb6197c2d683ef04ba1784025878503e23bc2020c02d04de00b4028804501a2013c03886c50f3a02dc02085ad0cda01a430f8c331912164c01e85e080d316b42f185df04be023a020c04f005a196c32e8661002e1a4402a800b055a010202cc5d702ad01567728e8a80a302dc0288747193202dc0288ba118c200b4616803720a21af43ab83f7191e02b4027839d0fea42d42d68091195101461fb805900a201a402a80cf01263032034c02d00d60fdc05b865d0cbe01a47e1805100b2034403e803720a216dc3618701188e06a4608918f192101f606883f70cbe198461385b7006a2f2488581a9028e302403a86c30e02463c617406b80a2016401683f700ce01540358067006e414435f86cb0b6e3f145dc4055805a0152034c05100b200b402783f7015a01f421784890896019c034805598b60154610406980ce01a4035cc27175a00cc2db4069806e414435f86cb1a222ee43fa85ad0b5e18645e1405180b200b4028842f087e112c6148c5d00d22eea028c059005a013c1fb80ad00fa197432f806b01be4b940288c8b185231741ec803720a20e4c35e86c30eae1c0485a8c9d08ee127c061855b03f606ec6998c1280d7016401683f7015a01f4033806b185231745dd8fe71ec23f12035c6930cba197c1d1806a80b30fdc056807d0d26197432f8059173a0e8c972843f00d701ac14d8771105206e203ec6470c8a0b442e5807c80b3021405b83f700b21a4c05c80df093e07ec2b940b987ee2e6c0168b8d17262e1423e8fc4810b0fdc5cd839d016e01640168b8d172602b4027842f08962e1468886cd1e6e42d49878ba70b5a021205bc02d0d2202b40588477016e0ac415680df017102f65c68593173102e6322869f101e3d6205bc0ad1d9602c4322869f10fa0ff4056809108ee17f4124802d04be02dc06f885c816f191434f800b0d261974323864b0cb6192405a89fb135227c405b873d0f86421420a81b9036a268472587ea816f196c00586450d3e0dc41898129236a278205ac01317662eb41488bb08163191434d407d84ae096c03e40ad805a09ba027c04f174a00b4201804518ca414435e875707fa324c2018c87072a32ac23683dc809f191459f804e80ab00dc2db404f994e2e94016804f00aa3194618840f1926034401b80710d7a1d5c9878747193501560278ba5010200b41fb8c651862011406880710d7a1afc3738f190d964d7462280ad18a63ec45228055195a179464d40ad859e30c463280ad01be3f145e040ada04e1ecc3b48bfb03061d94603405598ca3de49c0842f1a222f02027c02d00aa0fdc0228ba518ca034403886bf0e0e1af438a85ad010230c463288d504de3a2c37d8c5304060a440274055974a00b4349869118ca30c42078c9301a200dc0f585b7062a326c02a806a80b32e8432386450c96196c3248473091212345ce84e91c9601647db407380e2092c0398067181a05640d48bcc813311b4056409381a2019c0d481eb17990206322869e80d30264688406781a2031c5d9404f845204ea022c067173201145c6402d80d200b413186450c8e0fdc2e8865b00160f940408477009d020661e9388805b02c4034802d0102191c322865b01262e6c13185d1014f029c5c740938126320432386450cb6098c2e88c3b014f002c04ec5b307c9024e349865d0cb6197c330809d04c6049400b800b07ca028c357807f01ee0a3c49d809281472f542d98bca8127192c32d83e5187a11dc0c6809318b616cc61a40938cba196c06890530d8a1cb416e85d723850206049802d00d2197432f83fd1742318464180d120a61b14396808117b2098c03f8c41051e0adc16a408198c2414c35f8eff0072016c32e865b0cc204942d683ef01022fdc0a580eb008600640898ee5069a1304051892e8103318434982630bd631041878080812700b403484f5081e02d40498b99270a2e4c32e865f04c61abc03f8b8f01ea0a3c15b8b8902a22e2c0d492031709024e05a865d0cbe054c04982630d5e01fc07a828f17d62f9c15b80a6812702d40ad815902a6197432d865f17a62f145e3803904c60e1c0e98bcb016e02e414588e102be024a05cc1d3016e1974325865b0cbe19841f78083002e283c1f284910b622c345ef836b077201741b08af0816f3b9442a83ef028502d632e865b0cbe036c02183ef02e9029e053872b1e8601d4829815317dd029e06882d4805b))) (q (q (ReplayFast.packedGroup 6 0x445880130012006c00b803500e21b143968661003a188c60d8c4502aa0adc7968018803b196c60a8155005d005e00d8015000e008400088b10026197c3308017003a30545eb90cb01ea2fd40df814f076d0076349865d0cbe1a44330862318360c54865807f228203d41518bfb18a6053c2528caa8037005400080130012008400d8c3f003e2f5c00e81a918563e8c5de401f803e008400d865d0cb60494650401f8042002400d86470cb6197c38c81fd0a4a09f464f401d9162197432f807f03520a3c00f8bbc8037004c0038623002a008400088b100121a4c3488c4500361af44f58071178200d40d4831480370adc02d8cab08c602ac683809718fe301c0e691bf17f500560048270800f00541c880150cb619840958021000222c400980090cba197c00e82b706820d441c782db00360dc439582e11e863d1c7f38071000e00d401c935923e619a4398873b062e3dd46048bc7181e47dc03f8103269900764588c3f18160d4400e80710d8e1dec3fc8c42803b197432f8661006200d401c8033006e2f2c61d8baf183a049c0d3807f164e3f0a00ac021000222c400980090cba196c330801506820e1c00d8045051e007461c82b905b61cac7a189eb00e200d401f401d8cba198415b82db0e563d0c7a38fe713d601c4003803500822f245e8801d06223d7c5e240459162016c16e872b0e4e3d0c7a389eb00e2001c01a803f056e01045eb8bd101562f6a020cf0703522eac0e38bb6807f2ebc0d48bca803f00cc7ce4015804200044588013001209ac00182b7002a051c7fd40158cb6198409586930d2200540c7803506de210a00ac65d0cbe19840298127003a06a4147806d1769000600a8b87003e00045cc801300122e3c15b805f00422e7c5d1846301522e2c0d48b85086e00fc0a44015803e0054005934e802b00540228040802b00045cc80211742130c5d08b9f0cbe2e8c6f2855d002901160be8b948083007c0098009171e0adc02f8021173e2e2c0548ba2805b197432d865f0cc20bf4518800b12a9007e0098021003e2e7a000c021173e004c000801f8c462e92000c013002e015c00f8b85005a00245c782b700422e7c06c865d0cbe0b5c39486cb008208b4000842f08663f0c43b8b9c80031a4400f8021173e004c06c8017170a015c0168009171e0adc16b87290d961cbc3bd8041055e497c0458d1b08be00045d38b9d0b5a474a020c6610cba197c974842f011900b632e828f052a091c5c8401f974a007c0108b9f25ca2e7422f8017002600245c782b701b2197432f862324be0b5c217872b269a3cdc1d08b9b0b664c3a00fc01700ae004c32e828f048e0a4c5c84017801209ba009c02118be2e4c45880170d861c040048c35005a004c62a801f0cb600be0058042803f05ec0b1817318c22fac6c88c0c8027008462f8b93001230d4458802d005e2ecc00b86bf0d963d0c349865d0cbe06dc3f18cb3025e03341478c59085e31741d1801f269a318c0098463014a42c462b402f8042317c5c98009186a22c4017835118a900be0168bcd002e1af43738f4300b600bc5f5876520962ff40d18c0c805f31545e68041005e07ac630404198aa0104990402d802e1afc36586bd00b631540168bcd02aa3034020c38718ae0b0c0558c62805f191c8df80a118ae11840528c62805b051c32e865f0cc247dc0168bb3006633f40448c59085e0a6a016c1470cbe198483481a901ea30340a78bea802f197432f8661066631647f389eb00e23dc46108bb3006a051c5e68c5500fe47dc04d829a80130024010801718be00b4020802f05220134627402f8042002400b8ca1005a098c348805100aa0ab2016c02118de005e0168009005e01140278017009b0d047454017816a01a400b83510cba196c32f866101b604945e481a9009a049c60480f5029e2f9200bcee5007a196c32e8661002e088c5c086230c3a319c168826100520d4432e865b0cbe19840929069179901a66328c310522314a027c045005e008401688b100121a441a08e8b055a01446328c31009e314a028c65d0cb600f44fb4045805e008401688b100123b94745804518aa308c625804f9fce0ad4362872d1c41011601780091dca3a2c6118c550522312a017cee504c6082c0048358805b00b41318b94805b00245d2803d0cb619745c98021173e188c5c088ff0cc2005c06c869104e62e3405e8a0504460ac415692e51d162e7446a832508be2e5c5c482b9039600ba004c009174a0084027802d001216b43488ca100d232b42e38c93081a31cc1318044809f00b40048021009e01442e38ca1195a01a60348c3104c631ca034c0370c420aec14e92ea80a3008402788b104b200b400485ad0cba19846508c93245a103423085fd076a242c82b8c31006e414435e86bf0eae1c1c9878c9b25ca3b2c62980af1f624264115404f80122e92022c2b118624b9401b905119363ebc7cc402d98ca0026016800904c63152016c02d00122e4c0108c5f0b5a30849dc86c504be1e74027402d80122e4c0108c5f01a616b4348861d18ce171c62d840d005a098c61093b9006e1afc82c86cb18ba4b945d982b11d9602d4043402d98aa00262d68021005a002430f86231946171c0108c8d081a22c402080371fce416435f8c970d9611ec9728bbd1a2210bc9264009805a16b4010825f008a) (ReplayFast.packedGroup 6 0x1c1c0883d021a13e430380790066234201fc00f0041009635b87c100523b2402c8025000d00f6031806f023a0014013403b86ae003201ac0c1006a04aa01cc1ed04f5007e1b5801e801b018c01340018ce61a6c0068615000100ae2a0802a805b12c4015402582220092005c00b005900de07d87c90ee605e4788403589020072018c895006100ce10f816680631c8c031800b852e009a003c00b000d00960058024805b002c36c402980160f92013c00b043900860058adc803f002c52b401d801628e200dc00b144d00660058a48802f002c564401580162bf2009c00b15a5000600084268023002c031809515f600160048004801b14cc01540099ea621e424c848d1079001e0048007001a0016002800f804e211a003caf106d6001a006c37b01e6009c1c7400993e2018c920400780c629ca000c0010a210016000850c80073aa4000c0b10002000c1348001000e1a442048635080e1004001817f000a002c349865d0c8e191432d865f0cc2043c0928c651862002405f806923a60a7c22892bd1781002600080070d22102431a80050cba196c001817f0c8e101c3228401021e04946438ca118620ab442f91d3005a10c464d4007800a07ac653800b00060004003800d04ce0022006c1eb0009001e002800b00020ffc1fd81eb0d2218d432e865b18c2003461640058016000c000865d0cb61a440038267000a31846168ca700120ffc1fd8635001b327c64186230b262e02004cc41194e191c322865b191e174404e40058006001c00280010802002432f81610cb600348da8524801b0004204887880130004001826700161a4c32386450cb61a4418a8bd908121004203810f01460f92002c00102fe0012003c4f500021a4c32d865f0d2219840ca80090562001c1c5800d04fa4b7c0f780b510a23792006c0010cc2197c97d802923ee012427a86450669001e348800905620654005800300021a4c32e86470cb6197c18a8007120e4b7c1338fdb0e3227da004c65b0016065402184f50d26197432f8009001a003c0088bc90b26045c05d80648023000402384f50d26191432d865f0cc247dc0d492fb00520cd42b9827c801f0004349865f0d220c540d48161183605445fd400980021a4c322865b0cbe1a44330840500120c540d492fb02c20714090400d8002197c5e981a902c2303c0a88bee80130004001826709ea002c349865d0c8e191432d865f0d2210141fd86350ba2020c1f285790352028a003cbc9179a0a7c007400582ee2f62001c00118aa000c6398005081210042038c6f18d631a406c86230aaa1d7c79b872d0ef21b742178437176a4af414782dc800b000403d8c7118e6000432e86450cb6197c330864904fa003497d80f509de3eec1ff934b0105000e6398c55030231bc002855b0002197432d8623000e10042038c6b18d20da400182651846164c01e8b80800f06046f240058d223f6a000c0150012001c000861b0cb6197c348849b00260ff4201862f000a318c64280d120a61af436286e70e5a00448da8bf90e2e05ec0be8bdb20963062008cc631f8e1fdc63e40058d2218bc20183fd09ea126c30d865b0cbe004438b91b502523f1c0028c5918b6315c01c839508da073c1ee87590ec21bd43638071019e019c606805d0352068c6248bcd17fa0d6c7954005800a11b400d8c77201a3ebc829400581a2016c6408c7920a6073c15c8f431a02001401d40118d2218bc20183fd0c36051c0b7817b02fa005c00880750d861b14396879d01c600645f88c1111be31e41698e8d03b20f1c600401980ea1b143968f430d7a034402d846d05ee0b945f38be30386237c66f8bed06422fa2008c6930d22324c6438bfb00220c5200bcc5918b62fac5e6801188da0042009c001000e1924322801709d2006400983510029006600c8017001232946308c7b191e006e06882b9039e026200cc017000e0004247849b00121a443178fc7026e0b4c74681d900362fdc6528c17191e053c00c8f748037005c20786910002001c24986930c9214d4318865f0c8a13a424b80090cb619840a6827f06d600745fc8bf317c6006c5f0401d83162ff46028c0100ea006617286bc802f0054004800700021a441fb862f002e0204169801917de321462c8c83039a0344746825503b203c45ff40198d2218bc16986450c9213b42478493092e126c34981371d1a06ec0ec853509e200646318c61181a2ff462e801b8abe219200cc4930d26192429a84f10072191427686910c5e414c35e86e700322fdc6528c171932300c0a784691f1602cc18783bd188100661a88012802f000434880070c5e126c7e38080802b001c0008691030218ba004c0070c8a19245d18009002a2e8427681eb170e0004009865d0cb6197c24b804b172a05cc5c5855f16960d1c0474015974600245c481cd000e000432d865f002a1c5c0a383fd08062e6c5cc846d201a1d7475d929927062e1a00ac009000e0ff48da400997462e4c00380010cb6197c3488009002a2e8438b84e117360184236849b091e100c3178ba5173240347e38761172e0ae40e7809f01aa2e2c0e988311d260b4405340159726000432d865f0d2219840f58b8701ea41a48658b8505622e3414f8497120d004e32d865f092e09f2004cb9502de058c9c28ba0800f4d2c000c00106a20052000c0070042)) (q (ReplayFast.packedGroup 3 0xc00680630016003c031800d003e00341b5801100c63f042fe8013003200c4004855b006a00740008029002a094400340158f0e00dc01540018026008c34f837f07023f042fe800d06ae22bc3038001002a001c99e80770f0d00561dc801480033b94031802d0056000200ac4170872419c8424013801a018c01e801e80170d5c005400980c6004c00480c080270dac006400f80760036002800d0012018c007801b002e00c400a801101ba12040198029004a1e0c0ca802f0072004c01e80208073043427c899f067e00ac3c3800680670044007801701ba018c00d86ed007e00f44578013007206540b6838f005e) (ReplayFast.packedGroup 0 0x1c8c0028063004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28272 : (runProg 6 (evenMask 217) (s28272,get4 s28272 0) p28272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3985,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z803 96),Z5316,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1853 100),Z6266,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2828,Z7623,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4346,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5420,Z1051,Z1051⟩,⟨Z2044,Z6602,Z2044,Z2044⟩,⟨(R (R Z3092 u58 58) u64 64),Z7839,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4768,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5710,Z1317,Z1317⟩,⟨(R (R Z2264 u36 36) u43 43),Z6931,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3472⟩,⟨⟨Z593,(R Z4899 u117 117),Z593,Z593⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5860,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u57 Z2518 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z5335,Z873,Z873⟩,⟨Z1899,(R Z6358 u88 88),Z1899,Z1899⟩,⟨Z2888,(R Z7675 u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),Z4415,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1099 u54 54),Z5470,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2083,(R Z6682 u116 116),Z2083,Z2083⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z483 78),Z4793,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1372,(R Z5759 u43 43),Z1372,Z1372⟩,⟨(R u100 Z2286 100),(R Z6994 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3528⟩,⟨⟨(R u78 Z679 78),(R Z5213 u43 43),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),Z6014,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z7341 u116 116),Z2605,Z2605⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4253,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5376,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1953,Z6434,Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z7729 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5535,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R Z6808 u28 28),Z2145,Z2145⟩,Z3353⟩,⟨⟨Z543,Z4823,Z543,Z543⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5794 u43 43),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7097 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3591⟩,⟨⟨(R u7 Z713 7),(R Z5259 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u36 36),(R Z6094 u116 116),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2655,(R Z7484 u116 116),Z2655,Z2655⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4290,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5395,Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z6518 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7792 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5564,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z6891 u28 28),Z2224,Z2224⟩,Z3412⟩,⟨⟨Z574,(R Z4871 u43 43),Z574,Z574⟩,⟨(R (R Z1495 u94 94) u125 125),Z5817,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2463,Z7197,Z2463,Z2463⟩,Z3651⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5283 u43 43),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6170,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7574,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4013 u43 43),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5320,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),Z6294,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2848,(R (R Z7641 u88 88) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R Z269 u14 14),Z4379,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5425,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2057 100),Z6626,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7851 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4775 u43 43),Z440,Z440⟩,⟨(R Z1337 u94 94),Z5725,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u100 Z2270 100),Z6955,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3498⟩,⟨⟨Z599,Z5198,Z599,Z599⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5962,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u121 Z2542 121),Z7273,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4214,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5363,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6378,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7684,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4535,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,(R Z5478 u43 43),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6698,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨Z493,Z4797,Z493,Z493⟩,⟨Z1377,(R Z5770 u117 117),Z1377,Z1377⟩,⟨Z2310,Z7016,Z2310,Z2310⟩,Z3546⟩,⟨⟨(R u78 Z689 78),Z5220,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z7377,Z2611,Z2611⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4259,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5380,Z917,Z917⟩,⟨Z1960,(R Z6450 u88 88),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z7749 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4590 u43 43),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5540,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6861 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z547,Z4853,Z547,Z547⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5799 u43 43),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2391 126),(R Z7130 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5268 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),Z6114,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,(R Z7510 u116 116),Z2659,Z2659⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4298 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),Z5400,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),(R Z6538 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7819,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4655,Z387,Z387⟩,⟨(R u121 Z1268 121),Z5570,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),Z6895,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3425⟩,⟨⟨Z578,Z4876,Z578,Z578⟩,⟨(R Z1499 u125 125),(R Z5833 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7211,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3666⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5292,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u100 Z1793 100),Z6186,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4022,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5324,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6322,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u127 Z2859 127),(R (R Z7650 u28 28) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u78 Z287 78),Z4391,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1077,Z5454,Z1077,Z1077⟩,⟨(R u100 Z2067 100),(R Z6642 u111 111),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z461 u14 14),Z4782,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,⟨Z2275,Z6965,Z2275,Z2275⟩,Z3505⟩,⟨⟨(R u78 Z628 78),Z5202,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z5982,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,⟨Z2560,(R Z7280 u111 111),Z2560,Z2560⟩,Z3737⟩⟩,⟨⟨⟨Z35,Z4226,Z35,Z35⟩,⟨(R u84 Z894 84),Z5367,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,(R Z6394 u116 116),Z1925,Z1925⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7701 u88 88),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4554 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5489,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2121 121),Z6723,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326⟩,⟨⟨(R Z518 u43 43),Z4808,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,Z5776,Z1386,Z1386⟩,⟨Z2339,(R Z7025 u116 116),Z2339,Z2339⟩,Z3563⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5227,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1704 65),Z6054,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5385 u43 43),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1971,Z6478,Z1971,Z1971⟩,⟨(R u121 Z2957 121),(R Z7759 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4603 u43 43),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5548,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z6883 u116 116),Z2177,Z2177⟩,Z3378⟩,⟨⟨Z553,Z4861,Z553,Z553⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5804 u43 43),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2422 u43 43) u63 63),Z7141,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3637⟩,⟨⟨(R u71 Z733 71),Z5274,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1754 100),Z6134,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),(R Z7526 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4307,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5405,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6554 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7826,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4675,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5575,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2240 u111 111),(R Z6899 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3437⟩,⟨⟨Z583,Z4886,Z583,Z583⟩,⟨Z1553,Z5840,Z1553,Z1553⟩,⟨(R (R Z2501 u111 111) u128 128),Z7233,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3675⟩,⟨⟨Z791,Z5301,Z791,Z791⟩,⟨Z1805,Z6206,Z1805,Z1805⟩,⟨(R u126 Z2812 126),(R Z7592 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5331 u43 43),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z6338 u111 111),Z1888,Z1888⟩,⟨(R Z2874 u117 117),Z7669,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u78 Z291 78),Z4402,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1082,(R Z5460 u117 117),Z1082,Z1082⟩,⟨(R u100 Z2074 100),Z6658,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z473 78),Z4789,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1365 u28 28),(R Z5754 u43 43),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2279 100),(R Z6980 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3521⟩,⟨⟨(R u78 Z635 78),Z5206,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1668 1),Z5998,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7288 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z5371,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6414,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7719 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4566,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨Z529,(R Z4817 u43 43),Z529,Z529⟩,⟨Z1391,Z5786,Z1391,Z1391⟩,⟨(R Z2346 u125 125),Z7048,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5231 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1729,Z6074,Z1729,Z1729⟩,⟨Z2634,Z7468,Z2634,Z2634⟩,Z3793⟩⟩,⟨⟨⟨Z87,(R Z4279 u43 43),Z87,Z87⟩,⟨(R u84 Z947 84),Z5390,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1975,(R Z6502 u88 88),Z1975,Z1975⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7766 u28 28) u111 111) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u32 32),(R Z5553 u43 43),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2188,Z6887,Z2188,Z2188⟩,Z3385⟩,⟨⟨Z561,Z4866,Z561,Z561⟩,⟨(R u30 Z1455 30),(R Z5809 u43 43),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7159,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R Z5279 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6154,Z1763,Z1763⟩,⟨Z2668,Z7557,Z2668,Z2668⟩,Z3831⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4327,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1038,Z5410,Z1038,Z1038⟩,⟨(R u71 Z2016 71),Z6574,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),(R Z7834 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4695 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R Z5581 u117 117),Z1282,Z1282⟩,⟨Z2255,Z6913,Z2255,Z2255⟩,Z3446⟩,⟨⟨Z587,Z4891,Z587,Z587⟩,⟨(R u96 Z1582 96),Z5850,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2506 u128 128),(R Z7244 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3691⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5307 u117 117),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u100 Z1846 100),(R Z6222 u111 111),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5317,Z811,Z811⟩,⟨(R u100 Z1855 100),Z6278,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2829,(R Z7628 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4350,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5421,Z1054,Z1054⟩,⟨(R Z2052 u36 36),Z6614,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7844 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4770,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5719 u43 43),Z1322,Z1322⟩,⟨(R (R Z2267 u36 36) u43 43),Z6938,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3475⟩,⟨⟨Z594,Z4901,Z594,Z594⟩,⟨(R u127 Z1592 127),(R Z5863 u117 117),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2525 57),Z7267,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4199,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5336 u117 117),Z882,Z882⟩,⟨Z1908,(R Z6362 u28 28),Z1908,Z1908⟩,⟨Z2897,(R Z7676 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),(R Z4518 u43 43),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5474 u43 43),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6686,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u78 Z484 78),Z4794,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1373,Z5761,Z1373,Z1373⟩,⟨(R u100 Z2288 100),(R Z6997 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3533⟩,⟨⟨(R u78 Z680 78),Z5215,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R Z6018 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),(R (R Z7351 u88 88) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4254,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,Z5377,Z909,Z909⟩,⟨Z1954,(R Z6438 u111 111),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7743 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4579,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),Z5536,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6816 u116 116),Z2151,Z2151⟩,Z3355⟩,⟨⟨Z544,Z4824,Z544,Z544⟩,⟨(R u96 Z1426 96),(R Z5796 u43 43),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2386 126),Z7103,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),Z5260,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),Z6098,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2656,(R Z7491 u28 28),Z2656,Z2656⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4291,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z5397,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),(R (R Z6522 u88 88) u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7797,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4643,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z5566,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6892,Z2225,Z2225⟩,Z3413⟩,⟨⟨Z575,(R (R Z4872 u43 43) u117 117),Z575,Z575⟩,⟨(R (R Z1496 u94 94) u125 125),Z5823,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2472,(R Z7200 u116 116),Z2472,Z2472⟩,Z3661⟩,⟨⟨(R Z780 u14 14),(R Z5288 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6174,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z7578 u28 28) u88 88),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4014 u43 43),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z5321,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6298,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u127 Z2856 127),(R Z7645 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z270,Z4382,Z270,Z270⟩,⟨(R (R Z1074 u69 69) u117 117),Z5426,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2058,Z6630,Z2058,Z2058⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z450,Z4777,Z450,Z450⟩,⟨(R Z1339 u94 94),Z5732,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,(R Z6957 u116 116),Z2271,Z2271⟩,Z3500⟩,⟨⟨(R Z620 u14 14),(R Z5199 u43 43),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z5970,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,⟨(R u121 Z2547 121),Z7277,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z5364 u43 43),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6382,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2907,(R (R Z7690 u28 28) u88 88),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z315 7),(R Z4539 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5479 u43 43),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z6702 u111 111) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨Z499,Z4802,Z499,Z499⟩,⟨Z1379,Z5771,Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z7018,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u78 Z691 78),Z5224,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z7378,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4269,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z5382 u43 43),Z935,Z935⟩,⟨Z1963,(R Z6454 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4591 u43 43),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5542 u43 43),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6867 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨(R u96 Z1432 96),(R Z5800 u43 43),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7131 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3632⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z6118,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2660 u116 116),(R Z7518 u88 88),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3809⟩⟩,⟨⟨⟨Z141,(R Z4299 u117 117),Z141,Z141⟩,⟨(R (R u84 Z1017 84) u88 88),Z5401,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1993 7),(R Z6542 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7820 u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4659 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5572,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),Z6896,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3427⟩,⟨⟨Z579,Z4881,Z579,Z579⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5835,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2491,(R Z7217 u28 28),Z2491,Z2491⟩,Z3670⟩,⟨⟨(R u78 Z785 78),Z5296,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1794 100),(R Z6190 u88 88),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5325,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6326,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u127 Z2860 127),Z7660,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u78 Z288 78),Z4395,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u30 Z1078 30),Z5456,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2068 100),(R Z6646 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z462 u14 14),Z4784,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1362 u28 28),Z5744,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2276 100),Z6975,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3506⟩,⟨⟨(R u78 Z629 78),Z5203,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1659,(R Z5986 u88 88),Z1659,Z1659⟩,⟨Z2576,Z7283,Z2576,Z2576⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z5368,Z897,Z897⟩,⟨Z1928,Z6398,Z1928,Z1928⟩,⟨(R (R (R Z2929 u88 88) u116 116) u128 128),(R Z7712 u88 88),(R (R (R Z2929 u88 88) u116 116) u128 128),(R (R (R Z2929 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4555 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3327⟩,⟨⟨(R Z519 u43 43),Z4811,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1387,Z5777,Z1387,Z1387⟩,⟨(R (R Z2342 u111 111) u125 125),Z7026,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3564⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5228,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1706,(R Z6058 u88 88),Z1706,Z1706⟩,⟨Z2623,Z7428,Z2623,Z2623⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4275,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z5386 u43 43) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1972,(R Z6486 u116 116),Z1972,Z1972⟩,⟨(R u121 Z2961 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4606 u43 43) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,Z6884,Z2183,Z2183⟩,Z3380⟩,⟨⟨Z555,Z4862,Z555,Z555⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5805 u43 43),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2423 u43 43),Z7152,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3639⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z7546,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4313,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5406,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7829,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4679 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5577 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2241 u111 111),Z6900,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3441⟩,⟨⟨Z584,Z4887,Z584,Z584⟩,⟨(R Z1574 u32 32),Z5841,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7234,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3677⟩,⟨⟨(R u78 Z795 78),(R Z5303 u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1808,Z6210,Z1808,Z1808⟩,⟨(R u126 Z2813 126),(R Z7593 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5332,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6342 u116 116),Z1893,Z1893⟩,⟨Z2878,Z7672,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z293 78),Z4403,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u30 Z1084 30),Z5461,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2075 100),(R Z6666 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z478 78),(R Z4790 u43 43),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1366 u28 28),(R Z5755 u43 43),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 Z2282 100),(R Z6986 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3522⟩,⟨⟨Z637,Z5208,Z637,Z637⟩,⟨(R u1 Z1669 1),Z6002,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7289,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4243,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z5373 u43 43),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6418,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R (R Z7721 u88 88) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4567,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5532,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,(R Z6762 u116 116),Z2131,Z2131⟩,Z3339⟩,⟨⟨Z538,Z4819,Z538,Z538⟩,⟨Z1392,(R Z5789 u43 43),Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z7049,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨Z705,Z5232,Z705,Z705⟩,⟨(R Z1734 u36 36),Z6078,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2635,Z7469,Z2635,Z2635⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4283,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5391,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1976,(R Z6506 u88 88),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7776,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4627,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5556 u43 43),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2217,Z6888,Z2217,Z2217⟩,Z3386⟩,⟨⟨Z564,(R Z4868 u43 43),Z564,Z564⟩,⟨Z1461,(R (R Z5811 u43 43) u117 117),Z1461,Z1461⟩,⟨Z2454,Z7163,Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u71 Z748 71),(R Z5280 u43 43),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z6158 u111 111),Z1765,Z1765⟩,⟨Z2671,(R Z7562 u116 116),Z2671,Z2671⟩,Z3833⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4330,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1044,(R Z5412 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6586,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7836,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4699,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5582 u117 117),Z1296,Z1296⟩,⟨Z2258,Z6919,Z2258,Z2258⟩,Z3447⟩,⟨⟨Z588,Z4892,Z588,Z588⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5854,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2507,(R Z7252 u28 28),Z2507,Z2507⟩,Z3696⟩,⟨⟨(R u78 Z799 78),(R Z5308 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1848 100),(R Z6226 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2821 u117 117),Z7612,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5318 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),(R Z6282 u111 111),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2832,(R Z7636 u88 88),Z2832,Z2832⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R Z1070 u69 69),Z5423,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2053 u36 36),(R Z6618 u111 111),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7845,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4773,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R (R Z5721 u43 43) u117 117),Z1328,Z1328⟩,⟨(R Z2268 u36 36),Z6942,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3488⟩,⟨⟨Z597,Z5193,Z597,Z597⟩,⟨(R u127 Z1594 127),Z5954,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2535 121),(R Z7270 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4209,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z5337,Z883,Z883⟩,⟨(R Z1919 u69 69),Z6370,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7678,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4519 u43 43),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,(R Z5475 u43 43),Z1109,Z1109⟩,⟨(R u57 Z2100 57),(R Z6690 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u78 Z485 78),(R Z4795 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1375,Z5768,Z1375,Z1375⟩,⟨Z2291,(R (R Z6999 u28 28) u116 116),Z2291,Z2291⟩,Z3534⟩,⟨⟨(R u78 Z682 78),Z5216,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1694 65),(R Z6022 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),(R Z7358 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5378 u117 117),Z910,Z910⟩,⟨Z1956,(R Z6442 u116 116),Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,Z4582,Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5538 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6827 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3357⟩,⟨⟨Z545,(R Z4850 u43 43),Z545,Z545⟩,⟨(R u96 Z1427 96),(R Z5797 u43 43),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2388 126),Z7114,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R Z5264 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),Z6102,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2657,Z7506,Z2657,Z2657⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4294,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z5398,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R (R Z6526 u88 88) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7803,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4650,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z5568 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6893,Z2230,Z2230⟩,Z3415⟩,⟨⟨Z576,(R Z4873 u43 43),Z576,Z576⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5824 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7208,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5289,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1791 u43 43),Z6178,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z7581 u88 88),Z2735,Z2735⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4015 u43 43),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5322,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6306 u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2857,(R Z7647 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R Z271 u14 14),Z4383,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5427 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2061 100),Z6634,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R Z3120 u128 128)⟩,⟨⟨Z456,Z4779,Z456,Z456⟩,⟨(R Z1340 u94 94),Z5738,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2272,(R Z6961 u28 28),Z2272,Z2272⟩,Z3501⟩,⟨⟨(R Z621 u14 14),Z5200,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5974,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 Z2548 121),Z7278,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4219 u43 43),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5365,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6386,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z7693 u28 28) u88 88),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4543,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5486,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),(R Z6710 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨Z514,(R Z4804 u43 43),Z514,Z514⟩,⟨Z1381,Z5772,Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z7021,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u78 Z693 78),Z5225,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7384,Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4271,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5383 u43 43),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,Z6466,Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4594 u43 43),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5544,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R Z6879 u116 116),Z2166,Z2166⟩,Z3375⟩,⟨⟨Z550,Z4857,Z550,Z550⟩,⟨(R u84 Z1434 84),(R Z5802 u43 43),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7133 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1752 100),(R Z6126 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),(R (R Z7520 u88 88) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4303,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5403,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6546 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7822,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5573 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),Z6897,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3428⟩,⟨⟨Z580,Z4883,Z580,Z580⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5838,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2495,Z7222,Z2495,Z2495⟩,Z3671⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5298,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1796 100),Z6198,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7590 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z5329,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6330,Z1871,Z1871⟩,⟨(R u127 Z2868 127),Z7663,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z289,Z4398,Z289,Z289⟩,⟨Z1079,Z5457,Z1079,Z1079⟩,⟨(R u100 Z2069 100),Z6650,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z470,Z4785,Z470,Z470⟩,⟨(R Z1363 u28 28),Z5745,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2277 100),Z6976,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3517⟩,⟨⟨(R u78 Z631 78),(R Z5204 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7285 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4231,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,(R Z5369 u117 117),Z899,Z899⟩,⟨Z1931,(R Z6406 u88 88),Z1931,Z1931⟩,⟨(R (R (R Z2930 u88 88) u116 116) u128 128),(R Z7714 u88 88),(R (R (R Z2930 u88 88) u116 116) u128 128),(R (R (R Z2930 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4561,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5496,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z6729 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨Z522,Z4815,Z522,Z522⟩,⟨Z1388,Z5780,Z1388,Z1388⟩,⟨(R (R Z2344 u111 111) u125 125),Z7027,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3568⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5229,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1712,(R Z6062 u28 28),Z1712,Z1712⟩,⟨Z2630,Z7430,Z2630,Z2630⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4277 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5387 u43 43),Z943,Z943⟩,⟨Z1973,(R (R Z6494 u28 28) u88 88),Z1973,Z1973⟩,⟨(R u121 Z2962 121),(R Z7762 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4607 u43 43) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5551 u43 43),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2185,Z6885,Z2185,Z2185⟩,Z3382⟩,⟨⟨Z557,Z4863,Z557,Z557⟩,⟨(R u96 Z1439 96),(R (R Z5807 u43 43) u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2425 u63 63),Z7153,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3641⟩,⟨⟨(R u71 Z739 71),(R Z5277 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z6142,Z1757,Z1757⟩,⟨Z2665,Z7548,Z2665,Z2665⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4315,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1023,(R Z5408 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z6566 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7831 u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5578,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6910,Z2242,Z2242⟩,Z3443⟩,⟨⟨Z585,Z4889,Z585,Z585⟩,⟨(R u96 Z1580 96),Z5844,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7241 u88 88),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3689⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5304,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1817,Z6214,Z1817,Z1817⟩,⟨(R u126 Z2815 126),(R (R Z7594 u28 28) u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5333,Z859,Z859⟩,⟨Z1897,Z6350,Z1897,Z1897⟩,⟨Z2884,Z7673,Z2884,Z2884⟩⟩,⟨⟨(R Z296 u69 69),(R Z4407 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1087 30),Z5466,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2076,Z6670,Z2076,Z2076⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u78 Z479 78),Z4791,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1369,(R Z5756 u43 43),Z1369,Z1369⟩,⟨(R u100 Z2283 100),(R Z6988 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3524⟩,⟨⟨Z644,Z5211,Z644,Z644⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2593,(R Z7322 u28 28),Z2593,Z2593⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5374,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6422,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7723 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4570,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5533 u43 43),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6788,Z2136,Z2136⟩,Z3351⟩,⟨⟨Z540,Z4820,Z540,Z540⟩,⟨Z1393,(R Z5790 u43 43),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z7058 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨(R u7 Z707 7),Z5233,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u36 36),Z6082,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,Z7475,Z2651,Z2651⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4286,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R Z5393 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R Z6510 u88 88),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7783,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4631,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5557 u43 43),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2219,Z6889,Z2219,Z2219⟩,Z3388⟩,⟨⟨(R Z571 u28 28),(R Z4869 u43 43),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1473 u61 61),(R (R Z5812 u43 43) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2459,(R Z7167 u111 111),Z2459,Z2459⟩,Z3647⟩,⟨⟨Z758,(R (R Z5281 u43 43) u117 117),Z758,Z758⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6162 u116 116),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2677,(R Z7568 u28 28),Z2677,Z2677⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4334 u43 43),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5413 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z6590 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),(R Z7837 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4711 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1305 30),Z5584,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2261,Z6925,Z2261,Z2261⟩,Z3469⟩,⟨⟨Z591,Z4895,Z591,Z591⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5857 u117 117),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5310,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1849 100),(R Z6250 u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2825,Z7618,Z2825,Z2825⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5319,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),(R Z6286 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2838,(R Z7639 u88 88),Z2838,Z2838⟩⟩,⟨⟨(R Z268 u14 14),Z4362,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5424,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2055 u36 36),(R Z6622 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7849 u111 111) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4774,Z436,Z436⟩,⟨(R Z1336 u94 94),(R Z5723 u43 43),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2269,Z6953,Z2269,Z2269⟩,Z3489⟩,⟨⟨Z598,Z5197,Z598,Z598⟩,⟨(R u96 Z1638 96),Z5958,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2541 121),Z7272,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z5338,Z884,Z884⟩,⟨(R (R Z1920 u69 69) u117 117),Z6374,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7683 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4531,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,(R Z5476 u43 43),Z1112,Z1112⟩,⟨(R u57 Z2102 57),(R Z6694 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨Z490,Z4796,Z490,Z490⟩,⟨Z1376,Z5769,Z1376,Z1376⟩,⟨Z2295,Z7009,Z2295,Z2295⟩,Z3545⟩,⟨⟨(R u78 Z683 78),(R Z5218 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),Z6026,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),(R (R Z7359 u28 28) u111 111),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4258,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z5379,Z915,Z915⟩,⟨Z1957,Z6446,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7748 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4583,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5539,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6837 u88 88) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3359⟩,⟨⟨Z546,Z4852,Z546,Z546⟩,⟨(R u84 Z1428 84),(R (R Z5798 u43 43) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7124 u88 88),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3613⟩,⟨⟨(R u7 Z719 7),Z5265,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),Z6110,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,Z7508,Z2658,Z2658⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4295,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5399 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),(R Z6530 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z7818,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u88 88),Z4654,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u121 Z1265 121),Z5569,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,Z6894,Z2235,Z2235⟩,Z3422⟩,⟨⟨Z577,(R Z4874 u43 43),Z577,Z577⟩,⟨(R (R Z1498 u94 94) u125 125),Z5825,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7210,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R Z783 u32 32),Z5290,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1792 100),Z6182,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7584 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4018,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5323 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6318,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2858,(R Z7648 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z284 78),(R Z4386 u43 43),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1076,Z5428,Z1076,Z1076⟩,⟨(R u100 Z2062 100),Z6638,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z460,(R Z4780 u117 117),Z460,Z460⟩,⟨Z1341,Z5740,Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6964,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3503⟩,⟨⟨Z625,Z5201,Z625,Z625⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z5978,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,⟨(R Z2556 u117 117),Z7279,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4223,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z892 84),Z5366,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,(R Z6390 u111 111),Z1924,Z1924⟩,⟨(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z7695 u28 28) u88 88) u116 116),(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z2926 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4547,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5488,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325⟩,⟨⟨(R Z515 u43 43),Z4807,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,Z5774,Z1384,Z1384⟩,⟨Z2330,Z7023,Z2330,Z2330⟩,Z3551⟩,⟨⟨(R u78 Z696 78),(R Z5226 u43 43),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),Z6050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z7388,Z2619,Z2619⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4273,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5384 u43 43),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1969,Z6474,Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4595 u43 43),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5545,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R (R Z6881 u111 111) u116 116),Z2171,Z2171⟩,Z3376⟩,⟨⟨Z551,(R Z4859 u43 43),Z551,Z551⟩,⟨(R u84 Z1435 84),(R (R Z5803 u43 43) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2405,(R (R Z7134 u28 28) u111 111),Z2405,Z2405⟩,Z3635⟩,⟨⟨(R u7 Z725 7),(R Z5273 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1753 100),(R Z6130 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),(R Z7524 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4306,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5404 u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6550 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z7823,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4667,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),Z5574,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R Z6898 u111 111),Z2239,Z2239⟩,Z3430⟩,⟨⟨Z582,Z4884,Z582,Z582⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5839 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2498,Z7231,Z2498,Z2498⟩,Z3672⟩,⟨⟨(R u78 Z788 78),Z5300,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1799 100),Z6202,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2809 126),(R Z7591 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4030,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5330,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z6334,Z1879,Z1879⟩,⟨(R u127 Z2869 127),Z7667,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u78 Z290 78),Z4399,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1081 30),Z5459,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2073 100),Z6654,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u78 Z472 78),Z4788,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1364 u28 28),Z5750,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2278,Z6978,Z2278,Z2278⟩,Z3519⟩,⟨⟨(R u78 Z632 78),Z5205,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1666 1),Z5994,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7286,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4235,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z5370,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1937,(R Z6410 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7717 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4562,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5500,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335⟩,⟨⟨Z525,Z4816,Z525,Z525⟩,⟨Z1389,Z5781,Z1389,Z1389⟩,⟨(R (R Z2345 u111 111) u125 125),Z7033,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3569⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5230,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1718,Z6066,Z1718,Z1718⟩,⟨Z2632,(R Z7466 u116 116),Z2632,Z2632⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4278 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R Z5388 u43 43),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1974,(R Z6498 u88 88),Z1974,Z1974⟩,⟨(R u121 Z2963 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4614 u43 43),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R Z5552 u43 43),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2187,Z6886,Z2187,Z2187⟩,Z3384⟩,⟨⟨Z559,Z4865,Z559,Z559⟩,⟨Z1447,(R Z5808 u43 43),Z1447,Z1447⟩,⟨(R (R Z2426 u43 43) u63 63),Z7158,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R Z5278 u43 43),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6150,Z1758,Z1758⟩,⟨Z2667,Z7553,Z2667,Z2667⟩,Z3830⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4326,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1032,Z5409,Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z6570,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7833,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6912,Z2254,Z2254⟩,Z3445⟩,⟨⟨Z586,(R Z4890 u117 117),Z586,Z586⟩,⟨(R u96 Z1581 96),(R Z5847 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7243 u88 88),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3690⟩,⟨⟨(R u78 Z797 78),Z5305,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1845 100),Z6218,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2816 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4194,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5334,Z864,Z864⟩,⟨Z1898,Z6354,Z1898,Z1898⟩,⟨Z2885,Z7674,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z302 7),Z4411,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z5468,Z1088,Z1088⟩,⟨Z2080,Z6674,Z2080,Z2080⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z481,Z4792,Z481,Z481⟩,⟨Z1370,(R Z5758 u43 43),Z1370,Z1370⟩,⟨(R u100 Z2285 100),(R (R Z6990 u88 88) u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3527⟩,⟨⟨(R Z651 u69 69),Z5212,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1674 1),Z6010,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,Z7339,Z2596,Z2596⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5375,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R (R Z7728 u88 88) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4571,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5534,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,(R Z6791 u116 116),Z2140,Z2140⟩,Z3352⟩,⟨⟨Z541,Z4821,Z541,Z541⟩,⟨(R u96 Z1421 96),(R Z5793 u43 43),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2382 126),Z7077,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579⟩,⟨⟨(R u7 Z710 7),Z5258,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),Z6086,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,Z7479,Z2652,Z2652⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4287,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),Z5394,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),(R Z6514 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7787,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4635 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5560,Z1235,Z1235⟩,⟨Z2223,(R Z6890 u88 88),Z2223,Z2223⟩,Z3390⟩,⟨⟨Z573,(R Z4870 u43 43),Z573,Z573⟩,⟨Z1487,(R Z5814 u43 43),Z1487,Z1487⟩,⟨Z2461,(R Z7178 u28 28),Z2461,Z2461⟩,Z3649⟩,⟨⟨Z776,(R Z5282 u43 43),Z776,Z776⟩,⟨(R Z1788 u36 36),Z6166,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7571,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5415,Z1049,Z1049⟩,⟨Z2030,(R Z6594 u116 116),Z2030,Z2030⟩,⟨Z3071,(R Z7838 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z4721,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5709,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6926,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3471⟩,⟨⟨Z592,Z4896,Z592,Z592⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5858 u117 117),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u57 Z2512 57),(R (R Z7254 u28 28) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨(R u96 Z801 96),Z5313,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1851 100),Z6262,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2826,Z7619,Z2826,Z2826⟩,Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28272 ok28272)
