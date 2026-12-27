import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s14450 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8560145008904202862600) (lf 286725) (lf 286725)) (lf 7449731147) (lf 3227913) (lf 8265123215508996046876)) (node (node (lf 972865490711134344) (lf 7674728321559367811092) (lf 972865490711134344) (lf 972865490711134344)) (lf 12765570287955625001034) (lf 3408241) (lf 119858847760436)) (node (node (lf 58827831877675) (lf 8560262132181328658494) (lf 58827831877675) (lf 58827831877675)) (lf 9076870068535266164902) (lf 102266124582956) (lf 123159530176596)) (node (lf 4094124085) (lf 62129454063665) (lf 128658162139236) (lf 8634112174264247173210))) (node (node (node (lf 1140957193) (lf 720657306387382284) (lf 1140957193) (lf 1140957193)) (lf 6107603027) (lf 3457325) (lf 128654135607336)) (node (node (lf 6375612447) (lf 1071947978161569818) (lf 6375612447) (lf 6375612447)) (lf 6241755165) (lf 3416479) (lf 116560447045686)) (node (lf 4228243495) (lf 8121098345) (lf 126455917625396) (lf 136354475212896)) (node (lf 5704884293) (lf 974931) (lf 8264961083723387158552) (lf 936845487368699952))) (node (node (node (lf 117110136348821) (lf 108856348983308) (lf 117110136348821) (lf 117110136348821)) (lf 14564253847) (lf 3244363) (lf 116559775957036)) (node (node (lf 15369412777) (lf 1071947978161602598) (lf 15369412777) (lf 15369412777)) (lf 6913040483) (lf 112160387203096) (lf 8634031089679745056822)) (node (lf 12550856883) (lf 61030076801099) (lf 1736788) (lf 8855392030659290234956)) (node (lf 4765294601) (lf 991351) (lf 8634085116382599184408) (lf 6493929528659879837704))) (node (node (node (lf 1677893641) (lf 7674521155976508391444) (lf 1677893641) (lf 1677893641)) (lf 6510288921) (lf 3440993) (lf 8855392013067104190508)) (node (node (lf 3288670247) (lf 8781587019075087368230) (lf 3288670247) (lf 3288670247)) (lf 127558718603460) (lf 119857237147676) (lf 136351925076026)) (node (lf 3691421737) (lf 7315693645) (lf 119860995244116) (lf 8486484175180238897236)) (node (lf 12175328519692063703115) (lf 893021) (lf 116558702215196) (lf 7231871349203642138632)))) (node (node (node (node (lf 872488965) (lf 8560172030501967134728) (lf 872488965) (lf 872488965)) (lf 1712209) (lf 3260687) (lf 94569274638376)) (node (node (lf 1286173) (lf 7969714098252183502870) (lf 1286173) (lf 1286173)) (lf 1818843) (lf 3359091) (lf 128654940913716)) (node (node (lf 1417261) (lf 7674737355146901635140) (lf 1417261) (lf 1417261)) (lf 66527500755045) (lf 125355869110316) (lf 131955623329876)) (node (lf 4094074909) (lf 132507192074449) (lf 131956831289446) (lf 9150621011627589025888))) (node (node (node (lf 3288473609) (lf 855765297221763084) (lf 3288473609) (lf 3288473609)) (lf 1744981) (lf 3391803) (lf 7527082324569524437036)) (node (node (lf 1318945) (lf 972881979022753818) (lf 1318945) (lf 1318945)) (lf 15101321435) (lf 3539325) (lf 126456051843126)) (node (lf 11215841098488869093392) (lf 132506789404901) (lf 116560447045686) (lf 136354743648356)) (node (lf 125908377247941) (lf 13651122103079349665842) (lf 116558433779736) (lf 74771756843016))) (node (node (node (lf 116560313417877) (lf 855771894291628044) (lf 116560313417877) (lf 116560313417877)) (lf 1108007568621060246) (lf 3375445) (lf 126455380754476)) (node (node (lf 15302295720) (lf 8560081975002093977638) (lf 15302295720) (lf 15302295720)) (lf 7181459491) (lf 125354526933016) (lf 8412724203990356328502)) (node (lf 12148162708) (lf 13355929156955920744490) (lf 1884262) (lf 8486484170782192386124)) (node (lf 5973270537) (lf 974903) (lf 94568469331996) (lf 7969669054559328321544))) (node (node (node (lf 88520954929301) (lf 81368826724372) (lf 88520954929301) (lf 88520954929301)) (lf 16711885013) (lf 3391845) (lf 8634085127377715462188)) (node (node (lf 7046766631) (lf 1071961172301299754) (lf 7046766631) (lf 7046766631)) (lf 57731273252903) (lf 128653330300956) (lf 8412724206189379584058)) (node (lf 8120623145) (lf 62129856929895) (lf 123159932829786) (lf 8634103163766457532500)) (node (lf 42336231399437) (lf 210014640652382) (lf 126454307012636) (lf 8191102041038283653128)))) (node (node (node (node (lf 11275534473) (lf 8560181037701221892104) (lf 11275534473) (lf 11275534473)) (lf 7584096337) (lf 3244321) (lf 100066832859176)) (node (node (lf 18143888187405) (lf 7969849206241004863510) (lf 18143888187405) (lf 18143888187405)) (lf 6241869909) (lf 3424633) (lf 8265060178308352278580)) (node (node (lf 1441965) (lf 1071965570347909190) (lf 1441965) (lf 1441965)) (lf 62129454243881) (lf 100067638165556) (lf 126458467762266)) (node (lf 4228341815) (lf 132507191877809) (lf 136355548954736) (lf 8855491123045232099428))) (node (node (node (lf 46732801122323) (lf 936830091722391564) (lf 46732801122323) (lf 46732801122323)) (lf 102762974726248130400518164) (lf 3350935) (lf 8043600165833586163756)) (node (node (lf 10805805208) (lf 1071965570347876378) (lf 10805805208) (lf 10805805208)) (lf 12986944728738600517712) (lf 3473791) (lf 7822338321638029361206)) (node (lf 16107577512) (lf 136904835915945) (lf 112162668904506) (lf 131957099724906)) (node (lf 125358554316997) (lf 1859795) (lf 126454038577176) (lf 5903624711100845686792))) (node (node (node (lf 1253401) (lf 891803990382395404) (lf 1253401) (lf 1253401)) (lf 1777753) (lf 3490133) (lf 7822338316140471222316)) (node (node (lf 10847144912193109426215) (lf 7305793449980110340134) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 128658297356515) (lf 92369446043676) (lf 9150611981338590085174)) (node (lf 3691307031) (lf 15973834978) (lf 116561923440716) (lf 8634103159368411021388)) (node (lf 5973254153) (lf 2023655) (lf 100066027552796) (lf 891787497707880456))) (node (node (node (lf 119307817394327) (lf 720657307058569236) (lf 119307817394327) (lf 119307817394327)) (lf 123709622493337) (lf 3359079) (lf 9150611975841031946284)) (node (node (lf 11879653543) (lf 8781541988576371720240) (lf 11879653543) (lf 11879653543)) (lf 128108608643271) (lf 123156577386536) (lf 116561923440716)) (node (lf 8120606745) (lf 110620845065368920025317422) (lf 131956025983066) (lf 9150621005030519259220)) (node (lf 13960323268) (lf 2040049) (lf 7822338307344378200092) (lf 891787497708011528)))) (node (node (node (node (lf 42334217805837) (lf 8560226073697495678984) (lf 42334217805837) (lf 42334217805837)) (lf 15034097868) (lf 3326247) (lf 119858042454056)) (node (node (lf 1310877) (lf 87965896540186) (lf 1310877) (lf 1310877)) (lf 6510321741) (lf 3187075) (lf 9150593965840568942644)) (node (node (lf 7449485359) (lf 8781650087062056714310) (lf 7449485359) (lf 7449485359)) (lf 7584161893) (lf 116560312827956) (lf 125359358771296)) (node (lf 1564854) (lf 1085498367650955440) (lf 7822194189957278826520) (lf 9150666050922397696102))) (node (node (node (lf 46732801187861) (lf 1071938082556772364) (lf 46732801187861) (lf 46732801187861)) (lf 117112082825364) (lf 3408201) (lf 102266124582956)) (node (node (lf 123156108116120) (lf 1071975465952673818) (lf 123156108116120) (lf 123156108116120)) (lf 123710025179297) (lf 98966247473176) (lf 9150503894947532996662)) (node (lf 3959857203) (lf 1117024664621465828) (lf 128655343566906) (lf 8265096220299510841420)) (node (lf 1884359) (lf 991349) (lf 8412670144302153367576) (lf 675614712641273864))) (node (node (node (lf 1677910025) (lf 1071965570347876364) (lf 1677910025) (lf 1677910025)) (lf 8120901717) (lf 3490139) (lf 8855355984270085161004)) (node (node (lf 15436415143) (lf 7969885243834116915238) (lf 15436415143) (lf 15436415143)) (lf 13134604255219359170628) (lf 102265050841116) (lf 125356808634426)) (node (lf 1107989974220161190) (lf 7315742765) (lf 126457528238156) (lf 9150639015030982262860)) (node (lf 12101532535098593280008) (lf 8121032793) (lf 102265050841116) (lf 7969714090555602108424))) (node (node (node (lf 119307817394313) (lf 7674566191972782178324) (lf 119307817394313) (lf 119307817394313)) (lf 1794139) (lf 3457387) (lf 100067638165556)) (node (node (lf 128104984289447) (lf 8560172060188781084734) (lf 128104984289447) (lf 128104984289447)) (lf 9076870068535266394310) (lf 131952670539816) (lf 128656551526476)) (node (lf 11584834534455804051482) (lf 16108085482) (lf 128657893703776) (lf 9150593986731289870426)) (node (lf 6376005711) (lf 3260675) (lf 8043735265026314502172) (lf 8560081958509419560968))))) (node (node (node (node (node (lf 548869) (lf 7305793433487435923464) (lf 548869) (lf 548869)) (lf 6375989319) (lf 3178765) (lf 9150593952646429409308)) (node (node (lf 50031738724379) (lf 936830091722833940) (lf 50031738724379) (lf 50031738724379)) (lf 12765570287955625000986) (lf 3441009) (lf 123157382692916)) (node (node (lf 10994736874783114616866) (lf 8781623061066245931070) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9076870067985174806694) (lf 1409068) (lf 125358553464916)) (node (lf 4094124077) (lf 13577312605488510992464) (lf 131956697071716) (lf 9150639022727563657306))) (node (node (node (lf 3288473613) (lf 747678904554258444) (lf 3288473613) (lf 3288473613)) (lf 1745107) (lf 3178801) (lf 131952670539816)) (node (node (lf 6375596059) (lf 104457765732378) (lf 6375596059) (lf 6375596059)) (lf 1826911) (lf 3441021) (lf 119858981978166)) (node (lf 7449468967) (lf 66528037642281) (lf 128654940913716) (lf 126459138850916)) (node (lf 6778626117) (lf 811091) (lf 102264782405656) (lf 666607512983797768))) (node (node (node (lf 98966516727957) (lf 4966268940) (lf 98966516727957) (lf 98966516727957)) (lf 14967005335) (lf 3293515) (lf 119858310889516)) (node (node (lf 15369412781) (lf 7010555472807673069606) (lf 15369412781) (lf 15369412781)) (lf 7181475939) (lf 116558433779736) (lf 8855392018564662329398)) (node (lf 1482805) (lf 61030076604459) (lf 1785946) (lf 9150539935839179931724)) (node (lf 7047094343) (lf 8121147495) (lf 9150593950447406153752) (lf 7010438362724686807048))) (node (node (node (lf 2214797321) (lf 81366679240724) (lf 2214797321) (lf 2214797321)) (lf 66526963769369) (lf 3490145) (lf 9150539918246993887276)) (node (node (lf 26940786663433) (lf 8781650069469870669862) (lf 26940786663433) (lf 26940786663433)) (lf 1892455) (lf 123155772080156) (lf 8412670162993851039802)) (node (lf 3691421721) (lf 7315693613) (lf 123159530176596) (lf 9150566961834990714964)) (node (lf 1679437) (lf 892989) (lf 119857237147676) (lf 7305658325498614562824)))) (node (node (node (node (lf 1409392645) (lf 891787497976676360) (lf 1409392645) (lf 1409392645)) (lf 7583965263) (lf 3293455) (lf 8486276985408123666472)) (node (node (lf 18143888236565) (lf 8191075027137100775446) (lf 18143888236565) (lf 18143888236565)) (lf 1794258) (lf 3252619) (lf 131953475846196)) (node (node (lf 33538393350187) (lf 8560181070686570725444) (lf 33538393350187) (lf 33538393350187)) (lf 7047274597) (lf 128654404042796) (lf 136353669906516)) (node (lf 4094009373) (lf 132507192074417) (lf 136354877866086) (lf 9150639026026098540640))) (node (node (node (lf 3288604689) (lf 882786895388639244) (lf 3288604689) (lf 3288604689)) (lf 102762974726248130400632900) (lf 3473723) (lf 100067101294636)) (node (node (lf 53328528777241) (lf 999903577189629978) (lf 53328528777241) (lf 53328528777241)) (lf 15034212570) (lf 3359103) (lf 128655075131446)) (node (lf 91882494582086001678942224) (lf 136904835916005) (lf 119858981978166) (lf 128658296356966)) (node (lf 14228750533) (lf 2023651) (lf 119856968712216) (lf 999873890375270408))) (node (node (node (lf 1237015) (lf 891800691847462924) (lf 1237015) (lf 1237015)) (lf 1108004269683425430) (lf 3391829) (lf 128654404042796)) (node (node (lf 15302295724) (lf 8781442903887011250214) (lf 15302295724) (lf 15302295724)) (lf 15504023779) (lf 128653061865496) (lf 9150593966940080570422)) (node (lf 1499191) (lf 15973834978) (lf 1917034) (lf 9150566957436944203852)) (node (lf 7047012361) (lf 16712130791) (lf 8633850931400998748188) (lf 8191029983444245594120))) (node (node (node (lf 84122774184073) (lf 936830091722440724) (lf 84122774184073) (lf 84122774184073)) (lf 14564368537) (lf 3424613) (lf 9150593961442522431532)) (node (node (lf 3288670217) (lf 1071965570347876394) (lf 3288670217) (lf 3288670217)) (lf 61029808136231) (lf 131951865233436) (lf 8855464078357723643962)) (node (lf 8120623129) (lf 7584211051) (lf 125358956118106) (lf 8855464092651374805076)) (node (lf 44535388872717) (lf 210014640652350) (lf 128653330300956) (lf 8560036922513145774088)))) (node (node (node (node (lf 1245321) (lf 8781541966586139164680) (lf 1245321) (lf 1245321)) (lf 7583965201) (lf 3211559) (lf 102265856147496)) (node (node (lf 85837127663781805736230924) (lf 87963749056538) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 6241869901) (lf 3449251) (lf 8265096207105371308084)) (node (node (lf 3288719403) (lf 7969930297422576746566) (lf 3288719403) (lf 3288719403)) (lf 8121032807) (lf 102266661453876) (lf 128657491050586)) (node (lf 12819316918) (lf 16175145137) (lf 85772107743256) (lf 9150639028225121796196))) (node (node (node (lf 29139004497941) (lf 972858889278226444) (lf 29139004497941) (lf 29139004497941)) (lf 118761551708356) (lf 3547567) (lf 8264961094718503436332)) (node (node (lf 123156108116120) (lf 118753161986074) (lf 123156108116120) (lf 123156108116120)) (lf 12986944728738600517664) (lf 3506559) (lf 8265060179407863906358)) (node (lf 131953275011240) (lf 136905372803301) (lf 119859250413626) (lf 136355146301546)) (node (lf 125358554316997) (lf 1859763) (lf 128653061865496) (lf 6493920521460625080328))) (node (node (node (lf 1677910037) (lf 1071947978161569804) (lf 1677910037) (lf 1677910037)) (lf 6510288981) (lf 3359067) (lf 8265060173910305767468)) (node (node (lf 10847144912193109418018) (lf 7969876236634862157862) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1876069) (lf 94568469331996) (lf 9150639002936354357302)) (node (lf 105015642841255) (lf 7584194667) (lf 119860458373196) (lf 8855464088253328293964)) (node (lf 7046995977) (lf 16577781943) (lf 7527091322972686172188) (lf 74771756957704))) (node (node (node (lf 88520954912905) (lf 7010483405318030360596) (lf 88520954912905) (lf 88520954912905)) (lf 136903762026649) (lf 3424615) (lf 9150620983040286703660)) (node (node (lf 11342766217) (lf 8781587024572645507120) (lf 11342766217) (lf 11342766217)) (lf 131407277777095) (lf 125355600674856) (lf 119860458373196)) (node (lf 8120508441) (lf 132507192090855) (lf 136354072559706) (lf 8855491114249139077204)) (node (lf 1704141) (lf 2040033) (lf 8265060165114212745244) (lf 74771757088776)))) (node (node (node (node (lf 9887797112474236461060) (lf 8781587002582412951560) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16107839692) (lf 3162411) (lf 123156577386536)) (node (node (lf 1286292) (lf 972865486348091418) (lf 1286292) (lf 1286292)) (lf 6510321693) (lf 3219847) (lf 102266795671606)) (node (node (lf 3154468903) (lf 1071978764487606346) (lf 3154468903) (lf 3154468903)) (lf 8121032805) (lf 119858847760436) (lf 126458870415456)) (node (lf 12819316918) (lf 958563) (lf 98966247473176) (lf 9150666053121420951658))) (node (node (node (lf 99516339658901) (lf 87963077918732) (lf 99516339658901) (lf 99516339658901)) (lf 118761551593620) (lf 3490121) (lf 8633913990591875072044)) (node (node (lf 2886000675) (lf 7969849211738563002400) (lf 2886000675) (lf 2886000675)) (lf 123710025113761) (lf 100065759117336) (lf 8043735279319965663286)) (node (lf 3959873587) (lf 1080992019110461608) (lf 131953878499386) (lf 8412670172889455689804)) (node (lf 5436399685) (lf 958565) (lf 8634031073187070640152) (lf 5903633718300100444168))) (node (node (node (lf 5972893719) (lf 1071971067906097164) (lf 5972893719) (lf 5972893719)) (lf 5973385241) (lf 3277151) (lf 9150503889449974857772)) (node (node (lf 126456052383911) (lf 8781541983078813581350) (lf 126456052383911) (lf 126456052383911)) (lf 13134604257418382426180) (lf 1277980) (lf 126456320278586)) (node (lf 1107989974220161174) (lf 7584194661) (lf 128656551526476) (lf 9150666036628746534988)) (node (lf 58829979623499) (lf 13872496543863466164312) (lf 8633913981795782049820) (lf 8191075019440519381000))) (node (node (node (lf 720660063086346376) (lf 7969714097152671875092) (lf 720660063086346376) (lf 720660063086346376)) (lf 51133398212635) (lf 3285391) (lf 102266661453876)) (node (node (lf 15637815465) (lf 7969885257028256448574) (lf 15637815465) (lf 15637815465)) (lf 9076870068535266394278) (lf 136350717116456) (lf 131955086458956)) (node (lf 12752216242) (lf 16108085478) (lf 131956428636256) (lf 8486529214475047567450)) (node (lf 7449747535) (lf 3318163) (lf 8265096193911231774748) (lf 7231979435594699227144))))) (node (node (node (node (node (lf 548899) (lf 7674728314962298044424) (lf 548899) (lf 548899)) (lf 7449731143) (lf 3162383) (lf 9150611967044938924060)) (node (node (lf 50031738740763) (lf 8781695095570539806740) (lf 50031738740763) (lf 50031738740763)) (lf 12765561280206010400794) (lf 3457393) (lf 125356405981236)) (node (node (lf 10994736881380318609451) (lf 8781650082664010203198) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1908841) (lf 119858310889516) (lf 126458065109076)) (node (lf 4094124061) (lf 13577312605488510992432) (lf 136354743648356) (lf 8634103170363527299168))) (node (node (node (lf 5435957261) (lf 81366679191564) (lf 5435957261) (lf 5435957261)) (lf 14698586323) (lf 3424565) (lf 136350717116456)) (node (node (lf 6375596055) (lf 118753161723930) (lf 6375596055) (lf 6375596055)) (lf 6510338139) (lf 3473789) (lf 123157516910646)) (node (lf 1450033) (lf 7584161833) (lf 131953475846196) (lf 128658162139236)) (node (lf 6778691653) (lf 811059) (lf 7822257240352062128152) (lf 675614712372756488))) (node (node (node (lf 116558702772373) (lf 118753161592844) (lf 116558702772373) (lf 116558702772373)) (lf 1108007568621060294) (lf 3457357) (lf 123156845821996)) (node (node (lf 12081004712) (lf 7305703377987562766374) (lf 12081004712) (lf 12081004712)) (lf 7181492323) (lf 119856968712216) (lf 9150539923744552026166)) (node (lf 4094074901) (lf 13355938164705535475786) (lf 1835104) (lf 8265123241897275113548)) (node (lf 5436399625) (lf 8121147447) (lf 9150638986443679940632) (lf 7231799291609604079624))) (node (node (node (lf 5972959257) (lf 855765297221812244) (lf 5972959257) (lf 5972959257)) (lf 8120901657) (lf 3514795) (lf 9150566939844758159404)) (node (node (lf 57727649128487) (lf 891817184522125354) (lf 57727649128487) (lf 57727649128487)) (lf 61029942616135) (lf 125354795368476) (lf 8855392020763685584954)) (node (lf 8120623157) (lf 7315497005) (lf 125358553464916) (lf 8486511196778003169364)) (node (lf 44535388921925) (lf 761917) (lf 123155772080156) (lf 747672309900558344)))) (node (node (node (node (lf 1122313) (lf 7674737322161552801800) (lf 1122313) (lf 1122313)) (lf 6510223437) (lf 3277083) (lf 9150359772062875484200)) (node (node (lf 18143888236557) (lf 6494001593950499291158) (lf 18143888236557) (lf 18143888236557)) (lf 14899962066) (lf 3375481) (lf 136351522422836)) (node (node (lf 26941055131661) (lf 7969930296323065118788) (lf 26941055131661) (lf 26941055131661)) (lf 66528037642343) (lf 131952938975276) (lf 123159932829786)) (node (lf 1564735) (lf 16175194321) (lf 131957099724906) (lf 8855473108646722584676))) (node (node (node (lf 5436219409) (lf 891794094777597964) (lf 5436219409) (lf 5436219409)) (lf 102762974726248130400632852) (lf 3506491) (lf 7527091331768779194412)) (node (node (lf 10625473221738958618640) (lf 1071961172301299738) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1843297) (lf 3383707) (lf 131953610063926)) (node (lf 132503030833321) (lf 128108608659625) (lf 136351656640566) (lf 131956831289446)) (node (lf 15302492357) (lf 2023635) (lf 123155503644696) (lf 5534689829625983565832))) (node (node (node (lf 12282175639) (lf 87965896540172) (lf 12282175639) (lf 12282175639)) (lf 1108007568620961942) (lf 3424597) (lf 131952938975276)) (node (node (lf 56628540153895) (lf 7969849215037097885734) (lf 56628540153895) (lf 56628540153895)) (lf 15772459235) (lf 131951596797976) (lf 8634103147273783115830)) (node (lf 4228309031) (lf 1949931) (lf 1966192) (lf 8634085144969901506636)) (node (lf 7047094341) (lf 2040055) (lf 9150359765465805717532) (lf 747672307484540936))) (node (node (node (lf 119307280507029) (lf 972858889278275604) (lf 119307280507029) (lf 119307280507029)) (lf 15101272217) (lf 3457381) (lf 8634103141776224976940)) (node (node (lf 7046832169) (lf 1071971067906097194) (lf 7046832169) (lf 7046832169)) (lf 108203214782563847118798918) (lf 136349911810076) (lf 9150611983537613340730)) (node (lf 3557105689) (lf 7584211047) (lf 126458467762266) (lf 9150611997831264501844)) (node (lf 100344827939109294114947140) (lf 210014640521278) (lf 131951865233436) (lf 8781397851398063046664)))) (node (node (node (node (lf 1376393) (lf 936823494653067272) (lf 1376393) (lf 1376393)) (lf 132506252353741) (lf 3227943) (lf 112161460944936)) (node (node (lf 10738704532) (lf 855771894291628058) (lf 10738704532) (lf 10738704532)) (lf 6241869853) (lf 3473785) (lf 9150539922645040398388)) (node (node (lf 3288719399) (lf 8560226107782356140102) (lf 3288719399) (lf 3288719399)) (lf 7047274537) (lf 1474612) (lf 131956025983066)) (node (lf 12819316918) (lf 132506789224625) (lf 92369177608216) (lf 9150666049822886068324))) (node (node (node (lf 46731190542357) (lf 999880487445102604) (lf 46731190542357) (lf 46731190542357)) (lf 118761551708308) (lf 3227975) (lf 8633895976193365557292)) (node (node (lf 15033704604) (lf 1071971067906097178) (lf 15033704604) (lf 15033704604)) (lf 12986944727638820388896) (lf 85772107743256) (lf 8412634131997808754742)) (node (lf 1466419) (lf 132506789388457) (lf 123157785346106) (lf 136355548954736)) (node (lf 6912860231) (lf 1728691) (lf 131951596797976) (lf 7010429355525432049672))) (node (node (node (lf 18143619768329) (lf 4966400012) (lf 18143619768329) (lf 18143619768329)) (lf 66526963769429) (lf 3391835) (lf 8412634126500250615852)) (node (node (lf 127005875314855) (lf 891803990651093030) (lf 127005875314855) (lf 127005875314855)) (lf 107598678076773038304280644) (lf 98966515908636) (lf 116560715481146)) (node (lf 105015642742935) (lf 7315742821) (lf 123158993305676) (lf 9150611993433217990732)) (node (lf 5973352457) (lf 2023607) (lf 7822239228152575868956) (lf 972852292208508936))) (node (node (node (lf 119307817394325) (lf 7305631310497920057364) (lf 119307817394325) (lf 119307817394325)) (lf 136904298930329) (lf 3391851) (lf 8855491092258906521644)) (node (node (lf 15637749927) (lf 7305793463174249873470) (lf 15637749927) (lf 15637749927)) (lf 128108608413863) (lf 126455112319016) (lf 123158993305676)) (node (lf 1531963) (lf 131957436268774) (lf 125359358771296) (lf 9150639019429028773972)) (node (lf 1679556) (lf 1974497) (lf 8412634117704157593628) (lf 999873890375516168)))) (node (node (node (node (lf 9887797121270329483268) (lf 675621309442588684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 131956429430988) (lf 3195179) (lf 125355600674856)) (node (node (lf 10738704532) (lf 891803990382395418) (lf 10738704532) (lf 10738704532)) (lf 6241820749) (lf 3375485) (lf 8264979114614571089974)) (node (node (lf 4228243499) (lf 8781623070961850581072) (lf 4228243499) (lf 4228243499)) (lf 66527500738601) (lf 123157382692916) (lf 128657893703776)) (node (lf 5033746499) (lf 958547) (lf 100065759117336) (lf 87968782221324))) (node (node (node (lf 117108525703317) (lf 2818785292) (lf 117108525703317) (lf 117108525703317)) (lf 14967054535) (lf 3162443) (lf 9150422824656682041388)) (node (node (lf 12148121769) (lf 8781587015776552484896) (lf 12148121769) (lf 12148121769)) (lf 123709622460577) (lf 102264782405656) (lf 8265096208204882935862)) (node (lf 12282405043) (lf 1117024664621449384) (lf 136351925076026) (lf 8486457149184428113996)) (node (lf 5973270597) (lf 958549) (lf 9150539907251877609496) (lf 6124994647185017716744))) (node (node (node (lf 18143619751945) (lf 5903633724897170210836) (lf 18143619751945) (lf 18143619751945)) (lf 66526426865689) (lf 3318163) (lf 8412670155297269645356)) (node (node (lf 15436529831) (lf 1071947978161864742) (lf 15436529831) (lf 15436529831)) (lf 13134604257418583777348) (lf 112160655638556) (lf 128655343566906)) (node (lf 1107986125593821334) (lf 7584194637) (lf 131955086458956) (lf 8265123246295321624660)) (node (lf 12175256455500821782594) (lf 16712016089) (lf 9150422815860589019164) (lf 6494001586253917896712))) (node (node (node (lf 972865490711134356) (lf 8560009907512451268628) (lf 972865490711134356) (lf 972865490711134356)) (lf 52232909840411) (lf 3342703) (lf 112162266251316)) (node (node (lf 15637749897) (lf 1044939574134521918) (lf 15637749897) (lf 15637749897)) (lf 8781695141208057757862) (lf 98967589650476) (lf 136353133035596)) (node (lf 1556667) (lf 16040935654) (lf 136354475212896) (lf 8634103167064992415834)) (node (lf 5302214727) (lf 3482023) (lf 8412670146501176623132) (lf 7305766411889671651336))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7969876220142187741192) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 7449862223) (lf 3244303) (lf 9150638988642703196188)) (node (node (lf 10404224882845128286226) (lf 7010483406417541988374) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14899962066) (lf 3482023) (lf 126455917625396)) (node (node (lf 10994736881380318601250) (lf 8781695118660283990078) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 62129454243941) (lf 123156845821996) (lf 128657088397396)) (node (lf 4094074925) (lf 13577312604388730732592) (lf 128658296356966) (lf 8855464099248444571744))) (node (node (node (lf 2214731785) (lf 792714901499052044) (lf 2214731785) (lf 2214731785)) (lf 1794259) (lf 3359035) (lf 98967589650476)) (node (node (lf 6375858207) (lf 104458571202586) (lf 6375858207) (lf 6375858207)) (lf 12913153249393756454942) (lf 3506557) (lf 125356540198966)) (node (lf 62125695672361) (lf 8121032745) (lf 1490998) (lf 131956697071716)) (node (lf 55531042086981) (lf 679987) (lf 112160387203096) (lf 74768535617544))) (node (node (node (lf 116560313385109) (lf 87963749056524) (lf 116560313385109) (lf 116560313385109)) (lf 999917878626533526) (lf 3490125) (lf 125355869110316)) (node (node (lf 15302230184) (lf 7969786164642314584102) (lf 15302230184) (lf 15302230184)) (lf 7181459523) (lf 123155503644696) (lf 8265123229802647207990)) (node (lf 11363716799950764785684) (lf 13355938164705535475754) (lf 1867876) (lf 8412697194487219961932)) (node (lf 7047159879) (lf 974951) (lf 92369446043676) (lf 675614715862499336))) (node (node (node (lf 5972893705) (lf 891794094777647124) (lf 5972893705) (lf 5972893705)) (lf 15101272277) (lf 3375461) (lf 8412724198492798189612)) (node (node (lf 2751782921) (lf 1044939574134423594) (lf 2751782921) (lf 2751782921)) (lf 61029942616103) (lf 126454307012636) (lf 9150539925943575281722)) (node (lf 3691323417) (lf 1957999) (lf 136353669906516) (lf 9150593983432754987092)) (node (lf 44535388921869) (lf 1711431637323710524) (lf 125354795368476) (lf 7969741112153366380552)))) (node (node (node (node (lf 9740061028098951421956) (lf 8191246156226359771144) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 7583965261) (lf 3490077) (lf 98967321215016)) (node (node (lf 15944730714125) (lf 7969741119849947774998) (lf 15944730714125) (lf 15944730714125)) (lf 6510321755) (lf 3408249) (lf 8043699249423435006004)) (node (node (lf 11068532865974057410572) (lf 8560226106682844512324) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 7584161895) (lf 136350985551916) (lf 125358956118106)) (node (lf 34638576148511) (lf 16175194289) (lf 136355146301546) (lf 9150621013826612281444))) (node (node (node (lf 1220629) (lf 81368826675212) (lf 1220629) (lf 1220629)) (lf 102762974726246480931749908) (lf 3522875) (lf 7822239236948668891180)) (node (node (lf 123705863938201) (lf 972886377069330458) (lf 123705863938201) (lf 123705863938201)) (lf 53332690018337) (lf 3408255) (lf 136351656640566)) (node (lf 16107577516) (lf 132506789404841) (lf 1523770) (lf 136354877866086)) (node (lf 15302557893) (lf 2023603) (lf 125354526933016) (lf 666607513386516488))) (node (node (node (lf 12215058583) (lf 972865486348091404) (lf 12215058583) (lf 12215058583)) (lf 1108007568218308758) (lf 3473749) (lf 136350985551916)) (node (node (lf 10847144907794660253730) (lf 8560145025396877279270) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 15772475619) (lf 136349643374616) (lf 8855464076158700388406)) (node (lf 4228309015) (lf 1925346) (lf 2031736) (lf 9150593979034708475980)) (node (lf 5436383241) (lf 16712130743) (lf 98966515908636) (lf 74769609474056))) (node (node (node (lf 88520954929289) (lf 1044916484389945364) (lf 88520954929289) (lf 88520954929289)) (lf 16711884953) (lf 3506533) (lf 8855464070661142249516)) (node (node (lf 7046766601) (lf 8560145030894435418160) (lf 7046766601) (lf 7046766601)) (lf 108203214782563847118798886) (lf 1376296) (lf 9150639005135377612858)) (node (lf 8120606761) (lf 7449960551) (lf 128657491050586) (lf 8634112170965712289876)) (node (lf 100344827939107644646129676) (lf 210014103650366) (lf 136349911810076) (lf 792708304429465608)))) (node (node (node (node (lf 11275534473) (lf 999873890375778312) (lf 11275534473) (lf 11275534473)) (lf 131956429430988) (lf 3309863) (lf 116559507521576)) (node (node (lf 10738704532) (lf 891800691847462938) (lf 10738704532) (lf 10738704532)) (lf 6510321749) (lf 3506553) (lf 8634058110177997701172)) (node (node (lf 4228259887) (lf 8781587036667273412678) (lf 4228259887) (lf 4228259887)) (lf 66528037642341) (lf 112162266251316) (lf 136354072559706)) (node (lf 1564858) (lf 16174948529) (lf 94568200896536) (lf 9150639029324633423974))) (node (node (node (lf 46732801155093) (lf 1044916484389896204) (lf 46732801155093) (lf 46732801155093)) (lf 972894631594852500) (lf 3293511) (lf 8855256905078282829868)) (node (node (lf 15033704600) (lf 999917870841004058) (lf 15033704600) (lf 15033704600)) (lf 123710025179345) (lf 94568200896536) (lf 8633995060882726027318)) (node (lf 3691421747) (lf 136904835899561) (lf 125356808634426) (lf 8043735291414593568844)) (node (lf 1468229558850871362) (lf 135255098540210) (lf 136349643374616) (lf 7674512142180183867400))) (node (node (node (lf 2214797335) (lf 972881979022753804) (lf 2214797335) (lf 2214797335)) (lf 53332287332377) (lf 3473755) (lf 8633995055385167888428)) (node (node (lf 12215189671) (lf 7674737338654227218470) (lf 12215189671) (lf 12215189671)) (lf 13134604257418583777378) (lf 100066027552796) (lf 123157785346106)) (node (lf 855784546461073558) (lf 7315742797) (lf 125358016593996) (lf 9150621000632472748108)) (node (lf 7047094281) (lf 2039929) (lf 8264961085922410414108) (lf 7010483398720960593928))) (node (node (node (lf 119307280490633) (lf 720657309206052884) (lf 119307280490633) (lf 119307280490633)) (lf 1117015867454554264) (lf 3441003) (lf 9150638997438796218412)) (node (node (lf 97318121824393) (lf 7969876249829001691198) (lf 97318121824393) (lf 97318121824393)) (lf 131407143297191) (lf 128654135607336) (lf 125358016593996)) (node (lf 11584834534455804051498) (lf 131957436268774) (lf 126458870415456) (lf 9150666041026793046100)) (node (lf 13960323268) (lf 16644964576) (lf 9150503880653881835548) (lf 792708306174345224)))) (node (node (node (node (lf 1216014783430770704) (lf 81365605449740) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16107962577) (lf 3309867) (lf 126455112319016)) (node (node (lf 2214846491) (lf 972868784883023898) (lf 2214846491) (lf 2214846491)) (lf 6241820701) (lf 3391869) (lf 112162400469046)) (node (lf 7449468971) (lf 7047258153) (lf 125356405981236) (lf 131956428636256)) (node (lf 1613893) (lf 974947) (lf 7822239225953552613400) (lf 104461456883754))) (node (node (node (lf 117110136316053) (lf 104457765601292) (lf 117110136316053) (lf 117110136316053)) (lf 14967054487) (lf 3195211) (lf 112161729380396)) (node (node (lf 15369347241) (lf 891803990382428198) (lf 15369347241) (lf 15369347241)) (lf 15101206689) (lf 1245208) (lf 8486457137089800208438)) (node (lf 12550840499) (lf 59930564976683) (lf 1671244) (lf 8634031101774372962380)) (node (lf 7047012421) (lf 958517) (lf 8412724187497681911832) (lf 675614713715015688))) (node (node (node (lf 2214797333) (lf 7010438369321756573716) (lf 2214797333) (lf 2214797333)) (lf 8120967257) (lf 3408225) (lf 8634031084182186917932)) (node (node (lf 1384489) (lf 7969930279830390702118) (lf 1384489) (lf 1384489)) (lf 15638241477) (lf 116558702215196) (lf 131953878499386)) (node (lf 1107989974220062870) (lf 7584194605) (lf 136353133035596) (lf 8412697198885266473044)) (node (lf 12175328513094859710530) (lf 136905708339416) (lf 112160655638556) (lf 7010510420318724866056))) (node (node (node (lf 972861642219094152) (lf 882786895791685652) (lf 972861642219094152) (lf 972861642219094152)) (lf 50033349713947) (lf 3375473) (lf 116560312827956)) (node (node (lf 1044931881915957384) (lf 7969930293024530235454) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 9076843046387410583718) (lf 100067101294636) (lf 119860995244116)) (node (lf 1532082) (lf 1974385) (lf 126459138850916) (lf 9150612001129799385178)) (node (lf 6375989323) (lf 3178761) (lf 9150539909450900865052) (lf 7969849198544423469064))))))
set_option maxRecDepth 524288 in
private def p14450 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x258210ac21503e5101616182d6807314a401c808d011e21c201cc529104a022c423403786b20d8c2024035844208b2019c037006612e401c84c2806700d40198518806f12d426a803709bd0abe161810103b60d220c9c2250515002608e800912ea14bc02781930a9e09bc1f983f104fe0aac05a8487069a0abc41484e109c613ac27482a506d62412414c0830a850abe45188a7115222ac44a88ad055e0d0c2bc47d589120ff41c1442b88f210aa295c48908da0b52294c83d1126024443145118322149a256c183132d10162ad849b0aad0ffe17b858d06be142a17bc35306b214320c7c18f06b60d542c6418f8b020d4c2c14021801e0082004c9750a5e013c004806d00e201bc0c9811d09b6020c010411d8a4e0644297406f84fe150a004c27f0012150a007c82910e6023c4244009801225844ba852f0326149c00782590a81003e26d804f00a2020c28888a5115201bc08e818f001d008641f8894801f21b445988450faa05a40a6800b0042003c44f83ff01ba12b420288b903fa0bdc457451190da226c04888448013066c00444d788a208b2224c21f03e5002613f80090a8625d4297852709b6020c2a283f5090e15340c8834d115a0dac2a54009809e01ac034802f04fe25d42978511007e002426b85290a560a6c041822104aa08b422484530ac30a941414009855a09fc00485610322138445488bb011a215a004c051032222dc042808309be095445d88570ffe05a400448b7855a22a444a82af08ba22aa288c2ad12ea14bc0248223051622dc288851b09aa020c22e8191054a22aa45bc9750092088c145852f04be0ab40b284d70a56117404182a5116d15862b082550ad1268e05780989343149c4cfc1650a2925d604c8069013524e649c83f890cb25d4115448b8772122a41fc865012220fa414c08b011a20a2427c08f109d26761528532933703c406c4999809a088c0dc824a932f0d64080849d084605da4cac0f501b1264e100819d05d606da464c3c707d51fe64c987f901ce23224c9c0ed01c203ac3f5499186b6260a4c7c2671293088c4a4498d85860b6a415c1e703ca20aa4c5c38507fa12524c4c2f701b9006e1008343023e00940f3801b0806104421981df03c200142568085020d261e23184a2930b06340bd44b388b212cc22b847906d60d141cf83e891d304041b588e8911f053c447498385820b5a4c0c2ef08e2119a4bfc2b312fb118c259497b807605224bcc36b07d511de232847692ef12241fe838692eb11442514973854a0a3c1594971844a08d24b7c13f02fd25b6213846905aa0e8c115496b87aa093a4b4c13d12bd056e1ea815a846f088c11b4967891211e41a449658762258e0d582e092c3088c11a495f87aa01340ad440f881e128a4aec45f056124e6226822c8917122c1ed4815827e05ea225c44b08ed101e21a8406895b0804202434b859e0d2a254c227050d129e1678378894b089c15482868943088c119449f8722205224cc199092705040bf448786f60de423ec2cf069d02b617181b88013002404680ac88f70b3c17f407380e60042239c4a308c60ac20afc3d502b1055e0ab83af02bd0b661dd82d885b70eec16d4147877e051a118c3bd046108be1de822e845b0ef4116422b877a08aa16ec3bb05b90b561dd82d485af0eec16b446b892611ca232c49308d510f6250849e880b12642024433893210f2217c433085d118e232846288b3119422c445188ca1142223c465088d10ee232843a881f11942074479890e11e2222c487088911b6243846c875312b41d44471895a11c2218c43108f9116e23d845a87cf12a41f344a3894e0f9a24fc49f07cd127624e83e6891312941f343f989460f9a1d4c4890751001e1fc8006815b009c056800e80d301a40274877815e0fda210c4870841126e166834e89231244046808b105d1246426808f10ed1176155827f844e0a2a13dc27f04f624a2204c30f1271007e204801e887f05a437042b98572092a20ac415003d107e24d843e8817023425a4405880a007a067c40b019d105620a80d08803117420f40ad880202b2214c4a10851122e1f3848f0942127a22ac4a108a9112e2498490884f1284225441b827606440bc44118932106a200c41109161002211c4ad084d04ae211812a92530ea41f38929091112ae1f6848587ce24a4255441d8936107220ac4850829101e203801e886b122c21a4417882e117421b495b8176033a242c48b080d103623d840c805700ac09443fb87f6105a23ac4af094211d2205c417003e0fec20541298252108e00f8423093210121fec3fd090925661e083eb124324841ed4957809a05724aac3c107d9254e01d8951827a05224a7c22304d225224a6c3c907d9252e01d89469293010411a4947827e05224a2c2b11287112c250845e9283088c135893f807a08d249ec13f007e0522226c493089910b622c8465085924ee2248453895a114a212c493084924e61f48383095612b423f493780e6004a49ac35b12670eec16e893187ce11ac24984a280df01bc058492f87960f7a03cc0790025093603a827681fb03f400a4247849a0eb4123492d8492091c1e881b885770aec155492b8526076c1ab828107ce114c494c4ad0939249e2478469894211a2492c29303b60a12491c28f05052486246891f895a12aa1edc3b907b5) (q (ReplayFast.packedGroup 6 0x1cfc1ac86508e9b27e43b347398e9e1a643bc89250f151cde39c8299051e1cda39cc73905261d72334c3a110c9158611085608ca719a41ab83590ca519a63a683650cd1289e513868c94c3096c2de49d393a619e2496c2530d950aee0b2825514b9093637c817f076a050413f81f30136026412682bb00d224b252fc25f0e011a663bc82210ecd1a563bc8767052208ba349c6930d32094c34a469384be09643494a5d84b21af252dca5714b31abc0b0862494af05bc0b286108b8705bc2ca45bd8b86094c2de4a5582de185a34bc2a50d2d294e1dc843c858b0b141b4834694a30de417c4a4f827e01040a446f99282292a314c6290df129360ed842492370a941b781db12351a3e14c828f0d1d292e05b8098949329240b1816d0c2129262ce81610b29291e51286af02c616da3ddc36b0f750d160ed8344948b0dbc4c288c89487290c1ab83590cb5290e33b83650eb1290619b80c4943328641f74a3f86560f7a31bc35906a618da51ec3d301aa0b2c19682fa8df3192c1b286f894770b2c0dc4a39844609a411945198e42059435244ab835207d2212c28f093a114c1528281074228642554147877e0fe42128519028d28de1378a35866224ba519c30507bd28c61298a06945f0cdc1ef42458446091233ac32106361e42336c67506be0d6c3364a2d823204a233ac79106c619d2515c3c3091528a60c3864a848b09a41224a27830e193a512c16502e21672511c20d0561288651086f505261c32510c28f05321bca50fc2c30636097c16b8a1d924e0f6a482c03d1209286e0a088b2943306340be432985960ca417049ed877227b24ffc35513fd285e0b58678942b28542fb82990c052856150829b0e9d1cf614c829b0bbd17ee3b082930e7917e62fc828f052a17ea2fcc75d053617e2509c1a514231d442594871834a22bc3a8c87108dd173e3a885ce93e706244f94a0f86b219c2300c29f0c011d1e148829d0e8d28361b1864a8c030a4414b860094170a4414b870c94130dbc1e383e8940f08844324a0582ca18ca318c1650c61280e0d3896c9403061c4e7474585220a7414b874493ff0d643234499893205f24eac9d508dd27f60b2862a93f70a5c2eb49f982ca1af24fbc3b302fd27d60a083d302b921961de886493e7061c2e445e5852e17924f8c3d5009a09224f7c3f908ca26c24f6c31b10ad27ae18d88ae93d30594358462f82ca18ba4f3c1650c5927961aa89e48c530d641ab86288ea3062c31346578ea20d8c1b086568ea319b41b2875093cb0d641ab865493c30064251844703dd17ce380829b0bc117c62f989e10be20a642fd49e185360a8439c45f3853a0a5c14f85f293bf277c4f049e38bfe0a843a149e18de20a842f049df853a0a7c2ef49dd8e1619ee33d867e88eb0b0c23a49db82de186a4ecc36f0d0d275e493883e93ab114411849d382d2183a4e8c2cb0652258a4e7c2c306aa273649882d69397060436a444d884a11324e4c1810dbd26a61eb83f6913705bc30c477b86de1dea33dc1650d41115e0b286a2873b05c42d9439b87e21c5a1a4c9a90cf509161e68244850b226c1cd839d0692115c142489b893a259c229889a937726ec345430d861a22da4e3c1cd0561271619083da93870594356444d874a051a207c44d028a08b2049c40f012527062408382937f0f1c1b683e8937b0f2c17c49bb831217b249dc281127608aa4dcc1a512da123a4acc78b054a1e0a24bc451092e20fa258c36b12b10fae23c84b107d526de1dc83bd0d2926d61b688c888ef11dc16b49b382de18824d8c1a5131926be24783da8cf719ec0c285ce93570eec4d549ad82ca1a9a4d5c3550586259a4d4c181031217624d3c1650d55269618b868a92170c1c48542ed878e0bb2425c26b109526561048994900b072c402434586d60d12457c355115d26361aa898c93230c1c4c8450986ca14224ccc1ad0465226e1d1828481a702ec069484f884e08b2045c08b109e226a4cbc319061e0c843c74995838a073a4c3c3d305960be23abc771034e1d5a490c3c112420fa24c0c29712eb0954245419b82fe066a4adc2f30371242e160899106da2602484c36105a9211614882210455074e4c382b4811702440458844839f24240e781d31229242648481d71215241617083b1047120160e1880485db0db417648978176033a430c11b12b5212e1ea8998806b0a4401a43a987521232402c1bf10092106161835505ad0c0616082d485fb0c041d582fc811f210444b808f10952106048808b10811eee1e083e880f7012403d44a785fe129c180405b80b61eea3d6c0570f5921763dd80530f610176031806100b2217202ac05500ba218245dc8ad12b922e617a899481a7046c069445788f2115a45bc3c307b522ce11183d5076d11d61b08474915f0694259c2c305a911d60d1831b05a90d161a982a509660e8c1d0834508ea0fa2259c2a506a612cc14048ad86b60a5c1298319034a25b2140c28f054a0a02455c06300ce0ad2241c46509050c462c5831109f522a61d5834e914f0b1449448a5852e0ef443142af86ae0aba451c389043d227e48f83ea912b126c4144873832223a2438c451045500de1b2803690c704ec0c884ac90af10f4424c48f107f0f041ed4829835e07d2284c36106ae142424d850a8a530a8414a85528a3300bc04d44c384ce) (ReplayFast.packedGroup 6 0x19ce193860e8c1b1a3c308460b94aa19fa18ac315064e0c4c30543158ce60c543064261868e0982349c37d07311a3e0c886128b7b1b840c886ae84c329842de82610ecd19de4ec86888b7716ec34145c580161714390466d82de0c4c30f466b809a06e41234665809a055a331c92d0d89197e322870b04a61c82322c25914bd171632285c48caf1a34312816d0b6d194e357862502ce16da328c6d503221a82322c717054a1c8231ac7f901de03b407487dc8c63026c0238075813201d404d462f832e0562314c69f0d4207b43514627816e02522e2c6fd0e2e07b438545c382e2170a2ddc9db0e4107be34186810cfa07bc33f45998f4225da230c0bf018611661ce845888b7094c486445994b21a321ceca5713a50d1e12c82650b310b0e12c82650b7508ee12c82650b5108c60d284468113001c1fa834708b6022422c844f046208ec0cf883f091e11a416e4231868e116c2278231011200f4161839d08b50d1e18d845a85871164227845b068e022434482c3134a088c119819f13ae0b52094ca250251116e2498089068e11844a0845a88b3022413380068753004c07f4347949e022209ac30b0f31022622c817f027e05042e2800707ea189c0bf8141027e04d422c808907520eec1d2829104420d1c500831713850d1e16183bb0d1619e418b83c5068d189e22c817f027e050433d45c5934e1a2223fc36b131620fa118c3c10461116600383f502fe118400384a507de04fc38587170522088422c847e8b4f11a44e044598e2e1cd4148822108b111fe0d2868914522192230c3f3000d11660d28319142100c6018829105261d0a018c763053a1d2a003c4590062001c0bf8141027e0fa64d68684806311841f4817f028200c428c446187d205fc09f868287d305fc230847f07d205044d343e988fe0fa4230817f028200c43698163128217121f4c47f02fe05041f48461134d11fe0bf8461027e1a22230c46108b30fa44a0817f028200c4523845882570e04095445982fe04fc22c4477874e0a0a230c3550782287a094ca170b35045e08b802d0251116e523868c88b300c4346442586aa08c21f4c00700621ca41f480310e410fa6018873300620fa41f7896f144e0eec14b89ee880b0f544ab43ef86c60d5433b43e980621c2a1d4c9fd0c4d0e9622b8680868f0ea41ed423187b6123c2348404806300c400382310e310a9e44f847e846308c4018871c803f007c22d82a6846300c4322834704fe00c437c870d07e21c041488230870b09a41ef434787e209fc018894b129e0e141f8871f0e1a253c1a383bb0632273a1c2c7010b5a0f94386871f05af088416b434785221c0216bc3550632069412d8a1084630eec38f868306322802106c253084905d61348960826f25fc1f64031800e00c409b83f10e4d04de018813704fe001c39286f7028f0d14387410b84de0f7a018c007026e042c4b78147051e0eec1f482a5046210f422f8175149a00c410687070562250413085b28463042c4b782d7030e08c216bc3f10d1505d61f886fa828f09fc08583f10e2904de09b80070a8d04de00383f1089e09fc085871512de0a3c1dd83f10d161cc43268187091211b44c6819f03e9042e00383f1089e0f3413f8a4b129609bc4a0838507de0a3c137894b07760f341f8844f02161a240c3848908da28cc16b83a5028d042e15283bb06d60d1c0c38a33021611fc0ba891f028204dc33c43858776190c38986810dfe061c14b8a33139d0d1e152828f087a12bc50c410b85860e140858477068d113e336835306b20d54337423584e608d21f5c3eb068f0b0c1a34447926212ca1f7c64b07de1902222c483070d109610888ba87df0a5c321864704420c641f7440f915a2702206c1670b350b26185898280630a5c0188689034a28a45184031852e0b2401882970c7e094c0d28187140d0fbe1298a1287d3279432b43418776273a164c0310cf9001e4b78006858f05cc2d342bb82d2167213dc1270c3106360c68814849b00bc4a841ef854a07b60d0820d04a625144224007800e1be40f783f1089207b2118c3f10c9907be520800683db27dc4b1417588fe247c4c283ee826f0dac1e483e8800f001c0bf8089876a0a2a043c2a30951002e3a28736800f001c12686f90d061a4c04386810d1e18a433e822103420834005884503b6109c34b895c810f001c37c867e800f124c1268006806308840ed825300170684106822b03da111422740078df218bc3a280070016061c01886650cee196c11081db04a6068449d4031830e18c4018822104aa0a942078461144500c60c389e680170efc0058a4309461144018874b04a60684106823103a600bc054809c80630efc24e891f094611642b0803104a606845034031877e1d6435c842507920a9409b827b06820fa2005c00b02ca00c41b283570c6900c635b83590c59002e0b286a3077e128c2318255140e215c15289c6800f1be431780890ca6001c0c38a050cd5001e3a283bf02ea128c223845108b20aec365874f0d321de43c58739026e06841e4892b1252076c0f7869501460b24163800b0062021c206800685770aec3a283bf094611440b286b30d8e0684422462f8e9a18bc35d81650ec518be328865f030e18bc331465f877e197c3ba8a4d0e85197e1df89e902ca293436046518ca20d941ab865e8ca3))) (q (q (ReplayFast.packedGroup 6 0x22a41e583f301ef11241ba814680f30fcc243834d08ba11241448147060a06640be83f308ba0a245198449090e0d3425380f70222004c03c807700ea06742ab83190ab906760ce84e909c613ac1a284e0833b00e428683190a8d066e0aa85250a46147428d83450a2d05562938163097d034e012854f002a0fc41e7830507e6121c22e834d0512034c224814782a6051c2ab83070ab9051e0a3857b0b1a246c2b84147860e15d40a3858082a716242bb85870ada0d142ac40d381aa129a025c493032d0096012860b0616151a012c627004a0ebc1e9819a804b0674069802500960c140a9862905f1054e243819d01a6009402586290c4e0c1417f815502a606620aac30505fe189c0cd80d507e205520cec28908ba0c1414583ad07620be41fa848682ab14ec2c2402583f200940ce80d3032606fc0d787c481a706740fc82ab0ce60f440d880d3056e06bc40240d38b0a055406941b18446099c125419d848608fc13f82ab0ce616140aa899901a5055610a863081a7159c2c281f90362157c0d381c7100d00963138305004a1f3c3f987bf0fea09f40ce40258c4e0c140ee819d004a1ea43d3827d0f55009631381f901a61f4c40b820301460664171830502960f4c0aa82fd05061f94074811b082a008c012849f0fed034e182862703f2034c0cec19907a6055417e831505060ec4146839a81a706740fe82e3036e10dc1fd81990296055406987cd04fa1fa20eec2e303f21ee43e587c704fa080c0ce866503ba110421a81b68ccb1f1c3d281e303d206b43e246278a9e189c332467387e60aaa332c3cb060a0fcc1f8848708ba05f44de80090c530ec4127462787960c140ac83f102620444063415981aa0bfc1d981588a770c7c27d450d8a1a1634080853a83f318a40fc847d0c4e163a318c3190b21189e3f8880b0686204c2c28631090e08542af86650346200a0fcc7d10fe2202c1f983f108fa121c22e881303f20a2431346298c1618a4336c30b0b0919962af81b103b6064c2b9463188ba1f440fc84a90ae518a63e887f110160fcc1f8848708ba0a24409834d03f2189e1a1856e8c17162c2bf831907e21622301ca1d0669173e18d8432896717fc14b860286070c0c19c447b858214aa223c355088d11164b689ae835306a4119411f86b603ac22282dc8003235c46d88c500022142089c11f0236044c4654443844610f61ea804d049510ce4f58259143910b61b9834a88231b6c0c886a888070ef414f843c8803100446a82e511b9100617482e7122107ee0fd882c85070de423d837a840f20cc436808d10f507ee43a808d10cd019602b806300ca1f220fcc80f04fa202a0f3c13b02f1017e02f80a900ba1eb2067c1610d05001600280ce83bf081c0fd82b083a71a7c0b2867c823301044a84117862e069412c82dd124e2712016c4b3029a00b2082c2cf05f5040e0fc80a7022d00b62e789b4803b0a540c2843c803710b41414003815606140e940018686046410081e700360434001800103be040c20084428037079c0868343023200b4100801b003a100c2088433020a020c0f0440f84220d6c20746018382243a2fcc983124e22da2e7c4af08d22642259c3c71215105e30085f8872f27cc2e7433586aa12ca068c2eb1326105c0684087856225f41f64047854a2532005c0870182021c05f83f5001612ac19a80470c4d0cd60058087066a0e5c0d489048b8b11741444397872e07d400543978016067c24c8087066a126c1cb81f28a33153c0b2852688af01344f8815b876a056a1cbc27f0c62026c04c8397126e02a407f865f0556115c06a866a88af115c2c7853d0a5a15f42b388a50a1d115e33d81ef052e1464159845f084e1ae442284568a330a9434a81650d01002e04380bf07ea1be44e883f500150b3637886f3053a1bfa10cc291053a154a005c087066a0b34005821883df1464341400b859a001c04383350356182c13f85c5001607bc28c81650d2a18a2166c087066a0b32331c291140d195e12f8265098d182e17080f10c15194e18985488c1f01dc07f42cd859a258a18ac3d305fd07b634c8662810f021c061831503da021c0f98397022107b604381ed0221182e1d983ab0c5d0e4e0cb866483db0fd41c98965051607b22e1c39703e5086610c8692873308641cc440582821012043c0870e3a021c18ac3151282195a18ac9410b85021e06283f5010e16ec37b8652810f021c06283f508fa001c2dd8314810f0fd404345bb92a6292a15dc2bb0c2212160b58594862b1bdc15d86cb0c110aee0b982ba827306e4004824a810f1adc04383f50cbd021e1fa85bb02721c2c14b849b000e1ccc2428717010e0c52242c7330e160a5c15283158c9e0d6424241398c1e182c398849b02721cdc18a80870ced0c563368672827316ec14b83c104420a9433b83150ce61a5c0c1816f136604e430f8359114d1cde44d86808e63126c00346f185220a4c378471d8082026a242c7330e161cbc3708a09077a060c24246f78076026a365c6210c36185c30988a50c211ae633f88450d011ade04c809b007602da357c3b502911a6612f8a5c8c1f0efc4db45c38b86166c0b9860e8d2f0c4c36d424784a2091a34ac6a3054a1a9233bc83f1242123433b891f136605bc504861e83db16ec00581ef0b8a182c0b786190c2a07b430d82a50c31) (ReplayFast.packedGroup 6 0x64431c405b80b61f6402c888880b7019c02d408b8ca2095435281910dad01e6415888080df01bc44181e9106101be0f581e5105d017e3ab878e80bb0dcc082403980ba017c42e4003838a06ec4044001800613bc1938000800701e405f849b0006140c1ac854a800701e40608079007200041eb800b017e01bc1cb8003095608540628329033e1914048400380062684000400380f2000c04580c50596035450d8392818b194c000408b80f200e424d830503560ca41be808b07ea0e62045c03900f206ac19481b900de00041eb800b017e0e5c1dc808b0912108409280f10a06043c1ec807909360df403780910a7e07a400c840109cd02463318540811709e40b8829309b901e6000831b0a8d01d607b80fe80ab0474289818309f9012e37b819a8073012c2a640038006031402580390a49012e1908000807300e400180c1009500e6001800100ea000400183210b05000e02a8099018a145402a8003004a136c01c896f0a5e01e424d80c3028e152a03cc96f0a5e06740488503085a04042a5400380aa02540018079011604b44b7819d0a0605f427084d909ca137427481010306076c4d5419d800202f4277831d0a8d05f60be896f00020ee401b848908f2140c2a585430a7e151c157852e825b10b4048c0010a920c242a3408b80f2000c06280550002010c28f808b061210b429040798006031402a849b00f2010c04540798936000c02a809500020ee44b780c3006e01e404884d909ba13a4269810103b6060c1fa84e3093a259c22983a3050102464b78055012218fc28584b70a02076c041889901560fd4283409192de0154048819d003204b425e853903b6213405583f50a6904b602a8083020220ec26580ab07ea04b20cec5310202156a048c96f012214c42608083112602ac1fa85548123006442a883d03b6020c29c407992de131427085530a0a006403c884701560fd42b4408b8a36135428b852303b60242001c0c500aa00041eb8215000612e426a80430a3a098c045819d0a3e12ac13b419d86360002001c00303e505f64b781850a5d000e10a805500020f5c32b8003064e0c6c0ce856a8007000410a817d0cae08244b78055012a0f5c1dc832706260c6c0ce84e50afe14dc264842d0006020c055858111320cfc449419d842a12ac022827701160304268408b8116081a0bec001064e0c6c27880c10ae9025604a817101321384149828f02f902560c98025012a066e0cd829f05420a6c2a882150ac5066e26f829d052e05f626e821509c505c614d82950a5208542b4415389ee126c279412d800215e424d842d0aea0c242bb4091892204b444c8091108504b62488868818b0314000405580aa02d4000411d8302061c28040c582e212fa011c023019102d625f81710a2900de01b85090c7d015605b83f500aa00042a38075862e153202ac27f016202dc04d804100ea0b3424d80c307fe00bc02a8001077212fc2a185410a0609741108183127101d615f81f280ab25bc297404b8002012c19084f8809700041918173099900960c980990089008e09680ca8003153c00081b9004a0c141e580230216292a011c3cb060a042c1e58305070a000418280c5004603b406a804b0482055a011c0c5004a008c1f8804f008a02d410f805512de030423e827f082e01d425a84df09d613a427282d709c101560228013006604740eb883110d621e402a840a823b1ebc3d887a30f661edc046838109d5008e1f88025018a008c10f847d03e609fc0cd40f7817a04ba062c0c5008a000418280d3018e28ec24d83f107960de417d895101ad03161f8808f826204440624075832e0474010402587e6153a000c075004a000404780c1000219b42c5408f81820fc41f9837b08ba0d3414480f6804702f41f8812e800301d44b7802500020c142a7802301aa11f405e854b0a5e0664288808f028f0404281408f8396239203ac001004a01d42a7407b890e0d3203ac305001a023c24c819700ea0f3c1f881590a9a0c3c2a44075893200241e683df04ea09cc03a80b500f5023e047809902570fcc05b4113860a072c0e7408f8162023a076c3cf07bd023e02184db0396023a012c0250001034e1f880a382620442012c0ef09dd008e1e583f1094d00060a380ed00460674012817d07e6005424d83770892036410e8549000206fc3f64023833a03b406980250936153c1f883f308ba0a24249844902a6126c05f8449043a008c1bb80a302260b9407987f0822723ac0e188ec8147126c187850c80f314cc080856e80470a241bb80df089208740a984010362044c0008079038e0ba40fe88a110a6238c4708023021a028c09541c79162216448c89170046043405181ff025500060d8840105ce0b94000889c836306c417382e5117d06c647582e9118106760ce80250362153a0dfc2e9102506c61f880bf025d06760a3813081db034c01283050596261c18a80d501da04c401280d3060a261c1658315071e03b60ce80d50362044424d80c507e225bc2c784fb0a7a143c08080ed0fdd06c624d8378833b035400a417d862216420a3c3f10a9d023e04781fa81a70664012854f02fa14bc29380d30a06126c2a583f10a9a121c43940d38a4e030c05f851502c213ba03cc8cb05d223c2012c02501a6153c1f8801500f20eb40a3828b0ce5051e03c83ad051a)) (q (ReplayFast.packedGroup 6 0x24058801300b612d425d84bd012e13121c7c001039d0e2e2f382950e1d0e260b585b2870b05ac2d442b981220ae21c0c3b9093a108c0b5831286ff001c02a437d93921a2a1b9c00705990dc601f84c286df1dcc33080ad0dc9081e103862286a3061404b4345875a0ec452843438e8e1cec149875e863b1c6414b8702857f0c7415f85fc85fb0bf42f3433f8d52059434343138626167214cc2990d660a7435e429985320a5c358432993ba0a5c0f743278d36060c3154307860e0a6c15086b286470c840b58593053e16a2190c5d1053e1a8217ac2f50d7a0a6c2ea431d853e0a742fa431582d61742188c3110c810c4e2d98597015a168a188c6d5015a1c1a0a5c14b13fe1c92184c1690c250c1e2e982990bad0c0e0b585b0839b1ab40b585b48227044c4028803039a203217ec18b0c8d0bee32681830dbd0be60c5860885eb0a7c4fd42f182d616ba176c0bd04190ba612c870285cf099412c85b885cb0a4438742e385460a1a16ec26b01c90b5e1898722859b191c0c186d8858b19240c186da822b04540c2818b0c710afe150873a82bb0054040407180e2057215ec267035a128215cc9790e490636246891f031a25e20bcc1850322011c152808302f212ba154c2670941045e0c28116840b0aa410242b78202075204bc083052a1274211841a812702bc04b40198032024a157c3bb0a550a9e01f8950851b01043574289873e122a141c03b013906fe14e81a7037e0e7c1d08751121106760ce89ae850304fc021427d86de07520dfc361037d09e6160830705a909de14d848a84c7060c0c285cc8007000c40c8601122909760b88906849f03d418140a583460292001c99500062042125c26f079a28ba124c90711fa0d0c47342438cea1e4c18c879a847f09bc497423d89d20dac275423192de065a110c3bb077a1db210ec1850d3610fc309420d8d4e1ca40b4861c8413171c2e881690bdd081e0b486ac80a7016402987b480c3217c03087c281770c3422580ba840b089c124420393c60a7c14e85f6840308043aa83650ce108061b183610cb507fe1e382a507d907f60b086a083f70eec2234179885211540bc83a7124507e618c840e822f0a9408b41eb832e115a00dc29f0106088400d81e6822f020c14a811683d30bc40dc41e58be60a7c2f241e38b7e0d542e041e18c461a2c0b685b483bb074c37e419d86c206720e1c1610819000e0e1800281130b4c044406b80d6013a0ebc26b088507561aa83ea839f0ee442b40b5816a153a0e5c2910ac1071e1d28716837f0a640d382550889038e01f80e2836f0a5c334897483630f0c1848363091506ae1e683de83530a5c106419d853a280a0acc3d302b105f61a9847e82ef1a2c35681650e6905c60b8879906de1e6a0b8c36b06da1e5a0a5c3551419051e1ad836b0b4e0cd209ac2a7070501961b6806482170f34085412d88d60bb2091c1a503461d0208ec3550461045e4aa84af0852115423b8178822b17240c185d8820f062c0c2863c820b040405d40ff932e03fc18d83130f1903fe4cb879505a6265c09a40a5814a0c6c50e40fd86b6045a07dc77b0ef903e607c888b00b21f6a07cc06300ae1f2a049c79d012501961ad830705820e0c24182d480b7019402d40f7833e180a072c2230351038e135896081a3062c1b289e081770d4c16240ad820204ec0c8818302ed029618d82dc810b12cc14f829b0ecd009e2ce81910b45001607280271062001441680fd0f46021440e80a5036102160138831000a20b407e87a3048205f2013c0ff000a20b4056882f10720394412834301f6208c05d80d1004e045407e87a301c621842098419083a107c218810706e20dfc10d81e303c2021440f40e581a2009c07d8823022a03f43d180e3023a05c400281d481a304b441c8201105d001607e87a3039220cc00280d10296039440e804f047e01c40db883481cb034407d81be81a303e441880fd0f46009c07d8823022a038c0e580f7107203444174005800a07f4417400581f220c401380fb1046045407e87a301c6047400280e505d203dc41c40fb804e03f43d1882f01d603ec4188825000203dc41c8343000203dc41b834d01ea13da07dc0fd0f4603ec0eb883681f722e441680f981fa051a013c827000220dc01380fb01f2208a07dc0fd0f46039c4178825104e071c07d8027000220dc27a82f105e60d4441c834309ed03ee413800101f503e607c82f501b1009e0008837033a0e54013882301f204c2013c82d0002067441b839501fa1e8c0828027104203f43d181c9043e0af441941058002067407b8839024620b41028837072a071c07e87a30356072410f8833020a0af441a8821014200120cec82d01fa06720d5c0fd035503ee07d8836838f000441b80fb000220dc0e78839038e208c17581d5815a20b20e7c38b0261071e171899a838b014402741b781422082096c001105e20dc0fe812c833b06743d140e585d60394002c407000a06da0dfc151104506c641a823d02f906ae07387a2833b0714418417d83aa20ca0b8c8971049051e0e287a2825b256c41641258722087a08ec0290f4603f607e8001106d03ce0798014821f037c00a4105838a072441882b71065039607280e3106e03f43d140ff800203de41b8389090d03c615c824e818b01144a840918d4e064436c40678c56) (ReplayFast.packedGroup 6 0x24e00586a5012603f400580010d3e1a840d0869f0d420d5c0c84007800e030c11b40078186001a082c12903a9024e049800b0112000407e8105007e030c38e893d049a052c128897104be175c35986330d8e1a740ed808302020a120a5c0fd0016024c0008105018609340e7410587ae07bc0e9835704be073a07ec09300160f5c07e8461000d03f611b80c3017719e40c485d08127002c04480930532250418340938016000404480bb012604141dc80fd091211b434f84750d4d0416082893d03c50416352869f0d4e06fc3504093801602240008092800f001c19340938d3e024c35340fd86aa0d5c35a40bb80160224000869f0d4e19e404985d10312068c0fd40938d4a06fc4a086a08017152c04483d70772267c071817d001609dc0498169020a02ec304820906120a7c43140bb933e0224071817d001609dc04982f702d2041408a804b01fa0a7c2f685c90bb217a40808259017503f61e280010471024e044899f02960304005817d01c60f1400083d707ea05a4104861b0c2e182417c82608017267c044803b012605f41eb8089133e052c060800b05ee252c07183c5000203f20a5c17d0112267c07183c504ca052c13b83f502d204142e78727044212bc15c41058c2e012c188842b0209052e132817d029602244cf80e3000209dc1e2811503ca0f5c32f848a84ef25bc4cf4265933e022401d8093133e022400083c501c605f40a583d70cbe0f6c212831d091e0dcc529417d933e030c4cf83d705da02244cf80e302f902b614f80ac82fb05f41e285ce82fb05a40be423984b2122a114c1930749008e011811083630a8414985e282fb02f430b416b87ae07bc12a89dc82cb038c04440fd82d203f2094c0bf0739040e057828281ef064c51040ad8522178a044c0ad01ee1674132808881ef03dc11d808881ef040c09480c101ed040e0b5817d0112094400085af02060aa4261819f066a119c0b48165123e108c2ca859b0626012c4a48281148a16c20bec129017a03da081c16b0112097c2d6408982061674081808902e61842081c08901ed03f630d86170c12184c0c1898081ef05a4242408981ee1aac07b8239011204a402586ad03621aa41e180fd061902261fa808901ee000411c8129009618ac35285d1046e1aa41ac829b1455022609480c101ee05f40818129009602240d8c62b0d5a1aa4114869a81130224353410382fa03dc06f8001021220fc24a848d07fa247c08186ac82fb0fd409480c101ee08e4003832702fa04a4025862b0d4a1a8435486a7052e06c20ffc6bd0d7e07fc35d417d8e3a04a2081c35306d605f425887bb02060e0a07bc0f7071109861ac8980820b19043848705020a1b5207bc0f7018204a2114c101017503de07b82f084430bf40a584030bcd03de110823901ee00041aa822902d60c8c15b81ce84430bc411c812900960f14044816b0606165c2d18027020209f207bc385025202f41e28001029605ac178871d04420adc13080f70551098613b85ac849b0d641ab862c847302f40944221862a164a0eac37f072d06fe12a81be839b0d6c13c41b7877208820c8c255036d034615080d0823f03bc08f4187830e18aa0c2c1850316060c2ed41858c7606142e5404b809607540c88251017a25bc08a897b076a24fc12c82c2832307540258001017a064408a81cd0182254c1668327078a10920c8c0bd03aa012c000813f12f603040c882fd07821092116c3e508660e8443841d580960f5c05e822d03aa09444b7811512920984161818304aa1b5a0eac22d017a012c1f28001049a001c0e68239058607540608951059a00bc420842508de0e8426b41d5809602f4116824d000e0c9c1e2804b017a08b412680070002073411c82c30866075211cc11900820a341938239078a067c30181d4845b08b4126898f0475093605e804b12de0452116c0bd00960f94000896f022a07344c782c301820b34420842508de0e841e28451045a093419342c38c82060c36a42b78b26062c2cb42378ba2062c31541e38d3606142e841d581820b320e6c64b03061b720c8c64b031617aa056c5b302d61aaa025c0bd0182063405683f5039a02b40c8814b0096000432281ce839b038c0c8406781220d8c033419183220fd40564191815a064405b8094832306440a5838e832307344b78190839b099412f81e283230e04132825f0b4102b60c68191039a02b407181d50e120a44252871483ab038c0ea4191815a113c00083b912de06441e0849d0916108c12c8288832302b40e6844f000209ac01f823706e2067c499819104be1e1a0e6c18d03990a261b786c2839b02b40e641d58e3e0a5c3844191889e0004144844f00020ee44e68726815b02b40c6c96f027a0f4c06a862e81fb063435540ad800226a4056896f06e206441e081d5056e1b0407e86cc856f0f04258842501210756000883f091e0f041b882c303aa03f4383419186e225bc12c870707820dac17486d50c82194415b40ad9352113c1dc839112de02b40c88001107e123c23482e70d4e1aac4f586a085cf000441f848f058607543838291094a1c4a161c001107e123448f83c105710756214846913d60c420c8c25904ca0d1c17382c30b3e169408083c503220dac0ea40ad80020ee424e8423039e096413283470586167c05685a48723263c133819312de)))) (q (q (q (ReplayFast.packedGroup 6 0xf6c245848f08d2019a034c5fb05220a743a4406785f60b344c882c480c70314001406192de000c02dc19712d1014e029835f06c61c9a029c64d06b6191a023c05b0c9d00962db80250bdd00e60cc817a8027004c3274021807200840c8403991ea1fec0e488f6804307440de87fc8007011c1fa896f008e0fcc001401b80a60182001c00300360dd400381950b7a0304010401b803601640a48003008e0d3c04c83b1075600e202cc3b3069d004e0c186e0800725bc023801b131e0fcc00980bd12f605240608063013204bc00183a913120162001c3d100d20ec41a282ff112a03cc00140638036004c0a480c1017a0f4402383f30132018c17980598696001c02c406387e601a41d88487049d004e023801b0206006c02383d1076a0a2c04283f300ce004c03a89890696001c0314085808e006c0818085008e0fcc19683050036263c04d834b035e00bc003858f0ace133c2c281f50432096c07b408587a2011c00d82f300cf0ed400480f10131018e00081950b1e16f41244059832a163c287853d0b2216f447440478d6e006e4b780bd0035008619c80ff04b9006e00d83f50182008400d804700ce0dc403183f3089e001c08a81b702e216f4042805880cf0dc444a406380360fcc010847d000e006c1b881b70b7a02140318066810b159c14f84ec80f302b4044406386e206dc227811507ce10bc1fc8465000e018c252807880c70d044d883190511011e060801b07e60084023801b06e20afc0be81150002161407e8564808f008400d837113be011a02cc49d123e2324042404780360fcc010801b06e206cc031817d022a065419c80ff008e022c47c8059034a0b04382406380c6008400d8371022a11f451a8007040605f41dd800707f211940588933131a090a001c21b0005022e2de82590ca1018e00d802104e2277c010801b04ea09c4128817d022a011e4f6805901620e8c499886506321dda00dc01b07e2018c00d80c10156011c0b2809103ca022c51a8375089e04540ca85c501ba05ac108870304a6240c23982a501f5011e031801b03ca0304055844f022a0eec24e891f07f211940458a35059217142088047034a0f34519893281bb0ef43cf81010ed102ae00d808b146a0fc40c3408b803609bc0104085800e1cba033c6ed0da21e4c09d80aa80370304031811500ce16f404585c5010a06dc00d80dd07f2052c23289b10ece1b143b186e702f217fa06ec3ef141d022e033834f07620a2c296857d0a7a13b40bc857280cf0fdc0608063022a06540108007085a022c1a783b1076605240d781b905160004004819b05560d340f880dd00ce091c45181250c1e2402045c3f7000e10b4045834f07620eac09c408b822a018c06083f7000e10b42f88251006e0f0424589ed05ad019e1e08067034e022c24540b1834606943a140ab8dda12b4338406381c6008202dc18b0bdd009605587208043004c4b780b10012008402d84be804306540588021004a011201cc1b900d1009613380b912de08c40098021004a002405c82ab0072015c07c8511133a14d201cc4bb098e12f425a8179098900860048039004e008425a40598776068418c8489024611b416d405780b2018c02b87c280b3221c02c87d6834f1044185809083430eec4e641918ffe070447d418786f60d320c2c1a70eed011e0ff8765008e1d820bec17d06be0d741ad865482fb05f433783650ea505f61b083630cb1059633781650f0d05ae36486e90f0a21cc33341658d9e1dac3c888a50dd501a603480f0820f098c08385dc829718143bf86ed06a21b4200dc6d3030a256400d407982961b4a001c1b3000501be037807910fd052e3c986070dde1e0c1dd8350811b023411e41298fc606f43f0411382261f9a08ec11d02a20534448411d911e233200dc6070eea1bbc00d87828227234c0e088d88007044c001410586d604d2080c6e30202197207bc1a513aa22ba068c3bd091211b40d282d50746219205fc9d5039902ee1ea826d009a0812049c1b10de60a542ef40898bc20a5437f400b85ca1c0a003c00b0d56002c05f8089000e0c82044c00b01ee024c00080bb000e030c11b8637039e02fc00582590d41001e00389a3011102ee00580f7017e00041eb80bb01a218dc4ee80fd84b2073a07bc3f5000d03460c38678817f001c04483710112002c049800712820f5c1dc82dd0552067c0c984590ba207741d281db017e034427f40bb8252024e00380bb01260224005837102060c8205dc093000e002c04483d70176277414884a5074902ee4a085d1052a08a2049c00b0d4e00041a080070112024c005810312de078a049c09307ae27741f483c10b9d024e003808906e20fa40058089000e250405d800103f6067c1544007801602241eb8093000e03dc16e82f50dee0ca207bc007001603dc08e82970d4903de0b280f6800f024c00583d7020a12ac0f680fd020a030c0058007000218ac1ac81ce823b002c350410580160414000811d06821a9a08ec6a10d4a095411686a6820b059407ec00b00020f5c07e811d03de05ac4ee81050252052c1ac862a82970f5c22c848b03220f0c0cf833f05960cb4170411d81fa00041eb83b907d2277408e83d701fa27740b583e9000208b207ec09301120b7407bc3d703de097c0058001109211a442086a68127002c04980f70531) (ReplayFast.packedGroup 6 0x552042c0011491020e0008a5a80f700040e3407986a6041200cc0191002039c4674069800207ba032c61b0002033c352406186be166202dc0010a4d01661f886ac8023004405a4055800205da029c5c500a50136000820c802b000c00a40118006004201cc13f0071010e00089dc806700041f4402b807e1abc11a401f879628fa00cc0e901de1f7a009c05902fd000600080690002004c02a80050122124c030401380aa0014026801301aa27d41c9401383720134249808b08ba25aa002c05b0a9d00060008003000a004625f854f02e613ba002c06507e60212000c079093602d41f8800106f228f40474001816a0fc403c849b00260ddc00080d90022007c09881e107e6006405b821f03720844002836909961a240b68152800b245c47088ed103622d4479885b117a06d408d80e7013e0434015400180f2126c05a83f106ee0cdc1f98a4b008605d400080b3006621f40028885011a21ba03cc0130a8d00d64b989430069007e00f861e80e30d7c3274029842200a2037c32b047d019e158897d137d01761b6840880530c3c0144013802601c202ac3f304de117424981ea8027004c169805500ba031a032c3f3032604f41e7826904460aac1ef83b703d2091202ac2d300260322011c1a5115a008a024c86507460aba011c439023e076200fc5b102da1a1a00cc61b0d0605b42d640138006006405a83f30026000c249801914960d22009c3f30926004c0cb801e80270fc400c8003016e026402182d30046063c00081b9043e01240d7803303e201bc2f8855d00261302024c19305560912011c3f100f5007e06a8a350662055c120815880270eec0098705004600a41fc82c1037604b2009c35b034a0c6412d866300260b040e6846708de247c238843b08c601241e3836d00ca26d44df82ef0416084c0538121003d012612d8211052e024a009c71b052e004a011c06504221c0200cc06705a6000c249805500460f8c024834913461be403c854f043e06bc0fb81a50031019e03383f300e301242a7406184da0182033c09100ce09bc22e866a80cf0124048800305a601c42c880230a1e0d8c0334071809202441ad80678afa00040dc81d70ace0a5c0d283bb08f60344129878880270d6c009402986da1f5200cc07105a606cc03382170212000c13780830052022400c8691041e019200cc18100321b5a044c21108b5020e001801900f3272c33f402981be1c6c18c83e5042206a445681f904a610e422f848103be076415a838700520284516407180060df400cc26f00321012033c3cf042e28d4198806701aa000c4dd837d028227d4038806d0139019e18c890f0422083c37a404980920b4c06382d30092000c06540478776011a031c1a5109211a421380970455014e5058082809702bc01e809c8093014c024800300f201240258003027a08c40af80d908fa00041e0806700c608ec04d4079842a028a031c05305a60af2029c0490006044405185c30092012c00183c100ce195c04a404b80d201261eb80b500b6024405283f5014a268c05282d3009620a405d804b00f20224024805301e610141a48062814b0b4c01189a8813710940ce8706812f0e8c16c409181aa024204ac3610149024e45581d8812310141c9408b832e056a044c35b06c21bea041c6ff051e1c02023c3f9089a068200ec31b07ae0eec13f89a1000608244b7801d043a05a4184868f0c32025c08b835b0c360fd4103401d84fe26844b7800305760f5c104801d01c6009402382550d49011e41f848f08aa1a8c34d80830d4900764d0800305760dc413f801d008e20fa00ec48f07ea25bc00e40838106072a03ac3f50b8900761dd86a30d5a1a6c2e8835b003900c60d2803080cf0b1c30a40638002073c128806180c20ed40dc843c80c3065c4af405f8006005a02ec00301a5016e28a816f09dd012e425804a80a70134136807e8097010c261404784b20092022c877013900c612c8844800f126c00340258c2e05a4350400b8c4a1cd4093864e8007000c0c6800a80270c64068400b80160fc41f984490025006607a80ec8017002c2a7401392de006400985bb0005004e00c800b131e0fcc1fa8003017a03044a88201002600bc13f8031004900664b780030032016c03140198326014c00c800300d2011201bc1ad1471006600182a7017a002c0608053057a00bc0dc80370556091400c4025836e12242368729004a017c4c881850eb50096251848908a211b416d83a3058208bc3b8401981722854023864f0bde1bf40128018801702f4060800b00c20cbc025800307a6035402e406180c2000c09e807500cd0186030800b069a0e340f940858d6e0312030c96f00ce000c08c80610002002c08a82bd017200dc04a8657039d019e0018061001603141fa8a4a8017000c09e800b00ce000c09e800b030e01d616888b28017002c030823a80d308c44b4405392a2000a005c003027a002c029806780960b3c459405392de000c00580750232000402983e107820f6c2478469071601a404940538002014c03340758326002a034c06903ea067c180406989ce0a542b6400b800606344b7800b089e22540be400b8002019c13f8069112a002c1e083db084a123c23489830f020a443b7406980ce01a42fc834280cf019c166848b07861c8a033c067073e0f0c16281a080cf)) (q (ReplayFast.packedGroup 5 0xac08780188057030c099402780b6059c25f402180b6008401381c300be00640158041013900ae02d81670b520fcc06f805502660004049805b0386059c2d68023018616ba013c00d0012008401383dd0101009e004805b004200a4013803d007601dc33f811d07e6094c341402784de01f2010c05500b605a40b380df0b6e001401d80448033002402d809102a2053c00c40098002013c02a80df0146002200cc7df01d6230a004c0df018e000400c8021128e0022010c047001a0cac02d800100d601b416f81b90041002e02d816902ce16dc1b8805b02d2059c2db893d060a015406f8721067a084406184ab0e3a041c099864f00161cf410b8060803300a402d800d02d21a3400b832b01be032200bc05b01be00a41e481670b36005c34180550d1608440b4868d0d0e0cec137827f00560a3c152806700ba094c1ae867f01ca19f200bc3f30009003602d81670052037c031800100b2016c006814d01c203a402a80df026223ba006c0010332005c006805b02d2059c0148001003200e4013810b0b3500e634680390b79018e2cd810b0009005e00b810f0fd5005e031801700b605a402a83250e69005e08580df002d009e00080390216009a031c63500aa037c0984047808e016a02cc0390329008604a814d0041015602d83f1008f05a42a7402980c601a40b080df0002021402a802b051e00a4353831f07e21ab41ad8023011a09cc4b08941005e17440c480468053058403482ad0002015434a80590002058406f8085005201bc354402981be02140b08001011e00a4129808c80ab01a40b0800101be021403a86a7063e0fc43568023011a09cc112893f046617440cf818900a901d606f8085021600040b080df010a0ccc19586ad0d52089c014808d04a60b8c0474029877e0b744a0869f0e7a17441ae8189005101a60a180df07e60192031c0df010500ae00086a300d216ac0b4871707e60584340802b0dfe1c3403a871500461c3c03780750e2a037c0b0868100d216ac0b4871707e61c3401586ff00461c3c06180630266094c00080db0e22033413788c6804708441928253004501d60b4839a80d300040b386a280c709ec3214055853624d2012c31b004a0f5c1e0809f00a6010c034825500c6015441f848f084e00c403a807a80c70c5c1ad809a804b027c001802504b2027c001802500a60c6c031409f87ae000400889410039026e4dc83da8133016c0b18514812f244c48e82eb11bd0256089812903a2072446840938b6a059c35640918122038407387c081231ef4075888c811f0f1c108805d07c2019a046c00103f9022e000821c804b000401240898002) (ReplayFast.packedGroup 4 0xa8c1528018803b002c008c023003a09ac008401d92c2008c0088023007e000400e402387e60fc4224803704d228e416f81aa8043089c2a1401d8a320072003c0070a9d0076003868c803312a42a140078002001a00bc2870a85003e002861a800f001c0078025094a003c18d8543002e002c12c84970061005e0078025003a0f5c0258010801f0f5c019800300990036002860c801700040028617000602642d480430016092c381400b800a185c00180990b52010c0058a370e09002e0058709005a1a82005c00b0006001430b400b87e2010a002c00501be002600080d6800b001411880290a29001602a80df000a002c00c8008801700a4005805b02d21a340b3859b001a09cc13a80230656005a004c05b0052002c0b3859b0012043c03f400b800a002c09580090042003c00a807e8043001406f8055003301cc0988018801f00341ee800b81be003402a803906790016006805501be00840138005067a00ec005802b0031002e02d81690bde037c00280550e6a002c385829f077a0cf40b385b7000201dc4a385bd0dc2022c00781e7085e030c03883e68077016c0b4802701be059c2db800902b9009e00480df004e00ec139815c807715041f98545004e002402d825304de0472011c05500521a2c33f868500461a0a01cc0df00aa))) (q (q (ReplayFast.packedGroup 3 0x2c1f981a506b60c3c029800f028a012200bc015000a0004308800911be05340cc88fe802b001c0018015146a0fcc0328253003900560038025001a0004001801107e6042c005825300ca1c7c352871b066e00b438c400d80060034044859a801f069405f400d8132000e00080230006001430d8011001a094c005400d800e0014001800f0b2a09bc1f8862312de0654011800d0422087c47f400f8006008c00780110016095c4b7819500a6003400a801b005e071402b80a9006a008400b82a3056604dc22f83a1109d006e00a805112de0654006804f003500961f88006801b25bc00080030019008e1f980068033) (ReplayFast.packedGroup 2 0x1882001c011000e0054012800d00020fcc08580530026000c1bd800b0d521c6c1e48019010d002e0dc80968007001c00a800d0216004c46f80170496009400080030016053435686a7001e19e2009c0f5002d002e003800d0016042c1828025002e092c000872d0e4610440d2814700261caa007c0070022)) (q (ReplayFast.packedGroup 1 0x422482168007008c2a24001800e00341378007004a00140008015000628d4497801f0c22188c00483050c3a0f2446f835b029a04d403c83670696) (ReplayFast.packedGroup 0 0x250a9a009401180030422)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14450 : (runProg 6 (evenMask 217) (s14450,get4 s14450 0) p14450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h69 h82 h94 h96 h97 h100 h107 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u3 := (R (R u69 (R Z3922 u32 32) 69) u96 96)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14450 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6854,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1993 7),Z3353,Z5029⟩,⟨⟨(R Z597 u92 92),Z7147,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z2316 u61 61),Z3827,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z1032,Z7792,Z1032,Z1032⟩,Z2664,(R u69 Z4200 69),(R (R Z5610 u32 32) u96 96)⟩,⟨(R u62 Z1507 62),Z2897,(R u69 Z4680 69),Z5828⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6886 u70 70),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z2089 57),Z3531,(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z7331 u77 77),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u62 Z2368 62),Z3875,(R (R Z5433 u32 32) u96 96)⟩,⟨(R u7 Z1146 7),(R u36 Z2683 36),(R u69 Z4296 69),(R (R Z5636 u32 32) u96 96)⟩,⟨(R u36 Z1723 36),(R u57 Z2940 57),Z4806,Z6513⟩⟩,⟨⟨⟨Z485,(R (R Z6925 u70 70) u77 77),Z485,Z485⟩,(R u107 Z2224 107),Z3665,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R u82 Z905 82),(R Z7577 u85 85),(R u82 Z905 82),(R u82 Z905 82)⟩,(R u57 Z2509 57),(R u69 Z4008 69),Z5469⟩,⟨(R u121 Z1274 121),Z2731,(R (R u69 (R Z4432 u32 32) 69) u96 96),Z5714⟩,⟨(R u36 Z1822 36),(R u63 (R u57 Z3019 57) 63),Z4885,Z6753⟩⟩,⟨⟨⟨(R u28 Z560 28),Z7048,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u36 Z2260 36),Z3760,Z5274⟩,⟨⟨(R u28 Z975 28),Z7626,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2607 u118 118) u122 122),(R u69 Z4092 69),(R (R Z5519 u32 32) u96 96)⟩,⟨(R u28 Z1396 28),(R u62 Z2789 62),(R u69 Z4560 69),Z5763⟩,⟨(R Z1895 u5 5),(R u62 Z3191 62),(R (R Z4981 u32 32) u96 96),Z6810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6861,(R u1 Z36 1),(R u1 Z36 1)⟩,Z2030,Z3386,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z652,Z7198,Z652,Z652⟩,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),Z3833,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨Z1076,Z7798,Z1076,Z1076⟩,Z2668,(R u69 Z4232 69),(R (R Z5614 u32 32) u96 96)⟩,⟨(R u62 Z1519 62),Z2910,(R u69 Z4700 69),Z5845⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6892 u70 70),(R u7 Z340 7),(R u7 Z340 7)⟩,Z2136,Z3591,Z5197⟩,⟨⟨Z758,(R Z7366 u77 77),Z758,Z758⟩,(R u107 Z2428 107),Z3879,(R (R Z5438 u32 32) u96 96)⟩,⟨(R Z1203 u32 32),Z2693,(R u69 Z4332 69),(R (R Z5641 u32 32) u96 96)⟩,⟨Z1755,(R (R u57 Z2948 57) u61 61),(R (R Z4828 u32 32) u96 96),(R (R Z6725 u70 70) u101 101)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R Z6937 u70 70),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u107 Z2238 107),Z3707,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),Z7586,(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,(R u57 Z2525 57),(R u69 Z4028 69),Z5488⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2744 u61 61),(R (R u69 (R Z4452 u32 32) 69) u96 96),Z5727⟩,⟨(R u36 Z1827 36),(R u63 (R u57 Z3031 57) 63),(R (R Z4924 u32 32) u96 96),Z6760⟩⟩,⟨⟨⟨Z573,(R (R Z7062 u77 77) u101 101),Z573,Z573⟩,(R u107 Z2271 107),Z3776,Z5294⟩,⟨⟨(R u28 Z979 28),(R Z7659 u85 85),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2623,(R u69 Z4108 69),Z5566⟩,⟨(R u28 Z1403 28),Z2826,(R u69 Z4624 69),Z5775⟩,⟨Z1931,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4986 u32 32) u96 96),Z6815⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z6867,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u36 Z2047 36),Z3471,(R (R Z5089 u32 32) u96 96)⟩,⟨⟨Z663,Z7261,Z663,Z663⟩,(R u62 Z2354 62),Z3860,Z5366⟩,⟨⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R Z7822 u101 101),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,Z2673,(R u69 Z4256 69),(R (R Z5627 u32 32) u96 96)⟩,⟨(R u63 Z1566 63),Z2914,(R u69 Z4724 69),Z5857⟩⟩,⟨⟨⟨Z450,(R Z6896 u70 70),Z450,Z450⟩,Z2162,Z3613,Z5214⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R Z7382 u77 77),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,(R Z2475 u64 64),Z3884,Z5454⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z2701,(R u69 Z4380 69),(R (R Z5647 u32 32) u96 96)⟩,⟨(R (R Z1763 u66 66) u97 97),(R u121 Z2961 121),(R (R Z4833 u32 32) u96 96),Z6733⟩⟩,⟨⟨⟨Z546,(R Z6964 u70 70),Z546,Z546⟩,Z2242,Z3713,Z5258⟩,⟨⟨(R Z942 u3 3),Z7605,(R Z942 u3 3),(R Z942 u3 3)⟩,(R (R Z2556 u81 81) u97 97),(R u69 Z4052 69),Z5497⟩,⟨(R u28 Z1349 28),(R (R (R Z2771 u85 85) u101 101) u125 125),(R u69 Z4516 69),Z5739⟩,⟨(R u36 Z1833 36),(R u121 (R u107 Z3058 107) 121),(R (R Z4953 u32 32) u96 96),(R Z6772 u77 77)⟩⟩,⟨⟨⟨Z579,(R Z7070 u85 85),Z579,Z579⟩,Z2281,Z3784,Z5301⟩,⟨⟨(R u82 Z997 82),Z7717,(R u82 Z997 82),(R u82 Z997 82)⟩,Z2642,(R u69 Z4164 69),(R (R Z5598 u32 32) u96 96)⟩,⟨(R u28 Z1410 28),Z2848,(R u69 Z4640 69),Z5781⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R u128 (R u126 Z3301 126) 128),Z5002,(R Z6822 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z267,Z6876,Z267,Z267⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3506,(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R Z7301 u77 77) u101 101),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,(R u62 Z2362 62),Z3866,Z5401⟩,⟨⟨(R u7 Z1139 7),Z7831,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u36 Z2678 36),(R u69 Z4276 69),(R (R Z5632 u32 32) u96 96)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z2927 u118 118),Z4774,Z5866⟩⟩,⟨⟨⟨Z459,(R Z6900 u70 70),Z459,Z459⟩,(R (R Z2187 u110 110) u122 122),Z3653,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z7394 u77 77),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,Z2487,(R u69 Z3988 69),Z5462⟩,⟨(R u57 Z1242 57),(R Z2713 u100 100),(R u69 Z4408 69),Z5710⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u62 (R u57 Z2966 57) 62),Z4862,(R Z6748 u77 77)⟩⟩,⟨⟨⟨(R u28 Z554 28),(R Z7021 u70 70),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u36 Z2256 36),Z3739,Z5265⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z7614,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,(R Z2584 u18 18),(R u69 Z4068 69),(R (R Z5515 u32 32) u96 96)⟩,⟨(R Z1389 u92 92),(R u62 Z2781 62),(R u69 Z4536 69),Z5748⟩,⟨(R u36 Z1844 36),(R u28 Z3091 28),(R (R Z4966 u32 32) u96 96),Z6789⟩⟩,⟨⟨⟨Z590,Z7077,Z590,Z590⟩,Z2295,Z3806,(R (R Z5314 u32 32) u96 96)⟩,⟨⟨Z1003,Z7774,Z1003,Z1003⟩,Z2660,(R u69 Z4180 69),(R (R Z5604 u32 32) u96 96)⟩,⟨(R Z1470 u61 61),(R (R (R Z2875 u87 87) u103 103) u127 127),(R u69 Z4660 69),Z5821⟩,⟨(R u7 Z1986 7),Z3323,Z5013,Z6837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6856,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1995 7),Z3372,Z5040⟩,⟨⟨Z609,(R Z7158 u101 101),Z609,Z609⟩,(R Z2318 u61 61),Z3828,(R (R Z5345 u32 32) u96 96)⟩,⟨⟨(R Z1046 u5 5),Z7793,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2665,(R (R u69 (R Z4204 u32 32) 69) u96 96),(R (R Z5611 u32 32) u96 96)⟩,⟨(R u62 Z1509 62),(R Z2899 u64 64),(R u69 Z4684 69),Z5833⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6888 u70 70),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 (R u107 Z2112 107) 121),Z3545,(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z7334 u77 77) u85 85),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2401,Z3876,(R (R Z5435 u32 32) u96 96)⟩,⟨(R u7 Z1148 7),Z2684,(R u69 Z4300 69),(R (R Z5638 u32 32) u96 96)⟩,⟨(R u36 Z1724 36),(R u57 Z2945 57),(R (R Z4813 u32 32) u96 96),(R Z6713 u70 70)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u107 Z2228 107),Z3668,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u82 Z908 82),Z7579,(R u82 Z908 82),(R u82 Z908 82)⟩,(R u57 Z2512 57),(R u69 Z4012 69),Z5470⟩,⟨Z1288,Z2735,(R (R u69 (R Z4440 u32 32) 69) u96 96),Z5715⟩,⟨(R u36 Z1824 36),(R u57 Z3020 57),Z4887,Z6755⟩⟩,⟨⟨⟨(R u28 Z563 28),(R (R Z7056 u77 77) u85 85),(R u28 Z563 28),(R u28 Z563 28)⟩,Z2261,Z3762,Z5275⟩,⟨⟨Z976,Z7631,Z976,Z976⟩,Z2613,(R u69 Z4096 69),Z5545⟩,⟨(R u28 Z1397 28),(R u62 Z2790 62),(R u69 Z4564 69),Z5766⟩,⟨Z1924,(R u62 Z3192 62),(R (R Z4983 u32 32) u96 96),Z6811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6863 u101 101),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u36 Z2036 36),Z3388,Z5068⟩,⟨⟨Z653,Z7199,Z653,Z653⟩,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),Z3854,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z1078,Z7801,Z1078,Z1078⟩,(R u36 Z2669 36),(R u69 Z4240 69),(R (R Z5615 u32 32) u96 96)⟩,⟨(R u62 Z1520 62),Z2911,(R u69 Z4704 69),Z5848⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6893 u70 70),(R u7 Z342 7),(R u7 Z342 7)⟩,Z2157,Z3594,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z771,(R Z7367 u77 77),Z771,Z771⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3880,(R (R Z5439 u32 32) u96 96)⟩,⟨Z1205,Z2694,(R u69 Z4340 69),(R (R Z5643 u32 32) u96 96)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R u121 Z2955 121),(R (R Z4830 u32 32) u96 96),(R Z6728 u70 70)⟩⟩,⟨⟨⟨Z493,(R Z6939 u70 70),Z493,Z493⟩,(R u107 Z2239 107),Z3708,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),Z7587,(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,(R u121 Z2535 121),(R u69 Z4036 69),Z5492⟩,⟨Z1341,(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R u69 (R Z4456 u32 32) 69) u96 96),Z5730⟩,⟨(R u36 Z1828 36),(R u121 Z3046 121),Z4933,Z6761⟩⟩,⟨⟨⟨Z574,(R Z7063 u77 77),Z574,Z574⟩,(R u107 Z2272 107),Z3778,Z5296⟩,⟨⟨(R u28 Z987 28),(R Z7672 u85 85),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2632,(R u69 Z4112 69),Z5574⟩,⟨(R u28 Z1404 28),(R u63 Z2827 63),(R u69 Z4628 69),Z5776⟩,⟨Z1937,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4987 u32 32) u96 96),Z6816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z6868,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u36 Z2049 36),Z3500,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z678,(R (R Z7295 u77 77) u85 85),Z678,Z678⟩,(R u62 Z2356 62),Z3861,Z5375⟩,⟨⟨(R u7 Z1132 7),Z7823,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u36 Z2674 36),(R u69 Z4260 69),(R (R Z5628 u32 32) u96 96)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R u128 Z2922 128),(R (R Z4738 u32 32) u96 96),Z5858⟩⟩,⟨⟨⟨Z452,(R Z6897 u70 70),Z452,Z452⟩,(R (R Z2183 u110 110) u122 122),Z3620,Z5215⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R (R Z7384 u77 77) u101 101),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,(R Z2477 u64 64),Z3885,Z5457⟩,⟨(R (R Z1234 u72 72) u96 96),Z2703,(R u69 Z4392 69),(R (R Z5648 u32 32) u96 96)⟩,⟨(R (R Z1764 u66 66) u100 100),(R u121 Z2962 121),(R (R Z4834 u32 32) u96 96),Z6737⟩⟩,⟨⟨⟨(R u28 Z549 28),(R Z6970 u70 70),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u36 Z2253 36),Z3733,Z5261⟩,⟨⟨(R Z943 u3 3),Z7608,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2560,(R u69 Z4056 69),Z5504⟩,⟨Z1378,(R u62 Z2774 62),(R u69 Z4524 69),Z5740⟩,⟨(R u36 Z1834 36),(R u121 Z3059 121),Z4955,(R (R Z6773 u77 77) u101 101)⟩⟩,⟨⟨⟨Z583,Z7073,Z583,Z583⟩,Z2284,Z3787,Z5305⟩,⟨⟨(R u82 Z999 82),Z7726,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2645,(R u69 Z4168 69),(R (R Z5600 u32 32) u96 96)⟩,⟨(R u28 Z1414 28),Z2852,(R u69 Z4644 69),Z5783⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R u128 (R u126 Z3302 126) 128),Z5005,(R (R Z6823 u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u5 5),Z6877,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3517,(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R Z7303 u77 77),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,(R u62 Z2364 62),Z3868,(R (R Z5418 u32 32) u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z7841 u101 101),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2680 36),(R u69 Z4284 69),(R (R Z5633 u32 32) u96 96)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R u57 Z2935 57),(R (R Z4786 u32 32) u96 96),Z5869⟩⟩,⟨⟨⟨Z478,(R (R Z6917 u70 70) u77 77),Z478,Z478⟩,(R (R Z2188 u110 110) u122 122),Z3658,Z5231⟩,⟨⟨(R u1 Z823 1),Z7457,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2489,(R u69 Z3992 69),Z5465⟩,⟨(R u57 Z1248 57),(R Z2715 u100 100),(R u69 Z4412 69),Z5711⟩,⟨(R u36 Z1819 36),(R u62 (R u57 Z2970 57) 62),Z4864,Z6749⟩⟩,⟨⟨⟨(R u28 Z556 28),(R Z7030 u70 70),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u36 Z2257 36),Z3754,Z5266⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z7617,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R Z2585 u18 18),(R (R u69 (R Z4072 u32 32) 69) u96 96),(R (R Z5516 u32 32) u96 96)⟩,⟨(R Z1390 u92 92),(R u62 Z2783 62),(R u69 Z4540 69),Z5750⟩,⟨Z1879,(R Z3092 u64 64),Z4975,Z6790⟩⟩,⟨⟨⟨(R Z593 u92 92),Z7078,(R Z593 u92 92),(R Z593 u92 92)⟩,Z2304,Z3823,(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R u82 Z1009 82),Z7778,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z2661,(R u69 Z4184 69),(R (R Z5605 u32 32) u96 96)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z2876 u87 87) u103 103) u127 127),(R u69 Z4664 69),Z5823⟩,⟨(R u7 Z1987 7),Z3326,Z5014,Z6848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6858,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1996 7),Z3382,Z5045⟩,⟨⟨Z615,Z7172,Z615,Z615⟩,(R Z2320 u61 61),Z3829,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨(R Z1047 u5 5),Z7795,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2666,(R u69 Z4224 69),(R (R Z5612 u32 32) u96 96)⟩,⟨(R u62 Z1510 62),(R Z2900 u64 64),(R u69 Z4688 69),Z5839⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6889 u70 70) u85 85),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z2115 121),Z3566,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z7339 u77 77) u85 85),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u63 Z2404 63),Z3877,(R (R Z5436 u32 32) u96 96)⟩,⟨Z1182,(R u36 Z2685 36),(R u69 Z4304 69),(R (R Z5639 u32 32) u96 96)⟩,⟨(R u36 Z1726 36),(R u57 Z2946 57),Z4816,(R Z6714 u70 70)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z6928 u70 70) u77 77),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u107 Z2236 107),Z3675,(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),Z7581,(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,(R u57 Z2518 57),(R u69 Z4020 69),Z5471⟩,⟨(R u28 Z1300 28),(R Z2740 u61 61),(R (R u69 (R Z4444 u32 32) 69) u96 96),Z5725⟩,⟨(R u36 Z1825 36),(R u57 Z3022 57),Z4899,Z6756⟩⟩,⟨⟨⟨(R u28 Z565 28),(R Z7059 u77 77),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u36 Z2262 36),Z3763,Z5290⟩,⟨⟨Z977,(R Z7653 u85 85),Z977,Z977⟩,Z2619,(R u69 Z4100 69),Z5548⟩,⟨(R u28 Z1398 28),(R u62 Z2792 62),(R u69 Z4568 69),Z5769⟩,⟨Z1925,(R u62 Z3193 62),(R (R Z4984 u32 32) u96 96),(R Z6812 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6864,Z141,Z141⟩,(R u36 Z2041 36),Z3446,Z5071⟩,⟨⟨Z654,Z7216,Z654,Z654⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3858,(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1079,Z7808,Z1079,Z1079⟩,Z2671,(R u69 Z4244 69),(R (R Z5625 u32 32) u96 96)⟩,⟨Z1553,(R u128 Z2912 128),(R u69 Z4712 69),Z5854⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6894 u70 70),(R u7 Z344 7),(R u7 Z344 7)⟩,Z2159,Z3595,Z5211⟩,⟨⟨(R Z779 u32 32),(R Z7369 u77 77),(R Z779 u32 32),(R Z779 u32 32)⟩,Z2454,Z3881,(R (R Z5440 u32 32) u96 96)⟩,⟨Z1221,Z2696,(R u69 Z4364 69),(R (R Z5644 u32 32) u96 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R u121 Z2956 121),(R (R Z4831 u32 32) u96 96),Z6731⟩⟩,⟨⟨⟨(R u107 Z529 107),(R (R Z6940 u70 70) u101 101),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u107 Z2240 107),Z3710,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z926,Z7601,Z926,Z926⟩,(R u121 Z2538 121),(R u69 Z4040 69),Z5495⟩,⟨(R u28 Z1346 28),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R u69 (R Z4460 u32 32) 69) u96 96),Z5734⟩,⟨(R u36 Z1830 36),(R u121 (R u107 Z3047 107) 121),Z4935,(R Z6766 u77 77)⟩⟩,⟨⟨⟨Z576,(R Z7064 u77 77),Z576,Z576⟩,(R u107 Z2275 107),Z3780,Z5299⟩,⟨⟨(R u28 Z988 28),(R Z7681 u85 85),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2634,(R u69 Z4116 69),Z5575⟩,⟨(R u28 Z1408 28),(R u63 Z2830 63),(R u69 Z4632 69),Z5777⟩,⟨Z1945,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4988 u32 32) u96 96),Z6817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z6869 u101 101),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z2070,Z3501,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z7298 u77 77),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,(R u62 Z2358 62),Z3862,Z5380⟩,⟨⟨(R u7 Z1135 7),Z7825,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2676 36),(R (R u69 (R Z4264 u32 32) 69) u96 96),(R (R Z5629 u32 32) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z2923,(R (R Z4755 u32 32) u96 96),Z5860⟩⟩,⟨⟨⟨Z453,(R Z6898 u70 70),Z453,Z453⟩,(R (R Z2185 u110 110) u122 122),Z3645,Z5218⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z7391 u77 77),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,(R Z2480 u64 64),(R u69 Z3976 69),Z5458⟩,⟨Z1235,Z2705,(R u69 Z4396 69),(R (R Z5650 u32 32) u96 96)⟩,⟨(R u36 Z1771 36),(R u121 Z2963 121),(R (R Z4835 u32 32) u96 96),Z6739⟩⟩,⟨⟨⟨Z551,(R (R (R Z6976 u70 70) u85 85) u101 101),Z551,Z551⟩,Z2254,Z3735,Z5262⟩,⟨⟨Z952,(R Z7612 u101 101),Z952,Z952⟩,Z2581,(R u69 Z4060 69),(R (R Z5511 u32 32) u96 96)⟩,⟨Z1384,(R u62 Z2777 62),(R u69 Z4528 69),Z5741⟩,⟨(R u36 Z1836 36),(R u121 (R u107 Z3060 107) 121),Z4956,(R Z6775 u77 77)⟩⟩,⟨⟨⟨Z585,Z7075,Z585,Z585⟩,Z2287,Z3803,Z5307⟩,⟨⟨(R u82 Z1000 82),Z7769,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2649,(R u69 Z4172 69),(R (R Z5601 u32 32) u96 96)⟩,⟨Z1447,(R (R Z2872 u103 103) u127 127),(R u69 Z4652 69),Z5784⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R u128 (R u126 Z3304 126) 128),Z5006,(R Z6826 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u5 5),(R Z6884 u70 70),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z2080 u72 72) u103 103),Z3519,(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),(R Z7325 u77 77),(R (R (R Z704 u70 70) u94 94) u110 110),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,(R u62 Z2365 62),Z3873,Z5424⟩,⟨⟨(R u7 Z1143 7),Z7845,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2681,(R u69 Z4288 69),(R (R Z5634 u32 32) u96 96)⟩,⟨(R u1 Z1672 1),(R u57 Z2936 57),(R (R Z4800 u32 32) u96 96),(R Z6041 u70 70)⟩⟩,⟨⟨⟨Z479,(R (R (R Z6920 u70 70) u77 77) u85 85),Z479,Z479⟩,(R u107 Z2220 107),Z3661,Z5233⟩,⟨⟨(R u82 Z901 82),Z7482,(R u82 Z901 82),(R u82 Z901 82)⟩,Z2498,(R u69 Z3996 69),Z5466⟩,⟨(R u121 Z1265 121),(R Z2718 u100 100),(R u69 Z4416 69),Z5712⟩,⟨(R u36 Z1820 36),(R u62 (R u57 Z2971 57) 62),Z4866,Z6751⟩⟩,⟨⟨⟨Z557,Z7038,Z557,Z557⟩,Z2258,Z3756,Z5271⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z7622 u101 101),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,(R Z2586 u18 18),(R u69 Z4080 69),(R (R Z5517 u32 32) u96 96)⟩,⟨(R Z1391 u92 92),(R u62 Z2786 62),(R u69 Z4544 69),Z5761⟩,⟨(R Z1893 u5 5),(R u128 Z3114 128),Z4977,Z6807⟩⟩,⟨⟨⟨(R Z595 u92 92),Z7080,(R Z595 u92 92),(R Z595 u92 92)⟩,Z2310,Z3825,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u82 Z1012 82),(R Z7785 u101 101),(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2662,(R u69 Z4192 69),(R (R Z5606 u32 32) u96 96)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R Z2877 u87 87) u103 103) u127 127),(R u69 Z4668 69),Z5824⟩,⟨(R u7 Z1990 7),Z3335,Z5015,Z6849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6859,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1997 7),Z3385,Z5052⟩,⟨⟨(R Z620 u5 5),Z7193,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z2342 u101 101) u110 110) u125 125),Z3830,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R Z1049 u5 5),Z7796,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2667,(R u69 Z4228 69),(R (R Z5613 u32 32) u96 96)⟩,⟨(R u62 Z1518 62),(R Z2904 u64 64),(R u69 Z4696 69),Z5840⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6890 u70 70),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3589,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z7364 u77 77) u101 101),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z2423 u43 43),Z3878,(R (R Z5437 u32 32) u96 96)⟩,⟨Z1195,(R u36 Z2686 36),(R (R u69 (R Z4320 u32 32) 69) u96 96),(R (R Z5640 u32 32) u96 96)⟩,⟨Z1729,(R u57 Z2947 57),(R (R Z4827 u32 32) u96 96),(R (R Z6715 u70 70) u77 77)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z6934 u70 70) u85 85),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u107 Z2237 107),Z3677,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z7584,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,(R u57 Z2524 57),(R u69 Z4024 69),Z5481⟩,⟨(R Z1313 u18 18),(R Z2741 u61 61),(R (R u69 (R Z4448 u32 32) 69) u96 96),Z5726⟩,⟨(R u36 Z1826 36),(R u63 (R u57 Z3029 57) 63),(R (R Z4908 u32 32) u96 96),(R Z6758 u101 101)⟩⟩,⟨⟨⟨(R u28 Z566 28),(R Z7061 u77 77),(R u28 Z566 28),(R u28 Z566 28)⟩,(R u107 Z2269 107),Z3775,Z5292⟩,⟨⟨(R u28 Z978 28),(R Z7658 u85 85),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2620,(R u69 Z4104 69),Z5549⟩,⟨(R u28 Z1402 28),Z2825,(R u69 Z4584 69),Z5772⟩,⟨Z1928,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4985 u32 32) u96 96),Z6814⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z6866,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u36 Z2042 36),Z3456,(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z657,Z7223,Z657,Z657⟩,(R u62 Z2351 62),Z3859,Z5365⟩,⟨⟨(R Z1102 u18 18),Z7810,(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u36 Z2672 36),(R u69 Z4248 69),(R (R Z5626 u32 32) u96 96)⟩,⟨Z1565,(R u128 Z2913 128),(R u69 Z4716 69),Z5855⟩⟩,⟨⟨⟨Z440,(R (R Z6895 u70 70) u101 101),Z440,Z440⟩,Z2161,Z3596,Z5212⟩,⟨⟨Z797,(R Z7379 u77 77),Z797,Z797⟩,Z2461,Z3882,(R (R Z5441 u32 32) u96 96)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z2699,(R (R u69 (R Z4372 u32 32) 69) u96 96),(R (R Z5645 u32 32) u96 96)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R u121 Z2957 121),(R (R Z4832 u32 32) u96 96),(R Z6732 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z6942 u70 70),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,(R u107 Z2241 107),Z3712,(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R Z940 u3 3),Z7603,(R Z940 u3 3),(R Z940 u3 3)⟩,(R u121 Z2544 121),(R u69 Z4044 69),Z5496⟩,⟨(R u28 Z1347 28),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R u69 (R Z4464 u32 32) 69) u96 96),Z5736⟩,⟨(R u36 Z1831 36),(R u121 Z3048 121),(R (R Z4939 u32 32) u96 96),(R (R Z6767 u77 77) u85 85)⟩⟩,⟨⟨⟨Z577,(R Z7066 u77 77),Z577,Z577⟩,(R u107 Z2278 107),Z3782,Z5300⟩,⟨⟨(R u28 Z990 28),Z7703,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2635,(R (R u69 (R Z4140 u32 32) 69) u96 96),Z5582⟩,⟨(R u28 Z1409 28),(R u63 Z2836 63),(R u69 Z4636 69),Z5779⟩,⟨Z1949,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4989 u32 32) u96 96),(R Z6818 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z6871 u101 101),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R (R Z2077 u100 100) u103 103),Z3505,(R (R Z5117 u32 32) u96 96)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z7300 u77 77),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,(R u62 Z2360 62),Z3863,Z5393⟩,⟨⟨(R u7 Z1137 7),Z7826,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2677,(R u69 Z4272 69),(R (R Z5630 u32 32) u96 96)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R u128 Z2924 128),(R (R Z4771 u32 32) u96 96),Z5864⟩⟩,⟨⟨⟨Z456,(R Z6899 u70 70),Z456,Z456⟩,(R Z2186 u122 122),Z3649,Z5219⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z7392 u77 77),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,Z2485,(R u69 Z3984 69),Z5460⟩,⟨(R u57 Z1239 57),Z2707,(R u69 Z4400 69),Z5709⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4836 u32 32) u96 96),Z6743⟩⟩,⟨⟨⟨(R u28 Z552 28),(R Z7005 u70 70),(R u28 Z552 28),(R u28 Z552 28)⟩,Z2255,Z3738,Z5264⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z7613,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,(R Z2582 u18 18),(R u69 Z4064 69),(R (R Z5514 u32 32) u96 96)⟩,⟨(R Z1388 u92 92),(R u62 Z2780 62),(R u69 Z4532 69),Z5745⟩,⟨(R u36 Z1837 36),Z3071,Z4959,Z6784⟩⟩,⟨⟨⟨Z587,(R Z7076 u101 101),Z587,Z587⟩,(R Z2294 u100 100),Z3805,Z5308⟩,⟨⟨Z1002,Z7772,Z1002,Z1002⟩,Z2658,(R u69 Z4176 69),(R (R Z5602 u32 32) u96 96)⟩,⟨(R Z1469 u61 61),(R (R Z2874 u87 87) u103 103),(R u69 Z4656 69),Z5786⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R u128 (R (R Z3315 u96 96) u127 127) 128),Z5010,(R Z6833 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z6885 u70 70) u77 77),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3524,(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z7328 u77 77),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u62 Z2367 62),Z3874,(R (R Z5432 u32 32) u96 96)⟩,⟨(R u7 Z1145 7),(R u36 Z2682 36),(R u69 Z4292 69),(R (R Z5635 u32 32) u96 96)⟩,⟨Z1712,(R u57 Z2939 57),Z4803,(R Z6457 u85 85)⟩⟩,⟨⟨⟨Z482,(R (R Z6923 u70 70) u77 77),Z482,Z482⟩,(R u107 Z2222 107),Z3663,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u82 Z903 82),(R Z7571 u85 85),(R u82 Z903 82),(R u82 Z903 82)⟩,(R u128 Z2500 128),(R (R u69 (R Z4000 u32 32) 69) u96 96),Z5468⟩,⟨(R u121 Z1268 121),Z2729,(R (R u69 (R Z4428 u32 32) 69) u96 96),Z5713⟩,⟨(R u36 Z1821 36),(R u62 (R u57 Z2972 57) 62),Z4883,(R Z6752 u85 85)⟩⟩,⟨⟨⟨(R u28 Z558 28),Z7044,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u36 Z2259 36),Z3759,Z5273⟩,⟨⟨Z970,Z7623,Z970,Z970⟩,(R u82 Z2602 82),(R u69 Z4084 69),(R (R Z5518 u32 32) u96 96)⟩,⟨(R Z1392 u92 92),(R u62 Z2787 62),(R u69 Z4548 69),Z5762⟩,⟨(R Z1894 u5 5),(R (R Z3121 u92 92) u122 122),(R (R Z4980 u32 32) u96 96),Z6809⟩⟩,⟨⟨⟨(R Z596 u92 92),(R Z7146 u101 101),(R Z596 u92 92),(R Z596 u92 92)⟩,Z2313,Z3826,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨(R Z1021 u92 92),Z7787,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2663,(R u69 Z4196 69),(R (R Z5609 u32 32) u96 96)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z2878,(R u69 Z4676 69),Z5826⟩,⟨(R u7 Z1992 7),Z3351,Z5019,Z6852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14450 ok14450)
