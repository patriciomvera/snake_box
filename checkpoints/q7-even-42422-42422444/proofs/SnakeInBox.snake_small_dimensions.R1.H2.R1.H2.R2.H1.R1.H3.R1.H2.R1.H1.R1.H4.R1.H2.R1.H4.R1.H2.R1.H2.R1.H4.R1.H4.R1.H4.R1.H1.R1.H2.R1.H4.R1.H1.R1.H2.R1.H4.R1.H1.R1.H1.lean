import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s18196 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228185172) (lf 90117) (lf 90117)) (node (lf 6912663591) (lf 1103464381473275916) (lf 6912663591) (lf 6912663591)) (node (lf 6375989319) (lf 8560181059691454447664) (lf 6375989319) (lf 6375989319)) (lf 974935)) (node (node (lf 112710479126669) (lf 954863182198259736) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 7969714090555602108424) (lf 4228243499) (lf 4228243499)) (lf 9076770979996205891734) (lf 3490077)) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 3691421721) (lf 8560181039900245147660) (lf 3691421721) (lf 3691421721)) (lf 15772442819) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 131953610063926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295867589) (lf 7453250302382673575962) (lf 14295867589) (lf 14295867589)) (lf 7584211023) (lf 954848892238331932))) (node (node (node (lf 1335435) (lf 1080981567642140758) (lf 1335435) (lf 1335435)) (node (lf 401445) (lf 936831193717538838) (lf 401445) (lf 401445)) (lf 12396716473473078771728) (lf 1153058410180968664)) (node (node (lf 1433745) (lf 1117009263874179096) (lf 1433745) (lf 1433745)) (node (lf 7583703085) (lf 8191102041038283653128) (lf 7583703085) (lf 7583703085)) (lf 15101272279) (lf 3350935)) (node (node (lf 954862087049461892) (lf 126455380754476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276699) (lf 6493992585651732906004) (lf 105015911276699) (lf 105015911276699)) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 2080595991) (lf 123158993305676) (lf 2080595991) (lf 2080595991)) (node (lf 15638143175) (lf 7453250305681208459296) (lf 15638143175) (lf 15638143175)) (lf 62129856946257) (lf 11543085067))) (node (node (node (lf 13221601413) (lf 15704580202) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 1071978764957499486) (lf 102815948431523) (lf 102815948431523)) (lf 5839151123) (lf 17249018081)) (node (node (lf 5435957261) (lf 1117019159478976536) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8191291192222633558024) (lf 12550840499) (lf 12550840499)) (lf 6510321741) (lf 3244369)) (node (node (lf 1677910037) (lf 112162266251316) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 8560036930209727168534) (lf 4228341791) (lf 4228341791)) (lf 61030076604459) (lf 100064618266648)) (node (node (lf 53328528777241) (lf 136353669906516) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 7674593222366639472676) (lf 1663051) (lf 1663051)) (lf 8892402629997261095088) (lf 12080734260))) (node (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 90673421238057828838834188) (lf 7969660047360073564168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1098997070630109380) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 7822257242551085383708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309031) (lf 6272613637970259607564) (lf 4228309031) (lf 4228309031)) (lf 53332287299617) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 131953475846196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17181311136) (lf 7674755344256643710998) (lf 17181311136) (lf 17181311136)) (lf 7315742797) (lf 126452897726488)) (node (node (lf 12013854883) (lf 9150639026026098540640) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 8781505954281794551846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023603) (lf 1053942375476805643)))) (node (node (node (node (lf 548883) (lf 1053958868151468043) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 936825696159399948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 7674737355146901635140) (lf 14966989007) (lf 14966989007)) (lf 16712130775)) (node (node (lf 112711552966797) (lf 1035927976698888216) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 6272631650169745866760) (lf 11879702699) (lf 11879702699)) (lf 53332287348821) (lf 3244321)) (node (node (lf 46732801155093) (lf 136349911810076) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120623129) (lf 8191291194421656813580) (lf 8120623129) (lf 8120623129)) (lf 61029942616135) (lf 3449251)) (node (node (lf 88521223397517) (lf 8265060181606887161914) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 7674737332057157451802) (lf 1630279) (lf 1630279)) (lf 132507192090855) (lf 10469212171))) (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (node (lf 401417) (lf 1103509463195516966) (lf 401417) (lf 401417)) (lf 15101206733) (lf 761917)) (node (node (lf 1695883) (lf 1053959967663112216) (lf 1695883) (lf 1695883)) (node (lf 16174686383) (lf 7010528434717234380808) (lf 16174686383) (lf 16174686383)) (lf 136904298930389) (lf 3211591)) (node (node (lf 47832447000599) (lf 9150638997438796218412) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155454618) (lf 7969903248337021779988) (lf 104466155454618) (lf 104466155454618)) (lf 9076870067985174806694) (lf 3506559)) (node (node (lf 10805829787) (lf 131955086458956) (lf 10805829787) (lf 10805829787)) (node (lf 15638143173) (lf 8560081971703559094304) (lf 15638143173) (lf 15638143173)) (lf 62129454063665) (lf 1053936880133685292))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (node (lf 129205167022243) (lf 6051162634893771505672) (lf 129205167022243) (lf 129205167022243)) (lf 14295916691) (lf 2105569)) (node (node (lf 5436088337) (lf 7527082315773431414812) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 6272559594774731063308) (lf 12282388643) (lf 12282388643)) (lf 6241755165) (lf 3391829)) (node (node (lf 48930482233367) (lf 8265096207105371308084) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325087) (lf 8560054944608236683286) (lf 12819325087) (lf 12819325087)) (lf 13355929156955920744490) (lf 112155286503435)) (node (node (lf 10625756950164884619280) (lf 123159664394326) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758980291) (lf 7969759141945038684196) (lf 13758980291) (lf 13758980291)) (lf 974947) (lf 837769590141796363))) (node (node (node (lf 1155211) (lf 963856087935844376) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 7453160220494521352200) (lf 130303739125901) (lf 130303739125901)) (lf 1761367) (lf 3326223)) (node (node (lf 1812127763) (lf 8855274910680699322396) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 7453223273088327909388) (lf 105015642841255) (lf 105015642841255)) (lf 12986944727638820388896) (lf 3359083)) (node (node (lf 12550643867) (lf 8264979114614571089974) (lf 12550643867) (lf 12550643867)) (node (lf 13624713411) (lf 8560226081394077073430) (lf 13624713411) (lf 13624713411)) (lf 7315497005) (lf 131950724382744)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323533) (lf 8781559997477323096102) (lf 130306155323533) (lf 130306155323533)) (lf 1108019663920054450) (lf 1116992772206690358)))) (node (node (node (node (lf 1204357) (lf 1008923973604081750) (lf 1204357) (lf 1204357)) (node (lf 319525) (lf 1103473178103300116) (lf 319525) (lf 319525)) (node (lf 16040714443) (lf 8781560015069509140550) (lf 16040714443) (lf 16040714443)) (lf 16577650871)) (node (node (lf 7527046286980976582794) (lf 12482723864) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 8560027915313891016712) (lf 11745452199) (lf 11745452199)) (lf 53332287348761) (lf 3457325)) (node (node (lf 99516339626131) (lf 9150395803058917769260) (lf 99516339626131) (lf 99516339626131)) (node (lf 991257) (lf 6272568606372032331796) (lf 991257) (lf 991257)) (lf 108203214782563847118798886) (lf 3375485)) (node (node (lf 87971467575436) (lf 123157785346106) (lf 87971467575436) (lf 87971467575436)) (node (lf 12027736550504854511622) (lf 7674755346455666966554) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407411994799) (lf 1116978478555529244))) (node (node (node (lf 1409392645) (lf 1053965467167572064) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1071964471306338372) (lf 1400875) (lf 1400875)) (lf 123709085556881) (lf 2007277)) (node (node (lf 1433759) (lf 1035951066443415576) (lf 1433759) (lf 1433759)) (node (lf 16174686353) (lf 8560081958509419560968) (lf 16174686353) (lf 16174686353)) (lf 14966939803) (lf 3195211)) (node (node (lf 118209782145171) (lf 9150404814656219037748) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 8781343815899115896854) (lf 4094124085) (lf 4094124085)) (lf 8121032807) (lf 123154362793995)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (node (lf 14564335753) (lf 8781559994178788212768) (lf 14564335753) (lf 14564335753)) (lf 13577312604388730732592) (lf 954862086109429812))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 7305541231908302716936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728707) (lf 3514795)) (node (node (lf 11879456909) (lf 8633886960198017777692) (lf 11879456909) (lf 11879456909)) (node (lf 4094074901) (lf 7674521151578461880332) (lf 4094074901) (lf 4094074901)) (lf 15101321423) (lf 3408215)) (node (node (lf 2214797333) (lf 9150539922645040398388) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 8560145016600784257046) (lf 12819243169) (lf 12819243169)) (lf 131407411962027) (lf 117656804573208)) (node (node (lf 15100813469) (lf 131955757547606) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 7010528451209908797478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987) (lf 963870384875814966))) (node (node (node (lf 1155085) (lf 963864884028997656) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 8781325793804024987656) (lf 792728653582860428) (lf 792728653582860428)) (lf 52232641372183) (lf 3211543)) (node (node (lf 10403094675) (lf 9150503880653881835548) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 7453250294686092181516) (lf 135801968320663) (lf 135801968320663)) (lf 1153045214564909216) (lf 3539307)) (node (node (lf 6862900449933387776138) (lf 116560447045686) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 8560289131788860375062) (lf 15235342531) (lf 15235342531)) (lf 16175177933) (lf 774704907143184412)) (node (node (lf 99517413499013) (lf 1103458883646619656) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062962225558880396) (lf 8560289140584953397286) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2040053) (lf 1035930178205564986)))) (node (node (node (node (lf 1204359) (lf 1053959969609433174) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 936830094205911060) (lf 3288653833) (lf 3288653833)) (node (lf 1712209) (lf 8781695132953935151192) (lf 1712209) (lf 1712209)) (lf 9445854497302812360920)) (node (node (lf 81605370723245044590002182) (lf 14227767320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 7305658325498614562824) (lf 16040452263) (lf 16040452263)) (lf 66526426865689) (lf 3391803)) (node (node (lf 117110136283269) (lf 7896161321232462676012) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455804051498) (lf 8781325800401094754324) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 131407143526567) (lf 3473789)) (node (node (lf 2214846491) (lf 8265096220299510841420) (lf 2214846491) (lf 2214846491)) (node (lf 14564253893) (lf 8560262112390119358490) (lf 14564253893) (lf 14564253893)) (lf 1080995317645164718) (lf 837764092583575563))) (node (node (node (lf 10000343173) (lf 1080987065200279648) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 936859781019861066) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16174948497) (lf 210014640652350)) (node (node (lf 1187857) (lf 15435874328) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 7674737322161552801800) (lf 3959873587) (lf 3959873587)) (lf 14899822746) (lf 3457357)) (node (node (lf 963870385950048390) (lf 8633913994989921583156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 8781370837496880168982) (lf 4094074909) (lf 4094074909)) (lf 16712016103) (lf 85771235328024)) (node (node (lf 14966579351) (lf 9150593983432754987092) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476048404616) (lf 8560262115688654241824) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 132507057856689) (lf 1008905281637974068))) (node (node (node (lf 1122313) (lf 1117019160754192486) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 6051198663690790535176) (lf 26941055131661) (lf 26941055131661)) (lf 102762974726248130400632852) (lf 3244301)) (node (node (lf 14026940553) (lf 7822239228152575868956) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751380) (lf 7305604284502109274124) (lf 134152566751380) (lf 134152566751380)) (lf 1008928926440472734) (lf 3408225)) (node (node (lf 48930482233353) (lf 8855446060660679245876) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752126112) (lf 8560172038198548529174) (lf 12752126112) (lf 12752126112)) (lf 1062978719843958954) (lf 123151744958475)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 8560081975002093977638) (lf 42336231399437) (lf 42336231399437)) (lf 2007251) (lf 12214919222))) (node (node (node (lf 80999653353768227677749252) (lf 1008905279020367896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 7305604282303086018568) (lf 1433647) (lf 1433647)) (lf 119311441748119) (lf 3195163)) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 7453277316283856453644) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7181492323) (lf 3457393)) (node (node (lf 15944730714125) (lf 8634085132875273601078) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 8781370839695903424538) (lf 46734412128323) (lf 46734412128323)) (lf 1957999) (lf 819740903148535836)) (node (node (lf 98967120789636) (lf 1103486371437723656) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436465223) (lf 8191264189316566958122) (lf 5436465223) (lf 5436465223)) (lf 991351) (lf 1116994971229945914))))) (node (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1103473177566429196) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 7674755358550294872112) (lf 7449731143) (lf 7449731143)) (lf 974903)) (node (node (lf 112711552868493) (lf 963870381587218456) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 8191075019440519381000) (lf 7449468971) (lf 7449468971)) (lf 9076798002144061472918) (lf 3522845)) (node (node (lf 46731190509587) (lf 126454307012636) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120623157) (lf 8781541968785162420236) (lf 8120623157) (lf 8120623157)) (lf 15772442787) (lf 3375481)) (node (node (lf 85837127663780156267462668) (lf 136351656640566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13758931077) (lf 7674611231267590848538) (lf 13758931077) (lf 13758931077)) (lf 7584210991) (lf 963856091224653852))) (node (node (node (lf 1597579) (lf 1117010364392734806) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 936833392740794394) (lf 3288637449) (lf 3288637449)) (lf 14027448525) (lf 958557)) (node (node (lf 1695889) (lf 1008923970718318616) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126800) (lf 8560036922513145774088) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 136904298930391) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 128654404042796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 8560036929110215540756) (lf 105015911211163) (lf 105015911211163)) (lf 8781695141208057757862) (lf 3408255)) (node (node (lf 4228112411) (lf 9150593979034708475980) (lf 4228112411) (lf 4228112411)) (node (lf 14564253833) (lf 7231916398394055458848) (lf 14564253833) (lf 14564253833)) (lf 62129856913489) (lf 11543863340))) (node (node (node (lf 11074183301) (lf 15704342539) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 5460866824533992112136) (lf 129204227498147) (lf 129204227498147)) (lf 14430150867) (lf 2105593)) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 8191327221019652587528) (lf 12148170915) (lf 12148170915)) (lf 6510321693) (lf 3293521)) (node (node (lf 48929945346069) (lf 8633995059783214399540) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732412989545260630046) (lf 8781397859094644441110) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 13355938164705535475786) (lf 100059182202891)) (node (node (lf 53328528777233) (lf 8634112170965712289876) (lf 53328528777233) (lf 53328528777233)) (node (lf 12175202411205714526218) (lf 8560036937906308562980) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 9445818464107209818288) (lf 1035926879402246196))) (node (node (node (lf 221195) (lf 819740897712504856) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 5903633718300100444168) (lf 97318390292645) (lf 97318390292645)) (lf 1098997070630109332) (lf 3244303)) (node (node (lf 1204243) (lf 8264979100320919928860) (lf 1204243) (lf 1204243)) (node (lf 4228309015) (lf 6493974566855176880140) (lf 4228309015) (lf 4228309015)) (lf 12986944728738600517712) (lf 3539297)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 7969903249436533407766) (lf 4765294659) (lf 4765294659)) (lf 7315742765) (lf 126453166161944)) (node (node (lf 15235080355) (lf 9150666047623862812768) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114897932) (lf 7453376409769309945894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1859795) (lf 1053942377691824182)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958870366240852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1103496267310956556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 8781541999571487998020) (lf 16040730831) (lf 16040730831)) (lf 16712130743)) (node (node (lf 6346382602072256233604) (lf 1053942375476805656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 6493992579054663139336) (lf 11879702695) (lf 11879702695)) (lf 66526426882133) (lf 3277089)) (node (node (lf 46731190509573) (lf 9150638988642703196188) (lf 46731190509573) (lf 46731190509573)) (node (lf 434201) (lf 8560226075896518934540) (lf 434201) (lf 434201)) (lf 61029942616103) (lf 3506553)) (node (node (lf 86322065875085) (lf 8265096210403906191418) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883331) (lf 8191246166121964421146) (lf 56630687883331) (lf 56630687883331)) (lf 132507192090831) (lf 1053928083772227612))) (node (node (node (lf 7158066364012550996100) (lf 15033171979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 860209) (lf 999895882152001584) (lf 860209) (lf 860209)) (lf 16174948557) (lf 1711431637323710524)) (node (node (lf 1302663) (lf 1080981565829988376) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 8560054936911655288840) (lf 11879686289) (lf 11879686289)) (lf 16711885013) (lf 3227975)) (node (node (lf 84022336846697872777953286) (lf 8264961099116549947444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155389082) (lf 8781623037976501747732) (lf 104466155389082) (lf 104466155389082)) (lf 1908841) (lf 3539327)) (node (node (lf 10805829783) (lf 136353133035596) (lf 10805829783) (lf 10805829783)) (node (lf 14564237449) (lf 8781442900588476366880) (lf 14564237449) (lf 14564237449)) (lf 13577312605488510992464) (lf 1080958476085461003))) (node (node (node (lf 73735) (lf 16107044875) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 6124949611188743929864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1761491) (lf 3195139)) (node (node (lf 5436219409) (lf 7822230220953321111580) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 7453151215494289850380) (lf 12282388627) (lf 12282388627)) (lf 1826911) (lf 3424597)) (node (node (lf 1677910025) (lf 116560312827956) (lf 1677910025) (lf 1677910025)) (node (lf 12819292335) (lf 8560081966206000955414) (lf 12819292335) (lf 12819292335)) (lf 13355938164155175485482) (lf 116557292929048)) (node (node (lf 10805829789) (lf 9150593984532266614870) (lf 10805829789) (lf 10805829789)) (node (lf 15772262603) (lf 8191120070829955956772) (lf 15772262603) (lf 15772262603)) (lf 974931) (lf 837769595577647158))) (node (node (node (lf 1269899) (lf 10469212184) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 7969669054559328321544) (lf 97318390243469) (lf 97318390243469)) (lf 48934106587207) (lf 3424531)) (node (node (lf 3422740499) (lf 9150422815860589019164) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 7969732107153134878732) (lf 100617327796375) (lf 100617327796375)) (lf 123710025179297) (lf 3391851)) (node (node (lf 10671579283) (lf 7822338321638029361206) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 8191327228716233981974) (lf 14161584323) (lf 14161584323)) (lf 16175177963) (lf 136348502523928)) (node (node (lf 1351717) (lf 131957099724906) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697860) (lf 8560226090190170095654) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 991349) (lf 954865381221548043)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 1103486372243030036) (lf 2617548809) (lf 2617548809)) (node (lf 14966972615) (lf 8560226107782356140102) (lf 14966972615) (lf 14966972615)) (lf 2039929)) (node (node (lf 7527046286980775231620) (lf 13690830872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 6272640657369000624136) (lf 12819226795) (lf 12819226795)) (lf 66526426882073) (lf 3522861)) (node (node (lf 117110136283283) (lf 100067101294636) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 7453160227091591118868) (lf 1531963) (lf 1531963)) (lf 108203214782563847118569510) (lf 3391869)) (node (node (lf 86321998758028) (lf 131953878499386) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503777987) (lf 8781559990880253329434) (lf 15503777987) (lf 15503777987)) (lf 1080995317913796814) (lf 1116978478823964700))) (node (node (node (lf 4630618117) (lf 1053965465221333003) (lf 4630618117) (lf 4630618117)) (node (lf 58827026571307) (lf 936857581996605510) (lf 58827026571307) (lf 58827026571307)) (lf 132505178579089) (lf 17181868268)) (node (node (lf 1695903) (lf 1053965465221333016) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 7453340364479616499720) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14161633435) (lf 3244363)) (node (node (lf 118209782210711) (lf 7822257255745224917044) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 7969714098252183502870) (lf 4094124077) (lf 4094124077)) (lf 8121098345) (lf 128651921014795)) (node (node (lf 12819095707) (lf 8634040113371674230868) (lf 12819095707) (lf 12819095707)) (node (lf 15638143113) (lf 8560226086891635212320) (lf 15638143113) (lf 15638143113)) (lf 132507192107217) (lf 954862086377865268))) (node (node (node (lf 1237127) (lf 1053968765702455398) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 5534689829625983565832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728659) (lf 3178761)) (node (node (lf 14026940557) (lf 9150395794262824747036) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 8559964867118130970636) (lf 3557072917) (lf 3557072917)) (lf 15101321375) (lf 3424599)) (node (node (lf 1677893641) (lf 117659824472116) (lf 1677893641) (lf 1677893641)) (node (lf 17248542897) (lf 8781505945485701529622) (lf 17248542897) (lf 17248542897)) (lf 1071986469458690250) (lf 117653515730955)) (node (node (lf 15100813457) (lf 136353804124246) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 8560054953404329705510) (lf 1679437) (lf 1679437)) (lf 13651122103079349665842) (lf 963870381587218443))) (node (node (node (lf 42334217707533) (lf 11543085080) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 5903651732698609958920) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 103367511432038939215151174) (lf 3227927)) (node (node (lf 12013707411) (lf 7896161312436369653788) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 7674611223571009454092) (lf 855784546461073558) (lf 855784546461073558)) (lf 1153045214564843680) (lf 3285391)) (node (node (lf 1286173) (lf 8486457137089800208438) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 8781695096670051434518) (lf 14161633475) (lf 14161633475)) (lf 16175177901) (lf 810733703893778460)) (node (node (lf 810742502000967812) (lf 1103463281693196296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062963875027648652) (lf 8781695105466144456742) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007253) (lf 1053944574500093963)))) (node (node (node (node (lf 1335431) (lf 1053959967663112203) (lf 1335431) (lf 1335431)) (node (lf 319497) (lf 1103496267847827476) (lf 319497) (lf 319497)) (lf 62128917192781) (lf 1153058410315284712)) (node (node (lf 1187979) (lf 1035944469373550616) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 7453232278088559411208) (lf 16040583343) (lf 16040583343)) (lf 66526963769369) (lf 3473723)) (node (node (lf 810733704834072708) (lf 116559775957036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11584834534455804051482) (lf 6125012668180596998164) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 127008828350631) (lf 3506557)) (node (node (lf 2214846487) (lf 116561923440716) (lf 2214846487) (lf 2214846487)) (node (lf 13356277897) (lf 6125057710773940551712) (lf 13356277897) (lf 13356277897)) (lf 1076488969238724782) (lf 954857688331354156))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 999910175803162698) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 8855446076609906966672) (lf 210014640521278)) (node (node (lf 1140957193) (lf 15704342552) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 8191246156226359771144) (lf 3959840803) (lf 3959840803)) (lf 14094516378) (lf 3490125)) (node (node (lf 963870386419851398) (lf 9150422829054728552500) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 8560027923010472411158) (lf 4094009373) (lf 4094009373)) (lf 16712081641) (lf 94567328481304)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874094915720) (lf 8781695102167609573408) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 141303419314385) (lf 12080021511))) (node (node (node (lf 9739988966106397196292) (lf 1080992562489983082) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 6124985639985762959368) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726248130400518164) (lf 3260685)) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (node (lf 1098977826827436180) (lf 7453178237092054122508) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1843297) (lf 3440993)) (node (node (lf 5972959257) (lf 9150593965840568942644) (lf 5972959257) (lf 5972959257)) (node (lf 17181425840) (lf 7674737329858134196246) (lf 17181425840) (lf 17181425840)) (lf 1071985919098699946) (lf 1105944)) (node (node (lf 12013838499) (lf 8634112177562782056544) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7969849215037097885734) (lf 44535388872717) (lf 44535388872717)) (lf 2007219) (lf 12214255627))) (node (node (node (lf 81000834017446539126980612) (lf 12080021528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8191047997842755108872) (lf 3288719403) (lf 3288719403)) (lf 122610110881943) (lf 3375389)) (node (node (lf 14161207443) (lf 8855392004271011168284) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 7674638245168773726220) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15772475619) (lf 3482023)) (node (node (lf 18143888187405) (lf 8855446061760190873654) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459212463857246274) (lf 6272631660065350516762) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 62129856929895) (lf 819740897712504843)) (node (node (lf 810742502000967812) (lf 999873891919446024) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6376005711) (lf 8560262121186212380714) (lf 6376005711) (lf 6376005711)) (lf 8121147495) (lf 13690830859))))) (node (node (node (node (node (lf 548875) (lf 1035944471588290644) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 1103486371706159116) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 8560199074089963962416) (lf 14027448523) (lf 14027448523)) (lf 7986667575)) (node (node (lf 95118293049477) (lf 1008906378532012056) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 8560009900915381501960) (lf 4228243495) (lf 4228243495)) (lf 9076798001593970114710) (lf 3178785)) (node (node (lf 29139004497941) (lf 128653330300956) (lf 29139004497941) (lf 29139004497941)) (node (lf 450585) (lf 8560199054298754662412) (lf 450585) (lf 450585)) (lf 1053968771877191842) (lf 3408249)) (node (node (lf 85837127663781805736230924) (lf 9150620988537844842550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295801989) (lf 8560054946807259938842) (lf 14295801989) (lf 14295801989)) (lf 7449960551) (lf 1008892087498440732))) (node (node (node (lf 1335443) (lf 1117010363385823243) (lf 1335443) (lf 1335443)) (node (lf 303113) (lf 936836691275677728) (lf 303113) (lf 303113)) (lf 15101206735) (lf 893021)) (node (node (lf 1302667) (lf 14362001432) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 8781397851398063046664) (lf 11879702701) (lf 11879702701)) (lf 16711885015) (lf 3195205)) (node (node (lf 954862087519248516) (lf 131952938975276) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 102816351084699) (lf 7453250299084138692628) (lf 102816351084699) (lf 102816351084699)) (lf 9076843046387410583718) (lf 3441023)) (node (node (lf 4228112407) (lf 126457528238156) (lf 4228112407) (lf 4228112407)) (node (lf 15638077637) (lf 7453277327278972731424) (lf 15638077637) (lf 15638077637)) (lf 62129856716849) (lf 1035922481624170540))) (node (node (node (lf 13221666949) (lf 15704612970) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 5682227753418909384712) (lf 129205167038635) (lf 129205167038635)) (lf 1745107) (lf 17248952545)) (node (node (lf 5435957257) (lf 8633850931400998748188) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 8781695088973470040072) (lf 12148170899) (lf 12148170899)) (lf 6241820749) (lf 3342673)) (node (node (lf 18143619768329) (lf 9150503893848021368884) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325111) (lf 7010528442413815775254) (lf 12819325111) (lf 12819325111)) (lf 13355938164705535475754) (lf 102258473893899)) (node (node (lf 10625473221738958618640) (lf 8855473099850629562452) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12175328513094792527882) (lf 7453250307880231714852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9445818464106941382832) (lf 1053941275965161483))) (node (node (node (lf 352267) (lf 918820090991050776) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 6124994647185017716744) (lf 97318390292621) (lf 97318390292621)) (lf 1098995421161226388) (lf 3260687)) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 3691307031) (lf 8560009903114404757516) (lf 3691307031) (lf 3691307031)) (lf 12986944728738600517664) (lf 3424615)) (node (node (lf 10671595675) (lf 9150639001836842729524) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 8560199059796312801302) (lf 5033746499) (lf 5033746499)) (lf 7584194637) (lf 128649974185995)) (node (node (lf 12013887651) (lf 128658296356966) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 8191246172719034187814) (lf 114912724082885) (lf 114912724082885)) (lf 1859763) (lf 1080963973643681803)))) (node (node (node (node (lf 1106053) (lf 1117009264881107028) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 999876090942701580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 8781560013969997512772) (lf 13893198023) (lf 13893198023)) (lf 16577781975)) (node (node (lf 7526974222789667537028) (lf 1080963973643681816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 7453223270889304653832) (lf 12819243183) (lf 12819243183)) (lf 48934106603545) (lf 3195179)) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (node (lf 991285) (lf 5903633724897170210836) (lf 991285) (lf 991285)) (lf 57731273252903) (lf 3187075)) (node (node (lf 88521223348365) (lf 116560715481146) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 8560181047596826542106) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192058031) (lf 1053928081825431563))) (node (node (node (lf 872488965) (lf 1035951068658057312) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 1103509463866605616) (lf 7046832137) (lf 7046832137)) (lf 14027432081) (lf 2105589)) (node (node (lf 1433735) (lf 1117010363385823256) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 7453277314084833198088) (lf 16174686381) (lf 16174686381)) (lf 16711950553) (lf 3260743)) (node (node (lf 84023517438318590189256710) (lf 100067638165556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816283967642) (lf 7674539171474529533974) (lf 102816283967642) (lf 102816283967642)) (lf 66528037642343) (lf 85770966892555)) (node (node (lf 12819112095) (lf 9150639015030982262860) (lf 12819112095) (lf 12819112095)) (node (lf 15637979273) (lf 8560181050895361425440) (lf 15637979273) (lf 15637979273)) (lf 13577312605488510992432) (lf 819754097288069172))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 6272523563778688778248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430134467) (lf 3318163)) (node (node (lf 9731940489) (lf 8264952078723155656732) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 7231799293808627335180) (lf 12550824099) (lf 12550824099)) (lf 6510338135) (lf 3490133)) (node (node (lf 48929945346057) (lf 8634031088580233429044) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 7969849206241004863510) (lf 12819292319) (lf 12819292319)) (lf 131407546245347) (lf 116553869885451)) (node (node (lf 15100813471) (lf 126458199326806) (lf 15100813471) (lf 15100813471)) (node (lf 13893198019) (lf 7453277329477995986980) (lf 13893198019) (lf 13893198019)) (lf 811091) (lf 954863185621057590))) (node (node (node (lf 1400971) (lf 1053928081825431576) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 8191029983444245594120) (lf 130304007577765) (lf 130304007577765)) (lf 52232775720983) (lf 3195157)) (node (node (lf 82814444134824463330082835) (lf 8265060165114212745244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642742935) (lf 7453232280287582666764) (lf 105015642742935) (lf 105015642742935)) (lf 123710025113761) (lf 3457387)) (node (node (lf 12550660251) (lf 112162400469046) (lf 12550660251) (lf 12550660251)) (node (lf 15235326147) (lf 8560262110191096102934) (lf 15235326147) (lf 15235326147)) (lf 15906726093) (lf 136348770959384)) (node (node (lf 3557138469) (lf 136355146301546) (lf 3557138469) (lf 3557138469)) (node (lf 936861435992506508) (lf 8191327237512327004198) (lf 936861435992506508) (lf 936861435992506508)) (lf 958549) (lf 12482723851)))) (node (node (node (node (lf 1597573) (lf 1035945571099918422) (lf 1597573) (lf 1597573)) (node (lf 7046750245) (lf 1103489670777962516) (lf 7046750245) (lf 7046750245)) (node (lf 16040845519) (lf 8560262136579375169606) (lf 16040845519) (lf 16040845519)) (lf 13872496543863466164312)) (node (node (lf 139275) (lf 963886874261880856) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 6494001586253917896712) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3309873)) (node (node (lf 99516339626117) (lf 102266124582956) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 7674521155976508391444) (lf 34638576115739) (lf 34638576115739)) (lf 128108608643239) (lf 3416479)) (node (node (lf 87971467526284) (lf 136351925076026) (lf 87971467526284) (lf 87971467526284)) (node (lf 15503909063) (lf 8191291202118238208026) (lf 15503909063) (lf 15503909063)) (lf 1080995317913796782) (lf 810742499986800684))) (node (node (node (lf 4630683653) (lf 1080987064931844192) (lf 4630683653) (lf 4630683653)) (node (lf 58826892337187) (lf 999907976779907142) (lf 58826892337187) (lf 58826892337187)) (lf 16175079633) (lf 7449862207)) (node (node (lf 1695919) (lf 1080987063388209176) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 8560145008904202862600) (lf 3691421747) (lf 3691421747)) (lf 14899888330) (lf 3342667)) (node (node (lf 819742003734659206) (lf 8264979113515059462196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124061) (lf 8191075027137100775446) (lf 4094124061) (lf 4094124061)) (lf 136905372803303) (lf 85770966892568)) (node (node (lf 14966579355) (lf 9150548947436481200212) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874766020804) (lf 8781587015776552484896) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 132507192107185) (lf 963869285364187188))) (node (node (node (lf 1368199) (lf 1053968765970890854) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 5682263782215928414216) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3227913)) (node (node (lf 10805715081) (lf 6863008536317934354460) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 6125012663782550487052) (lf 99517816152213) (lf 99517816152213)) (lf 123710025162959) (lf 3490135)) (node (node (lf 48929945329673) (lf 123157382692916) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248542881) (lf 7453367393773962166294) (lf 17248542881) (lf 17248542881)) (lf 1071986469458690218) (lf 117657073008664)) (node (node (lf 1008894837821505680) (lf 128657893703776) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921925) (lf 7453277330577507614758) (lf 44535388921925) (lf 44535388921925)) (lf 2023669) (lf 1008906381149601846))) (node (node (node (lf 42333143932933) (lf 1053936877918584856) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 6125012661583527231496) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 103367511432038939215151126) (lf 3277079)) (node (node (lf 14161191059) (lf 8265096193911231774748) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 7969759128750899150860) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1153045214162190496) (lf 3375473)) (node (node (lf 18143888236565) (lf 117659958689846) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 6125039693076896153626) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 810733698323546123)) (node (node (lf 98967590576290) (lf 1103464381204840456) (lf 98967590576290) (lf 98967590576290)) (node (lf 1695823) (lf 7969786166841337839658) (lf 1695823) (lf 1695823)) (lf 2007221) (lf 1053944576715079738)))) (node (node (node (node (lf 1597575) (lf 1053959969877868630) (lf 1597575) (lf 1597575)) (node (lf 860199) (lf 1103503964429336596) (lf 860199) (lf 860199)) (lf 12396644407632502292496) (lf 1153058410315284696)) (node (node (lf 1187975) (lf 1053958868151468056) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 7674593206973476683784) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384981) (lf 3522875)) (node (node (lf 954848892909928580) (lf 117659287601196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584825526706189451290) (lf 6125039689778361270292) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 135805726941351) (lf 3539325)) (node (node (lf 4228128799) (lf 9150539935839179931724) (lf 4228128799) (lf 4228128799)) (node (lf 15638077639) (lf 6272631663363885400096) (lf 15638077639) (lf 15638077639)) (lf 1974385) (lf 963864887586111532))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664867) (lf 999913474338046032) (lf 96218878664867) (lf 96218878664867)) (lf 1728595) (lf 210014103650366)) (node (node (lf 2214731789) (lf 16107044888) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8781541966586139164680) (lf 3959840787) (lf 3959840787)) (lf 122059885199514) (lf 3539277)) (node (node (lf 18143619768341) (lf 7822338320538517733428) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 7969741119849947774998) (lf 1564735) (lf 1564735)) (lf 136355549880550) (lf 98965106622488)) (node (node (lf 1318945) (lf 128657088397396) (lf 1318945) (lf 1318945)) (node (lf 1044953874766020744) (lf 6494001601647080685604) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 9445818464107210014928) (lf 12080701492))) (node (node (node (lf 79174032212100) (lf 1080992560946429963) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 6493920521460625080328) (lf 26941055082509) (lf 26941055082509)) (lf 119311307530389) (lf 3326221)) (node (node (lf 14027071633) (lf 8633895967397272535068) (lf 14027071633) (lf 14027071633)) (node (lf 134152566636692) (lf 8781343810401557757964) (lf 134152566636692) (lf 134152566636692)) (lf 53332690018385) (lf 3473761)) (node (node (lf 5972893705) (lf 126455917625396) (lf 5972893705) (lf 5972893705)) (node (lf 17181425824) (lf 8191246163922941165590) (lf 17181425824) (lf 17181425824)) (lf 1941613) (lf 196619)) (node (node (lf 15235063971) (lf 8855473106447699329120) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947140) (lf 8191210143922015158310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023651) (lf 12214951990))) (node (node (node (lf 112709673787525) (lf 1053941275965161496) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 6051252706886319079432) (lf 4228259887) (lf 4228259887)) (lf 9076798002144061571270) (lf 3440925)) (node (node (lf 12013756563) (lf 9150539909450900865052) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 7969786150348663422988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504007363) (lf 3359091)) (node (node (lf 85837127537679366701088780) (lf 126456051843126) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459208065340948484) (lf 8560036932408750424090) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 7584211051) (lf 837755296490422283)) (node (node (lf 98967590576260) (lf 1103509461182251016) (lf 98967590576260) (lf 98967590576260)) (node (lf 7449747535) (lf 8560145030894435418160) (lf 7449747535) (lf 7449747535)) (lf 8121147479) (lf 1035940073810214988))))) (node (node (node (node (node (lf 286739) (lf 1053958870097805396) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 1103490769752735756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 8560262124484747264048) (lf 14027448519) (lf 14027448519)) (lf 16712130791)) (node (node (lf 112711552835717) (lf 12214255640) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 6125057697579801018376) (lf 7449600047) (lf 7449600047)) (lf 1777753) (lf 3211553)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (node (lf 991287) (lf 8781559983183671934988) (lf 991287) (lf 991287)) (lf 1892455) (lf 3424633)) (node (node (lf 88521223397525) (lf 7822338323837052616762) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284410613892) (lf 7674638252865355120666) (lf 954875284410613892) (lf 954875284410613892)) (lf 7449927759) (lf 10470088732))) (node (node (node (lf 1597587) (lf 1117010364661170262) (lf 1597587) (lf 1597587)) (node (lf 860197) (lf 999887086058979360) (lf 860197) (lf 860197)) (lf 16174948559) (lf 892989)) (node (node (lf 1433739) (lf 1035945568885194776) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 6494019600652427411464) (lf 132503030849709) (lf 132503030849709)) (lf 15101272277) (lf 3227973)) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 104466155454634) (lf 7969759133148945661972) (lf 104466155454634) (lf 104466155454634)) (lf 9076870068535266164902) (lf 3473791)) (node (node (lf 6375858207) (lf 128656551526476) (lf 6375858207) (lf 6375858207)) (node (lf 14027366537) (lf 7674638256163890004000) (lf 14027366537) (lf 14027366537)) (lf 62129722695761) (lf 1053936877918584843))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649251) (lf 5903588682303826657288) (lf 102816082649251) (lf 102816082649251)) (lf 14295916739) (lf 2105585)) (node (node (lf 3288604689) (lf 9150359765465805717532) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 6124985642184786214924) (lf 12550856883) (lf 12550856883)) (lf 6241820701) (lf 3375445)) (node (node (lf 2214797335) (lf 7896161325630509187124) (lf 2214797335) (lf 2214797335)) (node (lf 12819325103) (lf 7969759134248457289750) (lf 12819325103) (lf 12819325103)) (lf 13355938164705535279146) (lf 102263909990424)) (node (node (lf 87046200935750735069642768) (lf 8855491114249139077204) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893214411) (lf 7674611236765148987428) (lf 13893214411) (lf 13893214411)) (lf 9445818463007429755056) (lf 1116991672695062580))) (node (node (node (lf 614411) (lf 954848888546885656) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 7305586267904576503816) (lf 130303739125925) (lf 130303739125925)) (lf 1098997070629994644) (lf 3293455)) (node (node (lf 1812111379) (lf 8633913981795782049820) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 6272631652368769122316) (lf 34638307581975) (lf 34638307581975)) (lf 12986944728738600452128) (lf 3457383)) (node (node (lf 10537361555) (lf 9150666023434607001652) (lf 10537361555) (lf 10537361555)) (node (lf 6644359235) (lf 8191291199919214952470) (lf 6644359235) (lf 6644359235)) (lf 7584194605) (lf 128652189450264)) (node (node (lf 15235113123) (lf 131956831289446) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 8560199068592405823526) (lf 114912724082829) (lf 114912724082829)) (lf 1728691) (lf 1080963975456096310)))) (node (node (node (node (lf 1138821) (lf 1008923973335646294) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 1103503963892465676) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 7674755370644922777670) (lf 14966972619) (lf 14966972619)) (lf 16577781943)) (node (node (lf 7527046280383705464964) (lf 1008908577555300376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 7674584199774221926408) (lf 16040468655) (lf 16040468655)) (lf 66526963769431) (lf 3309867)) (node (node (lf 83417800140907063963435012) (lf 8633886968994110799916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120606745) (lf 6124994653782087483412) (lf 8120606745) (lf 8120606745)) (lf 61029808136231) (lf 3219847)) (node (node (lf 87971467575444) (lf 8855392020763685584954) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027736546106338197510) (lf 8781541976481743814682) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411994831) (lf 1053928084040663068))) (node (node (node (lf 4630585349) (lf 1035951068926492768) (lf 4630585349) (lf 4630585349)) (node (lf 860169) (lf 936853183950094398) (lf 860169) (lf 860169)) (lf 132506252353741) (lf 2105581)) (node (node (lf 1695879) (lf 15033171992) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 7969786148149640167432) (lf 132503030833297) (lf 132503030833297)) (lf 1117015867454570708) (lf 3342663)) (node (node (lf 84023517546408279781031942) (lf 8633895980591412068404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 8559982887014198624278) (lf 855786745484361882) (lf 855786745484361882)) (lf 7584161895) (lf 98965106622475)) (node (node (lf 14966595743) (lf 8265105231896812109908) (lf 14966595743) (lf 14966595743)) (node (lf 15638143185) (lf 8781541979780278698016) (lf 15638143185) (lf 15638143185)) (lf 13577312605488510795824) (lf 837768490630152203))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 6493884492663606050824) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14430134419) (lf 3482023)) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 7453160222693544607756) (lf 1482805) (lf 1482805)) (lf 15101321431) (lf 3359063)) (node (node (lf 5972893719) (lf 8855392017465150701620) (lf 5972893719) (lf 5972893719)) (node (lf 860289795624386718) (lf 8191210135125922136086) (lf 860289795624386718) (lf 860289795624386718)) (lf 130307900137643) (lf 116557561364504)) (node (node (lf 10805813393) (lf 128657222615126) (lf 10805813393) (lf 10805813393)) (node (lf 15772246211) (lf 7969786163542802956324) (lf 15772246211) (lf 15772246211)) (lf 811059) (lf 954863182198259723))) (node (node (node (lf 1663115) (lf 954857684640038936) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 8559964864919107715080) (lf 130304007577741) (lf 130304007577741)) (lf 48934106488855) (lf 3227925)) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 8560036924712169029644) (lf 135802505322663) (lf 135802505322663)) (lf 1153045214564909264) (lf 3506539)) (node (node (lf 12550627475) (lf 9150503894947532996662) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 8781623039076013375510) (lf 13624729795) (lf 13624729795)) (lf 15906726061) (lf 774704900767711243)) (node (node (lf 99517413499043) (lf 136355548954736) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062963875027697804) (lf 8560262118987189125158) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 958517) (lf 12483387450)))) (node (node (node (node (lf 1138823) (lf 1035945571368353878) (lf 1138823) (lf 1138823)) (node (lf 401447) (lf 1103490770289606676) (lf 401447) (lf 401447)) (node (lf 8781650092566125297862) (lf 8560262142076933308496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775456473)) (node (node (lf 253963) (lf 1008922871206674456) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 7010510420318724866056) (lf 12819226791) (lf 12819226791)) (lf 53332287332377) (lf 3359035)) (node (node (lf 117110136348821) (lf 112161729380396) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 7969669061156398088212) (lf 34638576050203) (lf 34638576050203)) (lf 135805726957799) (lf 3441021)) (node (node (lf 1302559) (lf 8855491099955487916090) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 8560226083593100328986) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1080995317913600174) (lf 810742500255236140))) (node (node (node (lf 9463472261) (lf 1080987063388209163) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1071965570817966150) (lf 58827831877675) (lf 58827831877675)) (lf 15101206673) (lf 210014640652382)) (node (node (lf 7600842271574581133446) (lf 1117015860944044056) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 8781505937789120135176) (lf 3959857203) (lf 3959857203)) (lf 14899888282) (lf 3375437)) (node (node (lf 963857191810515078) (lf 102266661453876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 8560009908611962896406) (lf 4094074925) (lf 4094074925)) (lf 16175145191) (lf 85763786211339)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (node (lf 972891882010476680) (lf 8191327234213792120864) (lf 972891882010476680) (lf 972891882010476680)) (lf 132507057856721) (lf 963869285632622644))) (node (node (node (lf 1630343) (lf 1080990363735162982) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 5903624711100845686792) (lf 26941055131685) (lf 26941055131685)) (lf 102762974726248130400632900) (lf 3178765)) (node (node (lf 11879456905) (lf 7527091322972686172188) (lf 11879456905) (lf 11879456905)) (node (lf 134152566751396) (lf 6272586616372495335436) (lf 134152566751396) (lf 134152566751396)) (lf 14967038159) (lf 3318163)) (node (node (lf 2214797321) (lf 8634085131775761973300) (lf 2214797321) (lf 2214797321)) (node (lf 17248428193) (lf 7674728322658879438870) (lf 17248428193) (lf 17248428193)) (lf 1071986469458493610) (lf 123154362794008)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7969786164642314584102) (lf 44535388921869) (lf 44535388921869)) (lf 2007267) (lf 1008906378532012043))) (node (node (node (lf 42334217805837) (lf 954862082686615576) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 6272586614173472079880) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038389123694614) (lf 3326231)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 8191120057635816423436) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1859683) (lf 3408241)) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 8560009910810986151962) (lf 1613893) (lf 1613893)) (lf 1080994218401956012) (lf 810733704162213916)) (node (node (lf 94569074278532) (lf 1103473177297993736) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 7674755355251759988778) (lf 5436465227) (lf 5436465227)) (lf 2023543) (lf 1080966172666970123)))) (node (node (node (node (lf 1204363) (lf 1080981565829988363) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 1103512760522489876) (lf 7046750217) (lf 7046750217)) (lf 12396716465226540220432) (lf 1121531563521933528)) (node (node (lf 1302673) (lf 1080980466318344216) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 7969741112153366380552) (lf 1450033) (lf 1450033)) (lf 136903762043093) (lf 3309887)) (node (node (lf 954862087519248530) (lf 123156845821996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11584834533905444192282) (lf 6125057704176870785044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 9076870068535266394310) (lf 3359103)) (node (node (lf 6375612447) (lf 117661435084876) (lf 6375612447) (lf 6375612447)) (node (lf 14027382921) (lf 8560036935707285307424) (lf 14027382921) (lf 14027382921)) (lf 62129856946281) (lf 11543830572))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 1071971068376105040) (lf 102816082665643) (lf 102816082665643)) (lf 5839167571) (lf 17249018097)) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 8560199052099731406856) (lf 12282405043) (lf 12282405043)) (lf 6510321749) (lf 3178833)) (node (node (lf 13745439023113) (lf 8265060178308352278580) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 8191102048734865047574) (lf 4228341815) (lf 4228341815)) (lf 1925227) (lf 98965375057944)) (node (node (lf 53328528793629) (lf 131955623329876) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044953874766004360) (lf 7453232293481722200100) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 9445818464107210014896) (lf 12080021515))) (node (node (node (lf 1138699) (lf 1117021358502264843) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 7305577260705321746440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 119311307415701) (lf 3162383)) (node (node (lf 14027202705) (lf 9150404801462079504412) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 6125039685380314759180) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 3490145)) (node (node (lf 1269787) (lf 128654940913716) (lf 1269787) (lf 1269787)) (node (lf 140750240481440) (lf 8560181045397803286550) (lf 140750240481440) (lf 140750240481440)) (lf 7584194667) (lf 1138712)) (node (node (lf 11476983971) (lf 8855491120846208843872) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947084) (lf 8560145025396877279270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023635) (lf 1035927979182309430))) (node (node (node (lf 95118293082253) (lf 1116991671687872536) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 6125039683181291503624) (lf 7449485359) (lf 7449485359)) (lf 8191327264458147414166) (lf 3473693)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 450613) (lf 7674737324360576057356) (lf 450613) (lf 450613)) (lf 15504007331) (lf 3424627)) (node (node (lf 85837127663781805736280084) (lf 128655075131446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295802051) (lf 6494019610548032061466) (lf 14295802051) (lf 14295802051)) (lf 7584211047) (lf 954848891969896476)) (node (node (lf 1368103) (lf 1103463281961631756) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 7674728336952530599984) (lf 5302214727) (lf 5302214727)) (lf 974951) (lf 963886877818667092))))))
set_option maxRecDepth 524288 in
private def p18196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0348190997706bc06e8c9a997317d40fc469f89f6154a1a1c6670d3e0d0a65bc037011932d622584b4996706c407b8170995303f4160817096c7112c26784b4965303c40d4818702e103fe0b880ff09692c4e2818ca885030a0409f815516c50a06589814d16510586032828102c132c615f82d6995f104c1cb4cad86ae18ca653c56d0ab1327e0298c9e994702ec016805a993b0d2405b41c585b207e203cc1c500f1326614681bb193919660dd865898f30d4c3194c338b32165c615c4fb0ab11c7624e84430c3919be20a871c8cb30a6c619410f80f2043c33786588b7715ac2ac45b78b7616dc319472183b607da38ec29b0b311c6e31783608d1710d42e3465b8856171a0e2c65b0d1607121b5c36d06d617a238cc3550c651c5606a803918ed1c4e38b86df09c51c3e35d87168e1b00ec63b4437807a063421b42fb826e184417a42f385e6178417d431780c20c5a384c06119311c063238c4c8dff066c65146fb8be230aa03dc06100f508e60328238871f013c1c7407980c201e21c6c04f07190e460278390825b0134096412b809a04aa1e1c06707850f7620d83dc88b717b422d44598bda11621e2c0670789115e2f684568de717c465346ed80a631e2372c7090dfd03b638480ec8dc31c2437246d38e121b4a351c7150e2519be380866e8cc31c34330469d8d461a72349c6a30d251a0e35186828dbf1b8436f46cd8dc21b3235dc6e10d751a0637086808dd31bec37646e78df61b9a35cc6fb0d71174e39085d28d8b1c8437446a18d421b12345c6f30d151a9638786a48c571c7431547178e3618aa389c7130c551c46388862a8dfb1c64315466b8e2e18aa2e9c6fd0ba503b633580ec83c718240f14c4580da3112310c5f10c4130be2f88c2e986317c4618409380d2024a047c069011d0b6e2fa82da840f015410343d180de0f42106c0550419082e02a820a84130154104425380da094a125c06d04950936036824c849f01b41274c2180da3082128c06d04a118662f8861888c717cc231413580a604d209dc05302750236034808c811701a4045409180d2024209cc053027104de029813688cf17cc23344618be61182232c5f308c90b662fa82d885bb17d416e461b8be2186a30fc5f10c3d05c60358170986f17d461b4cab83561a1e02986869953140401546918df61a4221bc0cf00d20234045843703a9329e25286090c3110de324843680bb00dc028805c89d706bc27581d4872f015c1cb4ca589b21b5e22584ba8d3f1b5c34f46b58d421ad206bc03b01ad328e072813d025532860138386993f06ac05b468d83ae07da11dc68d0475327606f8c9b881202da18bc31700f5325e21a84f48d63325c0e446a98d521c3c35846bf80da0a2405b46af855e02da34ac0db03a9026604c869502591a9e02a828b016d197e21680b6883f026432f870d0d7e107a334c6690131198632f80988c9706f41af405b8096016a005c00b01321984325468f8dae1a3a33cc7010d4d195e35086ae862f195c04c4161862e026433c81609933012c05d807900b6195432c4c6b80aa31aa34cc7150d31325e33986888cbb1b14350865c992b3254082810911f1325644e810d10d9324e0de835c992318ac38287150e25323e04f80ab18f132362bc852899170e5424246518ca21b32635c28b18d51c1e38487068ccf199c04c46d58daa1b8439446c98e2a1b22644c1d106bd321e30084cd0c75319615c833f06351c7e390871f18c9321620580b6990708e4346c0990cc21a3202ec0cd00b919563808654825f013404c8695025d1a5e39086969847308c31d4c818bd63194611c62b18461c7a63fc1d106c1195e32f870d0cad198e331809898fb02641c786630d571c043554c7b81d2199263cc03900b931c60378405016d199633280988ce71c0433946958ce61c0433146658cca19d4095464d8132169433382a38546193434a4653813231c43294c7780a2017233cc6790cc31c3c3304c75869e0a341b0468781de04d2336c1c5021e1a1c387866c98e7074427946eb8e4607f638a86ea83eb07d400981fc98e31c3432f4c6f813e02841a74c6d80aa0a5c635c1d7040d1be602a829703ae0822327c64f0df131a62fc8639183b307430a461d8be60e0423041e38be6127c30e41e183c2078c2f446518ca21c2a633c4c303821392632c5f90c75318e2fa82bf05b1315e31584e718ae1c4a630c4a518bf182c6294c5d83b600aa62dc4e50bda10fc36d86cb08b13166301863a98af1c5436c4c558c121294629c64318a317c430e46ff8dfe174a627c67d0d971c243654c4d8be214d4303861a98971b1c367c7210d9d3126194832b059a0932154c2b1055202da040c1cf01020642623c5d70c653116148824c988715b41e583ea988318dc2d5871f0e421bd261fc4e3187b1c1c38486da98770ca4196806d03b20a4c12640d780a2035c02e42d78bea0b5a310c6410c4130e605180b303a919d63798674986f0b0416b4c35815202bc01541db83b607742f44c33882a02da618c6430c4130be303861e985b03bc08e4c2b895a1882241c5f10c4111fe24185df08fd30a60d781d5184f19243194c258bb218ca611c7210e2130860ef824a983f176421bc5750c6510962128437016d30763818c1b8e421c7a224c447089200aa1eec56509820f7230ac5eb0c29) (ReplayFast.packedGroup 6 0x1443218d0b09b22b0c0a78a6c94c7053c5314c2b961a30ac0a88a53828e294a615c053161a01445f0ca630282295a586c15702a6052c586483980a6014453681471505208630587668ec308043b0479f8ee620e23cac8210f2a07b43cf4bdd97ba0c1417f873c97bb1d0418587ac97a3015402982bf05f12d4e02a8b53045208945de4b5380aa014454a8221150d17162c784fb0a3d02fe13f80bf0cc5117e022838708be0ef22e0c5c10c5e17125a2c4a109de2cac212486183a610c4279485790ae2184435810911ed2186082810d1131215e43d88cf020e252a41cc7350e96043439e477390721dcc084877e9073041c08287b0904307b43de481d8c2217a2408c4ab0c391f9e3178c888fbb12fc68e47cb8322063c01e808e87e30f2c1f843dd89821c3c1ee47b78aea022413a47a9802232823cec06f00da30aa3cdc7dd060a1d7a3c7c5850a211d1e0f18d5d0a561e3c3a387670f3614cc29788588f37215c29888608e8f1e3c29580a70042081c3a381e31aba355c05480a50f3a1f9c42b853110c2190c30486fb10420d3c41c84d90f351e76299878f014e0084103852b0e8e355c05480a7014a14bc42c87df0c861bcc37d8817069e1364417879b899a2f723c7c1e31aba1e3c303879b0a6621423c7c52b03c635743b3878f0f37218418387e68f1f14cc295876710a11d1e3e583050e8d1dc630387678c86186a39dc02d062d078e0f187ee8d9f1b1c36784748c0b2d4c1708b4283c71f740f186490eee1edc6b88d7f0ece1e743028c5110161e3c3d446058ee201bc03584a90f361cec21f8d790c091e3e29f8d570152029c05286070f4a166c1a78585067e2d4c1728be08ecf19246bf87771aae029c052806d0ece20743c78237069e0cfc40847678c920cfc5a282370ece20766b9880b8152029c037806d0bba181c6b347679ae201bc035881d0e7e12e425d880b099610f43028766968b35fc6ab80a7014a01b41a78810959b131c0838c4a90232f441728b448f6f358442846d7887a12ea0f1cd6110a2190c6ba87dd0c862b346b586d703c617c43ce88110ffe0ccc3db8d7b097e17b4034806b1ada35da6bdc4970ea91ede2ae863283c7190c034806b03c6064c08b875506021eda36bc6d71af52d5e29d861a959b35ac6c243d596ae2b441ea8acc96af0f5c1ec8b569b0b1f742348d7f1aae02a405380a5069e13645eec33f169f2d3c1728bdc9b07190c1ae4d8186ca002a6bfc0a70042081a389c41b0e2535ee6bd86430c36029c052809b0a7607546bec2b306c135ee05480a500de01ac2ef84d9097935e626584b89aef350c2724d75894a342a6b9c4ad18a135c62518d0a9adf306c31c4d5f80de01a42b68d5e9adb06f40c84d6b899635a6037806b0971359e2ac855b0ad616626b2c6a30e0a358e2fc86149ac30c1c3ee47818ae21e026afc42907dd3576034806d055a35723bbc06900d61dda3d9c62b0d06060a3c0c06f00d210bc1f7477783a2064239fc06f00d6357a39cc7390eee1cfc086874e8eef041c08287b28e731ce43bb81090f01312e21f848d08b118162638605025212340838475189611626afc445097535762b982749ab71ba434d46d780de01ac36b4d5999b619aa648c5eb1921355e052801f0269355614881df0411354e1458d4c9aa318b40f2c1e503ce17a26a7c6d909c935360eb82089a97136404f843a8d531aa41e24d4981be10ea6a3c1b3064605c25ecc5ff0c7106b60d680b696df06bc05b4b478512098c0ec824a9563009c69e844902391c365a38ab104362f6206ac0d50e192d1e115821704522a8a38fc71f0e052cae0298d469633112c66f4b119a8202dc035832c85030a04588813f02aa2dbc2a08b4696232cac0a68b110a822c62595cb270a822caa6a3c05708fd351602181209a871b7c38b4d4180da0a4c05b43e987d2023c2b9843a8133013404c4d3f808e00aa69ec4fd0c1e17a269dc2ab0aea020c13a4d39867a08c41934d3784de03440474d35868a0b1c1934d3381120652698c9610a66258a697c28d069d326664c83609a5b306c31b4d2b8c52133468e8c5b19270cf46494c99993213d262dc6290912316a59ec2e3167934a621f848908b1349e1b0826d0c65347621f8d1c9a4b18a424484cd1a47321c690c4e51a3f1b7c3944d1d8912321c22c86cb0e49346e31f861a9a33112c25b412581e205c208fc1250022047a68bc57d0c713456222861c9a271ba46744d118c8618ca687c56b0c65343631f86328b631bf432785b09a1718246284d09888a118a683c38108c934160b48d0385820cb2674c55f19d1334e0448cd29a030b0416c4cff811205a40c94cfd8ac633ee38886c50a8d33e6308848499ef184417b4c978c8a325a67ac6fd0dd21522679c16919e30f2c25d4cef894e1182676c64919d717d43194ce98afa151a673c6450c65339604183ee99c719240e8835c99c30f2c25a4cdf82d212da66ec44508c1336e365845899b3191c3194cd7883615941ef4cd58d8a1c42669c19507e606f420c84e88d5f111425a42a7854e1aba668c10d03051a4e3498260999f129c2774ccd855a0d82665c31d19931a5c33d4cc78e220adc34b831c9923324430a4cc585820c9a661c2b706393306033806108360f7a33fc06300ce0184264817d07be1ae433f4cbf80d2033c05b4cbd8102)) (q (ReplayFast.packedGroup 6 0x19c5e68a8d04322efa258c1690971088e3df807f02fa361c1e984b10146034c1e88029002a02140c587bf1b0e0f4c04981fb044512c66c383d3010a02440478013002a00fc1e880b5080a093411143e982d209a625b85e70659088e317806300ca07b45bd8bcb178e06242798b9d042b137c41541ed83da1e82109c06300ca330a0f5c62f199d062e05080a3049a00a41e8417d8f7e01fc13485ef0aba018403284b10426062c0f5862b0d2605f20c5c06500ce2f140308af11b0e02141e9818b012600f410a418b80ce01940318b8100c22bc40c5821585a62c92109c4b10f7e01fc1f4808500ce01845768223014209340ec80cd0b7203445828651042a2ba2066c06700c21af4066821284471efc03f808515da12c41f482230a4607d4387452380c601840338adb036a2bb432885b90b6a0a245828b07049a142c00d81e7107e1afc20985228e1f018403386bd95d219441078af884472bb46c383d3011e004c01b803f049a0a24109c0670446084c54682191799084e10782131559088e5df8bd504462a6a258c7bf00fe361c04283d300c60184032840f07a200a400a837506de12c40fd86bd15ae2dec0478d37019a2dfc1118a768dbb13e467a46bd80c601845768251049a02841498295011e0ca456e8ad915aa17842a7c50f0a5220fa1f4c5ef04d202142ae87ab04df1bf403080650d2207b41304269866e05f63d080858ae6212a03fc7bf1b0e018c03380650ef605f4265870f0a9e1adc35c8c1b0dba1d7419b86bd0e6e1e9c0b4826f1056106c27381bd032209a403f808517022e0c20783e884df132c26781d110360644300826f0c760cf43f3475d8a9e1ae43b7454f8ef6018c0338d870bde18bc2ae806119820f7c41584190a9e13d40de81d10d7a1e34315868303011c3e3df870f066e1dec412470f8f7e17bc2ae870f0f7e361c317855d00ce018466083df105610643b281d10eba13d23b2c55d0c5e1efc6c3806100ce330441583df08321d942b783d3023e1d7427a81d30122215c42f476580ce01842ae8d8707c20ddc6608d7910551cde35c87988a9f1dec3b2417d8f7e1dec6c3855d02fa20ac66086b70d72306c39b879902d22c6425b84b90bce0ca4196833d0a9e321c40d47998aba200c3cc856f0fe5200e2f783310df91e663b78331066e1e623b7c5ef0aba1bf239bc77b0bde157437e86bd86720cdc3c6856f0edd19fe19c83370edd05f63df877b1b0e18bc3ae84ef09e210640de80dd03a219fc401806700c215746c3841907be1af434180631a1204040be87888cff0f4c3df855d08aa047c33f856f0122217c084810d0e6d217e033806100ca2b242a78aca8cff1e3464a867e8ecb12b43b2475d895a213c187875c904b20943d0476590be0c3c3b248258ade210a3bdcd870c5e157403380611b1e0ce46b986ef0d7633041ef84191b2635cc6c3855d1b1e0ce403380610dde1ba435d872719820f7c20c857d1056132c3178637148a180c30088251b16317c27a81d10ef5209626788249b271e24639882a9b2305a46444d8f80ce0194674855d1b1b17bc66a4d8b895a20aa6c4ccd519d1361e2f7855d0ff615d42b8856d0f42212c421833719aa35ca6c2c2c705e935fe0848c4a902311144084d7b893a11826bcc4a719b935ce033806519d135c6012801103f135b60eb820a9ad7179c17c4d618a5a2792530ca611ac215944d34d6193d629862af856113511db619c833b12211d565868a6b028229823a7c76d0e9e122c3aa4d43821a1f7265bc0cd196d348e0ec81f69913111425b4c45836a0492615c4ff005530764b1833113292fb62fc8c1d0c6d2c5e32385c2961f0cb41a74aed83be3112561c8c303da233a2cac64514a9164e2c980b50b290a2e2ee85d70bc607841458208808301040454a7394c2052c58b49b9891a124424989b888ff1d5c02b8053091212543a8876b08fe132c0a14a5b9a8613a252bc17b00f302f403c465180c2019c57644858bce178424244578ca2115a52ac5730c6504b635686ab0cea198c001812c948f178c2ee84808a4f149c2ee8522948b17e431b4a438796154a41cc57501120fca3d8c0af003a1ec21e1c3650785204e4098a57148605dc52a48139026291c0bc8a72902705ec0ba8a448f6315c42b583d082871d6c0a184a50f612016029805118551ec63b08155100a014c0a1805505e6121c05780ab09b2204c3d8881586161ed23d8c019001a048440a81bd067a1ec43128d22902b014c58688388f630cf43d8481386161ee23d8c30b0f6217b425f8d251aed201625581428ec30c143ec41439912050a10fc43f08ad050e0a1805500a22b0c0a7c21b17d9050e02b8055028605543218c511a16053c64486070ea21d84650821f08de2f920aac60b17a1050e0a186091025050e62f86430c32050c40285391ac220540a6c60916e1050e00c800d10262dc4090875b00aa014c028814314ca0554587414380aa01440a6814314b5204e409875b092220a25b8c05700a6110c24048058a721d8468e8497100a08043e648158fa2080440a421f80aa014c59f8d61043e14e45b84d618ec2124468ec7d5040220b23b0c7610e81328602b805300a22b0c536846f1575322605780ab00ae014c26c8609089612020a7c14f015e02ac029814b02ba2dac3218d0b09b1053e05780ab00a6) (ReplayFast.packedGroup 6 0x116c0ef8cb302be08c42e787090b6617b40ef8cb302be08c4060810d0c861dec2af8cc70cd61bf44ca86cb0dd2125422b84588ef727bc18182f313011de6198833911cd1c26659864313da0c0c179897e8b9f17b40d187090cb618ac37e869d0dd2173a384c5ed12721944315869d063a0ae4179892e8cff09bc1e3806f0e12200433f47738abe27ba3b7cce90abe3352384c26f0e1210ac2f683c7046201bc1e0842d0b6e1bec42087650e771bf468988488e1309bc1e3806f0f7a19fe21685b684df1c24137815f0462191c22dc94b0bde1cdc4de867f198e2632137c709078e0fcc1e4826e88af17342a4426f896609ba060c0c1198e2392137c3c104de17dc22b845b0b670cc419c88e488b7190c32385ed06ee057c2d985cb10ae116c36687170182157c3b781c11179172e18689ec8b67125424b88be88af190c32385ed06ee08c40d185b3092a34c42e586150b9a115a316c1f904ed09be33d83e500de18b46a8873b04a609bc144802b1ae209da3b7c10d08b6313c0bf470982da0904191816f07e60f24037838307ca1c24015476586721e1a384c70906ae20143ad4709813a07541ac426f80ae015402980510c8e1af429383a903f209dc1ab826f0eb5012602487088ebb0c0c46d4755855a0d6a384c06f078e0fec34587088e7707941298505015a17a407e802a83bf077c14882528e130fec1ad828904a6006c349c6bf03520d721cec39d0a5214f233dc0130022094c058817087f7028404f8253004a05c21f2c0f102450c96247889484df125c3aa424f8d2609ba0d3c8fd06062362024c265078e0f24037825502de0c9419182410c66012409fc5b700560316216838307e503062af8906809317542f883d3001a014c02a812305fa03041f287bd049e015c02a8051009217c4062813f021a1e441818778827f28745098a151422285c4f981a700660a1420080bb062d031602a8053140a27fc5008a03021a0b9c3bc40c180ae01540298051009217c41e987bd018a03043b9813f021a093e40683030f9904fe02a805300a2093c3bc89f913ee0b9c4fa40c1943a286c5098a1113e60fec06081a7050a1cea062ca0513e227fc5038a0b141e280450181a7027e031420080e508e20a1404c426582be0f1c1e4823100de01c41f380870106099441485b712aa26dc47f833919a219ec34b8cc3132119f62af89d68b6f08fc0b680b684cb09942db867d02be08c41e0894b0e121cdc32389bd0e1f19fc387473786620ce4470470f8bde1c4466386c519d2263a384c06f06b61a2e1498d470366006405b467f8abe26fa33ec06f02de0904400802a8b9717b42d984950bf2185438281fd0d46152432845b784ca01c40af823107821a2c2db8025003205bc07b816b04a6350414a82910bda2c5c2e5867d0dfe0d6c321867f05e60cc4371c8eb0606235233fccc70e2223a43628ce88cfb17b437f88e70c4f0cc466345cb962e189c2e5855f120e1c244c945cb962e0d640de835b0c8627b448284950c4e0434668867d0cf61a0c38386cb0d2e1b8c22c84e90b96174430a831d0b4e265a2dbcd470b6e191c387867f02e11c3e0af806f047e05b405b86fb0dfe1e1a384c10d056e332c0c146ff8bda0ce408687b28df721042af88488d7b0a542cb46b78b8e1a4e2e182950a6e166a345c26504620f04345801902de05ac6a0835b0c8e068c2f686430b6612542fc8d310c2a1c1432d86a28b9f15242e7831d126d1a2e132806f1a8e1ef4015823d016e19fe0d483588cb724dc19a88ce8b6f351c1ad45b38b6e16ca328c939066a23422dbc8d3066a24ea2d9c9671b1225922a7c495092e21fa0d1c95f0abe25820b0c1a302c102fe03080be86e710246a542d38aca3302145c6450d1509be2b8865a849f00b438442238c8e333210ac1ab026d084e25f8d2883db013437f418b8c821bea0bec3310425053628a828a819b127c0a6409385223082048c5710ff502162b9856b0ae201fc04280a307d20242042c5730ad615c403f83d107d20054049407f831616d40474037806e15ac03f884a806f01fc4258037010a018403385730f7e03340fa8ae8819b15cc0f640858f7e01fc2f7855d010a03343df807f02fa021401b8d8707a618bc03080650446093c1b9840504de01840328af300c62b5c57b82d31592061c57084f304290dce01b806500c21efc6c383d302fa01fc0428223049e0f4401480150b6d093e031806115da0dcc05a8411081a093412781e702d212dc56a8add15b2177c2a7437387a200a41b98cdf04a1088e3df807f010a19fc111803700c201943df807f010a07d42d945b783f616ce0f68ae684df07d457342238f7e01fc04288431b0e0f4c318855d00ce01840328aed044610642d985b7080a0f7c1e886b706de09ba2dac013002a148e12680b507a1088e3df807f010a2bb44218d8707a6148c05a829507a20dbc111452395da361c1e9824d00520f44208840d04471574291855d00ce01942dc85270445148e03380650b8214dc111c83f1b1a088a137c5270d8a20fc111c4f90a9100de3df807f02fa088c01b40cd8f560cdc1374037806e034c31780cf09e60344042806700ca03345fc8bf7042a2e82066c0a115da09340ec80cc806f02146c383d3011e00fc0338065006e07b45e2403787a6023c01f803700262bb4126828903da))) (q (q (ReplayFast.packedGroup 6 0x1bee37d852b0ca1173e2f680c519f6068c35189530af216142e48705091625742e786148df70f9c0d1857909ee13e44ae860d0a3d1ade1638d3c8cff13346bb4651818a35921f3c0c519f509961b7840d07a1068e0628cf4827f12dc070c5e7065103162b0894080930124060c3c700de33641568d3b0bb2176c1398275096e0c9c043816d068e02dc00d81f88093068c02480c1027e08c41e080e10856031209fc06300c219443e2878d10121fcc6688cc902f90316060804904620f04062884301c304fc21680e0827f17bc09f876f109504fe19c83310ef903863ba8265066a1eba062c3c70c8e0ab435b40c181c2030406240e1818a012437d83e7027e18cc2f88323078e08c403783c10e6e03842db80dd01be0d7a09fc0c50cfe04fa37dc0c502de0f1c1e48241009208c403783c1085a1cec070802b0b6e021c155877a81c31ccc397873110021cb437d80e08e77031439bc32303511c3e30385288e13183429447079a3e138a371c4e5187a1852132c2650d9717ac4b146bf8d7e03c468346bf8702046c23246bd8a72149a349c44d00551a2e1d484ee8ca31de4328467d867a06a223ec5e30bba11f233dc57f0a5a31a22e7c52b0a3d172e243847c8a9f1b2c168845881c317bc19c810d01c233d433584950b9a336a2a4c5ff0afe18da18bc04f062d113e22789c689e7181c28f444f8afe270a1f2c57d0b0a27721cec57d0b0a27121abc0b706920d6a1aac44f0bd10a9e07782f8847b17c468642198c8a13ca0d4c6470ea9012602481a386aa06a41e383c9046201bc1e0821903a2068c11e842d061a17bc60e80e0847b10b42e5421986ae022469982a70321068e21681a900de0f1c044835506ae0f2411883c10432173c1ce816702ca0a9c0d1867b129e25244a8823d051233a41f2827710ee1bbc023849b0dbe334a1cec67d0325068e216835701120f1c1e4806f02ce0a9c0d14357803602b412941a3811208c403783c11a660d5c13b81d907ca011c0d18d31073a256c1888878873b153c66986d90db607f438385490b9218544b14219878e1af421681df01120f240378c250c66311c25b85d50f7a059c0b2867b047a0a241f282770076011c6988839073a28b44fe8219145119f60c884b706ae114c6a28276854f059c0b2867b047a0a2415383e48cf7094c05b81d9055609da2e7c42d12ca0c4443e442d8be234421aac08902d2064425b85e7183e0d5419442a7808609da0d4c1a900de0f241e383fb0112059c0b282a704a60f941448277008e10ac41c42a780360764153827687f705a40d4c4b70bb23362024c3c704620f0402484b71a32176406281a919b21af41fd85ef0e6e08c41e0842c87f724cc465894d128e253c19a857d0ede29042668c27129106a602480c503be12dc2f385df0bb234641e081a90b9e33641fd454b89f216142a543fb8462309c2d985ed07f60cf43b78993067e0bd44c045cf99b2173a132c1a304c9173e2f682310782068c32d826584ca33ea0d4c049018a12dc2f185df0bb210f468c81a9184a309c2e746358d9a1c2c6b145cf8c8e190c4e783c70d7a077c31a85210a5619ec3668c950b9d19ee38589ed0916358a31ac9cf192a18044f585cf0d9a1c2c4f6848b1ac218522e7c21308b2122c4f043e584a602b401541a98bb2194411886330c8e190c1f240c5896e114c2f385d91a320ca431981a9184e0312217c57d18d103863b789ee818b0cf4120823f04620f0432380e10672031447c88f511f610bc47940c586720cf406287850f061e7c3ee40c5878e0f2403780c5005510be64386eb19d1031604383490189038632385ef07820384216c9bd0ede26fa070c647067a0f1c1e4806f078203841fdc5ef0cfa0fec3ee810d0ede241a1fdc76f13a1038619e83fb01c200aa062c0c516210386043834906aa0d4c0708b1087f720c4403878b1a8620620d4c4b70bb218cc2f38329048208fc22981a887cb173c1e081a30e221b144af854704cb15f44b041a987920f1c037834906aa0d4c132800d03510996091802b100a1cf20d4c0b7010e038613b803b085a0382024c04901831924132842f0cf60f941e0823102be32cc0ef83c7035201bc1fd868b0d7a309c2ed85d505fa17c4060833106721b8a060c5ef0d26030431a810d0e1d1a4e4828635021a26f231aca1d142618d450f42af813a020c157802a885f18cc13283c7046201bc1e088610b6e00341f2824f0d7a20043b280550bae175402b85290df617bc39d878710b6214c086857f143d093e21782ad049d173e2f585ed12a110c62bf8bd883530fec21784f3035205c4012801904a61afc14a85c284cb01bc1e3826507f61a2c3de869306b509be1568b1684cb0f1c1e4806f02de09043de85b7005610c404184f307e6036c3844049878e08c403783c104ca09bc024813f19660fec0ef868b0f32173c32386430f421e9c2f7876e8f4f278c18182f312f51e864f0830305e625e23ccc3c1046224d4466894912ae0cd42f686470ede256209fc13f12a90abe21982af0ef70fcc384c04704ed04fe120816f078e0f24118806f0782191c32187090ef604fa33ec67d0dfa344c4eb477b8cfa17bc3c283390e751c2618689e08b9f0cc419c88e288b70c0c4bb426f84ca09bc02444578a1a2fb2137c67f00de0f1c1fd868b04de0f040af82310856) (ReplayFast.packedGroup 6 0x97c1308123041e2b1a119c00b0ae615c406082330ae223ba119c2350206002c2b985710f6218c4317855d098e0cdc2f6854b07821bf437480c504660c0c4d281e512d9040e00585730ae2030411a81030f6218c4317854b03ca244c1818c4d124d040e1e0810286f30b1c69a83450c162bb417a41038bda15c42b9855d122e230c49084c50672040a11ac00b0ae615c4060862f07820fa411a8379060e31344b143798bda15c42ae894112ba233c2628378846b08d4496800b0ae615c42a587b10c620796307806f068634d425985b503ca1adc015423587d208d449643e9801615cc48643e7899a18da060c0c107d108d600583c1068634d40b4823104690a1630582f4846b17b42b88941119e131419d8534801708f40058235061a270211ac00b1295069e2668c228347183c17c40498bda0f9c38b400b8092002c1fd823d121101260d1800b00920fec66c82350eb9068e00583fb119d002e0058049034e068c142823d13d90a161428303061e222a1f3c6cd1afd068e024800b034e0f9c2008339098e17b41e086470346158c37e86e905fe260c0628c4d12f910060868339098e17b41e3806f0c8e068c2b1862b0d060d0c1a2823d02be05b4426817f0552192a1f3c0490016069c1e3806f0c8e0f9c0868339098e17b466c85d9096e057c0b684010ac618ac341830302fe1f640de82a906c11006181891287cf012414241a792be0a1432383c1098e17b4486892d0676158c3018cd90bb61a8c37e87230dd203144ae81a70af2151c69c8638846b34d41a2823486af2bb46c242859a6a0d1466c823595da17546c241a7885614dc2de413f883215e42de400b827e0fa411a800b050a232c69a842d034d08d6005813f050a1cdc32284c9127a08d41ab899c846b34d411a428587d2131426388c907d2170c32284c7098a0a1447883578be218ca142c4c7098a34d41ab400b827e0fa400588f700160a144de43798676040a142c00b027e01241e08285049e252c2f783390dfa1ba4062864713820abe62689ba850b252c69a8241860625c211ac30312d5002e09f83e900162414024813f07d2002c46782350c5a233c2f683c104820cdc37e86e9121203143808902848308f4463423587d234d43ae400b809204fc005895f046a13bc08683390bda09941e08923134e01dc4f6863f0e2e1aec36683e107be0ddc20c853b0de60ed44e78487087e116211ac3031a6a25fa081c6fd0dd20312005c00b027e012408141a3885a249a0c0c15f096d040e08181a30672093c32381810bda093c37e86e907820314119c9ab189a26920d1c3390c8e17b412786fd0dd20f0449380c5189a2482081c24f0606040c69a896d030309a403b87328217122c24a89c882070c0c69a8912818b13e42c285428017002c11e8962801704fc13280490782068c323863304d2176c0af8327067a019406285ed128224343dd85f9067608cc11a8077184618ac38b86a30d061aec391818103060f841ef8639033e0324085810306f20ff400541a38c8e18cc48685d90baa175c19d85ed0b9e172c37d413f8092068c120828511ee030606085b500fe04fa142c4c913350906024807f0b6a03040d184c5098e04fc47741a383460904323828511ed09060d18049055e26f42f78aed046209941e08240855f068c4a542418672266c48d86dd19fa26ec2bc85048347191c14281a300922bb4132824112090a160b486330bb212da120c231078209042f686330bb217542eb84b702d218b446188ef066e1b7467d8c8d1205090631985d9096e05a446741a3809203042da807f046205cc091824103460434323842d0c66249c4d5807713fd068e4af85ed04ca0f040d1842d0ed9068e1f381a30af213dc29a84f312c509063238aed046209941e08241055e13bc08685ed00fe2bb4132828486870b1c1a28328850b0ce418986330bb2285c5088a1d13fe12dc315804f080201840af83230d0605fc5098303033e02f4142834289df248c2b489a6855f043419c82310c8e17b4127871719ea1b342e68459090e126424a872d115d093e2b18561122d09064af890d067617b41f381a30af213dc29a87090a4e254c295848b0ca104fe0b481210325030601280270a45012627780c109de0f1c1e480490a9601bc11f824107f60abc39d824f09861dfc05b85b7069204fa127c73b09de0f1c4db8645049d1cee277806f0092152c1e48241055e0f1c1fd84bf098e191c66c85d9096e16dc12787848e6f130c26489988b87131425f84c711d913be2778736807f00fc04644ef80de090432382ad19b2170c2ec83d1096e007400a83230b6e0d7c0678cb904ed01c620284ee8093012403887378c8e0ab42e1827304ea0f4401f802903f11cce0af86fe8c5b158447745058a6e149a1bac3750a09170e20284110b85152e229816f096d0d5e18188d680e30d5c156864700e2152c17f897e80e310b41ab82ad0c8e0904118804907f61ccc03883391212152c3ae40718ac217bc15683c10e2e33ec35d857904de106420283df07a201c400a862c8e67191c4d5854b060625b22a5c34506b50d5e156823f0a961ef4323806f0a6e171c202843906ad152e4af864704620f044ae85850a961ba43938bd9067a0d6a29ac94112be1b744ae44f38a6a13ca398c63f0e5f14ec24146dd8ac21b72396c43509dd)) (q (ReplayFast.packedGroup 6 0xfec1968081021626c42ec85df0bc60d2457681e9099a09841e389bf0962150c2968415082614ac28f89ba827f04fc1f0892c827f0c0c09f41a783ce0304085816907be0ca41a1843d0bb20cf40d38645055e0fa419b891b123a153c18043e999020c0c2668974855f17e42f5894b12a613343ee82af18450b3624d88a48217042c24789b0818301fc0608963059a0b1c03f83e881830b0406045cb8c1a17a42b1c4fd185509960f382648a8f05a419444758daa11d2060c5470181107e064841e859b0b340f3c57b02d230ec1fd832d15da079a166c0c104cb11141ef41a78aba33640624123830e0b62060c07f13b2249c4e089ed097e158c2f681a70bce176c2f282c1059a0b1c4b183370d461c8c4c1860313da05a466f84bb099603042e5863713d227bc2bc826104ca048a0d3c07f13b227042f689ed124e158c25f885102d219141a18329065a30ec1fd896313060cf457681e7066e180c0d389d283cf05a419681e700520ca41a48b190896135c25d81e901020f42157c101055e34922bbc44d1a790de60b4834286031c9464342b58932122c451418f8da611d203fc07f06f225dc0b4862d12aa0c0445740cf9ade1bd203fcc550c8a0de432185f102d20f7c06786330bc6179c22280c50aee15ec1948c3b065a0fec040833d06922bb40f483c70962132c20a84130e1e01fc3418623097e18ec4a589bd12e226ec39282b50b9d033e0b483df0bce0fec222865f019d01fe1bc86830c8a0f7c2ef85e7088a114c0b483fb0036004c194834706920cf41968643031e04840de8c5100fe121c25884cb0d23348431d463f8c7e182c5ab40c5818a157c2b189248d07180430189748cbf15c411e43df82d2337c25d83df048d18ae0b4862a89df108c32f424f849e13ba067c013004a033a0c7c18f032200f40904651887e1b3a325c0a309b119160b4862c827b04f427241038db21c8c08142a1854216b2318c44d0bd118b6160862b987630da067c121019d040e30084cd0205175e26685488b9f13e40c286e507821b5a2e6c4c1097e24f22e5c57d0c0618da2e1c57d0b6f1a8c39186368b6b103c1e8424d83b209320c9c60f072a1492067c18f0326033c04743df814a0f7a2c2c409078e0faa123c40f09b107a600d81e9048e02da2bdc06b00420fea2b0c13705e5152e27c857b0a89151e08b82d88a8715f45f6453580d601b4195452780d601a40c9424d85120932291c4c10e2514163f483010ed513ce2218d7a8993013463d445b899a123c3838a44885715fc29685aa87bf02c40dd8c4886af13342478bec86730d1469a861106ad01fe0c9818f00fe0f1c65f42af837a063a134c5390ee1097e29c8c2e846b133463341e58e2205fe2ff857f099a34b2062c9eb0ace248a005c00b0be607940058445096e057c6c880c50be60f0411a863f055e29541bc842d0aba257c0bf88dd060221b20bfc3df09860ce42f784450e2e1a0435d89a704d2097c43a81c102fd0f7e4bc830111650abe11a88110015097e0828874846b002c22284b702be364406285f307820abc66c855d0ae6097c4688943046a243c365833b07bd097e2f98cd90ae6364412f8339066e231212fc5ef088a12dc2f98cd90ae615740af8d9107820c344d6890b1252097c1ef40c58016031431f84ab0e5d1006266818482470fec2f0852902462bb414b832a87f70cb4194829304990f86187888684df0ce419b88c284c315c466c41eb8bca0c9a062c00b0be60f042228d91096e057c66c855d0ae615c413080c50d96234c4a289110eda13241ef40c584c2002c6c880c5121107960f58cd8818b0984005826f088a12dc2f98cd90ae21ec42b9855d02be152c1e0892713560f8406289e903ca0fa64c18301117d0f8637886ef0d061aec134426f8be633642b88d9103d6097a130c00b1b220c34467830d0782002c22284b702be17cc66c855d0ae615c41f0826084d30cec13742618bd62434130894106761bf431586b90d0609a21f0c00b0be633642b88d91048211141f041eb886a07aa1f0ccef06d20f4420281ea855f002c2228d91055e12da1efc71700ee1a0435d8268855f15c41c086bf0856119401e83f284df01dc134c3e103060ddc080846484c3250403b890c84bf097c47884c11201097e26484c31345090612084c1098623ba120c9a1099223fa11ac235127e132446642358982130c46442338a76346a10cc57304dd083e61f8d62830b031437580c0827f0c2443d4123840e14a2081c637027e138a060c5850bfe18da042c34308b5002e04289bd0206002c2b98571018202140918573061a23f41bc88d90602219a091c1230206002c2b880850c5e15741e083390bde266c4e084c90e221b1406282ae8247040c042800b0a9615c43d885730c62157419c85ef0782266c26487110d8a03144dd81e50481040e4a58085801615c42b983c10182021448285710ae6157426385ed134e257c4918077021a0ce437f86fd0e2e057c35c86810d9a34641ef8185139e10640de821304322752042c00b0ae615c406080850466131411a8103066e17b43d886310c5e15741e086fd0dd203144818123189a2422091c3c1066e17b437e86e9018a240c2a581e50eb9021611982350206002c2b98571018202142ae8077021a131419b85ed0a961bf437f869102be09a41188aed0b6a) (q (ReplayFast.packedGroup 6 0x142e035806f01520294295850b0c43186c320862a8a1702a405380211016182c2cd820d157a142c54c41298152029429588590252187c3108609105e136440b84cd157504a629580a5003e12943b18137102e299c09488210fbd08f62b9823c896b009c22884bb0eda12d23dcc4c3097e23da124cc371a02010c12447b581ae0d823d9cd5d03c51ec60e884f089ab13545a246eb893222922c6c58d0dd51ebe2c685be8493091412481f68f5b03cc01547ab8976311425a47a785860b5a1fdc3fb005512c61e584b08c8b06d432247a1894e0e1a3ccc5f30c651e4619f82b906311afe27d86be8f1b03c407a84b682f705ec0ba8ad48f1701940318b848f0f0a5412947858f0a2f8c2848be88f0b14342858c108f072b1c58d817716391dfe3bf85310a66279a3bfc9ef0a5e27a23bec29b0b2d1dee0a3815702b629aa3bcc1b3064603fa3bac36507fe0e3a3b7c4a708c51db60da81708ecb05440de8b0d14a51cd640287348d63066c0a386b102551d7601d81f88eaf03bc64781348eab0c6c0d8c03b014231da07bc0f703611cee206836f072d1cde0fa868d0e670afc02182d88e5f03bc09c413b836e04ea038c4d100e212d2251c641094518d621f848b0c6a1162396c11718c51c7e2b6842c8e27264419f89768e1f178416b470d89f61482384c34d06b11b9e37387268e0f0f3c25a46ff866a1a8a37ec2ad0c8e0d7a1b4c04706d1143e36c872309c6168c31b431b83ae081a184c0d900a206ec64d414f80da0a4405b41458636053c0a28487015e02ac26c818108e20c3426686fd0a1e1bec18446fd80aa014c37e450f899a015c02a86e50a56149429887c28637053c18687b4829f053c3a88815029f053c18d83dd8dfe11c218dc30b0f8d053e18d8470828b02bc05584d9030211c40298051028a053c1ee850f06371dac18d81428a1f12440a943dd98a6208a0a7c05300a2053c3a8849b02a5053e029805100aa123c0a9831b029e3282181c56507b903860b480e0828b0064006812108e202bc05584d90032003422284b70e0e050c1818ca10a1e1f1c247811b00a62dac0c381450e79143e6508143088a12dc029830d0e121e44287818716d61dac0a2c145176d0c0e0a187b50606208a384c019001a1c22383c4710302133438387b48e1305cc08d470786360c3c62987088a1f11c4248876a88af0cf41794303861e1d420c0c303061a0602181c47106061ed405780ab09b21334383847106061ed426680af015613640c0848f00aa014c02884571542143c59f46fd867a1bf417987ac8a1f052c39e445788ae1f0c307830888af143c22b4181860611c40c087c70f6a1bfe2668142863713343a841818606177c23880af0156015402984d90dfe050c41182ff0fd20bcc19e8345190e1fe439182b706621a640c0831a8dff1c2430582ff0dfd1c2626688228e0f015c02a80511576086c5f246ff899a1f4237ec05500a6141617182e1167d0c0e3088609060614143e343038c220c0c184c7ad06121cf2181c61106060c3c3a0449d893a2dc237dc05500a617942ee82f88d7b1294595447188e21f54182875688e31af441d863f08e11bce2b98647055a16fa10fc6c9043d11c623887b906161d5a238c6f308e21dc441d83070faa145e3078bd088e311c4379851717a21f54183853910751bce23880af015a1662238c83508e220ec35ec3110ead11c635e805500a60144416857f08e22a945a1814b0ead11c60a184cb00ae015402980511a3a086c30582f914e22af42f3847119f2203a35ec05700aa1af2294c60f0a511bc663181f88947182425146bf8ad61afa377c64918e50fc62b683f085a71304169421581de0852332c029156118660268664825b013409642ab85560a9405b44a389461862162c2c505b11bae06e8c848dcb1c7c6b146dd816202cc2cb46d78262291a36ac13105f10fee1bc83fa8d9b17942ee82f68a3b14742f446cb83a20652318c6110c611ade0ca819102221ada362c4cf1a311afe2c4855486ab18341aa46b780d600aa341c06b00da0cb21b4c06f06d119160dd83288c7718ec5fa8afd04b62f3a31dc63b04ae097457a463b95d609645e4440986f218b2166c40909b1059e0b382cc8c5b112c40e462b994a12e2147c289051e15520d8c1b1026d189e182830b1261054e5398153028229aa311c1b101ee04d21b4c36900550a4e14982528b9f17e4648457b8bce0b622a7c2f905ea06dc09b4297852e0822123c2470975150e15f881c85f70bec179452d8b6a12ea23cc165096d11d630783790bd103ee17c80fb0bd10fee308835487d3044401543e185860b14015437985920de21efc4790bd10de6165802a869317bc31343398e1a08bc115821d15290c06305830081e703cc07a85e886030b2c17a41af835e1362166c453096d0abe1a38c9c84c30984245849911510996132848b093221c2132c919092621ba130c9b3092622720f4c1690975079e2f08c50834f10d41de40c18c0211d431b40858c0e190425685390c3102064578493139101fe03f808113b205a4322808512a9020604081a701820ce44bf40c180fe02044f686450181069e1bc808112fe01fc4f683df0bce18ac060c30312bd02060608081058e0b0409f408184ca0202085c48f059902062bd80c1034e12fc260899b02d2079c1ef8c3b0652) (ReplayFast.packedGroup 6 0x4ba332c26105aa07e2331c1d700761bc21b7c3610c5e09d403681df04a600e434f836f0a3d19864eb84cd13a118f631e8b3903322cc231ec1a103362de2190c3e513bd03f60d9832101f90fae00586ae82f32db42708b68821f0b945a8403980a200e43d640e781ce05e4087427b80ca09ec331404187de01041f5463b879609f2315c5910d3d188619f8c868b530cfc62c40bd833202f227cc0dd0b5112d62ff84f88013032400443e78c020f9a1e4c3c909690f0e1ff83c28c3719243d846138c8e0232306c57519d5053e02a814e8047008c33240fb859603ea23fc48708fd150e2fa85428bb7130466b41c78086317205ec0bd038d011608d811f008a337213cc20b04120b7c13c8618834b01340d286668bab177c6b541e78c86079a2a5c54b0639007e260801e8b8f14e441045bb899a0cfc61140cf8afe033a214c565085116b62f68d588b57192464c8ce2820f17b408345a9881606b22cdc5d9195913d60e984f48903183424044f989f21e3a2adc19f033a1b92129c4fb09fe094a2acc5590aa60a542cc40cf819e16aa2a5c065190514462bf84310dce14420f3c1e705ad14762bf851c8a8b15dc01544dd89ba152229acb130b75149e23d80f689a70c4418388868947134c251451d8b5a1bd460d863c8a1b004c012811c8a170f6c1ec8c028a130454088856284af019c12b436b846e0daa282c0f50d2513b62a28d5b063113a62b7842c811b15cc3cc403d807a0232269c21d03c5128e0f1821b04222a4223cc4d308f1126e2b68a428933009400881f68853106c2d544118ae2339a1f9c6470ae60ab42e343df8e6632c2098c2bf05ae33dc0f8813100550efe15f8cb118c60bd4021868c820f131c0838d58864b26e41928499093626ba1dec06f081e2dba192c9b9064a272a1cbc42907e50c964dc849713690ad615a88b71142122445642b5864a0ad444b4325892a0c921c6c38d166a052c541438d82ae051c5364285816208220a6c5f10c16190c4108c5f050a0bdc1ad814d07be03da0aec77b02b90dae2af854a865f191c675430f83761362173c56f048a156214dc3cb194d0a260f8811905b5022e069808a835b0a6c0d642818b261664208855884fb15b434f41e183ae09820a4c28904f904b60f0820880130fe40cd814908de04b40028008825b05240cd846f0259056628c851c80b7030c0ac805a825b04b41c6427d84c60aca06dc0db193d09c61b2838e84cb067413e866084c30dac69f425d837204da065c0cb0b52108212cc0430239089e24c849b136d05760ae8a8102962cca0aec15d14c5081e2fa81d703f103960728618808f011c1c341fb8baa176c17c40998b121c32004c099025a00241c641e383c62f0c1178a8683c708941138aa282a714145a740fd81fa05c2094cb0d0eca2f82034c1170a4d007e20d84e8802f10fc2458458801f01a43e0800f002e318c00f40a983ee32c2039c4a7192d01a61868072803f18843a3400f80de007c007806b0e7e097408e84bb0bce0b64052809b04ba01ac03781d50976176400f86c5026e02a40538069184e35742b7859704b235742f385df06a20bdc10340698e7e0974052809b00d601bc0ea84b909da13ac007802300d21e041c3809b001e14ac13040698136097405281d500d601bc25c801f0d8a04dc25d85df0bce1a0c0f1873f0e72178c27684eb001e047403980a900d2008417b833d06a209946af83ed0efa07ec0a980730c2601b4295851f0736142c094874f164d099604d8023001e14ac1c3826198ee0efa0a9c15304c2124c24c87fe84c301a4036863b061e1e5a0a9c6130ec61da43a7867a8253029400f813700de01b40a9826504c20a04094425d83a20212103c5e30bbe01cc30980a7004214ac10385210efd01ce0398084802f1cfc00b80690046007c0078021023a1adc090408581520294037806b0c5501ce03980a9004614ac42884a3010a0e5a12dc5e10bca147a12cc069001e01b401081f904e1095e1ff8d8080e708bc039420d8c16346a0b0c17915bd04a6034806d04ba04a45248257149d04a612c825b151501ce039809b001e31da039c0730a5620844284073877a04a429582e700e614343b3885880e7029c05480a500da01ac03985990b361e142f28b0f0a6901ce0538021041a01bc54d83ff00d2292c0358a7500da2a4c02780a50c822a9428488550aae156c2b7856d0bca1e943fe8b0f065e01dc0398161152d0cbe0358a75014a007c074813514c90b9e2ee85e1014e008410680a500da01ac587832f05ce1e1430d87e28f0b02a4053806f00da359a30dc8550fea143419f8a9685cf355c0538021041a02a4036853f0b360b9c30d86410a1a1f7c19f87f08c832a4c2a08aa48c372aa42a08ab685cf029c010820d00de2acc5348a9b0f0a0b9c3ef43bd80de01ac25c83bd01520294037806b19490ef6037806b0a5612ec2ef85e30a3e0ef405480a700de01b42958c330c5e186c42841c782ee071a29ac5350f651886036806b1a05142e034806d04e221143d182370fdd09765268a8904ba2a9a094c1290a1601ac53c806914a2007c00786410eee1e4c39f8179023a297a285c06b00de02a4052852b0c0e1882094c1290a1621421dec023001e10d43c083bd0edb1e841dc464181520294037806b107a3294035806f15761334413844b0979))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2047c3070e8101ce056807317ba02b4324800d003617d4675841103ee023c2dc80bc8153066c16d408f886a015c028801d001a1db40954073801a006c054805500a2003400d81f3011e06c4251800d0032046c00d81f300aa01442dc879500e61e7c0fcca5904362c7a039c5f3195a01ca0d8c00d003607cc05e408f803200340e88073024207ec04740ad83be02b404e800d003607e415981b083f307ec613805500a2003400d8207017a0ce40fc85170a7907ee02a805303f5081e37d80af015a015c02a80510ade09b42cb84a30a5214f20f0c01b001a07e20efc1a7038907263b5830d0e7907163f483110e8106c60fb80bd817a086c5a941a7860e0c143b5419d895a317a047c09d001a1b2c2ca8411011d066e2f3846282b312bc08b81448257015c02881a6824f0b042a3410f80ae015402985d519f103a608b857b08c9033625284ad0289032e25480cd028902f60288b53042202e610b8a8a813715cc675407b85c60b845a04061821e2f7a02fc4451a0d0176137890d0676233a01dcbd304362aaa01cc9d5046e2642019caff181e0f64604402380c61322004c9d913a61f744e040058eaa00ec63b80a11a9a183c04d805f040e075c02880050a2a07e416a80c6800b00ec63b80d90012001405e83b48013017c01d820703ae01441d983b101ae1d5463b809b014235343ae82d50d1a00242e0820d0ae60a2c28c815901d2117425740098076075c103800500be1c543aa8c77014235341d9875d05aa0e8c06b860f00461a3412a85070172028c04d82df00ba0ec4028819d09b6018401c80cb006615e428f84fd0ac614241e880e3024e002403d819b036219dc0a3812a83630ff432b86a10842168c6008775180901ee5d28ae300f62e8a004c27f0011049e09386b104562eca093cba7170e2ffc57d81470a1605dc43240cb8c1e014427d80c68067008c093805f03ae00141d9803b18ee02846a6875d0eaa183c0ce80390e2a0b541d180d705ee1a3402e806109b60954051809b05be0ec4028877d0a0e049c28f863d09fa158c1e880e30362032c5c78c0b175e00cc58140cb87fe1dd435686ab0cea1b040958147176a2eac0658bba8363049c31e8c0d17622c1c5c98033828e00cc0bb8078833b00ec0eb820700be1d5463b80a11a9a0ecc3ae82d501ae183c011812705ee1a3404d805d00a2067413a81b10c1e13ec07485e908ba208425741b1868a077a0cec05f0e2a035c38d41998ce21a941be41798bda270203dc03307ee0f5c20e865d00f5056e2538466825f0d8c06440e98c620fea073c3250569017e0eb803b03f2017c15f87548193013c2018c7c8013169400482a30d85031e2f4806b88a601aa018c03101cd008e011875505d600ec63b80a11a9a026c10381d700a21d7416c80ef0a8a056a011c039004501ae228802a80731d540eb8039057e1d7201cc03b18ee02846a6809b00a200e42b180f100bd00e601d8c770eaa02846a6860f0136081c0eb875d0bd20b64228803880471d5401d8c7701423534307809b00ba035410381d700a2008c28c875d057e056422482d901e6064408e4023817a01ac3aa803b18ee02846a6805d01aa001410381d700a21a340fc8255057e318c06381910045031e3aa803b18ee02846a6860f01b202e4051809b00ba035c06a820703ae00e428a84fb16b22da45a58ad3166e2cbc5b98b5f018e00cc0cc83fd04fe0c5a035c0bd00d5031e1e983d507a22d541ed8ace817b1d5401d8c7701423534307809b040e075c028851b07261d741bc803905b101ae2958755007631dc0508d4d0c1e096c346805f05ee1d5401d8c7701423534307805d01ae035410381d7068a0dba030c575072d00163aa803b075a00140eb806100be1d5401d8c7701423534307805d01ae003c10381d700a2078407980f10d1a07e408987a90aea09d41a1825280c30afc0fc405f83ae0712002c00500be0a64331831a80bf001401d81d70de200140eb8d6d0736096c01d81c480130ff42d28420800b0eac1cd83a700c2017c093806b028e001460b8c1308de03c45cb80f503ae00ec63b805d01422c2c6a68177090221a408881f8800b01ac07880e300c2017c0cd812f05be0eac1cd812b0ce61a240028c15171a138405e805d16010016071819b05be04ac33b8657019203d407882cb0076081c0eb83f9018e141c1c8838f08de001400481591832035c13f8c06818f35543c5827880d704bc01d806b18ed00260cd83f9001218640748b9880d700ec10381d700a2026c05081790cc9017e097805f033a035c5a5405f825e01841cd83a70076081c0eb8051018e017c0ce8b6916be2d441fc804f052e0bbc174850700d603c407a8b2f02b2018c0cc868d16e6095413f864c80d7013c063836904c22d94035806d04e22cbc5a486ab033209ea0cec03b040e01440ce405f825e00ec103805100be067637680ef05d60bc404d81e080bf0e6c5af83a716d2018409783ab0076081c0eb8051009e0fe40d8805f02f3183c6a6415b81de323c09b405f833a0cf40638b6d02f21b34079815b0cca072402f82650d0904be38a8c6b18da0d62030c39b0e2a2eb41d38bb307f20eac5dc803b040e075c02880d70eaa31dc02e8ba905be026c05080b915ca3534030860f0cca038c16580ef01e203d459b8b7702b211bc0d08bbb04fe) (ReplayFast.packedGroup 6 0x21cc19988908103042c04042278afa0f9a04fc8af098621aa007c09f001d05ee205859682db05b40bd84b90bce19120bdc16d097505863c1817b02c22dd2022c245008a26820a7c227029d03f607e81b3024b049416c40e9822e03a416c838506fe055213fc5cd1292131449f427385ae0b7408a815484a7094c49b83331219006e0aa801b05b1096616b82d909320962138c00b09a5077e3dc81df136d00fe01f8272818f17cc063426184ca0b620b5c06b02d612ea129c331066e2452079c0f3023908ae261822a83f707ec17942518162081604f82b283f708541ae41e1814202d421d41a78c8e343a095c34d025500fe01f827483371bcc1f981fb0351064e2c284d882cb098437589b082c70abc020414f915e125444c4099805200540fb408d81ee0bca005c00b062214c445c4045898a26da007c1cb02ca1f2a005c2530a56003c04c84351a6a0d0c1a282c70c8e183c1f982ab077e2bb417e80f7099e002a007c2a30c1e094c2958099068a0d0c022808d001e064c03f81630335003e007852b0de61bf40f081a6811b191c1f982ab00fe064a022c52b04a60a8c04c814f0c8e02341a180f11a6a0d14163860f07e60aac1df8aed008a0fac29382fc83c30d340d44193823e143465883df03ed026604c834d04a60a640d481928257072c1ae409984a607842138439013215cc09541e184a614ac1f982990327183c007852b19620f7c24c873703ee07840c982708257191c007852b02561ebc05b419b8c8e003c295856b0336162409585be829f34d41a18345058e183c213843905ea05b40a74099801e0aa4295860f0132081415a40998d7e162404c86f30125081600782a9084e183c295827f0256069c102829d0a4213fc12842b5884e191c007812b06bd002e0058b62855f027c32542ab8ad616242de42a9869a0d2c13f42a398c60a66188830d10f50a2e2f984450bd109fe2138439016d087e10f872284f7117c1dc4279857e04dc07782d884cb04641324271804a0b242a7426f824213d405b410f858e0d14087834284a714cc1294265822600aa083c43f020d0986249848b1131096e1b280c884a70c4445e422b899a17ac1154245898212fc4cd422b8a1e08ac35140fb81f6153a115c5a70b3e116a0efc7b9098e23fa0c8c44d03bd02260448190841b05d463241f383a21ddc0f9861a840f163c2c880b68337163c2e2840d0d3d023604685f30335031e22181de801b0034063406b801a01aa0e3c00d038d07ee00684f883e700342d541eb801a0ef2098c00d026107a6006850483c300342b141df801a172a0e4c00d0a1107160068c70835b00340d641b1801a11d20d3c00d0b19060600682aa82df00342044157801a0aba0aac00d07c1052e00684ee828b003465e4143801a32ea095c00d055102de00680b682430034212402b801a00aa08dc00d0891043e07b82f681ff03fc25c40e18aea10b2066c4cb0ddd01f60068cf102de33841e5856b064614d42ab8659086601f41f740cb848a07ac17340bd81c207a2056c0ad064633c2057c415194902b62b683cb0536155c27d866e8157338425885e307960a6c3bc84b8813b003403587070055026e2f4808f801a2c4a039c6b50789006e006811507d100660778136801b006c006801900e612b40f34073811e006a00cc01b0c8600640c080cd18a1006600d81430996003416e82d7186e179c0f9801b001a050c26586bd0c86043c1b0400d8036003462f815501990036006801b0c8635d43e883050ea1003600d800d02aa1d843ad400d813611a400d8643003200340a280cb18a201cc2ef81d10236118a04dc01b0136023e066808e8137006c1ee801b0c86006400684ad18a201cc2f081d1023a0b62047cc5f17b901ce00d8c5f17ba006c32180ac80af29bc0ab8b3680ab052c0a38a8480a710fc2d640518ada33b200ec64918fd006e039808f0036060424e81448037006c00e81210036007418281c4803b32c428b809b0a79006e04785f300e602bc04e805700aa014c028801d001a006c19c84a303ee026c1368cad18f20bcc05583810876117c0d840ab80aa014419c808f0be6128c006801b03ee09b463c8263198a01cc05780ab003213cc07484d902e2322204dc647001a006c0f0809b03ed023e039808f013a02ac05e81d4811f01cc04780bd003200340a2811d095e318c09540ad801a006c056410f815605146588c371a5e0d72056cceb06c209b40fb408f817a0064006808f023a043c5ee82d900ae014c242408f817a01cc0478019001a0474631809d01560754056408f97ba132c04780bd0032003408e8d00811f006405e800d00e6047404e80ab03aa11c409584870e6a201404784c30ed61fe43f481c10c060cfc34840bd817a069c0b48343038902f605e81bd00e611c40e481fb0e9611fc10381df011d081e2fc84bf00aa014c183869108ae07120fdc3110391077e265805500a6077c63185d503e72ca425b41df821e05120e4c80d0ed601cc238805500a60c1418587e90f8e175417986fb18c60cf42a181010fba208a0d8c805024102f605e81de8337343c03f41598ae20cba095c05300a20574090c08f0ed502f6039847100aa014c02880bd18c62f4408082f30c220cf40ac815d0ea21f743a540bd801a006409080ad900a0722039c649015a01cc156809b03c2)) (q (ReplayFast.packedGroup 6 0x7c1548893133e01244a0405d98be121c410864300ba12ac25283b3029a092c174811f10ae07dc0ef827706960d3405b821f01b603440b08129114a023c09b416185da32cc0b042778c860d7406d835a84df0d9c330426193a215f44e74221871a22f428e88b8843f088410f424b92aa0c2c45741f78bda17bc4a5416782ce32c2099c611057e32c43248295094204cc17a834b09aa09ba038c29518c607ec05585d5094e044c03840c78226031a0eec60f049503be30780ee8327191c39b838f052905be30882bf0bea0bd40b782230ae61c620b7ccb107be17d40fb809903ba05ba04ec56f079e064c04e425d8c1e0afc125c2e3051505060808d08821f12fc21f8601099a0502046c2c7021e34d41a2860f1aaa023208ac2bf022a318c00c81ef196105460a88c62831f04dc16882c482a30afc3058643104235d429c8018828305040a881470d9e084a0a0c43f09ca316c36d8141031d020e04180b6826f1334300867f1926308a08ac2bf022a092c16d84990163153c37c8d4d05ee02c409b4115857e32c4631811502221a342a7424b8a1a006600c8297054e153a00cc2f705ea0a1400c4243818a1c7c19b40fb8c8604ac0e7835101f5036e30581d518721a541a880db04a20bdc1798701059108a62558c5e82670d3409982f2844308841128a5c81f7190c1ad80fb016a1a9a0fccb9b043629f20cac019032902e60fc82f101722a1a0fcc2210422089454a416183ea058456181f8843f2c841148a588433082414b8260840f0a8c25a41d985961b520a6c2c7068a05341a140ff84ea09dc0ec829281f70c042b040f78c1617c42f185e701f5033607b80ff0199068e10f83e6819b1114123408b99620f7c0fb81dd0e6e126463182bf0bea002c31680fb0bbe01c4253825919c611e419e834b0242022a038c64904ba01c4179834b069a09ba045c0cd0dc9004e1e58c4307e2092c009808a81df068c077854e835b15b41e58c43084615642f18cf119c206d416641a9996207bc63185f50a7a15cc1568223035210d458b81cd068a06b43c3843704e9064e1b48552815f33cc2f180ae82cf074432485f51a4d02760b3809c82db31d41ae414b87520ebc41c40af8796126c258816902da02ba065c6490c1a0962043cd15094e064a03ec4fb0ada01f404383cb079218ac13e829b048600ac00882070296339203ec08500f9021e043838307e101f61e582e70196178c03e4193879615b4222871d07021abc67881b5032506b66ae82190352088c2c581d3035906c627d81b0871f14dc0cd42798e461bdc26e842a8457191c2b58798834316cc32d40a592c215944a0401180220292055c1b7015505ae300822a8277159429141078c0216ea056c48d020d0296052816a815709e409d409d9ad2027203ec07d015a02aa011c1a10045069e2fa81a6870b224c4778235133d0dfe48f8873118608d448e425d842a0974278437d816e048426886ee85930b241044293868a0a4a07fc1b9191102ce1d2868a81470f2c24d82e70ab2105405980fe80830f2c24d85590146102c0204235892208d2191c56f06450d9e26f85b0858717d4390428986ce0322105c305118102a61058d6d0f4d029e25380a9014e00a4161815585120b5c0f7815482331c543da40c78232031a1bcc77313d90ca64e989c104262762046c08d06510dbe2fe85fb13990da620a855886ab275c2b3891e869f111408b87aa866312fc4c8432f898a262a0b1c331124d046e3c685b50f55029e08c811a80db140c036408f865e21ca037c2cd02c501b604780a700da01ba035cd6900d612da190c34f097e0c841f28354869f0e7422742a38dce10c2051c0a101461662053c593011e15442a680a7069d092e2b68ca70496154a08dc11b05450d8e449856511790d7e1e4808500550d562bf89da819f17fc067434f8a0201bc61a8598848f091c25b433b914e1f7444d4337866e159c2b28916866f24942b489a8866722ac44f87dd11690cc62b389ee865f159c45e428197de085c60342738ada0a0200dc27303de07c400d43238f3a0c8a192c325044a086c5e041619026086c0b04325951e084454e40b5816a028c159432389f606461aa819100550c6e6588c37069d01ce03986688337066c11142958df2354c1ad426183aa0d620aac15504c10a06140855484970a54125406f8aaa155c037808e862f190c1b0430d84020582177c70f0ecd0bae2f08258833735740cd426384c6085c10d8aae84c72a7c1148bd680af015c17282e11699015e59e8bda80ab015402b4027804e005408e41d5814202c40ea424d84c6093201dc03b05d60874177403b845e086c01d8bf30a822f9a17ec21b17e50bc6114822504362ef2177c64115350bae55f8aab0a822b12174c0b5014630e46be42e38bca13f427f826085bf1b7420a84d8837706ec18780b5069d037606e843a85ab0b5c16c804318590b1621f8d2b0b5908161b0835d1a5e0a3410242b58bfa123c6484125995204920adc4c1130d02a60ad826503de02a2155c4450a5a3222154c99b083626da0bcc5eb02f1095e027825682731cbc162813885470994677429d92e212fc4bb40e9923e12fc48d406980d203a2132c38506fe099408d876e83c31184233844704c9035606a87b482f707840bd4245848a239419d8914848b0ccc19a88c28217) (ReplayFast.packedGroup 6 0x954007805104fe001403f8169024e0b041a38249161d01160ef805d04aa011402a805300e20adc020c1df00ba0954022805300e21c7c02f82370cbe0104030833f000a0a72030c57d0c4a18a418c84ed0d3a17243958d1680bf275425f89bc80bb001404281df008a03a402e862900aa0a7413885f9029e185438287030d32306c02f807102d2022402281df01d233fc0b481cf195601842658c59067a0cac05e823f03d501c6198898c80c3077c0e581cf008a03a42ba805d096e12e468c85d9078e12bc6568719016e015c14887b680bf15d419f86e509961e44632823102be1edc044859b096d017607480e1008901564e084bf13b1014e057807e80a30144197898880a312fc0ad4041937e12fc4eb4039800a00e201fc11700bd00e61058984806b182c62a826904520452015c00509a5008603d8060803f058c2db401d8ace0a8200cc21d045e2a5a00bc56d01460102006c43f0bfe12fc266848907ce068c06087230e4a1ca436486d30dbe084c23984e5006a07b41c581988017122426684bf087e0f9c06087230e521b2436f813d189500262058598800b00143af8021001205441888850801300143af830b0f810016006801f0016002415f8c63018e0e541ef8cb10bea15dc30881ef003604c41918191052600ac0f482d506960d341a28c8b02521b5c28a8005002e135c0c083df196207bc015801b18c61c6c041811a802f13ac0a18d3b04f5003600f800907be32c4308800c8017002c004801f1962064c0b7400d88960b0a005c0090c22007c15f85f519620f7c6318c550a7a04cc005812905f20bd41a5844b0a86076c04d81c706da0dd41b8800d08fa0ed418483ba801b11ec65a400b9aaa1be414a8d5303ae1cdc1ac862f0432063413a4009803e318c6588009057e03bc0c980090c1e007c15f8c6301de080c2fa83df00160724006400b803e318c00483df0c1e0afc2fa80170016006408e82d5004e059407a82f7062206c419e88bd085e22ea00cc01f057e07740044017803e0024631808d04d20f7c2fa8909117e274c4ca833504ba047401389c101ea02b40d883788013005c004800b003e006465882bf18c60444058860b0bee1cb42fa8647052a04ac0fd834b068a069c0ac8a5500aa093c00e804500a5005e004801f003232c415f8c63022202c42fb800b0e5a182c02a86150e0a1b242ee8101008600fc29e8039003607bc0b384af013a164c60c8321002e098201cc01f001200643968cb1057e318c08880b10c16015400585f70086348c69a8039066e014c04580448073007c00c8cb118c6010c6918d350d1a002415f8111016217dc005872d0c16015401f853d0bba01440628053097e022c257891f00722fea029cc910622042a028c53d00aa01442b68273095e0a3c1404009803e006465882bf18c60444058860b02021cb4029816700ba19f400440538032007c3968cb1057e318c08880b10c1604040298647052a04ac17d833d0696002400ec01d05620df202ac48703e6039a029c01f003232c415f8c63022202c4305810100861cb445f868d00ba1dfc29e80530c920744055811900a901764ec89e90652274c4f7817f0d8d006600f8c6307be32c415f80190c92067414a81fb01aa02ac1a5834d068a1754092812100ba096401380cb03520e1c1dc873b195e12f202ec01f1962006432480708033007c6318101196201740f781510032039c25780810326088c156871504c502063bf81df01ee00fc31a8311114900fe18888988033007c02e8613003e32c41ef8c6300ba02340f78151010214f404c82bf02aa318c65881ef0032177c046834f019a0f340c4862f007e0bcc07e830f096d02660ea82150e2a08241798351067102060f7811306bd01766588c6307be0afc12c849901321cdc6918229016234d42ef82450102017432381fb01fa08ac155405d84820cdc02e4081848a18740ac84870efe03dc6b1870b0dbe0dfc040862501a20d52040c05d0622027a02ec77f01ee02042e7401f803e067402e40538c920d740e682fa803f0584029801f014201740fb860b0466208462f8643090e052c022824b025a036c052818f026e043c43d40a18452017201fcd5504120284152803e81071c241ac80ff0696020a0c4c35d06c20d340c0405380a618fc02e405380a60586630805d85320172029c29900a5051615a8357091e1684107405380ba007c62f84870956077c42b80db011a0684070812d00a60296052830b06c504b64a9830b114904a630881d881f717fc28840f793b2274c48488bf13de27a411a8d1f0bad007e14c801f033a017206dc94b0616226200fc299003e0172068c36f01a2159c2b486611096211c4e889e7091e1b945f686e3041e0a1c2c3855b083d03461b785eb19221a8c15a89d104f22732047c5ff0d2101764b1830b117d01262718d1f0a91007e13481f50c1608cc114814d0c8601740958c5f090e2084295860b0be2090c1258253094a0ea41d783b30742012414f80b501f613641ae833d06960acc06881950442007c0a283ed096604b419284df03f208441128a7e803f07dc022826f003d01260fb86430256317c24388210a560d6c1b0833d069606f40e780b7003e1c7c2c983c7082e0fb426581891aee091c25f80f7137626f44df81ff040d007e0fb80450d4635dc52d86d90cc2))) (q (q (ReplayFast.packedGroup 6 0x12639486df0e4e193c2148384807300bc321803d0afe120c006852b18a2177c6858c5f12ea00e44bb85d7003e1c9c4b8864f0c3a10a44b640398066079c0178643007a120c62f8d0b12ea15fc62885e105b21e6c29585f70bbe07cc46d813901aa221c0ae80490c6e132c01c8461002612da024c7230e4e1b243278acd003a25c40538912806700cc62f892d006601c201ecc5f13020c1445e403385fe317c019403989961334059897680670c2c443402f84be317c4be825f060a22e2011c64318a217840f984e904b1007e10986c90db212fc24484cd0fba139419e81bd1b050036006864318a2178408082d900e20bfc006cc5f001a007c011810d0212218a011c00d0282007c62f88d9020a2202006c14118be25c40a081f300821cc4011801f0c86342c62f81091106003444240238282007c12f8c5f12e60424444401f98be190c62885e102020b64496400d8212317c44684cd091215fc024841b0019005e5a382490499004e0788b29030e0112008c8b910d60c344434007866a130c266860108d2136c2ce801107a6159420d8013002e15fc2c08583003e04ec61186ff0e221c5c0838c5709220d0436886970d021aec0e182d30066001c0af831502ee008c02785db087a0f0425e4007899a130c00885650836136c2348601066a0f4c00980170b02160c00f813b1846041c62b849106821c4434b87170d76070c169859d0afe1a0401980390dfe1b440b98313000e176c1f18183078200bc09780e508ee017c21e8cb30979001e26684c30022159420d84db08d2180419a83d30026005c2c08583003e04ec611810718ae12441a087110d2e1c5c35d81c305a616742bf8681006600e437f86d10cd605cc189807500ee295c0288007007a0134027846b00be32cc53d839f1715017e5ae839f14d9013e23b82890ba5013626685830afe18042e882bb08ee04bc12b8302807b110415e80ec80730cd40b98313007201dc0bb8b9519662d9c003c1a50c321a3c00380eb04720c7201cc3d307c62c240178cb7158100ce1e98173062611a41b982af007213642078413007a05dc1f18377005e04bc0198cb7157100f601e804d19662e4412d8b88809b2d8412d8b5a807b11bc30c8b8901c605c201cc3d3066a06d40dc8039165a013407286190306001c07580770a9500e60b9817502ee008c58a803d15a1007e19a801107a6159420d80170b06160426d84690c02133426180130b3a007c1b980390382070c0df804f061e136451781b503720cfc51180231441013e2078413147228cc033804f06ca01ca01cc46909b6007c00883d30b3a0dcc19a85650836005c2c0857f0c0213342618013144a06bc2078413147200e4519401f866a00441e985650836005c2c185810afe136c2348601099a130c009859d147a007c51380dd080e101451a8a3b00730d943548774803f136c0e081c3037e007c2038405146a28ec1b280670191007e21d8d4901b2034c51589fb141a012c6518655017d005e2ce84c3099a180423484db07ce16dc62087270e52193c36f85af09ce005c5208a3d081610ec06c822d13f5005e0b98373055e28fc20a84d9036a288c0ba8177143200f450440138b3a14fc2be85b700260dcc16f8a3e802729040bd8a3c8023004c008833500f6130c2668601002e09a42ce89ed06f205e42e1401780220cd403d801713da089c39486df046a22fa009c01301020cd403d8039002f204404140138102004419a84c3099a18044dd805f13c900460418173003e004c2b6859d08d2136c1e581ad002e0e0c2f1806d19c20044070806e8027007c29c8607010615b43ce84fb02e60c4c26d807d0536024c00985250732187a00fc08301020cd403d80390b3a130c0b984cd0c02136c2b6879d0c76021c03e857902f2007a040c0830afe175c39187290d321b2436f8235010202140438898810b175c39186c90d32130c19a857f0e521b7c04081fd0a0e020c03d859d02e60c4c26684690b2602142af836b030a079452083c9195e28dc1c583c30d6619e41bd8a3107022704070891a810b26f440889ec80bf157c2be805e810702140b984cd08d2020c04580890b51022e4d285c712d9022639486df0709021619a89ab00f7130c266807b0289020e0b985d70e521b7c234838481030cd426184cd091210fc0068459041a139203fc26503c100963b3819b05d50046012801080f7123c0b5406d89f601b200cc019156a086c5ef4071860a21ea02dc00500b624aa030c00512d20c14447405f8bda16da02dc30510f1015602a88af060a00fa029c4ab008100fe02a803f000a25da01fc02b007e017461887670c1200144ba805b125a014c255897080b700143b3860912ea1dc44be8c31090e178432182d9095604044b8821300160b14364857f0aba040c4c0402b805600144c14053892e13343008d7f00a61b240a38d4e80a719446bf403f80aa010402e802b007e12ac618403f8082130c260800500a625bc01f805a80bb00144434055831600ac02a88be80b7001409f862680ab062c18280050622260a029c305000a0c4446f40518096194c02d402f8096030c329802e808b047c08e8043186d00be017805a8083010400283070539010602a8041006a01144aa84bf12950106028829d05720102028c04503be017412a805100a601c2028c1df00ba) (ReplayFast.packedGroup 5 0x2df200ec01d006a2a8a017c8bf0c8600ba01ac00b060e0c1445f8643004a00be06a82ee803b002c183802f0ee2007c00583050039007e0058305004a00cc62a800d046614ec25585e100aa0b640808899003e2292019c00b060e00be18288be804f009c1ad402b860a003c43d400b8056002c002803f0a762602005cc5504d2003425684ab000a00bc0058886805f00144be400b800a15fc4ba8977001625c2013cc37002e3312012c00f0047008c43d400f85fe0c2c02e400798c63404637400384ce348a000c0050fb60c1c0008027109d000642786430be218cc000800300720032001c14d001a31542558d010202000c003800f003e0c143e7400f860a1f5a003c3050fa5000e00684ab18aa1d343a9801f0eb100060068487012a000c0008097001e00941678c5504d200d4255883f008200cc01787430e9a1d4c3ac801f099a001c19f866d011d00be18287d70f9e00bc3e940338f920c143a24025801a190c2f8802500c200cc25587ea806712fc01940258c8617c40128455008200ce01b8632804b00cc0078005004a1efc0be869b0d720b4c38f80230e910096006806700ca00943df817d0d361ba401e8ce9101100f60be869b0d3a1cac374849f00ce019467487e10c42206a012c06700ca016c419817d1ab633a2007c00f004a20dc3fb803d000a1f9201ec06300ca0ae419f831f0d3a1cac6438c55103d009632185f11a1d003e006800f109600f4255853b004900f641587ed007a011c2618788808f1efc0318065069100f62ae842c801f190c2f880670c661574007883710ba3154134881f080220fa007c6430be218cc01e865f047a003c321803518aa08cc0b685df0bc2048c123403d806e0244260882a8073014c01b403380461d62017c57f0015009e256800c80470c14002830b1259007645c852f1179003632184830a76190c0198c510bc200340f98023003a0962011c25f0046164c3218d0b005e00cc62f848303ce00f401c800d00921e6c62885e105b207cc01380d50afe14ac2fb81550c1a011c530804d067a18e4067872508321b841db83890402144a026c6431a16317c09c81f303ce097c05485f11b060d6c02b860503a609b42368c2902a5008e019800d00460076321802f0066317c241803d007200342bf8c510f3614ac2ef80a708c202cc26585490e4e193c182801d10e5009e014807f004d003601c86431a160034024c3051149003601981e7005e190c01e857f18a217dc2f08c5f001a0f9c31c833d0e260d6c00b8326801b00e4019802f0c8600f42418c51001a14ac2ef8d0b0092013400f8305113101262bf861d00d20124026c305115d)) (q (ReplayFast.packedGroup 4 0x2468082c10086004c691832c800f002c0028307060a22fc00684ab0c86003c00f828d06a2094415982050636001c24c80171a0a0112010c01d0002007c62a853c803b002c1838305003309a445f400f80160c1c18288bf18aa003c011800d090e190c00583051b0612ac25681bd004e0104004c891115e002c19f800b060a180c34884cd11490006005800105ca084410e8305001e001400484a316761d5c16e887a8013002c00082e1042e087401280090032035c5fe400980160c1c1828009005e0ce2004c009036e001469786871a010026005800105ca086c10b821d1696035c537400180160c140078005003a016411781e3067200040108009173e32ac591802d04aa09ac57780bb0062188c5be402d803a01640f181f5003a08bc0048b9f001600040108005195606ac16c80f9026900260de80011b0600ca000c01d00b20ce40f1822f003e002c1828351051a2e7c019876700aa00dc5f580df05660954000826b15de00b401a400180020074117801f00b20ce414680330ee200140f1876700aa00dc5f5800905fa037c0a48bd305060acc12a84db0c1217841a88b9f01860d4c025816d059a0714189868302ae2fc401d83f5033e08ea01bc60906a22e7c01b80b5007309b4216403789b6137c1878bf0806b065c0d9807902ee) (q (ReplayFast.packedGroup 3 0x6cc25681bb00020b5c2f384b68003004c0058305060e22fc0028007000600240078d2f03660d4400e826b0022001c0f88013003a007c007800b060e0c1445f80010042003425684ab0c2e17d419e852b020203cc27b8015067622c200ac20101f60cca009c00f000a000c0058307060a22fc010800d000e002469781b3095a06ec3cd801b005200540354009807230da001c007001600041838305117e00341d984ab062e02e40f880091a020b04009832d000610b2004c00b060e0c1445f8317037a003425584ad0082121c0108008800f002c1838305117e003425584ad008200041d984870042001c18b80b9037a) (ReplayFast.packedGroup 1 0x2800b060a0c1c0008025003202a2000c00b0056003c002800300160c1c18288bf0042003400380091a5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18196 : (runProg 6 (evenMask 217) (s18196,get4 s18196 0) p18196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h50 h63 h64 h76 h84 h94 h96 h100 h109 h110 h114 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s18196 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4566 u50 50) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),Z6034,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1995 7),Z7716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z288,(R Z4803 u76 76),Z288,Z288⟩,⟨(R u7 Z1143 7),Z6789,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2239,Z3456⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨(R u28 Z1397 28),Z7020,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨Z676,(R (R Z5496 u50 50) u114 114),Z676,Z676⟩,⟨(R u100 Z1749 100),Z7337,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u63 Z2833 63),Z4084⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4612,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z6213,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R Z2055 u36 36),(R Z3123 u92 92)⟩,⟨⟨(R u71 Z321 71),(R Z4866 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1195 20),Z6815,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u100 Z2273 100),Z3613⟩,⟨⟨(R Z490 u76 76),(R (R Z5298 u50 50) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1485,Z7084,Z1485,Z1485⟩,Z2661,Z3881⟩,⟨⟨(R u7 Z716 7),(R (R Z5732 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1852 100),Z7428,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2881,(R (R Z4231 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4678 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z6705,Z1054,Z1054⟩,(R u57 Z2099 57),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z338 7),(R Z4896 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z6875,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 Z2362 62),Z3691⟩,⟨⟨(R u28 Z549 28),(R (R Z5367 u50 50) u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 Z1569 63),Z7225,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2735,(R Z3990 u76 76)⟩,⟨⟨Z771,(R (R Z5777 u50 50) u114 114),Z771,Z771⟩,⟨Z1871,Z7496,Z1871,Z1871⟩,Z2927,(R (R Z4292 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,Z6744,Z1101,Z1101⟩,(R Z2183 u110 110),Z3384⟩,⟨⟨Z386,Z4969,Z386,Z386⟩,⟨(R u28 Z1346 28),Z6934,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2472,Z3763⟩,⟨⟨Z620,(R (R Z5405 u50 50) u114 114),Z620,Z620⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z7278,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R u62 Z2780 62),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5848,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,Z7604,Z1949,Z1949⟩,(R u121 Z2957 121),Z4355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),Z6081,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),Z7798,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z293,(R Z4808 u76 76),Z293,Z293⟩,⟨(R u71 Z1158 71),Z6794,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2243,Z3471⟩,⟨⟨Z456,(R (R Z5045 u50 50) u114 114),Z456,Z456⟩,⟨(R u28 Z1404 28),Z7028,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2619,Z3861⟩,⟨⟨Z680,Z5535,Z680,Z680⟩,⟨Z1765,Z7378,Z1765,Z1765⟩,Z2852,(R (R Z4099 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4650 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z6442,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u100 Z2067 100),(R u62 Z3193 62)⟩,⟨⟨(R u71 Z326 71),(R Z4872 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1217 96),Z6820,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2280,Z3644⟩,⟨⟨Z503,Z5308,Z503,Z503⟩,⟨(R (R Z1496 u94 94) u125 125),Z7159,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2665,Z3885⟩,⟨⟨(R u71 Z733 71),(R (R Z5740 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1858 100),Z7442,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2897,Z4240⟩⟩,⟨⟨⟨Z88,(R (R Z4682 u50 50) u114 114),Z88,Z88⟩,⟨Z1067,Z6717,Z1067,Z1067⟩,(R u121 Z2119 121),(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z343 7),Z4941,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),Z6889,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2368 62),Z3708⟩,⟨⟨Z553,Z5375,Z553,Z553⟩,⟨(R u96 Z1582 96),Z7236,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2744 u61 61),(R Z4007 u76 76)⟩,⟨⟨(R Z783 u32 32),(R (R Z5796 u50 50) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u109 Z1902 109),Z7508,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z2939 57),Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4742 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z6758,Z1112,Z1112⟩,Z2189,Z3390⟩,⟨⟨(R u1 Z398 1),Z4976,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z6953,Z1378,Z1378⟩,(R Z2480 u64 64),Z3801⟩,⟨⟨(R u109 Z635 109),Z5424,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1692 65),Z7285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2792 62),(R Z4040 u76 76)⟩,⟨⟨Z859,(R (R Z5855 u50 50) u114 114),Z859,Z859⟩,⟨Z1966,Z7622,Z1966,Z1966⟩,(R (R u121 Z2964 121) u125 125),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z6118,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2019 71),Z7822,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z297,(R (R (R Z4820 u50 50) u76 76) u114 114),Z297,Z297⟩,⟨(R u71 Z1167 71),Z6804,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2249,Z3531⟩,⟨⟨Z472,Z5206,Z472,Z472⟩,⟨(R u28 (R u20 Z1414 20) 28),Z7041,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,Z2635,Z3873⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5566 u50 50) u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1790 u36 36),Z7383,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2864,Z4114⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z6625,Z1023,Z1023⟩,Z2071,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z330 71),(R Z4884 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1228 96),Z6837,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u109 Z2336 109),Z3663⟩,⟨⟨Z535,Z5325,Z535,Z535⟩,⟨(R u62 Z1507 62),Z7187,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u20 Z2675 20),Z3947⟩,⟨⟨(R u71 Z742 71),(R (R Z5755 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1862 100),Z7478,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2904 u64 64),Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4688 u50 50) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z6724,Z1074,Z1074⟩,(R u121 (R u109 Z2126 109) 121),Z3337⟩,⟨⟨(R u71 Z363 71),Z4948,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1300 28),Z6912,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u109 Z2429 109),Z3718⟩,⟨⟨(R u28 Z558 28),Z5380,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1640 96),Z7263,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2758,(R Z4014 u76 76)⟩,⟨⟨(R u96 Z800 96),(R (R Z5804 u50 50) u114 114),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1920,Z7569,Z1920,Z1920⟩,(R u57 Z2947 57),Z4334⟩⟩,⟨⟨⟨Z247,(R Z4775 u76 76),Z247,Z247⟩,⟨(R Z1123 u94 94),Z6763,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2207,Z3424⟩,⟨⟨(R u65 Z418 65),Z5010,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,Z6976,Z1387,Z1387⟩,(R Z2503 u110 110),Z3809⟩,⟨⟨Z646,(R (R Z5467 u50 50) u114 114),Z646,Z646⟩,⟨(R u65 Z1701 65),Z7290,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2812 126),Z4056⟩,⟨⟨Z907,Z5954,Z907,Z907⟩,⟨(R Z1975 u110 110),Z7630,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z2992 121) 126),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),Z6149,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2030,Z7851,Z2030,Z2030⟩,Z3118⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4862 u50 50) u76 76) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z6811,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2258,Z3591⟩,⟨⟨Z486,Z5268,Z486,Z486⟩,⟨(R Z1469 u61 61),Z7052,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2652,Z3877⟩,⟨⟨(R u7 Z707 7),Z5710,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1846 100),Z7393,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2876 u127 127),Z4199⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4664,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z6653,Z1046,Z1046⟩,(R u100 Z2075 100),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z334,(R (R (R Z4889 u50 50) u76 76) u114 114),Z334,Z334⟩,⟨(R u57 Z1248 57),Z6864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3675⟩,⟨⟨(R Z543 u76 76),Z5336,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1519 62),Z7201,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u100 Z2700 100),(R Z3976 u76 76)⟩,⟨⟨(R u71 Z749 71),Z5772,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1867 100),Z7484,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2917,Z4286⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨Z1079,Z6734,Z1079,Z1079⟩,Z2159,Z3375⟩,⟨⟨(R u71 Z367 71),Z4956,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6925,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2452 u127 127),Z3759⟩,⟨⟨Z564,Z5400,Z564,Z564⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7270,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R Z2770 u125 125),(R Z4023 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5841 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z7586,Z1931,Z1931⟩,(R u121 Z2952 121),(R (R Z4346 u50 50) u114 114)⟩⟩,⟨⟨⟨Z268,(R Z4792 u76 76),Z268,Z268⟩,⟨Z1129,Z6772,Z1129,Z1129⟩,Z2219,Z3443⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),Z6986,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2518 57),Z3829⟩,⟨⟨Z657,Z5490,Z657,Z657⟩,⟨Z1717,Z7306,Z1717,Z1717⟩,Z2825,Z4062⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z5994,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u7 Z1984 7),Z7675,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 (R u57 Z3019 57) 63),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4567 u50 50) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z6050,Z958,Z958⟩,⟨(R u7 Z1996 7),Z7718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z289,(R Z4804 u76 76),Z289,Z289⟩,⟨(R u7 Z1145 7),Z6790,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2240,Z3458⟩,⟨⟨Z447,(R (R Z5042 u50 50) u114 114),Z447,Z447⟩,⟨(R u28 Z1398 28),Z7021,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 Z2551 121),Z3858⟩,⟨⟨Z677,(R (R Z5497 u50 50) u114 114),Z677,Z677⟩,⟨(R u100 Z1751 100),Z7338,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u63 Z2834 63),Z4086⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),Z6273,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u100 Z2057 100),(R u62 Z3189 62)⟩,⟨⟨(R u71 Z322 71),(R Z4869 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u32 32),Z6816,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2274,Z3620⟩,⟨⟨Z491,(R (R Z5299 u50 50) u114 114),Z491,Z491⟩,⟨Z1487,Z7105,Z1487,Z1487⟩,Z2662,Z3882⟩,⟨⟨(R u7 Z719 7),Z5736,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1853 100),Z7436,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2884,(R (R Z4232 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4679 u50 50) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,Z6713,Z1056,Z1056⟩,(R u121 Z2112 121),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4931 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z6878,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 Z2364 62),Z3694⟩,⟨⟨Z550,Z5369,Z550,Z550⟩,⟨(R Z1574 u32 32),Z7226,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2740 u61 61),(R Z3991 u76 76)⟩,⟨⟨Z773,Z5779,Z773,Z773⟩,⟨(R Z1893 u45 45),Z7499,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2928,Z4294⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4736 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z6749,Z1103,Z1103⟩,(R Z2185 u110 110),Z3385⟩,⟨⟨Z387,Z4972,Z387,Z387⟩,⟨(R u28 Z1347 28),Z6935,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2475 u64 64),Z3764⟩,⟨⟨Z628,(R (R Z5406 u50 50) u114 114),Z628,Z628⟩,⟨(R u1 Z1663 1),Z7279,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2781 62),(R Z4032 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5850,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1950,Z7612,Z1950,Z1950⟩,(R u121 Z2961 121),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4576,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z6082,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),Z7802,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z294,(R Z4809 u76 76),Z294,Z294⟩,⟨(R u71 Z1161 71),Z6795,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2245,Z3472⟩,⟨⟨Z458,Z5052,Z458,Z458⟩,⟨(R u28 (R u20 Z1408 20) 28),Z7029,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,Z2620,Z3863⟩,⟨⟨Z683,Z5544,Z683,Z683⟩,⟨Z1779,Z7380,Z1779,Z1779⟩,Z2854,Z4106⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4651 u50 50) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6521,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u100 Z2068 100),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4873 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1222 96),Z6827,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u100 Z2282 100),Z3645⟩,⟨⟨Z514,Z5320,Z514,Z514⟩,⟨(R (R Z1497 u94 94) u125 125),Z7169,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2666,Z3886⟩,⟨⟨(R u71 Z736 71),(R (R Z5741 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1859 100),Z7443,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2899 u64 64),Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4683 u50 50) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,Z6718,Z1070,Z1070⟩,(R u121 (R u109 Z2121 109) 121),Z3319⟩,⟨⟨(R u7 Z344 7),Z4942,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z6895,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2401,Z3710⟩,⟨⟨(R u28 Z554 28),(R (R Z5376 u50 50) u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1584 96),Z7246,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R Z2745 u61 61),(R Z4010 u76 76)⟩,⟨⟨(R u96 Z787 96),Z5800,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u109 Z1905 109),Z7509,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u57 Z2940 57),Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4745 u50 50) u76 76) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z6760,Z1114,Z1114⟩,Z2191,Z3405⟩,⟨⟨(R u1 Z401 1),Z4977,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1381,Z6955,Z1381,Z1381⟩,Z2487,Z3803⟩,⟨⟨(R u109 Z638 109),Z5454,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1694 65),Z7287,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2800 126),(R Z4042 u76 76)⟩,⟨⟨Z864,(R (R Z5857 u50 50) u114 114),Z864,Z864⟩,⟨(R Z1971 u110 110),Z7625,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u62 (R u57 Z2966 57) 62),Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4598 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z6134,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2021 71),Z7825,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3071⟩,⟨⟨Z298,(R (R (R Z4853 u50 50) u76 76) u114 114),Z298,Z298⟩,⟨(R u71 Z1169 71),Z6806,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2252,Z3534⟩,⟨⟨Z476,(R (R Z5216 u50 50) u114 114),Z476,Z476⟩,⟨Z1447,Z7047,Z1447,Z1447⟩,Z2638,Z3874⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5574 u50 50) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1794 100),Z7387,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2872 u127 127),Z4116⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4659,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,Z6633,Z1027,Z1027⟩,Z2072,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z331 71),(R Z4885 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),Z6850,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u109 Z2339 109),Z3665⟩,⟨⟨Z538,Z5330,Z538,Z538⟩,⟨(R u62 Z1509 62),Z7198,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u20 Z2684 20),Z3959⟩,⟨⟨(R u71 Z745 71),Z5757,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1864 100),Z7481,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2907,Z4276⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z6731,Z1075,Z1075⟩,(R u121 (R u109 Z2128 109) 121),Z3351⟩,⟨⟨(R u71 Z364 71),Z4950,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),Z6915,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u109 Z2431 109),Z3719⟩,⟨⟨(R u28 Z560 28),(R (R Z5384 u50 50) u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1641 96),Z7264,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R Z2766 u125 125),(R Z4015 u76 76)⟩,⟨⟨(R u96 Z804 96),(R (R Z5805 u50 50) u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1924,Z7576,Z1924,Z1924⟩,(R (R u57 Z2948 57) u61 61),Z4335⟩⟩,⟨⟨⟨Z263,(R (R (R Z4778 u50 50) u76 76) u114 114),Z263,Z263⟩,⟨(R Z1124 u94 94),Z6764,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2210,Z3425⟩,⟨⟨(R u65 Z421 65),Z5012,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z6977,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2504 u110 110),Z3823⟩,⟨⟨Z652,Z5468,Z652,Z652⟩,⟨(R u65 Z1703 65),Z7292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2813 126),Z4058⟩,⟨⟨(R Z911 u84 84),Z5958,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1976 u110 110),Z7632,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R u121 Z2997 121) 126),Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4607,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6150,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2044,(R Z3119 u92 92)⟩,⟨⟨(R u71 Z318 71),(R Z4863 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z6812,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2261,Z3594⟩,⟨⟨(R Z487 u76 76),(R (R Z5271 u50 50) u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1470 u61 61),Z7055,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2655,Z3878⟩,⟨⟨(R u7 Z710 7),(R (R Z5711 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1848 100),Z7398,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2877 u127 127),Z4216⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,Z6661,Z1047,Z1047⟩,Z2080,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4890 u50 50) u76 76) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z6866,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3677⟩,⟨⟨(R Z544 u76 76),Z5338,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1520 62),Z7213,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u100 Z2709 100),(R Z3984 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z5774 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1868 100),Z7488,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2921,(R (R Z4289 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4710,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1082,Z6735,Z1082,Z1082⟩,Z2162,Z3376⟩,⟨⟨(R u71 Z368 71),(R (R Z4960 u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1339 u94 94),Z6926,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2454,Z3760⟩,⟨⟨(R u28 Z565 28),Z5401,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7273,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R Z2771 u125 125),(R (R (R Z4026 u50 50) u76 76) u114 114)⟩,⟨⟨(R u65 Z845 65),Z5843,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z7601,Z1937,Z1937⟩,(R u121 Z2953 121),(R (R Z4347 u50 50) u114 114)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4793 u50 50) u76 76) u114 114),Z270,Z270⟩,⟨(R u7 Z1132 7),Z6776,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2222,Z3451⟩,⟨⟨(R u65 Z428 65),Z5018,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),Z6987,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2544 121),Z3830⟩,⟨⟨Z663,Z5491,Z663,Z663⟩,⟨(R (R Z1733 u36 36) u50 50),Z7308,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,Z2826,Z4063⟩,⟨⟨(R Z915 u114 114),Z6017,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1986 7),Z7683,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57),(R (R Z4531 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,Z6066,Z961,Z961⟩,⟨(R u71 Z2007 71),Z7721,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z290,(R Z4806 u76 76),Z290,Z290⟩,⟨(R u7 Z1146 7),Z6791,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2241,Z3469⟩,⟨⟨Z452,(R (R Z5043 u50 50) u114 114),Z452,Z452⟩,⟨(R u28 (R u20 Z1402 20) 28),Z7025,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,(R Z2556 u114 114),Z3859⟩,⟨⟨Z678,Z5501,Z678,Z678⟩,⟨(R u100 Z1753 100),Z7341,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2836 63),Z4094⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z6329,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u100 Z2061 100),(R u62 Z3191 62)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4870 u50 50) u76 76) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1210 96),Z6817,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u100 Z2276 100),Z3633⟩,⟨⟨(R Z492 u76 76),(R (R Z5300 u50 50) u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1490,Z7112,Z1490,Z1490⟩,Z2663,Z3883⟩,⟨⟨(R u7 Z722 7),(R (R Z5738 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1856 100),Z7438,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2888,Z4236⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4680 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,Z6715,Z1058,Z1058⟩,(R u121 (R u109 Z2115 109) 121),(R u126 Z3304 126)⟩,⟨⟨(R u7 Z341 7),Z4933,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z6883,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 Z2365 62),Z3696⟩,⟨⟨Z551,Z5371,Z551,Z551⟩,⟨(R u96 Z1580 96),Z7229,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2741 u61 61),(R Z3995 u76 76)⟩,⟨⟨(R Z779 u32 32),Z5780,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1897 u45 45),Z7506,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2929,Z4299⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4740 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z6751,Z1105,Z1105⟩,(R Z2187 u110 110),Z3386⟩,⟨⟨(R u1 Z389 1),(R (R Z4973 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1349 28),Z6944,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2477 u64 64),Z3787⟩,⟨⟨(R u109 Z629 109),Z5413,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1672 1),Z7281,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2786 62),(R Z4035 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5853 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,Z7615,Z1951,Z1951⟩,(R u121 Z2962 121),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z6089,Z969,Z969⟩,⟨(R u71 Z2016 71),Z7807,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z295,(R Z4810 u76 76),Z295,Z295⟩,⟨(R u71 Z1163 71),Z6800,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2246,Z3519⟩,⟨⟨Z459,(R (R Z5202 u50 50) u114 114),Z459,Z459⟩,⟨(R u28 (R u20 Z1409 20) 28),Z7038,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2623,Z3866⟩,⟨⟨Z689,(R (R Z5545 u50 50) u114 114),Z689,Z689⟩,⟨(R Z1787 u36 36),Z7381,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2858,Z4107⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),Z6526,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u100 Z2069 100),(R u126 Z3200 126)⟩,⟨⟨(R u71 Z328 71),(R Z4874 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1223 96),Z6833,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u100 Z2285 100),Z3647⟩,⟨⟨Z515,(R (R Z5321 u50 50) u114 114),Z515,Z515⟩,⟨(R (R Z1498 u94 94) u125 125),Z7183,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2671,Z3899⟩,⟨⟨(R u71 Z739 71),Z5748,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1860 100),Z7472,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2900 u64 64),Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4686 u50 50) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,Z6719,Z1072,Z1072⟩,(R u121 Z2123 121),Z3326⟩,⟨⟨(R u71 Z361 71),Z4945,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z6909,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 Z2407 63),Z3713⟩,⟨⟨Z555,Z5378,Z555,Z555⟩,⟨(R u96 Z1585 96),Z7261,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2746,(R Z4011 u76 76)⟩,⟨⟨(R u96 Z794 96),(R (R Z5802 u50 50) u114 114),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u109 Z1908 109),Z7516,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u57 Z2945 57),Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4747 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z6761,Z1115,Z1115⟩,Z2196,Z3413⟩,⟨⟨Z410,Z5005,Z410,Z410⟩,⟨Z1384,Z6965,Z1384,Z1384⟩,Z2489,Z3806⟩,⟨⟨(R u109 Z641 109),(R (R Z5458 u50 50) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1695 65),Z7288,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2806 126),(R Z4044 u76 76)⟩,⟨⟨(R u20 Z875 20),(R (R Z5858 u50 50) u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1972 u110 110),Z7627,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4399 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),Z6138,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2023 71),Z7828,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z302 7),(R Z4859 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z6807,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3550⟩,⟨⟨Z483,(R (R Z5229 u50 50) u114 114),Z483,Z483⟩,⟨Z1459,Z7048,Z1459,Z1459⟩,Z2643,Z3875⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5575 u50 50) u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1799 100),Z7389,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2873 u127 127),Z4190⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4662,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z6641,Z1030,Z1030⟩,(R u100 Z2073 100),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z332 71),(R Z4886 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z6854,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3670⟩,⟨⟨(R Z540 u76 76),Z5333,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1510 62),Z7199,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2697,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z746 71),Z5759,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1865 100),Z7482,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2908,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z6732,Z1076,Z1076⟩,Z2136,Z3353⟩,⟨⟨(R u71 Z365 71),Z4952,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1322,Z6919,Z1322,Z1322⟩,Z2432,Z3722⟩,⟨⟨Z561,(R (R Z5397 u50 50) u114 114),Z561,Z561⟩,⟨(R u96 Z1642 96),Z7266,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R Z2767 u125 125),(R Z4016 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z5839 u50 50) u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1925,Z7582,Z1925,Z1925⟩,(R u121 Z2949 121),Z4342⟩⟩,⟨⟨⟨Z265,(R Z4780 u76 76),Z265,Z265⟩,⟨(R Z1126 u94 94),Z6766,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2212,Z3427⟩,⟨⟨(R u65 Z422 65),Z5014,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z6978,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2506 u110 110),Z3826⟩,⟨⟨Z653,(R (R Z5475 u50 50) u114 114),Z653,Z653⟩,⟨(R u65 Z1704 65),Z7294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),Z4059⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z5962,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1977,Z7639,Z1977,Z1977⟩,(R u126 (R u121 Z2998 121) 126),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4608,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z6158,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R Z2052 u36 36),(R Z3120 u92 92)⟩,⟨⟨(R u71 Z319 71),(R Z4864 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,Z6813,Z1177,Z1177⟩,(R u100 Z2270 100),Z3596⟩,⟨⟨(R Z488 u76 76),(R (R Z5279 u50 50) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1472 u61 61),Z7069,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2657,Z3879⟩,⟨⟨(R u7 Z713 7),Z5715,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1850 100),Z7399,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2878,Z4220⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1050,Z6677,Z1050,Z1050⟩,Z2083,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4891 u50 50) u76 76) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z6868,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R u109 Z2347 109) u125 125),Z3679⟩,⟨⟨Z547,Z5363,Z547,Z547⟩,⟨Z1553,Z7223,Z1553,Z1553⟩,(R (R Z2714 u84 84) u114 114),(R Z3986 u76 76)⟩,⟨⟨Z758,(R (R Z5775 u50 50) u114 114),Z758,Z758⟩,⟨(R u100 Z1869 100),Z7490,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2925,(R (R Z4290 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4711,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,Z6737,Z1088,Z1088⟩,Z2166,Z3380⟩,⟨⟨(R u71 Z369 71),Z4962,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6931,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2459,Z3761⟩,⟨⟨(R u28 Z566 28),(R (R Z5403 u50 50) u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z7275,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2772,(R (R (R Z4027 u50 50) u76 76) u114 114)⟩,⟨⟨(R u65 Z847 65),Z5844,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1945,Z7602,Z1945,Z1945⟩,(R u121 Z2955 121),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨Z286,(R Z4795 u76 76),Z286,Z286⟩,⟨(R u7 Z1137 7),Z6779,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2236,Z3454⟩,⟨⟨(R u65 Z430 65),Z5019,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z6988,Z1393,Z1393⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨Z674,(R (R Z5494 u50 50) u114 114),Z674,Z674⟩,⟨(R (R Z1735 u36 36) u50 50),Z7330,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u63 Z2827 63),Z4067⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z6022,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u7 Z1987 7),Z7703,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z6074,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),Z7728,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z292,(R (R (R Z4807 u50 50) u76 76) u114 114),Z292,Z292⟩,⟨(R u7 Z1149 7),Z6793,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2242,Z3470⟩,⟨⟨Z453,(R (R Z5044 u50 50) u114 114),Z453,Z453⟩,⟨(R u28 (R u20 Z1403 20) 28),Z7026,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,Z2613,Z3860⟩,⟨⟨Z679,Z5532,Z679,Z679⟩,⟨(R Z1763 u114 114),Z7348,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u63 Z2842 63),(R (R Z4098 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z6337,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u100 Z2062 100),(R u62 Z3192 62)⟩,⟨⟨(R u71 Z325 71),(R Z4871 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,Z6818,Z1212,Z1212⟩,(R u100 Z2279 100),Z3635⟩,⟨⟨Z493,(R (R Z5301 u50 50) u114 114),Z493,Z493⟩,⟨(R (R Z1495 u94 94) u125 125),Z7114,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2664,Z3884⟩,⟨⟨(R u7 Z725 7),(R (R Z5739 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1857 100),Z7439,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2890,Z4239⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4681 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1060,Z6716,Z1060,Z1060⟩,(R u121 Z2117 121),(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u7 Z342 7),Z4935,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z6888,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2367 62),Z3707⟩,⟨⟨(R u28 Z552 28),Z5373,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1581 96),Z7234,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2743 u61 61),(R Z3996 u76 76)⟩,⟨⟨Z780,Z5783,Z780,Z780⟩,⟨(R u109 Z1899 109),Z7507,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2930,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,Z6757,Z1109,Z1109⟩,(R Z2188 u110 110),Z3388⟩,⟨⟨(R u1 Z392 1),Z4975,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z6947,Z1358,Z1358⟩,(R Z2478 u64 64),Z3789⟩,⟨⟨(R u109 Z632 109),Z5415,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1675 1),Z7284,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 Z2787 62),(R Z4036 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5854 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,Z7621,Z1954,Z1954⟩,(R u121 Z2963 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),Z6090,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z7818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z296,(R Z4819 u76 76),Z296,Z296⟩,⟨(R u71 Z1165 71),Z6801,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2248,Z3524⟩,⟨⟨Z461,Z5204,Z461,Z461⟩,⟨(R u28 Z1410 28),Z7040,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2632,Z3868⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5548,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1788 u36 36),Z7382,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2863,Z4108⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6581,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,Z2070,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4883 u50 50) u76 76) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z6835,Z1224,Z1224⟩,(R Z2291 u76 76),Z3651⟩,⟨⟨Z519,Z5323,Z519,Z519⟩,⟨(R Z1499 u125 125),Z7186,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u20 Z2673 20),Z3911⟩,⟨⟨(R u71 Z740 71),Z5754,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1861 100),Z7473,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R Z2902 u64 64),Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4687 u50 50) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,Z6720,Z1073,Z1073⟩,(R u121 Z2125 121),Z3335⟩,⟨⟨(R u71 Z362 71),(R (R Z4946 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,Z6911,Z1288,Z1288⟩,(R u109 Z2428 109),Z3716⟩,⟨⟨(R u28 Z556 28),Z5379,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1605 u127 127),Z7262,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2755,(R Z4012 u76 76)⟩,⟨⟨(R u96 Z798 96),(R (R Z5803 u50 50) u114 114),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u109 Z1914 109),Z7518,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z2946 57),Z4331⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z6762,Z1118,Z1118⟩,Z2198,Z3415⟩,⟨⟨(R u65 Z415 65),(R (R Z5006 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z6969,Z1385,Z1385⟩,(R Z2501 u110 110),Z3808⟩,⟨⟨(R u109 Z644 109),Z5462,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),Z7289,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2807 126),Z4055⟩,⟨⟨Z895,(R (R Z5860 u50 50) u114 114),Z895,Z895⟩,⟨(R Z1974 u110 110),Z7628,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4400 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z6142,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2024,Z7844,Z2024,Z2024⟩,Z3105⟩,⟨⟨(R u7 Z308 7),(R Z4861 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z6809,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2255,Z3589⟩,⟨⟨Z485,(R (R Z5262 u50 50) u114 114),Z485,Z485⟩,⟨Z1461,Z7049,Z1461,Z1461⟩,Z2644,Z3876⟩,⟨⟨Z705,Z5581,Z705,Z705⟩,⟨Z1817,Z7390,Z1817,Z1817⟩,(R Z2875 u127 127),Z4192⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z6649,Z1032,Z1032⟩,(R u100 Z2074 100),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4887 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z6855,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3671⟩,⟨⟨(R Z541 u76 76),(R (R Z5334 u50 50) u114 114),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1518 62),Z7200,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u100 Z2698 100),(R Z3975 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5768 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1866 100),Z7483,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2916,Z4280⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4700,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6733,Z1077,Z1077⟩,Z2157,Z3372⟩,⟨⟨(R u71 Z366 71),Z4955,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6920,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u109 Z2438 109),Z3756⟩,⟨⟨(R u28 Z563 28),Z5399,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 Z1652 96),Z7267,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2769 u125 125),(R Z4022 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5840 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7584,Z1928,Z1928⟩,(R u121 Z2951 121),Z4343⟩⟩,⟨⟨⟨Z267,(R Z4789 u76 76),Z267,Z267⟩,⟨(R Z1128 u94 94),Z6767,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2215,Z3430⟩,⟨⟨(R u65 Z424 65),(R (R Z5015 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),Z6979,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2507,Z3827⟩,⟨⟨Z654,(R (R Z5488 u50 50) u114 114),Z654,Z654⟩,⟨Z1712,Z7305,Z1712,Z1712⟩,(R Z2821 u114 114),Z4060⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5978,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1981 7),Z7673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),Z6166,(R u20 Z980 20),(R u20 Z980 20)⟩,(R Z2053 u36 36),(R Z3121 u92 92)⟩,⟨⟨(R u71 Z320 71),(R Z4865 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z6814,Z1182,Z1182⟩,Z2271,Z3611⟩,⟨⟨(R Z489 u76 76),(R (R Z5292 u50 50) u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1473 u61 61),Z7082,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2660,Z3880⟩,⟨⟨(R u7 Z714 7),(R (R Z5719 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1851 100),Z7421,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2879,(R (R Z4230 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4675 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,Z6685,Z1051,Z1051⟩,(R u57 Z2086 57),(R u126 Z3301 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4892 u50 50) u76 76) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z6872,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 Z2360 62),Z3689⟩,⟨⟨Z548,Z5366,Z548,Z548⟩,⟨(R u63 Z1566 63),Z7224,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2719,(R Z3988 u76 76)⟩,⟨⟨Z762,(R (R Z5776 u50 50) u114 114),Z762,Z762⟩,⟨(R u100 Z1870 100),Z7495,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2926,(R (R Z4291 u50 50) u114 114)⟩⟩,⟨⟨⟨Z194,Z4715,Z194,Z194⟩,⟨Z1100,Z6741,Z1100,Z1100⟩,Z2177,Z3382⟩,⟨⟨(R u71 Z370 71),Z4964,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z6933,Z1341,Z1341⟩,Z2463,Z3762⟩,⟨⟨Z599,(R (R Z5404 u50 50) u114 114),Z599,Z599⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7276,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u62 Z2774 62),(R (R (R Z4028 u50 50) u76 76) u114 114)⟩,⟨⟨(R u65 Z849 65),Z5847,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1948,Z7603,Z1948,Z1948⟩,(R u121 Z2956 121),Z4352⟩⟩,⟨⟨⟨Z287,(R Z4797 u76 76),Z287,Z287⟩,⟨(R u7 Z1139 7),Z6780,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2237,Z3455⟩,⟨⟨(R u65 Z431 65),(R (R Z5036 u50 50) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7017,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R u121 Z2548 121),Z3837⟩,⟨⟨Z675,(R (R Z5495 u50 50) u114 114),Z675,Z675⟩,⟨(R u100 Z1740 100),Z7332,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u63 Z2830 63),Z4082⟩,⟨⟨Z917,Z6030,Z917,Z917⟩,⟨(R u7 Z1990 7),Z7707,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3029 57) 63),Z4556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18196 ok18196)
