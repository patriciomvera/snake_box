import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886040616) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 1035940074951065676) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 963886876543598676) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138928) (lf 891800692518862880) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1155211) (lf 12483387512) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 1008922871206674472) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 1103472078591655956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 8560289168072744091736) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 123155772080152) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 963872587053187126) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070927) (lf 1103509465611436106) (lf 14967070927) (lf 14967070927)) (lf 3350935)) (node (node (lf 120407194820755) (lf 1026940568519524376) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768159698950) (lf 117660227403862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 828744804740546580) (lf 131407143526599) (lf 131407143526599)) (lf 3244399))) (node (node (node (lf 1597573) (lf 9329115176) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 1035951070067343456) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430150867) (lf 8412724221582542372950) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 1071957877390688292) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 954875280248963148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 1080990361923141672) (lf 11879702699) (lf 11879702699)) (node (lf 15101272279) (lf 1103492969715548186) (lf 15101272279) (lf 15101272279)) (lf 3260687)) (node (node (lf 10182981044251920580612) (lf 7113867288) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550758555) (lf 105565331062838) (lf 12550758555) (lf 12550758555)) (node (lf 123709890961569) (lf 828744803935240200) (lf 123709890961569) (lf 123709890961569)) (lf 3178833)) (node (node (lf 990879889489084564) (lf 12483526696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1908873) (lf 131953878499434) (lf 1908873) (lf 1908873)) (node (lf 57731273498665) (lf 7969732111551181389844) (lf 57731273498665) (lf 57731273498665)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 102266796335158) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 102266795638824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186922882998292) (lf 8855473108646722584676) (lf 186922882998292) (lf 186922882998292)) (node (lf 8121147495) (lf 972878685991010346) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 116557561659476) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795094032) (lf 131953878990960) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999920078253867162) (lf 1103475378334548006) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 12886425624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864793395251757214) (lf 1026920778652483638) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1876069) (lf 891813890416492552) (lf 1876069) (lf 1876069)) (lf 3342681)) (node (node (lf 1302683) (lf 11544002666) (lf 1302683) (lf 1302683)) (node (lf 927853687049044106) (lf 117660629942358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630363545429098538) (lf 828747003898052630) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064618266648))) (node (node (node (lf 1237127) (lf 116560715931732) (lf 1237127) (lf 1237127)) (node (lf 1342097980609806346) (lf 12483117096) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 122610110881991) (lf 1103503963624030216) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007261) (lf 972888582535184458) (lf 2007261) (lf 2007261))) (node (node (lf 3288473613) (lf 123153356161035) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 116559776137300) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1103500667773452336) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 48930482233367) (lf 12885884952) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 981896881435787340) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 123708011454621) (lf 119859250954330) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906480269) (lf 1080989267780304996) (lf 15906480269) (lf 15906480269)) (node (lf 110620845065368920025317422) (lf 8560181045397803286550) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 100066028216374)))) (node (node (node (node (lf 548869) (lf 116557561364520) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1035944472997576788) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192783) (lf 8486511196778003169364) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 8560262115688654241824) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155085) (lf 125357211574372) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 116556286296104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603545) (lf 1103490770289606676) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 10403094675) (lf 131951865233432) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1035930181091246134) (lf 100617327796375) (lf 100617327796375)) (node (lf 8265145767599913156766) (lf 134705744511056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 123152416636952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15503843527) (lf 1080983769819512922) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 6051225691885624573972) (lf 135805726941351) (lf 135805726941351)) (lf 3408241))) (node (node (node (lf 1204363) (lf 12886310923) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 125354795532388) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698602707) (lf 8486529212276024311894) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8781695104366632828964) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 112157300195339) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 102266796605494) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905995) (lf 134700912476192) (lf 52232909905995) (lf 52232909905995)) (lf 3227925)) (node (node (lf 954848892909928580) (lf 12886310936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953542815) (lf 8412679167994082541622) (lf 12953542815) (lf 12953542815)) (node (lf 123709958062240) (lf 6125057697579801018376) (lf 123709958062240) (lf 123709958062240)) (lf 3293521)) (node (node (lf 1302559) (lf 123155772080168) (lf 1302559) (lf 1302559)) (node (lf 50033081294923) (lf 112163071918156) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 891813891221798932) (lf 66528037642341) (lf 66528037642341)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 981884783385329718) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1026920777309929512) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406036) (lf 1080990362460094566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 909828291610361904) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 117656804851798) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 117660630483030) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305051) (lf 1103492970520854566) (lf 15101305051) (lf 15101305051)) (lf 3211553)) (node (node (lf 100615985488019) (lf 123157785346072) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288670369) (lf 112163072458828) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542244) (lf 1044936277747367944) (lf 195719848542244) (lf 195719848542244)) (lf 3473755)) (node (node (lf 1826975) (lf 105565331357750) (lf 1826975) (lf 1826975)) (node (lf 1679437) (lf 1026940574693621850) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 828752501456273430) (lf 16175177933) (lf 16175177933)) (lf 12886007832))) (node (node (node (lf 22541666164741) (lf 119859250413579) (lf 22541666164741) (lf 22541666164741)) (node (lf 102816082649251) (lf 116561118134312) (lf 102816082649251) (lf 102816082649251)) (node (lf 135804250415255) (lf 1103466580496564236) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023647) (lf 127555697705040) (lf 2023647) (lf 2023647))) (node (node (lf 5435957257) (lf 1080989264223535204) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 117659287879766) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913153249393756454942) (lf 134703463465030) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326251)) (node (node (lf 48929945329673) (lf 963886874261880856) (lf 48929945329673) (lf 48929945329673)) (node (lf 1745101) (lf 981901279482298452) (lf 1745101) (lf 1745101)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 1008911880453079196) (lf 12483526762) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436465223) (lf 126456723079270) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 720660608143589402) (lf 132507192058031) (lf 132507192058031)) (lf 116558702665812)))) (node (node (node (node (lf 286739) (lf 125353386082344) (lf 286739) (lf 286739)) (node (lf 10773348921001831055364) (lf 1008923974744932438) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12396716465226540220432) (lf 8855464092651374805076) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507124990128) (lf 8781397866791225835556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1207006482650996746) (lf 126456722931723) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1062946280693858444) (lf 117655797940264) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769429) (lf 1103512760522489876) (lf 66526963769429) (lf 66526963769429)) (lf 3178765)) (node (node (lf 12013723795) (lf 12885229592) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 954868686333313078) (lf 12886417590) (lf 12886417590)) (node (lf 53332689952801) (lf 1103512766159634536) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 88521223397517) (lf 1080989262411497496) (lf 88521223397517) (lf 88521223397517)) (node (lf 1777863) (lf 1080987068354396256) (lf 1777863) (lf 1777863)) (node (lf 9076870068535266394278) (lf 720657309608706068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091))) (node (node (node (lf 1597603) (lf 125355869397092) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 12483657768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698569875) (lf 1080981566367072342) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 963886877550231636) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 112162669690956) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 1103478676735262756) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227927)) (node (node (lf 116558702747780) (lf 125355869110296) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581215) (lf 963870383869182006) (lf 1581215) (lf 1581215)) (node (lf 7181475939) (lf 8560027915313891016712) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 2080595991) (lf 12483657884) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 1026937276158738516) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044840) (lf 999900282278887444) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3383707))) (node (node (node (lf 1220741) (lf 1035927978913873974) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 12886425640) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106488855) (lf 1103473177297993736) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7969903263730184568880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695879) (lf 119856096542810) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 126456723505254) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305045) (lf 1103512761730449446) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 963857191810515078) (lf 112163071557656) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5570617411) (lf 123158188736608) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 5534689831825006821388) (lf 15369789605) (lf 15369789605)) (lf 3244383)) (node (node (lf 10625756950164884619280) (lf 1008906382558887990) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 182524098199564) (lf 119859653312602) (lf 182524098199564) (lf 182524098199564)) (node (lf 15906480301) (lf 8560054944608236683286) (lf 15906480301) (lf 15906480301)) (lf 119855827861528))) (node (node (node (lf 9740061023700435124228) (lf 125356808953956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 125357211287592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 135804653068487) (lf 134702523580428) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 1044957171689521246) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 10469310488) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 123156846018656) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 134705074077790) (lf 123710025195727) (lf 123710025195727)) (lf 3309873)) (node (node (lf 1269787) (lf 1080980466318344216) (lf 1269787) (lf 1269787)) (node (lf 1876101) (lf 116560715661396) (lf 1876101) (lf 1876101)) (node (lf 128108608643271) (lf 8559964867118130970636) (lf 128108608643271) (lf 128108608643271)) (lf 3457383)) (node (node (lf 1335331) (lf 117660630351958) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 963882478497087564) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 999900282681540634) (lf 16040911023) (lf 16040911023)) (lf 10469851147)))) (node (node (node (node (lf 1106053) (lf 9329000488) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 1026940572277702746) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839167571) (lf 1080980466855444564) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 891813892295540772) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 131954281373808) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 123153356161064) (lf 7449485359) (lf 7449485359)) (node (lf 12691792317210438565912) (lf 1103500666028621846) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326221)) (node (node (lf 7748434236364146507923) (lf 119852807553048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1026926280371372086) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457250336) (lf 6051198663690790535176) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391821)) (node (node (lf 88521223348365) (lf 8053932056) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564253833) (lf 1080989267377651812) (lf 14564253833) (lf 14564253833)) (node (lf 9076870067985174806694) (lf 828752501322055700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315))) (node (node (node (lf 1409359877) (lf 131952939196528) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 125355869110312) (lf 127005875298467) (lf 127005875298467)) (node (lf 186922882998354) (lf 8855464099248444571744) (lf 186922882998354) (lf 186922882998354)) (node (lf 1108019663920054450) (lf 999900283486847014) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647215) (lf 1026937272601968724) (lf 647215) (lf 647215)) (node (lf 62125695639569) (lf 123157785968736) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610245066955) (lf 1103500666968145956) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 47830836387863) (lf 105565330522136) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532079) (lf 1008906380142968886) (lf 1532079) (lf 1532079)) (node (lf 15369789603) (lf 8560036922513145774088) (lf 15369789603) (lf 15369789603)) (lf 3359063)) (node (node (lf 10805829783) (lf 119858311430234) (lf 10805829783) (lf 10805829783)) (node (lf 113813212455107) (lf 116561118429268) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175145189) (lf 909808493958610964) (lf 16175145189) (lf 16175145189)) (lf 10470121496))) (node (node (node (lf 188423) (lf 12886425611) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 119859250413608) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038939215151126) (lf 1103490769484300296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161192) (lf 999907981276201030) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7600842271574581133446) (lf 123152416636939) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 112161729740876) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832803997) (lf 134702523875376) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 18143619768341) (lf 125357211287576) (lf 18143619768341) (lf 18143619768341)) (node (lf 1728707) (lf 131954281758832) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 6124985642184786214924) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 123705863954589) (lf 12886425756) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758980237) (lf 1080987068757049440) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929871) (lf 101165136740374) (lf 62129856929871) (lf 62129856929871)) (lf 10470088744))) (node (node (node (lf 106507) (lf 12483117067) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 12885884968) (lf 130304007577771) (lf 130304007577771)) (node (lf 8191327264458147414166) (lf 1103509461450686476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 1044946171204337738) (lf 3260675) (lf 3260675))) (node (node (lf 11879456905) (lf 112160655638552) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 11543707754) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321375) (lf 1103503967784779846) (lf 15101321375) (lf 15101321375)) (lf 3506485)) (node (node (lf 120407194837147) (lf 1035945568885194776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 1008923976758198358) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 972878683977744396) (lf 131407277777063) (lf 131407277777063)) (lf 3441003)) (node (node (lf 11208532131) (lf 126456723374182) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 1080976068808933452) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 909828290536620064) (lf 62129856913457) (lf 62129856913457)) (lf 11543052299))))) (node (node (node (node (node (lf 90117) (lf 112159246352424) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 112160655884364) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 8412697198885266473044) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792661942320) (lf 8560181050895361425440) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1269899) (lf 117660630179926) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 1026937269984591912) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1103473178103300116) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 1812111379) (lf 125354795368472) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 981886985562701878) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070879) (lf 1103512764146368586) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 120409073901723) (lf 119854821228568) (lf 120409073901723) (lf 120409073901723)) (node (lf 14430036163) (lf 1008926175781453914) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 675621313334919188) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 1204359) (lf 100067101958198) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 123155772162144) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 1008923971389489238) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 7969885242734605287460) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046280383705464964) (lf 981896878281670732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 126451891093544) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 1103472079396962336) (lf 15101272277) (lf 15101272277)) (lf 3293455)) (node (node (lf 117108525670547) (lf 131948911853592) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816283967642) (lf 918834387595395126) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709958095064) (lf 7969669054559328321544) (lf 123709958095064) (lf 123709958095064)) (lf 3211601)) (node (node (lf 990879889489084556) (lf 12886179880) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638143113) (lf 12483231850) (lf 15638143113) (lf 15638143113)) (node (lf 66528037642343) (lf 8191093040436098662420) (lf 66528037642343) (lf 66528037642343)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 105565331185718) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 105565330522152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530389) (lf 1035953266674679908) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 1044936280029069354) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 1008923973335646294) (lf 1433745) (lf 1433745)) (node (lf 1369155862660448272) (lf 12483657848) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 999920078253801626) (lf 1103478676869480486) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083)) (node (node (lf 84023517546404981246148614) (lf 112162668904472) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526449) (lf 8855473083357955145782) (lf 12953526449) (lf 12953526449)) (node (lf 195720049893474) (lf 909828288926007304) (lf 195720049893474) (lf 195720049893474)) (lf 3359067)) (node (node (lf 14966579355) (lf 131952939335792) (lf 14966579355) (lf 14966579355)) (node (lf 981897982156300426) (lf 1080981571198910550) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630363545428901930) (lf 8559982887014198624278) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12483354648))) (node (node (node (lf 1368199) (lf 117660227526742) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 131953878499368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122610110881943) (lf 1103509461182251016) (lf 122610110881943) (lf 122610110881943)) (node (lf 1941725) (lf 999910180299456586) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 123154631426144) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 116559776251988) (lf 12282388627) (lf 12282388627)) (node (lf 53332690001951) (lf 1103503966308384816) (lf 53332690001951) (lf 53332690001951)) (lf 3195179)) (node (node (lf 48929945346057) (lf 1026932871938015256) (lf 48929945346057) (lf 48929945346057)) (node (lf 1745091) (lf 1026932877709574220) (lf 1745091) (lf 1745091)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 123708011454609) (lf 123157785837664) (lf 123708011454609) (lf 123708011454609)) (node (lf 1062970472097464460) (lf 125357211451492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143398363182) (lf 8560199059796312801302) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 12483526667)))) (node (node (node (node (lf 155659) (lf 117656804573224) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 116558702395476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192781) (lf 8855446078252865290324) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 6494001601647080685604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1206973497100812292) (lf 125357211287563) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062946280693907620) (lf 981902372551442472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769431) (lf 134700107169812) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 12013707411) (lf 10469965848) (lf 12013707411) (lf 12013707411)) (node (lf 12282290327) (lf 102266796064822) (lf 12282290327) (lf 12282290327)) (node (lf 1843297) (lf 134706147213392) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 8043618172539944263818) (lf 1080987063388209176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15503909063) (lf 119859250659418) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 828747003763834900) (lf 131407143297191) (lf 131407143297191)) (lf 3441009))) (node (node (node (lf 1335435) (lf 112161729380363) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 126454307160166) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134467) (lf 8855464093750886432854) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 1080976068271767563) (lf 385041) (lf 385041)) (node (lf 1433771) (lf 105565331488822) (lf 1433771) (lf 1433771)) (node (lf 52232909840411) (lf 1103500666699710496) (lf 52232909840411) (lf 52232909840411)) (lf 3326229)) (node (node (lf 116558702747794) (lf 116559775957016) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581243) (lf 8486466144289054965814) (lf 1581243) (lf 1581243)) (node (lf 123709823844512) (lf 6493992579054663139336) (lf 123709823844512) (lf 123709823844512)) (lf 3342673)) (node (node (lf 2214846491) (lf 126454307012648) (lf 2214846491) (lf 2214846491)) (node (lf 58829174317131) (lf 963886881375436884) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454227497) (lf 909828289731313684) (lf 62129454227497) (lf 62129454227497)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 981884783653765174) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 1035927976698888232) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 131949449314410) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 972878686393663536) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 1008926172358901850) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 119859653738586) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853205) (lf 134701315129382) (lf 14832853205) (lf 14832853205)) (lf 3244321)) (node (node (lf 118208171532435) (lf 125356808634392) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115221553312) (lf 116561118969940) (lf 106115221553312) (lf 106115221553312)) (node (lf 195720049893412) (lf 8191246156226359771144) (lf 195720049893412) (lf 195720049893412)) (lf 3490139)) (node (node (lf 1318945) (lf 918834390011314230) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1035947773948379226) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 828753600967917590) (lf 16175177901) (lf 16175177901)) (lf 12885098507))) (node (node (node (lf 22541666230281) (lf 119859250815066) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 117660629778472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609976631495) (lf 1103469879031496716) (lf 122609976631495) (lf 122609976631495)) (node (lf 1958111) (lf 999917876880851032) (lf 1958111) (lf 1958111))) (node (node (lf 3288604689) (lf 131948912394251) (lf 3288604689) (lf 3288604689)) (node (lf 3422855189) (lf 1026940573351444570) (lf 3422855189) (lf 3422855189)) (node (lf 12913153249393488019486) (lf 134703731900490) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178801)) (node (node (lf 48930482233353) (lf 1008922871206674456) (lf 48930482233353) (lf 48930482233353)) (node (lf 1876173) (lf 1008922877246570580) (lf 1876173) (lf 1876173)) (node (lf 108203214782563847118798918) (lf 8559955859918876213260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)) (node (node (lf 8265006124671624773776) (lf 131953878859888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6376005711) (lf 12885885034) (lf 6376005711) (lf 6376005711)) (node (lf 16175194319) (lf 828753601236353050) (lf 16175194319) (lf 16175194319)) (lf 117658214260822)))) (node (node (node (node (lf 548883) (lf 126452897726504) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 117658214023254) (lf 125905692565667) (lf 125905692565667)) (node (lf 101553901350691461298487312) (lf 1026937271326900308) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124957360) (lf 828755800930730020) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 95118293082253) (lf 12886007914) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 119853881704488) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 1103469879702585366) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 14161207443) (lf 112155286634520) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 963875885588070454) (lf 12886417590) (lf 12886417590)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 121506840682651) (lf 125352379449368) (lf 121506840682651) (lf 121506840682651)) (node (lf 1908935) (lf 123157785542752) (lf 1908935) (lf 1908935)) (node (lf 8781695141208057757862) (lf 7969714097152671875092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 125355869110283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 12886310952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043744303020015894674) (lf 8486511200076538052698) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795))) (node (node (lf 385031) (lf 1008922873824018516) (lf 385031) (lf 385031)) (node (lf 1958063) (lf 116560716202068) (lf 1958063) (lf 1958063)) (node (lf 1558295504352788506) (lf 134702523777060) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277079)) (node (node (lf 1237015) (lf 126455380754456) (lf 1237015) (lf 1237015)) (node (lf 12550856879) (lf 8265123229802647207990) (lf 12550856879) (lf 12550856879)) (node (lf 7181492323) (lf 8781388844198808289288) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 6375596059) (lf 12886311068) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 1035944475413495892) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404901) (lf 1044936278552674324) (lf 132506789404901) (lf 132506789404901)) (lf 9060024331))) (node (node (node (lf 1351813) (lf 1080963975187660854) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 112162668904488) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232641470535) (lf 1103475376321282056) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 1044931877553176624) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 1026943869403299936) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 12886311018) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 1103478677137915946) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 963870385950048390) (lf 116561118134296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6644359235) (lf 125357211992164) (lf 6644359235) (lf 6644359235)) (node (lf 15906709733) (lf 5682263784414951669772) (lf 15906709733) (lf 15906709733)) (lf 3277151)) (node (node (lf 1297089471455674384) (lf 1035927980323160118) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 182524299550732) (lf 1026943873228505184) (lf 182524299550732) (lf 182524299550732)) (node (lf 1080994217999302828) (lf 8560081966206000955414) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 126452897726488))) (node (node (node (lf 9740061028098951421958) (lf 126456320548966) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 837765199679471754) (lf 126456722931752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609976533143) (lf 1103490769752735756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 1071984267011932264) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 11544002584) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 1080989266438127716) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321435) (lf 134705745166440) (lf 15101321435) (lf 15101321435)) (lf 3326257)) (node (node (lf 1270031589404983306) (lf 116556286296088) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369674957) (lf 1080980471284629588) (lf 15369674957) (lf 15369674957)) (node (lf 128108608643239) (lf 828752500785184780) (lf 128108608643239) (lf 128108608643239)) (lf 3309929)) (node (node (lf 2617548835) (lf 119859653607514) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8486484170782192386124) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 1044936278955327514) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 131951865454704)))) (node (node (node (node (lf 1138821) (lf 131950455947304) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 119857237278810) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 8412697199984778100822) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 909828290805055524) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 12886007928) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 1035953265466703912) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449987498008) (lf 1103509462121775126) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3162383)) (node (node (lf 1220629) (lf 123151745089560) (lf 1220629) (lf 1220629)) (node (lf 1573049) (lf 1035933479626129462) (lf 1573049) (lf 1573049)) (node (lf 1585320401054597152) (lf 828743704423596040) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440973)) (node (node (lf 121506840682637) (lf 131949449314328) (lf 121506840682637) (lf 121506840682637)) (node (lf 15637995657) (lf 125356808798308) (lf 15637995657) (lf 15637995657)) (node (lf 1908841) (lf 7305649324896429572116) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 11543863416) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 126455380754472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531272257522515988) (lf 1026943868396666976) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 1044936279760633894) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842846736) (lf 125356809224292) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610245066907) (lf 1103503965503078436) (lf 122610245066907) (lf 122610245066907)) (lf 3522841)) (node (node (lf 47832447000599) (lf 963870381587218456) (lf 47832447000599) (lf 47832447000599)) (node (lf 1532063) (lf 8486529194683838267446) (lf 1532063) (lf 1532063)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (lf 3178841)) (node (node (lf 1319071) (lf 123156846313568) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 981902379396579414) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582820) (lf 972858889278717972) (lf 131957033582820) (lf 131957033582820)) (lf 2684551175))) (node (node (node (lf 319495) (lf 12886425739) (lf 319495) (lf 319495)) (node (lf 10920940892388331929636) (lf 123157785346088) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 103367511405016791359471638) (lf 1103492968507588616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 1044943977549987910) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 1080987064931844192) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 963886880033259604) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832738461) (lf 1103490772168654896) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 13745439023113) (lf 126456722931736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1859779) (lf 12886425720) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229092) (lf 6272559594774731063308) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440993)) (node (node (lf 123708011454623) (lf 112162669559884) (lf 123708011454623) (lf 123708011454623)) (node (lf 121509793849485) (lf 123158188195936) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897071) (lf 972878684648833046) (lf 62129856897071) (lf 62129856897071)) (lf 10469310475))) (node (node (node (lf 221195) (lf 12483387498) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 112158239719464) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 1103512759985618956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 8560262138778398425162) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 116558702215192) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 131952939040880) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245099727) (lf 1103509465343000646) (lf 122610245099727) (lf 122610245099727)) (lf 3359031)) (node (node (lf 102814874558611) (lf 117654858416152) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027664488512300269574) (lf 1026938375267713110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805324288199) (lf 1044936278015803404) (lf 135805324288199) (lf 135805324288199)) (lf 3457387)) (node (node (lf 11476967587) (lf 12886179946) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 8265105231896812109908) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 972878685319921696) (lf 62129856716849) (lf 62129856716849)) (lf 11543863336))))) (node (node (node (node (node (lf 155653) (lf 112155286634507) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 963886878959517780) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 981901275053113428) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792259289136) (lf 909815091028377632) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1400971) (lf 119859653435482) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1035944469373550632) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 1103478675661520916) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 1812127763) (lf 126454307012632) (lf 1812127763) (lf 1812127763)) (node (lf 12282388647) (lf 1008908583326974006) (lf 12282388647) (lf 12282388647)) (node (lf 14967038159) (lf 134704670638160) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 120409073868947) (lf 1026943867054456856) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503777987) (lf 1026940574290968666) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 7969669061156398088212) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 1335431) (lf 12483657739) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 1080987066341130336) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916739) (lf 8855446079352376918102) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 8560199067492894195748) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 1008918475777507404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450159) (lf 8053932072) (lf 1450159) (lf 1450159)) (node (lf 123159866687700) (lf 1103473178908606496) (lf 123159866687700) (lf 123159866687700)) (lf 3326223)) (node (node (lf 117108525670533) (lf 8053391384) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953542839) (lf 954863184614424630) (lf 12953542839) (lf 12953542839)) (node (lf 1013431976714764448) (lf 828750301493461000) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244369)) (node (node (lf 990878240020267148) (lf 112160655638568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127557845958792) (lf 131953878564976) (lf 127557845958792) (lf 127557845958792)) (node (lf 62129454243881) (lf 828753600833699860) (lf 62129454243881) (lf 62129454243881)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 954863185621057590) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 954863182198259752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916693) (lf 125352379498596) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 1044928579018293290) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 1026938371845161046) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 112163072344140) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 134702523793446) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326235)) (node (node (lf 84023517546408279848181766) (lf 116560715481112) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526433) (lf 1080963973644107830) (lf 12953526433) (lf 12953526433)) (node (lf 1603338648727339044) (lf 972878683709308936) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835)) (node (node (lf 1302679) (lf 11544002680) (lf 1302679) (lf 1302679)) (node (lf 981896882577490058) (lf 117660630057046) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630361895557480490) (lf 828750302432985110) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12483387416))) (node (node (node (lf 1630343) (lf 117660227559510) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 12483231784) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415303) (lf 1103512759717183496) (lf 135804250415303) (lf 135804250415303)) (node (lf 16376496348) (lf 1044946176573243466) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214731785) (lf 125351439925259) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 1008923975818674262) (lf 12550824099) (lf 12550824099)) (node (lf 12913153249393756520526) (lf 1103509463866605616) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3260715)) (node (node (lf 18143619751945) (lf 1035940071326973976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1876163) (lf 112162669264972) (lf 1876163) (lf 1876163)) (node (lf 56631493189671) (lf 666609716033650700) (lf 56631493189671) (lf 56631493189671)) (lf 3391845)) (node (node (lf 864779649745649808) (lf 125356809093220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1695823) (lf 126456722964582) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1044917583902015510) (lf 16175194343) (lf 16175194343)) (lf 12886179975)))) (node (node (node (node (lf 286731) (lf 119855827861544) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1080980469271363668) (lf 1351717) (lf 1351717)) (node (lf 62127843418129) (lf 1008922872817385556) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124990184) (lf 828753601907441700) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887797105876965343236) (lf 125357211607140) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062946280693907596) (lf 1008923970718318632) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348761) (lf 1103500665894404116) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 14161191059) (lf 11543052312) (lf 14161191059) (lf 14161191059)) (node (lf 16577388695) (lf 1080966177365033014) (lf 16577388695) (lf 16577388695)) (node (lf 53332690018385) (lf 1103509466550960216) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 123153356161048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127008023044291) (lf 1026943872825852000) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 693635711844433940) (lf 135805189808295) (lf 135805189808295)) (lf 3457393))) (node (node (node (lf 1335443) (lf 116559776374868) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 10469965930) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134419) (lf 1026938370838528086) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 828759099599880230) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 112159246712908) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 100067101835318) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 1103509462792863776) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162391)) (node (node (lf 116558232961156) (lf 117659287601176) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581239) (lf 963870382929657910) (lf 1581239) (lf 1581239)) (node (lf 1859683) (lf 828752500516749320) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 2214846487) (lf 10469965864) (lf 2214846487) (lf 2214846487)) (node (lf 50032947060803) (lf 981901279884951636) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738601) (lf 101165002522644) (lf 66527500738601) (lf 66527500738601)) (lf 3219847))) (node (node (node (lf 1155205) (lf 1008906381149601846) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1080963973643681832) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232775721031) (lf 1103463281693196296) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023639) (lf 1044936280431722544) (lf 2023639) (lf 2023639))) (node (node (lf 1302663) (lf 1026940568519524363) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 123158188621920) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853197) (lf 1103503965637296166) (lf 14832853197) (lf 14832853197)) (lf 3277089)) (node (node (lf 118209782145171) (lf 131953878499352) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 117660630597718) (lf 1597507) (lf 1597507)) (node (lf 15638241507) (lf 8781650052977196253192) (lf 15638241507) (lf 15638241507)) (lf 3162463)) (node (node (lf 53328528793625) (lf 954863187030343734) (lf 53328528793625) (lf 53328528793625)) (node (lf 182524299550794) (lf 119859653197914) (lf 182524299550794) (lf 182524299550794)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941)) (lf 116557292929048))) (node (node (node (lf 79790579942186610048679940) (lf 123157785665632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 783720904639398026) (lf 119859653066792) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609976631447) (lf 1103473177566429196) (lf 122609976631447) (lf 122609976631447)) (node (lf 16510730462) (lf 1044953873154637912) (lf 16510730462) (lf 16510730462))) (node (node (lf 5436088337) (lf 9329115242) (lf 5436088337) (lf 5436088337)) (node (lf 303125) (lf 119858311135322) (lf 303125) (lf 303125)) (node (lf 12913148743045081579550) (lf 16443179088) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211569)) (node (node (lf 10330573015638421454868) (lf 1026937269984591896) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1876181) (lf 1026937275756085332) (lf 1876181) (lf 1876181)) (node (lf 108203214782563847118798886) (lf 8781316788803793485836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079)) (node (node (lf 1008911880453079184) (lf 12483526776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449747535) (lf 131954281218160) (lf 7449747535) (lf 7449747535)) (node (lf 16175194287) (lf 8560054946807259938842) (lf 16175194287) (lf 16175194287)) (lf 125354795368459)))) (node (node (node (node (lf 548899) (lf 126453166161960) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1080981568782991446) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396716473473078771728) (lf 8855473099850629562452) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506990739632) (lf 828759099465662500) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 112710479126669) (lf 12885770251) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 119854821228584) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865689) (lf 1103472078725873686) (lf 66526426865689) (lf 66526426865689)) (lf 3244301)) (node (node (lf 12013756563) (lf 116553870016536) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 981890284097585206) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457315920) (lf 5534689829625983565832) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342667)) (node (node (lf 86322065875085) (lf 1080990361923141656) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630345) (lf 1035953271103864932) (lf 1630345) (lf 1630345)) (node (lf 9076843046387410583718) (lf 8560009907512451268628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627))) (node (node (node (lf 1089541) (lf 11543592971) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 116559775957032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 1080983765390327898) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 101166210482214) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 1026937272333533268) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 117660227829846) (lf 1450033) (lf 1450033)) (node (lf 12765570287405265141786) (lf 1103490771363348516) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293463)) (node (node (lf 30238247673875) (lf 11543592984) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856863) (lf 8486484158687564480566) (lf 12550856863) (lf 12550856863)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 6375596055) (lf 112161730035788) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 116561118314580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 891794095449096212) (lf 15638257893) (lf 15638257893)) (lf 12483387399))) (node (node (node (lf 1105927) (lf 100064618807350) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 116560715481128) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834326425623) (lf 1103478674856214536) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 8191327243009885143088) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880044) (lf 131954281644144) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101304989) (lf 134702523826218) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 963870386419851398) (lf 117660629778456) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1630403) (lf 126456723619942) (lf 1630403) (lf 1630403)) (node (lf 130307766132901) (lf 5903624713299868942348) (lf 130307766132901) (lf 130307766132901)) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 100066027978806) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14832738507) (lf 1035951072483262560) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 891813891356016662) (lf 1957999) (lf 1957999)) (lf 131950455947288))) (node (node (node (lf 79174032212100) (lf 126456320278539) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 12885770280) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804653068439) (lf 134699570298892) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 1044943972181082182) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 12483526680) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289702) (lf 125355869274212) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101321431) (lf 134706147819630) (lf 15101321431) (lf 15101321431)) (lf 3391797)) (node (node (lf 10404368998033136959498) (lf 1008923970718318616) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14295867525) (lf 116560715776084) (lf 14295867525) (lf 14295867525)) (node (lf 135805726957799) (lf 828753600296828940) (lf 135805726957799) (lf 135805726957799)) (lf 3359083)) (node (node (lf 2885984291) (lf 123158188490848) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 981896876067078220) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 828753601639006240) (lf 1974385) (lf 1974385)) (lf 10470088824)))) (node (node (node (node (lf 1204357) (lf 131950724382760) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 1080983767806247002) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933443) (lf 8855419057754612645974) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 972878685588357156) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 12885884939) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 1080989262411497512) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509781) (lf 1103475377529241626) (lf 123709622509781) (lf 123709622509781)) (lf 3211535)) (node (node (lf 5704458261) (lf 125351036780568) (lf 5704458261) (lf 5704458261)) (node (lf 12550824107) (lf 105565330948150) (lf 12550824107) (lf 12550824107)) (node (lf 123710025212065) (lf 7969660047360073564168) (lf 123710025212065) (lf 123710025212065)) (lf 3457357)) (node (node (lf 121506572181645) (lf 11544002600) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908953) (lf 126456320311398) (lf 1908953) (lf 1908953)) (node (lf 62129454243941) (lf 7453223277486374420500) (lf 62129454243941) (lf 62129454243941)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 102266796302390) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 131952938975272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522515988) (lf 1035951067651424352) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007253) (lf 1071957877524906022) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 1080980467862077524) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795094032) (lf 126456320852070) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245001371) (lf 1103509463061299236) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 47830836371475) (lf 1008906378532012056) (lf 47830836371475) (lf 47830836371475)) (node (lf 1499311) (lf 1026920777712959542) (lf 1499311) (lf 1499311)) (node (lf 15504007331) (lf 828759097586614280) (lf 15504007331) (lf 15504007331)) (lf 3227993)) (node (node (lf 14966595743) (lf 125355869569124) (lf 14966595743) (lf 14966595743)) (node (lf 120410282221763) (lf 1026938375670366294) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 1044916484390387732) (lf 61030076604459) (lf 61030076604459)) (lf 9060024344))) (node (node (node (lf 581639) (lf 112162669420620) (lf 581639) (lf 581639)) (node (lf 10920940892388331913224) (lf 125356808634408) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 119311441748167) (lf 134699301863432) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307046488) (lf 1071965575314260038) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1140957193) (lf 123153356161031) (lf 1140957193) (lf 1140957193)) (node (lf 450611) (lf 1008922876307046484) (lf 450611) (lf 450611)) (node (lf 8265136760400524181660) (lf 1103492971191943216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3408169)) (node (node (lf 48929945346069) (lf 12885770264) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624729795) (lf 954875283671515212) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 106113677893777) (lf 116560716070996) (lf 106113677893777) (lf 106113677893777)) (node (lf 130305886871693) (lf 1035953271506518116) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 999900282413105174) (lf 61030076833839) (lf 61030076833839)) (lf 10470121512))) (node (node (node (lf 352267) (lf 131953878720624) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 963886874261880872) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076770979996205891734) (lf 1103464382010146836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 1044953867785797712) (lf 3350935) (lf 3350935))) (node (node (lf 792721505079361672) (lf 117658213859352) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416639143) (lf 918836590779400246) (lf 12416639143) (lf 12416639143)) (node (lf 14967070935) (lf 1103512763877933126) (lf 14967070935) (lf 14967070935)) (lf 3408183)) (node (node (lf 120407060603027) (lf 1080981565829988376) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106338197510) (lf 117660227289174) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288167) (lf 1044912086343876620) (lf 135805324288167) (lf 135805324288167)) (lf 3506539)) (node (node (lf 12013838499) (lf 131954281513072) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 8412679184486756958292) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 999900283084193824) (lf 62129454063665) (lf 62129454063665)) (lf 12483387432))))) (node (node (node (node (node (lf 286725) (lf 116557292929064) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1026937273742819412) (lf 12013887651) (lf 12013887651)) (node (lf 62127843434573) (lf 8412724220483030745172) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 972865486348484640) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1663115) (lf 123158188318816) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 1080980466318344232) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 134702523645972) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 10134659219) (lf 10469851160) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 1026922981836488758) (lf 12282388631) (lf 12282388631)) (node (lf 14967038111) (lf 134705073340496) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 6862900449933387776138) (lf 1035951066443415576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14430101703) (lf 119859250544730) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941383) (lf 8559964871516177481748) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))) (node (node (node (lf 1597575) (lf 12483657867) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 123155772276832) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295916691) (lf 1008923972329013334) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 972867685371740196) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 1026932871938015243) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 131949449314344) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 134702523744288) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 85771907383428) (lf 12483657752) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953542831) (lf 8043744286519220420662) (lf 12953542831) (lf 12953542831)) (node (lf 123709958095008) (lf 7969714090555602108424) (lf 123709958095008) (lf 123709958095008)) (lf 3260753)) (node (node (lf 990879889489035404) (lf 116558702215208) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 954875284074168396) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 828759098391920660) (lf 66527500754985) (lf 66527500754985)) (lf 3506553))) (node (node (node (lf 1122437) (lf 963870384875814966) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 963870381587218472) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564368533) (lf 1080989262948466788) (lf 14564368533) (lf 14564368533)) (node (lf 7986798647) (lf 891813893100847152) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 1035945571099918422) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 116561118855252) (lf 132503030849709) (lf 132503030849709)) (node (lf 999919527894007962) (lf 1103490771497566246) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 117660227125272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460897) (lf 1080963974181027894) (lf 12953460897) (lf 12953460897)) (node (lf 1603338648727339044) (lf 999900281473581064) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440987)) (node (node (lf 14966579351) (lf 102266796474422) (lf 14966579351) (lf 14966579351)) (node (lf 981897982089117834) (lf 1008926176184107098) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177957) (lf 7969714098252183502870) (lf 16175177957) (lf 16175177957)) (lf 12885098503))) (node (node (node (lf 1122313) (lf 119859250413575) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 112163071557672) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311441649815) (lf 1103463281961631756) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023663) (lf 118759604551760) (lf 2023663) (lf 2023663))) (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 117659287765078) (lf 12550824083) (lf 12550824083)) (node (lf 105784551419033653416149022) (lf 1103512762401538096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309867)) (node (node (lf 48930482233365) (lf 112158239719448) (lf 48930482233365) (lf 48930482233365)) (node (lf 14295867587) (lf 963886880972783700) (lf 14295867587) (lf 14295867587)) (node (lf 65428391780423) (lf 7969660049559096819724) (lf 65428391780423) (lf 65428391780423)) (lf 3424613)) (node (node (lf 1008894837821505680) (lf 126456320720998) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465227) (lf 1080990367291932774) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 8560289131788860375062) (lf 132507192058063) (lf 132507192058063)) (lf 12886179979)))) (node (node (node (node (lf 548875) (lf 123154362794024) (lf 548875) (lf 548875)) (node (lf 6778331173) (lf 116558702510164) (lf 6778331173) (lf 6778331173)) (node (lf 12396644407632502292496) (lf 8486529211176512684116) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1085498367919587504) (lf 8560036937906308562980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887797105876965343236) (lf 126456723202150) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 1080981565829988392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 1103509461987557396) (lf 66526426882073) (lf 66526426882073)) (lf 3326217)) (node (node (lf 10403111059) (lf 12482576408) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 102266796179510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 1103512765085892696) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)) (node (node (lf 88521223397525) (lf 1035953265466703896) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466157489704943750) (lf 1035951072080609376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 828750302298767380) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023))) (node (node (node (lf 1597587) (lf 123156846141536) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 131951865299056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569923) (lf 117655798104150) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 8560081975002093977638) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 112159515148364) (lf 253963) (lf 253963)) (node (lf 1433767) (lf 12886425772) (lf 1433767) (lf 1433767)) (node (lf 1558297154224275482) (lf 1103473179177041956) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211543)) (node (node (lf 954848892909928580) (lf 123156845821976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581231) (lf 8855401025763917086774) (lf 1581231) (lf 1581231)) (node (lf 6913040483) (lf 7969732104954111623176) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 6375612447) (lf 100067102130230) (lf 6375612447) (lf 6375612447)) (node (lf 58829040083011) (lf 1008922877649223764) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642281) (lf 972878684514615316) (lf 66528037642281) (lf 66528037642281)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 1026920779659116598) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 100063611633704) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232775720983) (lf 1103472077786349576) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023607) (lf 7969885249331675054128) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 119855828107354) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 125357211877476) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853149) (lf 1103509463195516966) (lf 14832853149) (lf 14832853149)) (lf 3326241)) (node (node (lf 819742003734659206) (lf 12483231768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 119859653853274) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 8781695088973470040072) (lf 128108474425509) (lf 128108474425509)) (lf 3211615)) (node (node (lf 1297054836638023696) (lf 981884784794615862) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1495239061920104460) (lf 1080983770222166106) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 8560036930209727168534) (lf 15906676909) (lf 15906676909)) (lf 117656804573208))) (node (node (node (lf 9739988966106397196292) (lf 125356808634379) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654346) (lf 123158187999272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118211661586583) (lf 1103475376589717516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 1071975470918910040) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 131950724448368) (lf 5436219409) (lf 5436219409)) (node (lf 169328146415636) (lf 1026943871886327904) (lf 169328146415636) (lf 169328146415636)) (node (lf 123710025195735) (lf 134704671424600) (lf 123710025195735) (lf 123710025195735)) (lf 3244337)) (node (node (lf 10330573015638421438472) (lf 1035944469373550616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1745029) (lf 1035944475010842708) (lf 1745029) (lf 1745029)) (node (lf 131407277777123) (lf 828744804203675660) (lf 131407277777123) (lf 131407277777123)) (lf 3408231)) (node (node (lf 1008911880453062800) (lf 116561118724180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5302214727) (lf 8043744298613848326220) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 972878684917268506) (lf 16040911055) (lf 16040911055)) (lf 125354795688036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060565032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 117658214137942) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1035944470581657684) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 131954281341040) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1080987063388209192) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 134702523662358) (lf 66526963769369) (lf 66526963769369)) (lf 3260685)) (node (node (lf 14161240211) (lf 117653515862040) (lf 14161240211) (lf 14161240211)) (node (lf 1515702) (lf 1008911881861857334) (lf 1515702) (lf 1515702)) (node (lf 1585320401457315872) (lf 5903624711100845686792) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375437)) (node (node (lf 121506572230797) (lf 126451891093528) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638143175) (lf 125356808683620) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 6493992585651732906004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506547))) (node (node (node (lf 872488965) (lf 131952938975243) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 123156845821992) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933972369429) (lf 8486529217773582450784) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 972878685722574886) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1026937269984591883) (lf 647199) (lf 647199)) (node (lf 62125695688745) (lf 119859251085402) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610379350219) (lf 134701180911652) (lf 122610379350219) (lf 122610379350219)) (lf 3326231)) (node (node (lf 30238650343447) (lf 11543707672) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532087) (lf 981884782378696758) (lf 1532087) (lf 1532087)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (lf 3539285)) (node (node (lf 10805829787) (lf 116559776546900) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 1080980471687282772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 8560181044298291658772) (lf 16175145191) (lf 16175145191)) (lf 10470088728))) (node (node (node (lf 73735) (lf 12886425735) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 117660227125288) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232641372183) (lf 134702523547656) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264484952) (lf 972886383511928902) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695919) (lf 123154362876000) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 12886311032) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832804045) (lf 1103509463463952426) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 123158187999256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1663171) (lf 12886425706) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445)) (lf 3342687)) (node (node (lf 106113677910173) (lf 100066028093494) (lf 106113677910173) (lf 106113677910173)) (node (lf 15906480331) (lf 123158188081248) (lf 15906480331) (lf 15906480331)) (node (lf 62129856929895) (lf 909828289865531414) (lf 62129856929895) (lf 62129856929895)) (lf 9060679704))) (node (node (node (lf 1138699) (lf 126456320581734) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 131954281152552) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571270) (lf 1103503963892465676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 8560262136579375169606) (lf 3252619) (lf 3252619))) (node (node (lf 10805715081) (lf 12886179864) (lf 10805715081) (lf 10805715081)) (node (lf 1396180759362289686) (lf 1080990365949755494) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15101321423) (lf 134703462613062) (lf 15101321423) (lf 15101321423)) (lf 3473717)) (node (node (lf 87421711769747) (lf 1026938369496236056) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026937276964814980) (lf 981902378993926230) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407277777095) (lf 101164465651724) (lf 131407277777095) (lf 131407277777095)) (lf 3391851)) (node (node (lf 2886000675) (lf 125357211746404) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 981896877006602316) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 891813892027105312) (lf 62129856913489) (lf 62129856913489)) (lf 11543830568)))) (node (node (node (node (lf 1335429) (lf 9060679720) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 119857237393498) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 981902374564741206) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1044936279626416164) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 12886040696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 125352379449384) (lf 7449468967) (lf 7449468967)) (node (lf 14564384981) (lf 134702523695130) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 5704425477) (lf 126450682626072) (lf 5704425477) (lf 5704425477)) (node (lf 12550824091) (lf 1080969475899916342) (lf 12550824091) (lf 12550824091)) (node (lf 123710025179297) (lf 5903633718300100444168) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 720662262378037388) (lf 100066027552808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777801) (lf 126456320426086) (lf 1777801) (lf 1777801)) (node (lf 66527500755045) (lf 738671708118220820) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 102266795638795) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 11543707688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 186922681647124) (lf 1080987063925211232) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 116557293224020) (lf 1187975) (lf 1187975)) (node (lf 1369155862660497424) (lf 12483657834) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 999920078253867210) (lf 1103512761596231716) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 100063611633688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499295) (lf 8855464076158700388406) (lf 1499295) (lf 1499295)) (node (lf 1035953273856082082) (lf 8560081958509419560968) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277145)) (node (node (lf 10671579287) (lf 126455381196902) (lf 10671579287) (lf 10671579287)) (node (lf 8043708269824413548682) (lf 1035945574925123670) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 8560262109091584475156) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543830552))) (node (node (node (lf 1122439) (lf 116560715481099) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 126456320278568) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 1103500665089097736) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007277) (lf 111063023091786) (lf 2007277) (lf 2007277))) (node (node (lf 2214731789) (lf 123154362990688) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 1026937274816561236) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 134701986218032) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 18143619768329) (lf 131954281152536) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 963882482926272588) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 828743704692031500) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 123705863938193) (lf 117660227698774) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738445) (lf 125357211336804) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666995246) (lf 1044936278686892054) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 11544002699))) (node (node (node (lf 614411) (lf 12483231755) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 981901273039798312) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061472918) (lf 1103469879568367636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 1071984262045827152) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 119857237147672) (lf 1204243) (lf 1204243)) (node (lf 12416639127) (lf 954865387798429750) (lf 12416639127) (lf 12416639127)) (node (lf 122610245099679) (lf 134703731048522) (lf 122610245099679) (lf 122610245099679)) (lf 3522871)) (node (node (lf 120409073885339) (lf 117655797940248) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027736550504854511622) (lf 1080981570796257366) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (lf 3162479)) (node (node (lf 15235063971) (lf 12886179960) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 8855401042256591503444) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138960) (lf 1044936279357980704) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12886007848))))))
set_option maxRecDepth 524288 in
private def p30911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c7454189810606220c3c083030d3a160318e849dff01840208efe9f8f05ac0e84fc583721b5e03086d69f8701ec08181729f8317343324fbf80c206e40a746ed8ba20a2a371c6ed0dc51b0e03d86c28dcb06f428f81e6871f01941c746c382ea098c37286c29c9339241268d428e2b1c0438a4fbd8d221af63d586bc9f7704040ac813e9f7316dc16c4fb7805e0dda74dc20f1d353ed60dc80d89f6707e410e4e9d871611f2350c0851d3902ee35080ba9e43010402f8f209f6301147564faf808a3b22369c0411d9101d6012801f00e9023e369808e9f5b01840a8801d1dfd3eae2fd84109f531c14342467b80ae01fc33d8f969f33015c7cc4f459e8a02ea788c29b1e213e9e38387138f5a1c4a7d2c085054203621e1c08707851a6e02b80bb0d361eac3428071000e3c4a7d1c2cf01b13d1e05d8f4702813e8607a8f9e878f021c1e34ea79d4e10527cfc063054603627adcf5b03a93e7606282d89f233e441e34f9b806e023a7ccc24d05823b0c7884f9787ce015c1a7837c9f2b015c1be4f938da6022a7c8c02701b13e3e185859480df015c004806e8d4b1a9405d4f8d80ae057c0a04ea58a223a927c5c6890e4919de02b86769f131a6c05d4f8781761a6c3d5868500e13c4e789822e8f271ebc3c986229f0b1c842074f8381ca01ce02b80729f03015c124803b00d93d2e34486ee9e173c2c0394f1f80ae01ba36cc5110829004602b8f4b0eaa1b641168011000e3c7a7a5c0570d1a1ad47a54f459e8a08ca7bfc6b10d813cae00b80bb1e5619ca373c7550dcd3df603081c708c605427bdc34506353de60fd828c8e1f1c0438746d38da602ea7bbc04b04f607ec10b469d8d3a02ea7bac34906353a9605d84151d4a1a6a7b9c2a70c193ce60fc8f389ee3015c06e808b00de3dbe3448694895f107c27084ae9e0b018c7824f6d883610e2130c07d04c13dae35886ca8dcb1e0c3724f6980be010c77f4f678e561c0434c4f6581ea0a041694f53810203d41408f529ec7241c08e8a0a9ec30a8c11e46df8f1e1b7a77dc41b092a3bea340c6810e693c161518f049da73b4c28b47458f5e1d123d0c7a30f411a8e35180ba8e5f1ebc3974f0981e63c2233ec0f10cf93d7e0fc82169e2b01840e28f148dc31eac3704f5d83ee15a411a46d58f361b527adc6cb0d131e6c3444f5982be073a7abc05901763d1c0a34f558dc61bb415e46938f5a1a4a786cf0d05793c663118f190ec53d4e025809e9e9f1eb43714f459e8a1b5279fc1e106951c2602d8f4e8da71a6c3d586908cfb0204020809e8cf71c3c05d867d0d4919c636986d90ce219ec342870d1e7d1a7e34f80ba8cef02ec34d869f0ce219dc34287091e7f3cfc0384f518f361c227a7c1f7045d3d361a7845707013d2e0368005027d3d067a080ba8ddb1eb43764f49808601d27a1cf4301751ac63cd86b09e8f1ac47a2c79b0d3d3d0e3508ebd027d3d0635182bf0de319ec3784f3f80120df2784c08103323c22356c7ab0d593cf602c803b01ca057c79dc06d1e1702ec78586849e730abc03182fd04793cde3c186c29e6b083c6104f1b9e361b4a799c1b1027d3cc6157830e9e5f1eac36946bf8f5a1afa796c085055607ec13947058f561c12795c7ad0d393ca636381d09e4f03ac792c1cf01763c2c363418b8106062a791c0c105a53c8607880748daf041c0a746b38d661e0c36b4f1f827e01b478ec6ad1e371eac34246a78f5a1a9a78cc7b10f21088604282209d73021c75c4f178cf61b623bbc7af0eed3c5617f814e9e271b6405d867b0d450886155826e8433086400f8220831b020c0c64f1183ee08b20c6c10f03193c3e15d8f0d81761bac785c7ab0d353c26024809e9e0f018c1578f0583f208f23c6c063055e07e411f467f8cfe1e32781c0210062085a780c0f905ad3bfe07b80748dff020c0c646838d061bfa77ec203040a18e276dc4db1db53bee21d8ef98e6a196c340c6810f4d3bde3cf86f58f5e1bd277acebb00651bee3d886fa9de7106c21d4ef1899a1992777c13b05ed3bb616e822905e91e563ca86228e631e8c39846b98d021ae2775c72d0e871ec43a14ee98e861ec43ce4ee781f60b4a772c1e10a553b8e31187470f461e5239cc7b10e713b8676f863885930b4416480d89dbf00b4017853e9dbb136c04a81df03453b6e0ee809503453b66324848d0276116276bc6571dab1454769c7a10f461d6a768c41908713b3e0fe81fb06453b36191808503f60aac1364ecb88e611ac08c4ec980be03e403a447f86ba11fa763c08707f60d741e34ec5857a3b0e36987ab0dd53b0606280d503cd0006004800500020fa4228837b02823afe3858ebd8f061aca2bdc5710af618e2065c0cb01a200ca75dc1fd03fe18e275cc3fd078d3ade3068615054e3ad620280d89d6704342194eb189a60f8a757c1bd0a113ab607b8eab80be01d23a6c7ab0e9907be083812883d307bc06081e89d5317443324ea78e0a3a963d5872088ff021c1fd83be88f311fc31784789d47191424b865a9d4317443148e9f89b6199274ec2ad04dd3a6e32c85451d331e7c3b2c7af0ec93a5e3148e958ba23a4e26986649d230ec42594e8f8b163a12746c643091e196a745c11703113a267448c0b090e3092744c48b09222ffa743c6450cb51096212842700653a1610082a904893a0e270841f0959) (ReplayFast.packedGroup 6 0x11e2867c4030cd943360798d64a0770fa481d837e9f370d147cd4f558b7a3d52865c03721930f2c04650c789560ed2374c7010dd14316027812ca187162c1224173836204140b950c187e616f414e80e30796023434886e10e060edc00a8262a17f3e2c20850bd9ede022a85dc0e907ce3d1a85cc0850556036285bc2af047942d608a831f09fa1bfa859c101020a354a858c1150dfd3d1e02c8f469eff06c40b98f7f02813ef67de808aa15f155c10e50ad80a600ca855c6530c7142a616585d1214f025c14646e3852a0aec3718260a14b0fdc2af837ca14717ec16050a188ce427e0df810f02ad42760e0832105560d0284dc32104e1426614282db81ea028a16ac2db01860b5284bc4db013a069a84ac52f0a89424e20c8485087542462d68656826310a4260412b82620074095508f89e20f02846c5430ece1de2845c5c70c291c5e38b83d0a113132c2118448a10f1cbc3b285430c3a10e2842c63b0cc9420e266809d02fe069275bc0fb0a4606f475b50818842112283fc62b0cc941f626790788e2f1dd438b507b8eb2145283cc17f098141de3cf865aa0eb1d643ad872f0f4210ec30c865a8a6f14e429b8032a0e7124421c5071884612fa837c07f00fa170a7d1c2c71f4541b63128664a0d717b42f5906983b2149a833c5ed01b107660ef81d901b141968268526a0c70acc2f950618946148a82fc2cd0c2141760fd826c912301fc03c83ce90eb224443a505b80fe01f482a50598f421de2448c32b11210f3e20583ce895f12bc3a390578f42196a82ac5310b89414e1ff85f2a0a3106c259504f80b61c347a88f170d3e0034117504d810203cc06c504b803a085a824c0810345411e26684c4a08b0134050504386ae0f1a820c6930e0d40fe1a7903d86fa40ee7d480709d1710040db846b1d1612ec0ef85088f37016422b879b1d7e051a81cc03d00b2037c04587970d5a1a4281bc63b043940d626a81a6a0673ea478f5031808202827dfc10f1f7d13ee27d8429097d40be0df810f030d3a2e25d8e8aa05b0a947f682d69fc7022c7f181d0a057117c25f5029837e053a813c429099213bc25f5025821206dc0c78186a047061c0c58117097d3d560fa8f54a0431a140384587807601c22c0c5810b0e18e280fc53f0c713c2607d8f090332012414280a10262407626b901b8c7a199280cc0810349405e26c8664a02b3c840cf50138c9e19b2808c4f50a45403e78d822ea01b1dfc3a384aca01717ac3365009854a03ec1a382d2a00f106c2564ecf9d9e0872802c4e103a137e61a38df8a0070fac3b0500180c2071406c4fff9e3e3ff67b7808c9ff71a3c7fcc72b08293fde0e3814e9feb00747554ff3838a0a941a182ff06813fc615382d29f6b01847da4fef894e05d27f6c5c90cc93fae16f83228d931afc36481ce9fd3172c14743298652036275ac1c91d693f9e289840e9fcb112c0a84fe38d261b227f0c22f1fbf00541be4eb585663ad27eec69301153f6e28981d09fb315dc1c7401782823af400b4fd78ec21a94342870f00e23f56004837a9ed7143c22781d11ed60502762c2970ac217e4762822e9fa7115c0a34f298ec23ca27e8c355071d3f3e0128216850f0a1c332421f9d76087a7e6cf1b1e213f2e34480709f7701147554f9b85e20c427ccc34506213e56326866c9f1b0acc7c4c40301b13d5614a8f5504c53dc63a184ac86b7066c332435986b60d6431c4f5d80960a1c1f080a29e6706cc3b04f1d80da3c747994f4d8c9a13d43364f4980863aaa7a2c12d1e7b13640d1408f80f2023a789c05b1e251ec602d8f448f5f03bc7d5467b87de19ea3d6c2971f3119c602e86708f5706b479e46d987d61b623d1c05d1eb91e6e1f88f4c8f3301e47b84797835a3eea3cac1ad1f191e3e1f48f948f0f01e47cd407180ae01c2036c05700d905ce03d8172845b016c116417580f605d21bec05d06f9022e03c808a876f01fc1db437b80ba0dea1c0c05d07010dfe02e837e8463016c118423580b608d2117c05b045d08ce02d8232828f01640a3414180b205020a1c0590285051602c8144827f016409f43b580fe0ed2046c0790119024603c80908f0b102c1e6426380fa098a3c1c0611e911dfe3d187948ecf1e8c3b347198f5e1c6233ac79b0ce91cf63cd873c8d531e6c35447618f563e22337c7ab0cdd1c463d5877e8e071eac38846bb8e061aea3afc7610ebd1d2e3b0874a8e6b1d8439a471f8ec21c7a3bdc78f0ef51dc63c787708e3b1e3c38e47698f1e1da233cc7b10cf11dd63d887748edb1ec43b647018e021e1a3abc7010ead1d0638087408e571c0439547558eaa1e123b9c7550ee51b463aa86d08ea71e0c3a9473f8f061cfa366c7830d9919ce3d686728c471e6431147918f2e188a33cc7910c45005e33c80168ceb19d400b46738ce6005a337c66f002d3f26155832b04e53c4602d8f109e67041402c8f329f8706ac7e14f6180c63d821dfc087077d029e04080a681470204051455b8c76156a747c0631d1d08f6031823c8783021c1e043c5810e0f12122c063048909060318240847f018c11f424380c6090a139c08504e509ae042826a84db0214136426f810a09ba138c08504e1112631e8448829f01840a7415580c205520abc06102ad028604080a0813f020404f40a5810202920a9c06102a5054603081509d17)) (q (ReplayFast.packedGroup 6 0x3d7a81ec3ff055a17ca338d03d0ce145460fb9150a3eb193421484fd08ed47ce27e8130a3e3013c09751ef9cca39cc2de8e42a3db134422451eb81f614a28f4c6530a6a163a8f3c0f905b13b3619182751d99479632a8473061d456e08b915aa3c7144c20a503181e240c210dc2750aae07ec10d51e1884613028efc63906b2477629e8032a027404c1a051db821e3c528ecc2d30b960b62896c193225a06228ebc0fb03ca07b416982d923ab13548d751d3891212342478c0c9c9319042978e490cb122ce8e988b3091622c28e9c491090e230a8e8c52f0b3e46968d28658a2c315a48b051cf89b6069a8e6c1910141472e2e6863b1d2546b60f991aca393129c28451c7897a06228e2c2f12139470e1ea8664a38306d48dfc457028146f626683e29f9f00647e751bb81be02328dcc4d921013fb62698feca36f1e9432e519f87be467a8dac6430cb546ce3408438a36307dc789470985361c228d7c5cb0cc946b61239168a35705840eac1ad03a946a606780bf05b1469e1958862a34b19e43ce51a38e163d4475e869f0016050269fc5350ab534e6319862d08f9165e69f8d388b27165c3168592a34306b46a8519f87c219928bec64b22f946761a783b4a1f306c487c519b899619928ccc0cd017e07b48c0503d802a001c81e519789b63fb28cac3c906ed4606030805f230122ee45d8806a08341040465193899e463a8c8c21d231f173c332518d823a1102115cf810d0a08ac3b0509585ba4252444c20f1111425629790950c8e3c628c5c06500c2108423e48bb917608a44225189909a2354114880ea2f71ef48bd87c0a30f231c4238229101546166a281611a4146066c791811a36018402f918382b234828c0c0611b1e017c6924d8f9b1e057c0b28d809b1f363c0ad8dc48d6708d43598146a2ff057c6fe4d3f848e34fa8bec06500c617942cb517b84521f4a8bcc27505a520c610788309bef133c3324dd580ca018402f8dd51a82057c6fb517780c6017c69b8e2d04a638328bac24d049238528b9c06500c645c629a85949c8f019402f8d41049a391a8b7c01922db009410e4ef18ba23bc28b5c11d212501be345870b00de0dea8b4c2971e2519c6338822ea2cf06fc2338150a2cb133c0d3516383e6458614f822e9f97103c7e58724a2bf035406281eca2bb0f641e1515b89761bfa8accefd0479455e2558174a2ab06c40828146a2a701640da86a2a2a30a6c11a514f80a20ddc22383a4a29713341dd84faa29319148a4914b16b145368468638a29719148a48337163d4526196832b1619451e27a84a10a4544260d1903502121bfa846c3ff06c20f027dbc4f5093a148a795c1d910d51dee3bd8748940f240c08e8a069def018c11f802b01b139263cf87650a8537e62f28d738c9619b26a1c6410cad21ee21088778caa18e2438c5310a8521ae26a85268c3716a430d87690a8a185c30f86591dee0bba30dc6f70f4a0bbc30d865890cb068c0d080490145218632a8476908314c484685be8ffb14c43b187750b7d1ed62eb85330b7d1b762e8809d051918061b2837100650ece00e8fb6875f0ad430043ab845238ea047c827226621f4047825b8ffa16bc440408f875608343e28841104e0c5c88480c9017a021c040802900360214015823d0ffa40dc75583af05d2087416e85cf10f60a3415a825b044e08a443b8535011e16d46ef408f8f8a1ed40408029003604ec09b88650ca218e4210842910c204b4435811d1abe0ec41d98d1b01ba00dc047425b9b96096c69b815b0dba1bd417743af9bae38cc6a18e4902be37e21d5c7c50f6a210441383172212032405e8087010201dc00d808500560a3c2e885cf047a1ff4755885d10f621c41078e1b1c1a35cc6e48d2d075e0eac1138225026e04d406e80371e55403e807807088b31ce422c5145810e020c26784c2a2870a6c3b0514185d218e289fc791227b1cd421c513b810200a400d8083025a069289cc4db07c544a62649128a26f020400d80850056087414751358102021414682890b9e443a899c081010a0b3488951318cc60a32892c0810106449274ec6511d3944be268849d21010eb61f985e30eaa1a8a1d4c3a9075a3caa896c4c903cd44ae2988544a253021c04184f30985449e2d78658a24b13540f081a2a2470ec42df51218b56151288fc3b1095944662498ef28fd3021c04184cb22311ee63dc811d0fd13bbe3248eeea23b1064244843aa2370ec42e24f45810200a400d80831e8a067a88cc4230989445e33181a28adf15bc31c5115a06e0a3a889c5cb051940fe1f7903ea2230a3c887c01b005608723d4c7a90cb1443621484fd098d20762d685a91039442e32282f70cb61ea634187a89fff00dc7ff51098052031c0a751078552080411f5105854643f2881c04d0145081e10382090c71440631c8209064543fe741848b09c21d143ac8516a1fb07e411f466f80b607cc33750fb8ad20dfa87cc1051e8d43de1e083c721eb133409850f380fe0fc43b050f184b238ea877c0f504ee028a876c1c10642061a875c0fb21d306ec06c50e781f643960de80d884d70a8413a81fb04d5438e0dd82a5068e0d02870cd7b007a36ca86fc5a90a96437674c8658a1a3018486850db885241e286cc5310a91435e82c85c0a1ab180433f87a4a06740cc1bd50d39ace058c6a850d180ca) (ReplayFast.packedGroup 6 0x5fc91650a7899a0ef49038ee987aa3ba283fc17109613ba619d83bd1dd241fc191507b88364692774cee9031200bc91a83c69dd313348428087077a0eec266920520f6060c3f28fa31dd20acc308507b899a0eec0438665059a42a4314828b051a130404d8183064e45b406c4ee99f46429c06c4ee38b721832430c86108f12f1e326863893e719442cc44b39dd212ca4eecbd117d22f6c5e28b2108363b8a1dec3bd13ba136c04e89f3178e41ec37f81a5218a04b4148801f248b0a84139507b805a00bc13980d7078d30de0f09108978f034c06a9244967b1d1483d49f393ba0ef492e89f30656499c59e825f074e0cdc9148bb71762492458849f38656499c59e826704ca027426d8ec704be0e9c92d833713e648a45e3841b24be415492887b50b8a14b430b9257092230dc11e924ea4a330e49288b3e978f2f3c93587790f422f245e385a909221972935d055179149a63bc87a1224d47ee24891faa4cf499c1958bb8a4cf48a41958b3d04be0e9c5e8925f0b8a14c45f15073823a266a5a2c2dd05dd2cf61958bb52452499c20d92630656496c19b89f317ae12448398b450cba16a47438b3c968b3a1c5a2526786562f3292ac02724a949962158032a4c70cac5f5525d877a49744ee52578836495a77dc11d1df547ee8fd85c4a48f491c82f5261863632ca92fc41b013a136c1d387790efa1cc43a5905102e2069408d843ea49314c42d486452492171292dc09d09b60ffc92d525d813a136c91a925b86420f1c0d29259805e008409652578cb61e7c39787450876414408d81710349495606883c6a4a3124474390738f3e1cbc839522989b64212749c39d0a4527ce74986250cd927761de8ec704be0e9c4f9922524a227a44ee89e1245214b4299924f13cd48a620d89d90b8a1de4196866d138e18fc91451a58a6619048d252538e6a1daa928c3ff055a4912927c64b0b3149161398031078d27ce1de89f324893dfe32091fb0f69350e2d18d4293e718ec1d3832b1d2627d44f789ff1efe27ca771ce8305ba14cc7714f7f8836124419b89c905ba1914885865b0f3e1cbc3a2843b20a23a0c7bf524d8c4210ea775ce831dd6424a7bfc11d1efd49161de9244a4971e7c32c524990561de2922d24509a6199431292470cd9491619589ef248a0cdc19583a7248e19b431f864d139227c44f989f705ba106429887910e963a0c4fa524787fe410a922c32b13f5490e3bb87890bfd49062989120a47f00cc173923d885a18e291dc41b20a23bac21c5235a0da402a918d0870f3d48be029821ca1ff2f245f190ff1779487e2988e9b8b5a3a6a834c02104393a861ff8610877b0eec266921f245e0ef491b809d010e3cb483443bd813a48bc1de8ba19e5a0a422e1c2ab04e50ef604383bd0776133404e922f246205e491a92371d420a847d280fb212e046c2e18ba0a4733be422045c384be0e9c80985d516962d6c2e18b510ef21cc491c4ba18cca18ec5d08ba2a47312442204ba197422e5c530820f0c3541a614882a120d148c60d284c1086248e414881fb009e48c291cc2a104e6007c0965235a45e027426683bb010e48dc15592350382075c0d15237804a033c139523584e603640fd923385960a42750d233099a3a82919c087077a0eec917809d02fa05e4919827324620a840298290a46700940fd8fa3052148be266817f1d433a84260521fa43e48ba918c273019e00ca917c4cd245b1304915c6290cc948a616e877ea44f1e7c32b521f8642488c90f522584020aa4139522381860304139802d030d487e1dd921e92d3122c4b45221836e07aa90fc087055643b40e0802301b13f2e0748fcaa21313548844fe381be3f8a7b5c1af1ed5487607491e2a1ef0ffc87b4e498b3e392288ac65f222901be074806e8757169c1d550a381de428a7e3c0e51f8d40ee074903aa437072485a479b836a1e6a762c24f1d8919ee074867a8f5b039c3d6512d836e44b290cc03f0119455e0d9915690f718f443d50fb87ee43ea875c2a521d53dfe0828f7ea42f00f404552158b92185236cc0ed0db11e8e14e87a28f3300dc3cc520b899e482a419c4cb1065086e029821aa38f070c8e351bb807a46ea909c1b902a1459e0879166a1870ac486150db899e436a814c10f20511e5e02c87968f0f03743c3515b8386456a053c5cb0b92480c05380c5014a028c90480210789029e2e585c924060f0c1e092090042029a901d2032426028a83cc357078109c61e183c100620d7c83c8270a427007c010826d2423035c1e0520f8cc619b43178321098148362b48670a41705fc26152098cc6481e0bf9205898218dc191520381860314136803107813a3620282ad01b1225620585148ff33a343fc88949d1b1fe41958878915744743408e8c906b20d42e788e49053128c29547f98ff2173c414888b86562092415c7a10cb11fe63fc807f00f201f441587170b8920de0f0886a906705fc8f0482b8a6221bc195888a900b07e411e47f98ff2173c2e6882a8ff31fe445385d110651fe63fc88051156172441b48ab905620162e585d111551fe63fc85d11152416c29887790ece448440247f9906a416c29887790ece44843fc511d823a4472890c20f224121864308fc4a4030a8c12151ff805a007410e51fd83f209028fdd0590cb547e60738670a3ef1a1478f4f5f808a))) (q (q (ReplayFast.packedGroup 6 0x497c947929909220cac966c33725972b4c5658aab0a62106c83b52c98bca18328dbc769236d4b1e282866c9d333a6432e52c581de17ec14c8f0ca0ef191483b513d86562b345638ad709220cdc569853115922aac321841905ba1e4c3cf913ca587195c74cce9922554b0624a848712e924fe2488493127d4ab695690d8a57f494c86c4f719ee21d8a914c0bb0ea6139a7e1c02d24513e460438f908d933f0c0d580ed0d914af616e86490efd4aee0b881a0a57314bc3c952b78a621702880d1010d05191e29986470bae08a42b652b58a020eec261477b8ef616fa7c4c0651f114ace0188432a5630e1c2f952af887e494c4385055a0aa2b3a956c7430ec54aae0d081a32553012409644af8c8612ba934c64124d21ed2953c4050a114a962158bc6a5470ff41e15291885618e2849d273009a069276cc41f09c23b62301c40b0c054156195905515ad415e1fe83c0a0ab4a440bf84cf0b9a0db48f99091159a2b1c2488ac515aa2b2420586430cb6415c3cf875b0e5e146c82a9092a5431e943b8856ca52714d4949529f8baa19b288cc11d22314a762f5860ca51319449445291a5224a62928d25125370ac411e529986562b5a94bc493126d4a561c583a4a5234a441958acaa5234a4419b832b1556191477d8928a5270e2c928526f8b8e49ba948c36d251f0cac56352898716165293bc71d0e653b5676a865aa4e706840d280f3014549c620d8e90a15718ec29a90aaa4bf13f486d50d7a1ae196292dc2dd0c8a0bd28d9d1b30cb5495e041802b0d05495629985d70b812ba649b848d15d1491e2108bc6a46b02f406381ed1e8948a60bd8682a3f70314284519b85ca0b9c01950198106406285dc07f217544f632d86450c862c4a87fc0d7018a0b5a86ec1a1034a03cc0f64e8387622cf62708b3d1d0542462e39084a0bf3aec10b50558236072c0d045cd8c76173474f4a37841e28da80ec2a30c1d3bae3298bc98a7a18e2570c20f147d1a0e19182ab04d9029e34189f1014e27d62e4901c8d070cac34147919d32195a3a5c6510c711a0e34180a7106626ca341c0a7032f18f42e5919a814f029c0cb8ae1014e065c4fa874b0d062ed23a5c0a7032e2b844fa80a7032e0f0c1ff85cb20be2ed2341c5c9248d065e19581968c47172c82f4197814e27d46fc833717722ecc588853305ba1a0c2e38bc9032e0f0c31183ff24e51a0e053833716220b746fc8bb30a6627d45d8859f0c46065c56346238c8a2eb41d383c3201619345d5841f0f22188c33c874b0d061e7425682f7089e195a774c60d23b2184a750d0dd10e1029e4fa92550656029c5e4819724e127761958ad2814f029c6fc832b17d6497c5ef40a7865627d44ee80a693e30d5c1e240a793ea029c2e48197251120ae89e876a814f27d405383c3078a035c0628031005e00844f880a304da20aa576c419183d20ae805863f0c6203546fc83a71dd2198c2918323090605c40c4882b1d422bb2774c9b309aa48d24f8c9f507860ffc1e2900b0c7e189431880a71e9a00bc06a83a70b96199426a81890646097c4fb90550ef227fc4f889a30f42121c8484bc98b8e4a22053c0a7065627d44eec5c713ba48a494449dd93ea495493843bd841e28ca053c9f5014e065c19590430b9247ea0cbc5c913ea49540438ee9077a0cec91a8fa2814f0cdc6fc89f5074e0f0c1e280d701aa402c018802f0c6218fc326832b032e198c2e580a704da0c8c0b88189179227747508491090e2b92750cea10b3e495c5e54ea19d421e7c32b8aeda4762bb2750c74520a22b2a5e4c82b24ee496a415caf524ae2baa0cbc9f507860ffc19583c5006200841d38ea10c1a2f242cd83372016193431f86250c62031406b8df905a6199426e821d032e0a3c12f90550ef220ac4ee4bc9866e402c326832b0c4a18c406280d705a6199426e821d1792065e0cb827706452f2687f81cb051e42740cf811b17a62ef47758bc8a1ff43fc5e9528d823a10ea774c4db1dd148a69148ee8a4e30f14018802f24e141de16e879320ed0ef677483bd0db94a2e2d68a6ca5130d5c8fd83c6813f03cc04f528789060e92942c6250c4e163a907c4d30a45482622b8d6893eb27d4195928484e3198c904827107fe483a942c5cb15ae37e42e592851c922b42942c5c70b962b3a933c14f09011dce3b9870ca40f499c3b5476d8eda1e724fad20713ea13348b69283865626ca940c2dd0c8e19e27b9cf730c2949fe06981e4a4fb19441c58476a4f716dc306520793ea0cac4d984cf240e48d413852798cda17542df526b8c8249aa903c4cf240d49de2438491184147ee06b80c523f549d631784c0a3f70b4c75050a78b72156a832c04b014127d64fa9205065627ba4fad205065627ec85391fb240a49d419d906506560cdc6fc83a713fe27d44fc89c9092214cc32082dd0cb61e7c3bb87930b7e10642ea8f9513e1419604384c9246a0f040138fa320ca0a3293ac0c301ae0b1c1e0828d00420282939c59b0c19499e39a8440a3f74814933863b24da0cac4f789fb13fe37e412f83a723f549c60438600a3f727e4299864123f627d2937c5350b66156a936c4c90cc9499e1959266a4d7167c32c5267a40a37e44fb89f91c9227fa92fce4917c9497610789a2a4b730ec2428c2ca4a319442c7524986ba0fec1e0522d808e0e92902c4cf22db) (ReplayFast.packedGroup 6 0x235c29985c10b7e097c1d8828b051a232c81b8287099e0282461c5cb059a183a436c5450adb16dc8be45458ada237c46185450b6a213646988d70a623a6c322886d1099230e325856c8a8b236c46f85af0ada0194031859522e614b446988d7041e230c2a2456d91be4d4446a864111b6449c3d287710b4a175443691890ada1e7437d884d0c3e0bd2436c33710d94d4646f888711b616bc9a988d50c82449c3d2877126a20cb48c488d50ada14cc46b535380c601942c985b511a6221c927832d0a5a21343228e9a9187019403084831a72230c3218ea0a6a3175c46b534f8a62083c2a2534d8b164be2037c3e900dd428e14c90a2a69305649a4521981c2486290bc0df242d04c62648130a5bb133c96e53238b9e4c8a9a5c10724253ede2688fb68457016c11543a980fe0ea21d6c07f07593d0e02c8f42a34701648d15349835a4c523cac15f00de3af43ca8013000a40ca87cc07b21f14d1e0228ef4a68b4b64254534385960b1406c533789924cda9a0c7650a95419e2f59066a67f078c99c533d877612fa99dc2a721cd4ce6198832f01b14cde2798526a66b36bc6a2815b1bb54cce148828f058a09ca919c09324654cc6041808709894cbe0a6830ea5fb4bec97e532d81e2028a995c6bf0d0d4ca62c48638a64f078481a53258ca61652991c5390426156a990c1b70dfd4c7e0d381a30212431298ec539214d4a4632a9290a3070a3c14882c704e504c6277813095d32ba45784d8f9b1e34948c18d1aa47b194491e531b8106021419150a78b8e429a691c0871a4521de97d8876a63302f406482d2a5bb05f496e4877885221da6c9c0d71b25412e0df81509e47034c7914d93818a0b4a6c2c1c10dfd307e016904a97e3307c5f88c2e9a470d5c0194d1d9a46364c68e815f1b094c5e0a0800b0ec14c560808140a6270b341484dc789222512691cd271a4605946e34d2782b2056c6935311859a170c145530f8b7a098a986c35f077d499603081c5022649940ab530b861e07140a853099a8a392c1268e36a60f18ec6fb530582ee06840dc8118a203115c87c40cb899e10c40be80cb180b415c26240cb899e4ba426083c102fa032a576d10115da30120bcc17909814c0e32992fb0c7145d601c8f1e97572eac69691751c194c0618792ff822618e297ec65524794bee17092fa88d311a422f86389a7b10a49744bab975634f297dc2e300654be6158823e9757094c1238d3692ab25545d552f79a9239341268e3aa5eb195421682e30c714bce26c84250066048c2245139813a44e2978c49115fd34f671691751a794bbe028812ca5db042c0868638a5d72d642d78a5086530ca471682511a794ba626784bea5cf203c2d388d4a5cb226c3ff85a7111d4b8e08481a2a5c3044423e4c3d953208a461e52df8126068a884c1d901b2024c88452dd8862130296dc2a705b10ca612782591a6d0c9e1938328a5b313543324def81260b2c1464bab9bde2ee24aacbab090e2eac24a8954a5ab00640138376925b10bc1e042718952135413884831dca24b2945c40107494776247897097572eac247895287730ee475850439832266c2448c309bdf2f1424489608773410c1dc8eb8925b2b5c496827095b716b451e492d86d2120c25484d50c0e13d4868833922764b52303c607090e1254496460795b6123c4954271865609c430384a909aa18dc96c844905be0c54172812506d20b9c1b180cb078239848ee85f50a56399c0c781991f8a0f9c6f78d791bb605cc07183cb0d8a1cac20851dd8c7a13548ee51b788fa3fdc23b508f874a48b47554607a5b212a41388ad725b60cdc31e919709aa0c5484786650a1646dc73686070c16399c7378e4b07da0a6407785f5082a08643948e1d0de2083c15e51b7895213547db8ad3236e4a2a96dc2710c7a12a426a91dd06d209c296cc271094612a2847c4a9084605fc3418031211d4ab69568e90a11f1354419908f09894b5e18d830ea5ab1354966c5230a5613dc0ec4e139c2638842de8e1aa59714c42df4f9187fe3e425f8c3b117e1307620d8419183909c61958270a4af04ec6ed4271958e09c416f8637253212a492b92ca84e34a6413892cd158d4b4e3298590a59f16b453b52bf883610645dd52b589ea37e293cc01b025a406292bc4f320f9477e26a9146a3bb174c33250db89de436a8b6d2bf1ed93b7692b84a902fe1a0c76e802501b20eec278920aa27f106489f513d89aa41ac33651018836107c60042718952495c26a817f09e61a0c19d920b22da0ce401282711dba4ad406c505589b21122610c985091e3082254c32b09512776245849712ed12a682a89dd065612a2840c2c9069512a694c84a905be2aac29886451d3628ca7e1c5fd1e1924ce29d91dc8f7f125448d44a986562b3494c84a90922125c24184b11f86495c3df892b0c7a13642109081024a39244998ac58ca2477a258c497091624b2254c9dd065644f496984210c7a4b3c94c864d066e44040b88aab0a62191483b865b0f3e1d143bb84a909620ec41b48ac48953193429884df095249e2969d2cf25320cac8dbc531066e2b2420f9077155515168db8544a59f0cac96752d18916124456d445988b21e72967d13d159605fc31e8423106619a488044af891612ba947c49f2101087e029821ea4f7172493d513d865641541958acd227a)) (q (ReplayFast.packedGroup 6 0x303e45a84831012047449248b5890620242cd88b50b4216b42d58c0f20e6230631286270716163c3148477080a11f40e3865f0bd24d9c4604c0f823a265a45ac483101218ec45a811d132522d624188090922125445a8483101212542d3863b0716263a45ac4830b3622d2460c0610236198431e80d9117340643dc48b58cc218ec1d2922d1d5a14ac4c248098b3618ec31386250c7a197c3148809118222e460988b50b4e16bc607936526d23042460c59b0c4e189431e865f0c5216842d685ab182e22fc460936b183120262cd863b0c4e189431e865f0c52201c5418809151216a42cf8a87150a4dae1c5936988fa163c23b81c7080a17a406c93678c2a03e41d253658c7618f41c58c0ea6c718ec31e8bfd0b5a29f24f9c38b13e5435e29985d70b46435a80bc63d202d489e157915886bf0d7c25c83c6a10f421c9135361860e053a9afc26706454d762e78290a6b7255c1958948a6b3173c2ad52fda5fa00ca2d9c5e50b664cee2e3860c9c5f101499d4e1788524c32698c63b06b60f842e791028b2f385c2cb8d309c2f38bc12682491c2d38be70782531c5d4d5e25183769bcf06c40d98de6a65b039c12c85fd0581074e28881d2a487015c07382950175483692182531e953b5e32184e11dad0106020932ca24f2aec1078a309ee3106c298854307623dc288fc41f223d385632291269bdb042408684c0989319840d04c4380fa01ec6f64c4187ee4832551c0dd00e12a861568272953b2a7470f8e4d048e38ea54eca9d04aa092c7164a9d9c2a093c7064a9b9536310c54f8aa70b3a2a8a54dcc4115422a742d18a9a9543167c2d48aa09883169c2d685af1881310e6248c470b4a310a624c5a10b563122921c03b24854d5612c8072a6a700ec78f5185a30a05ac0af8ddaa6a304140a0501b89a2406a973c10502e94a5e1fe84bd078549de25392a29e973d2c15d524b8cd6493a2b9c5730c71490e129806ca3f30d3c1f7837ca3c300dc78f51c7838e05528d3d1810f6d46660ac8d5ea31301f414a8f0e85830a54160518781ee06e40f64fdb81da3f6a154c201055208f28bfc805008a45f60618eaaa1bb43740dc81a0a097043c8254043808604b28b9c3fb06ba0e3a885d04f06fa41f600780151e2541de1ab90568a2b0fe41f68514a043016402d82f89fa7172c1454f87899213cc2604e59820e054a6fec2b1048537360e281549b931cbc88e4d4d856a18126a5c5e50b1d351e2689060871b14ec1c6859495e340a4240492b8c661304262836120ad237e1fe83be91af235c49784911255236e571929715e1235e24b849515b91d3e27381750d7e1d3a46ac42d08f9234e07783eb1e1d231e92185be918b014c69148bb89fa34f2459c4850f0a49dc76848a58ad2158472d4885852e47e2441c195031121ce02b8f868ff7021404082890ff521b601c810301ca218e0ba932b1e3d21460da844f2629211e1f7834f06f520f628781af1f8d203608791c6901706d47e947e58996478222dc45b10c60cac44147c9865a0c5a22dc54508b61f9440587d302761f22405c5450fa6116c3f2813b0f85116e245845a8fcb1f943e982f100c20c5c6ed47e58fca1f243f287c386561f0a3fac0e700e11f963e984a502760bc43f287f500c6018402f8317103e34841248dca8feb04ec3fa84d90c7a1994178880b00c2006401283171b92155410e480b80c6018402f8317103e34846e582511bbd1f963e982dd0276120c88545c1849217023e9c7a906560cb441e47a99086115619b885685ef1a2c78f42f58a8a0bdc22a849705ea1f2222dc48d0fad115617a889a85ef0bd417b889a88a718bc334907c85ef0bd4011801905ee137c3e4845311061954868849f062a04b48cc445385ea0bdc26f85450c5e138444287e520fa215a1ebcddd22fe351a17bc2f505ee193444142f78c9e0bd405f80cd03da192c18a866900ca018c030805f1bba396471c8d471bfa11540af87d3101a1f0217ac66910da1514326845307ae0cac31f864b0c9e196c3d3875f0f3a199c28a851701da20f437d82dd05ea0bdc439822908b6057c0d680730d161b340e7445b80ca017c6a585691a99114e32585450916116c46343d78a8a193422983d688b722cc1b68e491189114e32784530fd61f8409d87b688a7193c26f845308b6211c270884888b7137c22991a709c204ec3e844538c9e18bc83e88630f8604ec41e43d790da193431f864b0c9e0f5c42388c705ba202c8c385a70f520be21ebc64f0c961514436848b07ae214416e910a87af1514270886d0916137c31f83d70cb61e7437d873908b6114c16e82f9101b159483b44538c9e2124327862f107a41f43f043d78a8a1384327864b09be019403180610832114c6e6880d07ae22ea406c06500c2018c6e6864f109208a440643d78c4a18bc0688027099612fc33283d7078121b6326806300c2232443688a51b96193c42a813b0fad2296436881f0fae1934464854500c2017c24688a51a42376c465c25111870e746ef48a5919204ec1968854910f0bc418b486d8c9e0c5a426c64d00ca0184407c429101d20be24f918a901f13f4240466f80ca018c71884571c71170601d866f2041151640788df0a8a17042dc884c8b8321b446a864125ce492c43688d50a8a02fc00c80250eee221c41785cb059a230c90a85d5114a) (q (ReplayFast.packedGroup 6 0x31b48f88fff18ce00e478f868f0e561b64208900518ee02dc6348eb9094e21b2636c63b0c7a23a41bb83c90cc20b340d1879918de31b480287250d121b54039825118f231c43048393062631ec63987a385e21e8a802c5f50db2104463b83e50386265a7fcc35726dd3e2e16692609e7b0b3414092609e1318f40b290c51a65327e18d8ca698930a7c128869a932f18ec16785cb1f463e94040911092770b3418d8997127603a4676493b804600a46248fa307ca24ec0838c970212327c0d8807b132e18ec8ff8cb3007603fc330862b0c7a0b3c16382cd1e12329c0af812b034609dc1918cd5068217ac1788cf5053a3d0a784c3e50bea3c240f68c710a16022c6768ff90d31312606a893b021200bc00e8023005218f48758c490255382e0d88ebd1e6e1b340a0900502e93126330863b0c7a068c04e83769277008c014862b0c520b3c163893b023231240e080d898933e2c4cb82cd063618ec8ff8cb319da03a4705493b9f160b3418d863b23fe32cc699810f189206e449d4c498c7618f46248a07041e23c249dc02300520b3418d893b19de18941678f3d03d93e2e4cb82cd063634cc49d8cef004600a431282cf058e056c0b28c97194e3ed40dc915f1e7b079428f913c9c17265c01d83e5005e007431d863d0bea3c7c347872b232a104249dc2cd1276112c1758d338636321a49dc2cf058e0b342e58483005e007401180290cc224ec295852321ce06f41fe8d329a6b03a420a8f8b1e3d17061a785c09a6718ec31e81e522720dda49dc6610c5618a449d81ed260a07a245ac8b505d524ee31d91ff127622d49304997803a0b3c1668d32916b18ec4cb88b5090e30ec1078a98932f18ec31e84850916265a49dc63b05d632046458c7f0a2624ea699ceab120934b67b384109a57441c882828e9a530fe43d549058636315a474c0310042445244ccf4723462236009837a90fb092c70f8e3b04923522125c87d04a2092c696487d9c1a095c69b481d83820c8a400c905023a2822194c32925ed1fee12582511a651fce08a81868b2f165c3fd8e0b0fe6165c3fd8e0b1a551fee2cb825504ae092c69a47f3849e34a21eac3d5096e4a8a3f7c10702591f9e2e591368fbf18cc3178d4a8fbb102c28d425b8102020c79e401b8fba096c04080830036067c3ef401b84b600a400d87fa8fbf1f9c89987de8fbb096c9c180810052006c04187f30b5e1fbc096819f0fb91fbe1b693830fe616a412d8f450fdd1fee7a281268fe7096c7a287f284b7096c4468899270616bc400425b84b6078440e87fb06da1ee23fdc01b111a00ac43e8349226a085c3fd487d817a006c755802904b607840938d1b068e369c12c87dc903b223440e825b03c24e0c2d487ee903b2074474425b911a4e1c12d887ca70f031c05e832b03d9223606380bd111a07b40f39133104e4e1689984a89fd302040428fe8911b4e149c38801270616b4446538783c24e149c187dd0b5a1fba9c2c59b0b8e4e141a38614a70b031c05e81e51073171c26a9084903b20749c147fba7061fec2d78838a4f3133c01487e924f14e0e44f832b11014e062e4860c8ef70ec43bd84aca6ff174474f537d8c6218d42c75113810202148894e0b84a2096412b8e0a9fd702140418feaa6f710a426352bd883e0ec495e87790b7d4dde26c90909793192c5e45237851e0a4491b8fa4a24327f489089a28f231e4443844f1877613c425f5083851e03d4050507f8c76463a7bdc4fd1f29230631d88c09e6b0e4c66d4c93931a102c4b34aef8c5600ac042801b01024c6c88a882695bf03a40738cde946f3e7c2c84a358202050a118c1f3049208c24cbcc13041e2a2249fca3715dd24ee79a8a8c91830a0410c476b8c7618f451a820f15bd0bae175815d02ce1dac6538c9311730bfc18b476b90121daa45ac63b0c7a301c1078a80901303dc21b476b85d605a462b85198f920c6a21bc0471d550bae40482eb12fe18f4485863b132624941078483023619849bb898d086e266c2a5876b0e3e236c28c9097034e259c044854788160f4a28cc63b13262634492820f0a96253c3b5875f0ec61d0c33086250cbe18a40e588b508ee137c28c840b12ce027489c9083034a0e9c83f8982886f120c31e8973086e4ddc4c6863b1326249410788c1132e14bc2a38763127e253a45acf7b26d90bae31e82eb12a60cac4a242eba6f622e44048483086e12449be89750f9e22d44be937f05d625e245ad37b26fa22d410790df0c8a251c19b893aa6ff16dc60b537d89224df49ad48c18b6e23029bec48326ed4dee241863b0c7a25dc4b6849126ee261249fc63b132614bc9408337127d4de67d48846a6ef198480851d183c21492175c52f0c8219648e8879f05d61d942a34f199e32150a673c29f052e339a9bac1f326e70a5c1175371812e0a429b7c3d906ed41060718847079641029b6c39319e54dae0fd88c4a6d3419c7a653678a0a402a9b2c5a3132125be604849712dd4d8e2488495130d41ce08e8a0e9173046c330863d11714066248849513153ade0a7802d0489305e330865f182d303e717860c901320246074c178c2a3adc2954c0f982e303c45a4c178c7a4d8c6004c0f8c76303c08e897e981f16b448bc49512ed22d631e891714fa125454848098b36120c31d8809116a303c24a891d0b52167c49188c1123d) (ReplayFast.packedGroup 6 0x4d4c6b485130d0a1d3427553b798ce0f9c1f483eb1ac635846b4899722e54ed603e829b049244543d553b3829e3542906c29524194e3e2258457271d3efe0da81b3035e35446a98fbf1aa94ec638293051d1e3a146b0855d06fd3a961f58ea4a75f0fb46b253ad8642456c1558c670cd24eae1038272a7530c849124f0981f235741cd93a91e1235aa75cceb91abd4ea607b8d551aca03e46ae839b073235ac6b385fd02c2144c491891b0c2a198c29553178e4a1c843589316a74f006c9cc53a580be03e406c480da06a20329d1c2491abe0c046ac50ad86b242b29d0cd5f060235429cfc1a9035a06ac6a88d5308c6043c0a84f7d9efa359a9cec5fb273719ac6b641c7838e05429c4c24703e60a5c1f480ef080a0ffc6b48d6300fe4e246aa81af22d2158c9ccc3a11ad54e2603f83e900ba4e243868f511e2e1a7c11681b503660bc46a88fbf1aa54e261a79389272f0df42b18d6a9d6f01746ae80ef04a600ec03886850e0a3cbc75b8d59052e07cc8f8822d1ada0bc420283ff1ad2358c8798847036a06cc2258d51213e354a75bcd5d01de094c01d80710d1e1cac34686f10d0a1c149cb855d214635b420283ff1ad2358c42384571aa20c2c75b50a39aba094c851539787ca03bc7cb8d6307fe35b42fd84e389c610529cac0f7219a344c129939380764e1a9c8c3431abd4e3e0ab8d50a4133ad4904538d8376475a9c5c32d03d94e26423844b271235447d6c1b91f594e2622883a31acd4e1e07480709eeb3dd46af538381de17f420a536f874635aa9b4c39f1acd3d6612382bc9e7b3fe46ac80ef0e221c843c08f5107ee1054271855d0f191ba61808d5e89c70fdc3c78f9706fe3cf46b184e31eb235a2131c29d04c61ba42f0534987fa0d7a982c2fd1abd46c603e91b0a5ef356c84e8d52a58b091c954cd571aca3fe62b483f701de17ec3758d6b23e2344c1d18fb11ace355463687251ea20df41bf834d069e3cf42268d631ad20ff47fc83c0a3e303bc14f824d18811ebe25e8ec68bbf158412787090db61c042ef85bd0f5e358a8f1c5f9049e0a5c02d81f1001a005400381f71ab60aac1398321057a354c3778f510d1242940388d611a26478c6b483f90366476a8f1c0650802072485c8d6501ee0fb496281ab1aa9177e2fc8561052e177a762c5f9049e476c0068ec4a3b70a5c02d8f0c989315848078c488f5f093c25bcd650dd635847638d650dd635841ae80650ac202dc0d4801b052e319c8ed8d53036206cc6a88d6908e612e425b917302a2055400e82f1260608cc36d892b0e560f243d751db897a35a40da8d51226f476c6af511587da0fac6b691118cd635a2807c003001a403a802c07f07ce1a6a7ffc11326053fe60e581ad035635446a991cf10193e2e63386649eb30fa47ac87810e223d44390837d0f5e0d341e490569eb30a642fd83e90bc53d066bf8d5e9e7b0a642fd800f01de0fa402e8f408dd71bac8518f09849e09546af8d591d733ce46ab46eb8abe0a642fd83e90dd61c442f14d7fa052354c0d58f991aa934ae755839b003a35843d1814e9a4b17dc6b24cf19d6a148a2b7c5750add31ee04981a698df419c3084c0791f62404248890a88cb125424b8c0688bb119422e8638932f11ac2388efc927737ec69281631b8923ce0b1816902d635fa46dc0e51eb1235e46b88da916b23cc08e89b682f3133c0bc43e3859a0f8c48282cd063622d41cf8cee916b31bc64388b5194e017c49d82eb0896484c45a8ca7192e114422781bb19d233c4200899698df24ec63d48b5916a0f8c166839f1209316e6358c5a916b072c49d82cd18de18f402188b49953100c6544cf58c763eca654d34d0b1600c41c748b58cc20c6c7d78d3319de14ac45a8cb2993f06b4228814498f718f40214c6f87c60b344824c6d87d2478a1f1c2cd06360f8a337c4f720150f8e637827701020f8c49d863d059e0b1c1668c7b18da34cc66a8c9f192e19bc0dd81ec8cdf17d4654850b02b600ec3308ced01d219bc2918d3521ce0fa40328ce89953142c0ad803b0bea0f9469a8cec993f02040308fb50372457c9b481508cdf015c28f8cf107d619bc34293528cdf33c40da810100fa1ab43b0931523820a6c14e866f19d233d420190ea98db06646364c7b98f61984295863d127631bc95482cd194e34cc1f18c7b0a1619842938f7d192e06b40b280e51eb64d4a63dcc6f07c624ec31e82cd0bea329c07292a91a66059445a8cef19da4d4c63d868f0d5a1cac64f86d919e1327e31e84a51efa112c9a48c9698f7039401d868518f633bc0b5935298f71c8434280e50c7a129478f86d902be33c42318c9698df31bc07485cb07c600ec166831b18e2022c34a868900e2095c1248cf3198a31de2db8d2a87c73cf416683e318e123a6029837687c731bc79e8f8b04ea23a431d910f07c624ec16782c7059a17d4074863b0c7a014c1bb83c91ffe1e1c34c831b25de34cc395815b0822325c1f28fb498e703747ff4c71863631c2637c2cd063633b2636c049025d31ae026863b0c7a3fe21f1c2c7059a0f8c07280dd19463d9463543e3927618ec31e82c7059a0f8c65b8ca91eca09d40298f0918ea23a48ca8ffe87c70b3479e926104ea23a4330863b0c7a0b342e5805306ee0f8c64f863b00a608740fc80250c7a09d44748377079224ec16685f51e12))))) (q (q (q (ReplayFast.packedGroup 6 0x35846b190f727811b0636087731ac11b0623993c08cef45a46b241478dd2051a2c6c5850b1a18e233acc67016235b41fb855d00f63d0433b4147805a08f2055c0ab052600b411e9305015502ce0a38ebf108d02c62c19328815702ac14980ff005e00740118029005a01b46ac829f052e0a6c6b68d5d1ab6359405890eb274a355468980b323360c846a9826d1d9a3e8c6ab866b0be600ec1248d690cce144433a8113086235441e3815f1ac63e0499591568ceb157405c80ab18ce18e42c08d61207e3f2c6b183c9211902ce6ac82930536356c01682728163356414d8d5b052600b4139829f1ada0ffc6b184031ac20d3c2028d6900460a6c6ad82971aba02e405980b101fe00bc00e802923360c846a991570d823d447668d5703e619d401d8d1307424e5a9e6c75309d94f1e1a183189aff0bfc6bf53c5872635aa89bc1b50366354489b8d52a77701b40a84ea582a235425e4c1af1d491c062b0829f04a208bc36d870117914e9e2de8d5aa7470a9c833832d05b14c3e12687f4a413021c75a51a38566017c03680f906864e9c16c85eb01b13dd6072880b82d63c7a3d1c7a3035e3dd46aa47a3a2d20fdc02e829d00fa02ec3b086a51d7a1a1438791a30f4615a46ac91052402355c178803b00e24eec6a88457111a202a3d1c07d053a0fdc8d1805d22d21a8c78b86a50e1e01b433b820306fe354422593bb1ab21e8c0aa51a380ba45a4352870f00da157433b820306fe3544225815102aa0b8c08993a3215647fc6ab50b3853a4c3a7c6c2a70be53dae8d1837a835301b41498299274a3572036cd6522d206ec6aa806d1a2607140e081c91aa242cc6b48f8d03523dac6b341a980da344c0d483991ac13e360d48d6102c23e32705c1611acd01b60dd8d551aca45a40368d59241235ac12881c91ad207140e093c51aa2354c85980731c161a2a904c1a9237f0e4c6b0516981d203b48df41a983524822694c51109d506a60d48457279906a66948d65037635540e48d690a220fa40d493c706fd34a66b281bb1aaa0fa407687951a2634a46b3806d1ab2158c9b74d29a2d235940d481611a524f3e35886cb1fb534a60b08d289893094414f8c489fdf3fbc1e353cb8cc618529a6c0eb01ce46fe6aa88091a2534a60d481c5038207246a890b3237e35a2036c1c500d91bce75e868b00e501b6069806d028b4c1411e406d8182007c755916900da354203ac3f5040501b6689814501ca057c03a8d6d269a07e46ab803b00da1a1435681a903821bcc859814080eb344c0af80e5028a06a49d780752796000c002803b1e86355c14c829d1aba34a46ad53cba78a051407280751e3a07046a94145a60a05129e4c6b70e1e0dfa0a2c0c101a608f400f81451d564f14689414581a608f400f80c11d56034c0a293050485051690493c91ad615e46b6857f1ac20fdc9e58145279b07246b453cb81a608f40fc8d571abe0c4c6898d5f04a60d0c6ae41459ac2115c2ae81a905e205129e4cd1301a6095c6ab8d5f05fa20129a6c0d3047e4d346b0823d05e215740d481c91ad20fd43748d5108ae05160a286b70e1e080a9e3c4eb0ea61c2a9e2d16902be48260e28d50a2d306ec6aa420388ae0dfa03ac2f10182034c11e82a903f2356c6ab807d053a080c03a8d129d870bc411e4d299e0a0cd413545df80ca006c06c90b9055e0a946ad8d591aba01f40fb8ec301ce177c8b44bc9853e0f942f1467381d221ca101c1bb039235546948d68827b08046ad807d03f2355c6a893c3055e115c6b481c903e2157463386730406358c09e8d6484070314101835f179119ce6ab8d5108ae35a40f8802b004a007c06c83fd1aca358c09e8eab1a2504f61a7805d00763e5c33d8707027a19ca379c2011ab607e46ab802b004a4f142c586f3241235829e2c44b00624f049da8d60a78708046ad81f91aae112c018802b004a0a746b682051d6a35a422b8d610b164f06201838e840b0a746b682951aba1bcc10253bf8552356a9dec3fd1ad14eee151910504864e8c6ab4fb581f63ed2212c063061218e41ac8113084a10ca9dcc39b1ad54ede1a7837ca73f0e546b0477387d235922d8c7730b613e361cc8d669d87006c2b185611ac23e346b646b38e02178a005c00b001a1aca4cbc5fb01de0a4c15782ab1ab2356c7fc92c51aae1c247618f588f5706b49d046f380fa162c6b0805d0af235ac06d80c50182030c05e87ab1a2603dc9d28d651aaa35741f485fd052a095478682bd035e1bcc6b4872b273e31b46b347ab8af235ac06d803b04ae01c4342868d0f561bc46ae8295057a17f46b247ab9aca1eac1f483ed1ac2162c6b647ab81f635546b280db018200ec2ae807d18ce265c6b0903b08961eac14e8d6d0b06162497f8d51276b115c88852ff8616055c90ec11125fd1eae02b87ab0ec235440d58d530616427a4cbc0fb1aaa359401d93870aba1a143478f2f0e56265c6ac858b0afe35b46b585f7243a3c6e1c88d66932f07d414d8249045d117678d8070840b03e468980fb1aaa359406193b51ab208149db823e840b03e46898d6501f635549da8d59018611746b08205047d117607d8d5501f2344c0af81ad00fa015c6b280db0f2a115c9a98d690d0a1d8414e939a840b036c07c8d131aca03ec6aa93b51ab2080c102803102be06b40628c67071e117422589971ace) (ReplayFast.packedGroup 6 0x42da17bc0151aa220246aa81ad04da0454011802900da0e241cd8f091aca35ac06c916905660a941578d6d1aba3b146ac426da22a359208acd65005e04541c780151aa2008c01483f31ad211841ca8d1321a609b40d681b11aaa354c8758d5d275a356c1c98d1322d235ac9aa868d0de24cb2136c02f022a0e3c1f98d6908c200541ca8d1321a645a42258d51015603fc0a0826d21763af46b1868b05ee01cc2b98d5887e745a40178115071e112c00a8d5100b202ac07f84df036a0fac1368d1310120e6c1cc83f31aaa35ac6b385291e8e4c5c36c850f10ea168c470426d805e04541c7844b002a354405580ff096e05041368f46896f02ec00a8d5102be357c1afcf9b1aa9045605d82f1002a354405580ff005a035c1f2840107f6100c1228d691ac635946b68d59036a01fc8b481151e8e35441f98d1321a631241cb8d6a822b00546a88401022a35a205dc0151aa202ac07f80bb07ca10041fd8d691ac635940da807f22d23d5c08ac44f1e3502ee00a81151d7a1a2c1ca8d130af6356405d8d5d096e4d349aa93c485ef005401683ed07d635b46b490c305c61ebc1af8118817700b417b82a3017515ee1ca8d13022a3af434586b51e2e02ac119857b1aba02b417b457b8156051c2b9c2512789051e0a38070846709349878147800e08b208ac0151aa215cc05b81b5035a06c417b8d691aaa354c6ae8809022a045c68981471ab209342bd82331ac915ee00a8d5101fe112c23090d3028508ce17b8d5d015600bc633838f0aba16041198d6d0db617ec3594147855e051a2b9c0151aa203fc09f83f31a2612de1c890d287e720241cc8e0b1aa90bde15280151aa202ac07f8023005201b406c93a501b603ec6898d5502be06b409f8f4304db3af400182f6828f00a4011806d01b200546a8802d18ce06d40d681b11ad235546a98e8b022a163411f40bba75e35b42c5823e802b02ec00a82b31ad9005605d8015054a357200ac0bb01ae044c088802f005a319c00a8d59028e35842c6838f029a09020a3c0151ab24d340a38d13005a0444089826d1abe043c6a98111022602ac01683010cea0902136cc6704b235ac6af8301048215f42b941478176030c7fa4015802a0934962824f1a264ee46b04015a69a09b405d810f1aa601ec05581471ad20fe400a8d13075a35841f9856127710fce9a691b10556356a1d6d34d0ad246b4954401584da016c0878d5300f602ac34f8f510d463c5c03683ad1ac215a48b087b1002a0bc41c0844b02a90eb61368c492789051e9d7805b269a09b405d810f1aa601ec0898111015600bc3518f17269a035c061806d05563b146ad8d6b03ee34ac8b08d13028e3582136c0bb01ae030c0878d5302260444055802f004600a405480b7036606ac6b48d551d6a202487582af1ada344c6ae8d59049a051c6208d60828f01b463385df08e635ac2bd838e8177043c6a98113022200bc0148c67028e3564136867b0d8235b41d68d6307e6358405d8d551f6a35743c081b31ad211cc1c784b70af635aa3c0c029004601b413680d90176355486686c11ada3ed46ae85fb07da19ec06d81471ab2043c6a9807b23b502ee3608d6d275e043c6a981ab075a358c014802300da09b406c80db028e356402d807b015603fc01780bb1e6e3fba1f9c6c11ada19ec014802300da09b406c80db028e35640878d53015615a41fb8780875b1b046b6867b0052008c036826d01b2036c0a38d59021e354c05583f3075a35842b487818f0235540d5910a8f03036c361c8091882344a1d6c6c11ada0fcc33d8029004601b413680d901b6051c6ac805b021e354c0898111015600bc63386c3071e157432586390ae235ac69283ad0bc606ac3c08d550daa3ed411791e31ab91b0e3608d6d07e600a4011806d04da036406d81471ab2016c0878d5300f60444055844b1d9635a40d984ab279a02ea360c029004601b413680d901b6051c6ac805b021e354c03d8113015603fc017866b1ad206cc3748d6307e2470a33dc02904da051c6ac87731ad646fc014802300da09b406c80db028e356402d810f1aa601ec05580ff005e1b046b68569258a0fdc6ae93a521d6344c6aa8d65035602ec33d8f371fde358a360c02f021e0444089826d0052008c03680d918ce051c6ac87731ad615bc36080db00b6354c03d80ab01fe19ac6b481b301763cdc8ab86e91ac509b60a38d5900b6043c6a9807b022202ac07f83e50cee09b454986c31ac24ca49628d5d1abe0c8c7f946c3828e356433b826d1ab607dc0878d53015603fc20083fb080635a46b18d6d036612ac2de86c2952719dc1368d5b021e354c0898f811ac210041fd84031ad2131c6b18d6d095616f45494f81828e356433b826d1ab60f9402d810f1aa601ec05580ff1f024ca66b6840507fe35a46b181b3238702ec79b91569f0307dc1f2810f1aa602ac8b085690db646c438781b31f0235a41a78f4187fa358a136c26d1afe357a136c3e5028e356402d810f1aa601ec0558c6701763cdc7a080ff005e00b41368175094e0f142e891c29f030f941be4f41821e354c03d80ab07ca051c6ac805b01763cdc7a08d6d0d3e3d4407f8d6322ae35a42008d610ad24eda7a0c0ff080a0ffc6b491571ac53afe1e38d628ee701b412782511aba4e9468946e9878e0f0426684c08d831b046b483f507e2)) (q (ReplayFast.packedGroup 6 0x1eac6ad801f1aae3aac03e83ad1ac201741d08d6b01b603e46ae8d65052a09541f48fc2875b0eb40be8f091aa10eb60d48d6d08060e846b5801b00be01b415980d883530e846b581a90abe4e7a0d4cd6526d212dc43a83951ac20e846b585f722d20fdc02e801b1012355463687250e563d441be837f069e112c22684511ac635a46a883ad07fa06a435244b7872a35841d08d6b0dd6357407c85f722d20fdc2ea801b1012355403685931f3e0e7c6b38c6d0e4a3d441be837f069e11349de8d6287e70a5c1f4856327061c947a886d51fc1051e1f481ad02c211440a3800f1131051e0b08146878f002c9dd43ad9aaa01b40d781ab1ad2354c1fe880d097a14221c0c8091aaa002c28885131efa35a20becd5f00163c520a3c1ad08a23daa08acd611ab204546ab83811ada47c437593991a25045614b805d22d20f94005806d1ff235b41ff84051ac635a403f834f022a442c35187610d3e158c78b86851ea235ac1bd938f089a0bc41e38d66822b002c03681af036a35546a88809022a344c423870d0e1e3c5c347817d028d0e0615a80d700da4e2475b8d1286bf35b41ff8d63080a35a41a7807f00ba45a41f2800b00da08046ad829506be1a7c7a8837b271e115c9d0435f84c23efa17bcd5d0bfa4d3420183fb1ada358c11f81f90402355c6ad82551ea909860da93a0846b4c149004233849a0a5c9a6800b00da1a2436a80730466434c0bec2f1029d05169c193c4822b002c0368fe481770a8c0a240ab835e43ca00ac6cb0d123dd2005c02f0176358417b8d5300160f941fa83ef075a35a2005c0151ada002c88840158cee05f405d8d61002a354400e82611aba35940558d550f2a3b2468940ab86be08d40058d69004609846ae817d022a356405580bb1ac215a4014880921ce0d1c07d8d1307fa364c16c90fb0492358c2fa870d1aae1d5413a93a70bc10d7e05d8d61022a35642b4867702fa00546a880ab070206b43618d5484c302ec6b081151ab215a433b817d002a354405592c5070206b46aa88091a2647c46b24235822a356405d8d61056635b42b482a51aba265c6b2417d8cee02ec6b080151aa211446b3844b022a35640058d6905ee354c0118029046a06b46aa88090a3e19ac6898d6d02fa35948f88d5d21ce0d1c8af417d8a3e030c06b8eaf065e05f4910423586be00546a881151ab208d46af813b05e202ec6b084511ace0bdc6a9805901561a7c34e86891e9e12dc276822507e635741a1909d04c2356a1f9c24d049e0fca276c1151ab20bdc6a980151aa2016405591b11e26356c0f983211aae09ac7878d5c896f08a42b1807307e508d60058d69046a4e6a1e3c1470746344a11ac1151ab202ec6b080151aa201640558569046a0d7e0058d6905ee354c017807f1ac60ff41af43ad9ac60d7e25e83c6801700b40058d59055e3b0c0058d59002a35440da80bb1ac2115c17b8d53015603fc33b8f5700fa06169d48d5a80170d7c05d8d61030a35b42b480151aa206d422b80ab01fe19dc0058f5686bf0d7c6ae82f1278e357a0c2c35f1aba00546a881b50176358422b82f71aa602ac07f806d054e19dc0c28f57075a0bc46aa834701f60d040bd81e4830b0bdc6a9802f005a01f403f8d5b030a358a1d6c35f1aba19dc00a8d51036a02ec6b08457015603fc7a3815f2332468c689435f802a35440da80bb1ac2115c05580ff269a0d7c68988091aaa12dc6b683ad1e8e05849b443ad805a01f46ad83ad154112de9a680151aa206d405d8d6108ae02ac2b492c507010eb617b83211aa50d7e9a680151aa206d405d8d6108ae0bdc6a980ab005e00b412683810ad235b41af807d00fe356c6b182ad030b0ffc1398185078d0d7e00a8d51015606d46af80bb1ac2115c07f8f471eae057c1af4381a09e41f41c042f785ee0eb21f9d36f1a250bde17b8d6d002a354403d80bb1ac202ac011802900da0a9c33b83f301b24e9407d8d131aaa35940af83e9220244421f9c2f71ada00546a881b100f602ec6b0805901560f941ff84050d4a358c6b4870f096d0eb617b8d6d002a35440d8807b0176358402c80ab1aba4d341d686a50e1e0fcc1ff84051ac635a425bc34f08ae0dea1f9c0bb1ac200546a882f71ada35743358d6908ae4d340d880ab00f601641d686a50eae00bc27684a709563afa1d6c2f71ada02ec6b083f522210bde08a8d59002a35440d8807b017635841fb83ad054a19dc05d8d6107ee04546ac80151aa206c403d82f7075b0eb46ae42f7802a354408a8d591abe02ec6b083f7036202ac03d80590d4a1c3c35187550d3a1afc2b480ff005e0d0c2f181750bea129c8f38d1305b203146b283c71f2e358a11ac6a30d4a3c5c3878fdf0469045601682af028902ee17b8d13022a157405d82f1002a3544055802300520fcc6ac8d5f096e02a40da81ad036204dc6b48d551aa610041a2909d21d6356c6ae81f7049a08bc797868500e512de05d83f31ab2357c17b8d1304da04542ae82f1015600bc00e8023005201b463384b70ae635741a183410c96466c2878251049235ac6ab85710c72045c766450f817602ac08a855d04da0bdc68982f11abe15cc6ae83431aca45a48d8850f1ab515ce17b8d1304da04542ae80ab269a0934807869a8a1f42746a9807b0d3512de15282ab1aba356c9a6824d23610fce05d82f1005a) (ReplayFast.packedGroup 6 0x5141e342338352344c05b82031ab209349a68072828b0a8412281151ac201940d48d13016e080c6ac824d00da05146a881b1036a354c6b480831d6a35b42ef93c4828b359412281151ac2080c6ac80b70352344c23384731ace35a428682330e4a0512150c2bd1ab6021412281151ac2019405b82031ab20a5c0d48d13049a4d3402b806d05421a7c03f8d6307f603641568d6d0586157480742c3822a35841018d59072621d42b08d6a857b091405b82031ab20a5c0d48d13269a015c03e869f054306a468980b70406356408a8d61072208ca130c1ad1aa909166b282451ad204546b0806507da0f9c6b692091ac509161f58d64846b0bc4005806d026e4eca09cc00b00da112c09c8ea4822b35941bc80b70406356414b81a91a2609349a6806d23e204541f48d6d046a356c04282ad01b201846a882450f66015c3b0869f10e63f5c34286d5000e01cc09d822c846b080c6ac81a91a2602dc12691f11ada0de408a82b3046a09146a890010106354c0d99110848b06d48884235840635640fb807d07d206a468980b7052e09349a68057001601b43b0869f1fae1a1436a844b00e608b409d8ea484070abc6b28063016e0ad40d48d1300da080c6b5801b04b2036411a82f71ac21bac6b6835f080a0ffc1228d691ac60bc413093a108ae02cc42380050ae108d66b582350712358211ac55d0352344c05b85fd04b24d343758d6d07fe358c7cb870d0de20b0a101c0b70352344c1c98d6107d2080c2ae85791ada0a642fd82350542094c6ab8f3d0bc50a869a681a91a264e1c004878f0e1a098e37882bc846b17ec1f481a91a264d34342868f0e0a1cac27142038726358405b82b50352344c03690fd1aae00ec12993870d1a1bc4851823f06be3bda05bcd5d040635ac1ea80b71ab215fc11a40b79aca35741ea806500da117405b83ed07ce35b46b182a7010e036205bc0b70542356c14d807d0352344c6af8d6522d2357418180570d3e1b544439150816f11741508d5b03ee357c6ae83d500ca0c0c1018d6b00da02dc152834301b20e0416c80871ada17d46b185bd04c511761508d5b03ee0a6c0d48d131abe35948b48d5d07aa015c1f2840107f6100c6b48d631ada11746bf81b51aa1117603e86a30dce42ca150c1a91a2611746af82491aae35741a182a088bb35948b48d5d07aa0194181806d1abe143c7d2845d07ca10041fd84031aae35a46b18d6d03e601fc8b1829f1e2e15cc789450f9abe35948b48d5d07aa019418182031ad606a4689805700da356c03e829b0e123c5c152850f01b20f9420086a31ad215ce6bf91531aa1143e6ad8087102a358c2bb8d6d0b7a206222ecd5d0406086c6b543d588ba35841018d6b0352344c0368d6507aa356c0428f9f1ab24e4428786091ada0a7c2be821b0492355a1ead39107aa358c6b08d6508ba080c6b5806d0ae635641518fb91ded15ce18181a91a263e5c3838f4f040635ac0fb8381216635b21eac3d527220a9416c450f80da46a47d243d588ba01b40438f9f1ab235946b082031ad606a468986091ada0a7c2be82491aae0f541668fcf05910f561018d6b0c1235b46b2860b18ce19940d48d13053e15f41248d570542356c3d183d51ad10a86150917888bb358418182031ad6035c28786630ae64e441c082d91ada35942fa845d18ee356222ec3e50352344c14f857d0492355c13a8d5b0f4607dc22e457d8352344c8b48c408af70aa4782828e8ae74e446c9450f81ae3e2c9c891d888bb098c6b485bd1e810c0e1818d59040635ac9c883811ada15a422e8d60896f14347fd938688bb080c9e243818c124b6a108c24903e600ec9c382110da21a32181c55d0469080e101855d0a1e080c00d806d0ac2158c6b68d6104d70a9c7c442038352344c10180631ab209441358812846308c417dc03b08b909ae6af820300ca018c2cd8593019e19ac1a18df905b1080e00d81a91a26002c633820304a2095c6ac8d571abe3c140fc830305f642b2101c3811ada006c036820304d63562101c4b70702006c2cd806d1f3e0e246b0937d1aca006c0058c6722d2080c6ab8f0503f2194c85645718e1e1a3c9c344b7896e143e11a8d5889db3bf411f42038352344c01d83e5001601b481f80711ac61a141fe87051ad20dfc10193a1271d12de1c08d6d003601b4135c26b054a0362135c29f0352344c1f286770ce2358420083fb1aca35a46b185f7200a1c040d981f71aa6356c190826b03e6355a1c0c01b0352344c03682a71aca03648b4840307fe35846b18f970e1a3c5c2f78381207e00ec6ab91051ab21c241f9cd5b075b09ac190831d1d990e060d48d1304a2095c6ac91051aad06a621b84b7035235b41f98d590b12160c1d08d6b01f235746b283ad1ac20fa42ae806d18ce13b46a8838127061c947a8837f08964bfa276c3f31ab20e846b580f91aba35941d68d6107d2036c25b855d00ba20246aa805f001606b427693830e4a1c847a8837d06fe003c1a787611ac6011c9e18d2289db06a46b68d6510123554288911087e70eb46b083a11ad635941f480f91aba036c06280c3096e157400d88091aaa1dcc14b84ed07e512de1d68d61074235ac00d88091aaa12dc6ac8563086e030c06280db01f21dcc6ae8d6507e60a5c1f484ed8702468488544b7835235b44048d55056237f488392f921fa))) (q (q (ReplayFast.packedGroup 6 0xa0405b480989a614aa3fdc03b04ae4e1a3d9c4e90f631d3436347af824a048c49947ad8a5e167c243867a8f57124484347a3a46219723cac5cb202d1e069d582888ee7193493e8477065e4ac23aac1dd0695156e11f91050a72156a3a5c2d10e2b171c2dc86148e1b3b4c8da470183f62a82375c501201515ce2e582cd0ae64c4a373c5b904d91b467e883a48d8b08e4105445988b2195a361d0d50cb11b0626a8ee48d6b046c95d46b38716194421084768d4713548e8469d9a9a0d2a34dc48f24ad1a5e19589e88cf73b4492985428cef48ac25f44ff8ca211f20bcc4ff02f119d608882e88ce3303c30a46478a6a1d2a2f0c47d020e46da157c2af0485177e2d2864689db0c3c15784ec8b7b171c2ad458d9bea372c0af8d368b03122c961457d891646d22b9c219043a172c7bc457188c6412a287c3e90f29138e0b38fda88bb0594436443b88c6471a1f9c2e305c218021f8c11d13dd0f562bc8dfc878f192c27b835f8bde19b2181c0c324fd005600a883c85ef0fc486341a1834601240d041eb809e012c0d240c7817a031c0f541b7821206dc0c442c381e60b0602480a0857b0ffc8ae42ad881617fa150c2a11c7e38a41248d4e85431fec69d82571c2109b62e582cd0c2908d611a86430c8a3d34136427d8c3210ea131c38b22e108d611a82630c8a2ccc19b8b8284eb174414842638bde190c322826304db2c9c1968bba84c7191427a82631096212458a84a1267e14a2131c337065a2d3a11ac6410c8a08d2130c5cb0c2908d659a832d179508b608e8a0c840b474c1028495092e2fea115d36312dd086e04383fd21c908168e98c2723a6124c60041a9835226344b9848512fd080699a82011b0205a4690420182c6057468d41a9830a4b044b54185892225a20bed185127505167d78614827b174425441398ba244e208ac2b321d102ee0958d8e816f03d402580a31d3e3d4a057c3d913e101b6084888280230fac07183cb095605d43628f370e2a1a5c1da800901190036076900280170134691400780160bc408a8d5902fa354400380b7001a3c146ab8205277d00360d480af0019002e0d480af016e03f408a8d59000e05f46a880b70016356c1028d5703f202ea005c1151ab200440be8d510352344c0578d5502be02dc06d800b00da080409c8d531e3a00d401d8d5704ea085a09cc32121da426c37f84cf18f504566af817d1aa206a468980af1aaa057c05b80db022a355c01d8007052e35741a1829b1ab60044005806d06220bc478e8d53064243b48b286fe822b001c14b8d5d05360fca008c007016e031406180bd0352344c0088d59052e0a7c14d8773049235746b68d5b1ad6355c6af83430c1209d416a4011800e02e400840af800e02dc07d8d5d052a356c14c8d6d052e356405c817d1aa202bc6b081150d0a4ed49d84115816e03ec6ae8007052e35649ca8eb8815f001c14a8d5b053235b414b8d59260a3a3a006c0fd016d001e13680071ab20034008d30502fa354405b80db018606a4689823d04863c1c6ab825304ae35746b580fb0afe35946aa8d61027a1e52006c0071ab205f46a881a91a2600340af8d5f1aaa0bf47cc400d82fa35440088261002202bc34686f102fa35440da8d690362354c0038d59001a0a846ae80b7219a061405b80db273a0b02008c0071ab200340be8d51016e036c0d48d1300ae3cec002803b1e86355c1788262801b01f403d8d5b2752354a003c17d1aa206a468981150d161b346af8007068a35540d688da800f06a468980071aae07cc05b80db028a04543428f2f045a0bc400682ad1aba48346ad822f02fa3544008909d045606c46a9400d82fa35440038d5703e6051408a86851e5e08b46af80b701b606a4689805702be08d46aa8761068a003208ac0071aae06a4689803b028a086a003c145016e02fc00582bd04fa1a1400386db0daa1c3c08a807d00fe356c9b58d62822b06a468980b702fa35440af8d55219a434c06d80570d3e04e41c88d611faa4e1a003c145016e05f46a881a91a260af40af8d55219a09f4342800721a608b411a813b022a0e446b040078352344c003938684fb06a4689817d1aa20af46af815f1aaa0d140a280b701b6015c0058c671e5e00343b08235036208b47888d5303e2356c876909b032609f4332400d80fa01ec0068d5b1aa6471411642bd828a02dc06d82ad1aba3d2c0a280af816e036c0d480731a2500460be8d51016e036c0d48d1300fa01ec0578d5b1aa6471400842ad828a05f46a880b701b606a468980fb1aaa06b40088d5f05e20d0c150807d00f64bda150c17d1aa202dc07d8d55035a036c0d48d1300ae3c2a0a2c17d1aa202dc06d80c5018602f40d48d1300ae09343b982491aba35ac6ab80fb1aca35540af81ad028a1d8434f86851ea20a8400480051e8608a43c791be854302dc06d81a91e3e344a131c1f9016e08ce061823c843702dc06d8070840707e4856414580fa086c6ad4115816e036c0d48d1300ae35947eb8003270d02de08a8d61054202dc20091371ad102de1508d65022a358403282031ab202dc0d48d1300da05146a881b1036a354c6b490b901063ad46ad8d6d0bf608cc11a87ac846704546b081a91a2602dc1018d59049a0a840a28d510362354c0418065036a35a475a8d6d1aca17ec14b934d04660916131868c828b) (ReplayFast.packedGroup 6 0xaac6074a15822e49ca3cdd2d115ca121c56e47978802072454946b787961e1a2f1c1c91ae5162632f860c8b0319842914413833e12a437f41a98352104a25cc4b907fa4c32271c5b9043902ae28880aa87ef0fdc1bf442587da0a642fd85e2828b195423e8d390c6e0512101c3e70796103c0d4cf670119051694892fc820b08140d440b38c861602058c639086210bc01940419cde17ec7254011808a33d40fc805f0742010400d917f1d56030c87e8653084a080c2c4814522fe011475580c321fa194c1d08041003633d402f81f9084a0e5410180ff1e423ec405981051e723ecc2a891e9177602c43358dc51b82375c6b78ddd035600420a2c0451d56030c87e81f909c60e840228eab018643f41ca804100be07e400d917f084a194c35b80b319ea080c07f82f11f62163c31c92f50162109c08b84311d3e3ce41cf866b0a523c840cf855d1f5e0e540a287971c9e39443cd8e548f2f08146034145873e1564790819f0a5205145138a25135105161cf85290bfa0e842ac8f21033e051450a8a1d187e138473546b7a2fe011475580c321fa194c00d8cf503f2017c1018589a5da138e29a821c884b0b8c7574185890e124454640b3872a0e7c0208425016601147d88f21003604142718101033e3aac06d917f0ca60bc467a805f1e720c1410181190c66109c216858f016206146f48e071c0238140d88ea4830b06b43cb81590d621b2c733890b030a0742271cf391bb10416022917f0ca633d40fc805f0612080c0898eb681673ec4790819f22fe0bc40fc804500be36346c880b31b063a346d640b3835636d46dd8133020a11440b080b311fa36e427f842d1a4510961ca804519ea07e402f917f1d56030c87e84250b062eec10e4425a3d23a7a0a1cbe1259e2fb2020c143008237947468e68808301140fc821d09c60ac440281f925f2160c2ae85891f5e35f41ca8eb902861adc1f4804519ea017c1b2836b1b2a0214624860125ea382c2128d871bc6374c9db80ef0e0e1a4c6de8d7104f601026dec03d219136566ca80451b6f02f47554d9586ca138c158880503f24be42c18faf1afa0e540a186b7008a33d402f86011ffe4be42c1855d07d201746f18dd31ba22eec03f93b701de0a546e18f510d3e19ac6f344e3808a07e48bf8e8f09c535f60fc8045016235f411e80d7043a28d61ab8a349afb0d5c0fc80451d1e08fc06b821d146b0dac1e040b186ae011402f81f91a46021c67a82b1100a4bec058836b1d3d1ade6f08e8d1cb505761f685fb0829050e8bf8eb9073e0e540228cf503f2017c17881431b7a39f473a815d08a228d410e86b706ca0dac38788471cf2021c6918c49016247a4908823e828707e4022814309c745f411f414389c60e7c02f855d047635f41f481430d6e1c3c729807506fe11447048e8101ee086a0a1c2f109c63ae41cf8fb11b2a3824080815d08a2050a6bec4e3072a3ec47014bbb86ca020c30081172605138e75c839f072a011467a805f035a35f478382f11c8a441c2ae8e8f0b062eec3cb86b70d621c3c3658db709c639da6dbc55d010a0fa4729807506fe0d5c228930326923a025ddcdbf1b6e0fa45dd8451279139167d78f5f008a3a7c2ac8e451d55394e1f48e7a9c8b03c41464d7d835a3ae41cf839503f236f473e8e7502b204042288d7d05523c1411e8e451ca60a4c158807d01d63d1c1fb8e7e9afb3ae46de82f11e4240e46be4eb9a2fe3ae408682e303f2011475580c31d6e43f275cc0451d723aaa73dc37f276e114473d4eb9808a07e402f80bd1d5d3ade855821c9d5f180410e4e8f9d1e3a7a752c45101653a7e0228fb29d1f0e548f44e8d860245fa745c52b037a148a13ec72f04f938fe32090d69c53012c10e4c3f9d1230fc618848518311bce0b186f30281384624391dc9c17018c019823f047a10c485540b187fe4be41e184310161373e1ff83c09aff02147464d6d80f63cca6b5c44f101902ae1f380ed01563e123f9c1c1063e1fca6b4cd4320b24952515c0a712d526ae51589ad0b3e26aa515c5a10b5a28aa6b3c05900b6373a6b2c04706ed242673988a51c7508b611689089ac7067c8b2818c9ac301f414a869e9abf2c547d388469abb16e46894d5ba40e150a6acc6310c6a16426abc3ff0785355620586049aa712447794d51893e04aa6a7c6410b4e19626a6c5b51a7d28962cd85af0b4e28949648a209a77046c8974d1582c23452695c0810511349e0178021025d34960a681189a274c8c3004c9f934616bc4fe4c7781924bec32a8f3098db41cc4854c6785b20a22276c63509d931261718600988330fc2498c18984f0bd48c54c0f8c6218ac31b93aa980304440a94bfb8c6a18c41828590902706ac409445d835611720c2c4970309051e07681469777058464f4b8381da31b259ac07d24852cce0739354819700b406542718a8209c2593c24d21e12c561f7919c846b142c11a4aa3a24a4e12278c4c909e12a4e0408fa0941b03748f04997859a3f4a4b9c03715450e36328838c90a30574428496f8b964c4a4b5c4cb20e10b0e0cc82c2836f063c0db49698c9a4d9a0c6c1bf031924ee02f934691c3172c98848db89aa41aa44cc2e32601220e2e5918281970074065486d82ba349a425c2e11dd520f60799044903303cc8e64815809e3bd2409c0df03a120360d89350816f)) (q (ReplayFast.packedGroup 6 0x213632587d70c7121260dd9012908b031406a81e49087141406c484189b24224224842700c503f607e87aa9063209c3d5482fa24a025441b84f70f550d7e326850506bd018e03181a4905b1f241a5482b89ee13e4300c32f0c01208e18b8f3e903f0a2c147881b81ea0b6240bcebb245d205681490dc902325a43d54681a2d61a042be480789aa0bd2052c0f50149006600c8d7e828b00640a240b1803202c2401c01910291fde00c8d5c8fd7006463b47e18032344a3d7c0190f5d19c600c867087e700641f9421b8032086a3ecc0191e551f5e00c89328fab0064562400b8032002a3e9c01911891f4600c93a2822b006408a47cf803233c23e6c01918dd1f0e00c93028a6f006429b47c1803248fa3dec019182d1ede00c93428f57006499c475580324cfa386c01920cd1ae600c8e2e8cf3006443b432780320c9a30cc01925e5185e00c913c8c17006497d4601803244222b6c019210115a600c919a8aa7006430045478032439a2a2c0192171150e00c90ea8a4b00647d1445b803241320ecc01903b1105e00c88da87af006475a42c980320b2206cc01901b100ce00c80328753172c96442ff89c21c3217ac01925990bce2798f87125a130a113c2ff1b99089681184c283271eac30b86191056150a0bec20f0b42425209bc3b1108104d600c833126724d0c3aa40d18816397a067c0191ae60f1c1598f2a819b00b495940bf899624aa035c4f30cd901a6279852480cb13f423d4063a642069a030c2fd0551017e1a3938c804f08e49694025820e0542011d21d02a10066012845b004a009c0118019108604b2012c05f019e0d1c01280611052201a030c0270046006421a812c804f009c012805f0f7a033c1a3918080bf1f4c030802500ca017c32280630f3e1c643ec8069074a01ac31d836b0aa6155c2dc880310361fdc332829109aa02242a3854480d7017c03283a50b361914031879f0eca2044438881680d315b401280610c8a018c3cf872f100e120c220811d0f79018e032805f0cb2196c2cd928680c3009440f4055912a0ab426f929e804b0094013c2f3062d00960be82f5004a1984331854501a2033405f806300c2017c02a8027004600641eb845b105e04b48c081e703260d6c26d84cf077e0bcc20b8855117e22b4467811d1a3636946c08dab00d601a41138225026a04dc1d4441781a2009c1df806100be0064011882f025a080424191810396033c03285691d0e1e7c3d3872f0ebe145c26f8481082e4a34450882d0fba22f413685b90ae515a6030805f0402120c8c081cb108a212408e90751b56362c255851687af05f417a80250a8a0f5c41787cd0fae12443db84cf0fa20bcc3e08e870f3e1cbc7b644e389163b5a012c02502fa0bd4417845a848f091c628443d9d7a01ba012c0cf065a05f40128023003204a405f80cd03ce0c5c8d343d782fa116a012c0cf07ae0d14067806300be00941a38baa87af033c0be80cd0046116c955884d06561bfa012c019004a0f5c10b417d819e05f421e82cd0ad20f5c3e484e28ad3033c13685b9017e006426a84d3014215ca21ec17d0032009421e85b91112085c2dc80cf00c6017c1a1887c887b10f426984d125a910f60be806300be006401282f3062e085c43e84e30b72182c4188cb30cc90f5e00c8025206e46420bec17d05e70cb4067417d85e621543f083d7109e033c0f088530b5e018402f83170f8205f424184a30cba48c442243d789aa18ec33285cf10450bce443806300c2017c17984a1094615a433c83d7119204ec6e588cb1a410f5e25184a10906018c030805f1d0e0f5c21e813b1b96094469046798046006428f812d230110f62418e870946128403083d70276230a1ebc7a70d721e7c397850b00c222c433c843d0f9e0f5c3e147cf826e37740d7816c887b033c030805f0236363c0f087ea87af142c067806100be008c00c843d1b6224241eb47c3819e37541a38e468cf30194031806100be372c7188d371c7204dc0ad843d87ea10f22b4c7c3019d0bce607889b15ba1f5470a879d0c8a0bc4032806300c21f3c6138c3f0f9a15a420c8ddb1c6e395c179917b08ae19e4735852d249530fe268852a984f018c02f8c270ad20db461f916f175530fe1a380ce984f033c031805f068e4c22607c7d71137033c00c806100be0804011889b02f9265e7e489968ad315a43e784870f9924260f081289137078409348899112009c00c921521164d5a44bcf2f0d0a4c3a449c3e906f510f677984e70ea23d441bd841d0879223e2e790169113019402f83a484eb027413a485781523c7a421c49f184d1ffe0d781d08adb127c251845a8ad3125424788b08703111c97740cf9136033c44787ff1a9e1e943b8885707020cdc42143818702225c2ef8892819f15a406744558b52191436140cf8702115406780bf00c6017c3ff82d9065115a61c080cf017e006401285b50ffe0b6410e845509c7018c02f8baa87030e042b6888e8703115403280630702138c4448e191c1a15a47104889921216e444487fe89c7006401284e31213157497284550702019403189088f5314bc950438187021ea2603c4d10a450e0644d8455017e018c3ff83ab045216e41c0916f22ed115622a83129777175c2ff4add89ea4342546c52f0b3a150a414c4d11051289e0ee92de944b19043228a4a943b) (q (ReplayFast.packedGroup 6 0xbd67d491f884c316b454b418187164c8c29a925104c505de0bb82f50b96405c0bb836d07520bd42cd826d0f2d05de17a818102ee09841f1919682ef0bd42e5859b253a060417a801b0b061fdc01780cb0c760ea40a2859b04da172c4de91d50ce218547b981770f7e16141068f650376067c08d85bd0b4e220c3228b0891072f9c5e58efb176516f65128bfd14d116160bb9091264616f4441819d0b0926f619d86708b070bd41d4859b04da160a130c2f50b3609824b6c04f033d16163198635038a04621d4c3a905e90e3e322864116750c265c284e116f5060617a818101820314338418185ea172c2cd929d0301060e0c181c90985060617a85cb0036166c2c292c9137a352c3fb836b005e0e3c1e081811a7a31dc27c830909060514539896c98ef31dc17a4d4b9a7a0bd42e5859b25921e5a69ec01b0f55202605384c28b0b0bd42e5859b259220244de833b0b0a31de00d87f721220dac01783c1030213724dec5cb0036166c292870d0c1d25de32680d92002141c23d48cb8b3e25da2f1c969102203040ee856c85eb0bd44de85e30c76232a61fc47b15a30e4424049bd8bc626ca0c0c4310a06060426345e38036166c17a85c7253a1d2c3d542f585ea26f42f18ad10036166c41b866b09f213dc61f4ad1959e167c56845e385ea26f425485e29013006c2cd84f512d23d342508809022a14a2595c66f06621d542b64a738c822caa465c5c7268a2aba3efcbb3092a256a2c1c5830b3e16b453947bd88ca1ef22f1ca310b4e26fa17ac145003631dc46584d90bc612a419c84a305e9178e3ef85e29a7313646904d2396c62dec88f8b849a4319441c5849f084217849474c4982f210a496e9266919731dc0a2859b11964b242f28df9189213e43099009054a0d0416980f5222e40d40bd92ee9197232c63b84a9028a178e2cd85e50bc60d041528612919705143efc01b0b36192c96485e50662197c30982c90712232c3ef92269a27013c0194cf196f2123c4a44c778b6626f2131c65104c526f64de85ad13392cae3218645165522c6458828a98df03cc146484f8c7a213a624c01b0b36192c33785e5066230fe1648612984f04ac0034c2585da48e21d4c59b0751305e24a865b0f3e1cbc8c64c15820e071a607c4f701b124ce8838932828b0cb40a2833725d52fee5fd85a71829302e2548aae9813012c02781a697cf24442d3895a828b05142e3859b253a0cb419f83370ce22aba549ca930b5e169c5f34abd8b9e4b624dfcabd095226fa4b8d0191816125c4b849c3938612a45604a8b9eda246488e8a8a97fb196c3cf872f0dea49341774bfb950a168c543410d821a4bba57bc5a715ed28ae0188a2a95272a4c53b4add81a6030416b4ac5923e168c4914a938b4629ca515c02f135524ce499823e89733a242d78185830a12e24d5c01b0aa524ae11f92f920391efe11585a70f7e24ac24b89148f7f12443df496d93de4afc8d9493385460a2a495cc090b4e2a0248bcb6709162daa2f4c6530bd208ec2c848db872a00448b848bf9c96093c71b48b1a0ca0a32425cd451b5e05946fd47d5917e245c5fe47bd930a12444b6461986c618620a2c33702891e5e4d585828ce3006c2cd85cb0a4a18520a2c1450b0b161452e85a7172916162cf85ad14bd160e5ee85a714e114ee00e80a28a13127c1c3908e82f310a40bc44ff8456169c2cf846512390e3669e902f26f5051619688b10bca22c40a284ff0c7a006c2cd838d0c26072415291d710524b2419b85cb1b26142442589d889ff0c6c2f28421093e49f41c584ff0b360c2c46d44b994fa122c54041459162166c33887bd060a051429d84a5020a1ef41c688b10b36161411c865300360c6c6778e670c7207242f2833727021f7c28486131cde12e43cb80b1244a39846bc80352182390229dc38b0ca622c42cd8d4b071a006c3de823b1162166c2c186130a760e2c0e493a5152614949648f7b066e4e04331914f0766018c4d947bd871a051432988b10b361ef40e485e525922fec9c085090b22198c495904b25ad1ef62cd88b1071617942c945858b0a160c1d2922d1d92184a19ac333066a0362338c0d7018a179c774442b8cbe18521c6cdf91161051645885e502890c26404908e828b22c42cd860d0b96184c6c98f230b1249ec329801b061208ec54991d7274a05142c7853b229e0e320a2c8b10b3618342c485cb0c263c8c184823b23ae364c54981450ca60e142c28bfb0c7201ac759838da06a26ca184c8b10b3618342e5831b0c26364c2c481450ca6006c6ac830f054a017c825900101ea445c4d941458036166c1c584a1074a1ef491686711aca0ecc018838d0856051418487d48f5f136431987af089124b61458e29051924261f18f2291b7164c6ac91e4919f01442244809a3d64f2c29146718036166c2e4920f0ce22022465c5e70712164a464c3630065231620282a701b122c645885ad0b520cdc53148c391863094247898a9187125c245897c917f123c243896c917b08e499248b191620cb45f0484b8c7a108c425836f06d20d8c06580328be317c42f780d8916322c42d78a5c91630c942d78a70915b226498548a188561f5244dc0f51e7d01060208e6691130c5c73648878df6496a43bc4830d81215620f900c85ff122c17f485389e628aa3bac7630eea4ada427c4210fa9) (ReplayFast.packedGroup 6 0x9f45fe820d1a9a0eba18cc2b90632050c1698b1906da2c4432e811d0f3e09f45fe820d14d90b4e9a78a4285730b4c15c88f685a70b4c15c83ab02860db432286570f4a1dc44d185df13f204ac18c85b507e236ca169c2d313fa0ae634d8929075618ec2e792d90d361f2c3e389110f220eac0a186450cae1e9c3af87a50cfe255c42586050bfe0adc15c85d90a363b540d78f249097102c1b589508f231a6c169895e8d371a6c3c8884b0c8a2b1c4558efb155e2b2486d8aca90971a6c1d588158c762af234dc8150f220eac0a18a330c8a195c3d287710f3e1cbc42585df0d36173c31d81811bee21c20c0c5b5030121c65d98bd522322f2a34dc319094a39b434d85b5177d212e5378a6910961a04528925f14d520561698791075618ec3228bb71466464c533479186da0eae1d582d30286191432b87a50ee21e445f08a710bbe2f7440a895906320ea44c88bbc8f23050c3c847b9851e491414843ab82860b4c1d586450cae1e7c3b289f70a6244821d5c2d30286191432b879f0eca0eac3dc89592482257a3dcc14305a61ee40a186450cae1e7c3b28871102b292c5d847b98c8a195c3cf8765075623e418c87b90b7634e440a86450cae1e7437d879f0eca0b749208eef177923e65ec924117a520565e18a8717c11ee626c8e6d093e20546ef813b178649045de43ab8c8a195c3cf876510e229c2169c95b151e171c18c81430b7239b41d5836d0c2a12847348f73025636cc3dc89b31e46364c1698ee702aa4e941b5907901ea02ec7328d7b079623e24d9c5b91cd2171c30a850b0c7629b414087f71fda42448708d7b005e13240718203078a39921d5c95b02862a3c4d985b90632268c7368a6d075616e41b6818109490eae18c91fd075627e24adca8f0b8e18ec96c8a33151e48d41b68143063229b484884cf09b6050c54783190b721fdc736802f094a0f140c08e6523fa29f4322884b0756256c77d8bca94db49bc98e82410a8216e47368e1f1c760e7c6a482111cd1212e4888efb14d91a6e18c869b1096427c72c918720292a3e54789f70c8a2a3c0a186570f3e1d9492e912a951f050c3c88a4b1762191432b879f0eca1e5454547918c8a1e42545cacf077a44aa543c20f01650ebe58d8b1f1a86175c6b487a504be19fc1d7828a950b3b7c5e34a7fa10e2e5a53ecba707622eb2533c95f1df62f3a525c1430c8a195c3cf86f512b20b7408e8c2505dd29262eb82ac9087141c42143038606116a522c09301b1212e34d81551cb206e44254a33981626ca067d129019d20c61958830832712440c9415d81de057245fc3eb14650d8631983608a1f03b445f41d381da074a072c0e50a1d28762da929284c716d4131410d888a0432013c53d004d032e01780ca863b0c7450e474f860e300225bc0e9096d156e0d9874e85470a8c2ad400d835e0032519c1af1a5108c612482308dd30a547ac436186c21ba24cec0f31a6122fe1f48fe683a706bc0e948159cb22052459c8b3090e12544a348b3928a123c5b347bf820a39b22d3c3590b4701441bb45858ca20e2c210849f236d160e2f787aa8973120c295810482ef1294736414382ee050c25c836d0b0a2fec2c185a68b0b168c2d78a85158a160e08e87bf0b062fec2c285a68f7f05142d185af14962b1454285858c8a125491c44b9828628cc2e7859b133a05dc0a2801b06d60db40c08d3f0fc22bc41b280cb14fa12e42c2817b05ce3b347838317094a22fc522458582ee166c0a28a33028606041b6899d00361f845788a7d09720dac1b280cb116616143df8b729167166c0a28143133a28cc0c0801b0fc22bc453e836b06ca032c1b685af14aa298452d8a5314ae29641d888b2948b299c5228a491d0d28ce4ce814302ee05142cd8af1150e29fc5194a87946216bc5604a7f895229f651283171675299e54587350f4e2cba524c79f0f3a1cbc39c8a8b122a2a0453f8ed914f928ce57b85a30b5e28ea4cec1430c76267451985cf25b22bc2519c17715aa16bc519499d828a050c0bb801b0b3626745788a9306d60db40c08a490fc22edc2c288c306ca032c3dfcef90f7d29260a181450632166c4ce85af14de0dac1b68181030a1294533840b1ccd26760bb8c0b13fa16bc4ce4a158a0a1eaa491c1e109aa4b8c99342618cc618e49768a14828705dc1308b4302862bc45128a8712461b0445584a1151d050e0bb8b430285289625186c09323128c4c8869a84c305dc1308a25149209860bb8a9b02ee2bc416e8b4312460984751879d0df62f9c7778a8e97cf19140a28d39182e2a1a5a1c5af0b5229c41958a5c967f12a455d4a498b5e16a40a28a4893bb277461048eb84c64a6c94940cf89e6033a473c8eb20b6239a59dc4d506d6078479f8b3b1a7e0dc484c9035034604240964b3ba63e302416dc28105b52bde57b8a3c951f2a3c2d68c2a9323054c72c842723d91ace24f86b29247248c2d68990950f30442d68a86948f19145234b2fa36a3a1c523426184c230e2578c177193e2bc42d78b2986562682578c177152f0cac4f545a7932a169c491497d9c222ffc24a897c910710a44414a4d865626c22c1c1450b062932512c145167e16b452648838716194444149bd86562792441caf126f51efe60e84388f2f418c7a645bd8c86191459445858c86191459745838b4e2d0a1d4c4d11a41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101e1d0839d0726389c6978e23081a101c81948778c8a195c3d287710f3e1cbc8c684411eda21dc5f985df17e921de32282dd0cae1e7437d90210f4e1d7c3d2867f05da3894707807f04521454619483984fa146c0a186450cae1e7c39787db06561e6e5c48f6d16e5146e1fc83f103990fe60a186b507f2146c55c8ab30922267a28dc3f90fb6270a1fcc51b039a09f435a81e109aa050c43b86450cae1e7c3978745157e2acc55883f9156d146e41c86b50fb607340a189c3133e120c28d879a933f191455f876d0cae1e943d3867f0ebe2ac455c89bf0c96015241cc1cd04fa1f7627988368fb70db498e87db132e09f23edc7db0c7607342e38df7268a49bc0a187dd05ba26fc55b907b15651f7631d81cd0b8e4d1455f47db9072073235ac32b04f90fe693886b51de507360e6827d0b8e16e43a5929d208a25bc41842f98dfa0be20e6c1cd152e09f20e6c1cd07f227544e5899f135e18ec2e7926d139e0ec4545926913a50fe60e6836d139a07340a189d513962744248840b0cba26bc3d285cf0cfe2eec6a689d2839b0db40e681430c8a0fe20e6c27d165219140e6863b0fb627042e7926d14363bec48347db8286191432c87a50ee209f42ef89e704fa14d42da93591499073632281cd06da050c1fcc6590f4a1dc450589b71516269a0e6c1430c8a19643d28771039a269450185df136a2a2c50041cd8286191432c82dd0f3a1bec81087a70ebe1e9433f89bb0fb626a424882ad1aaa1f7444a851507f20a6407581cd1e1d26ee0a186450cb21e7c16e879d0df640843d3875f0f4a19fc3b8872f1446177c5108535028616d46a693590ff22a1c4dd4a2394461fc45434a21944221d454349e78656279a545c5cf1a992a1e248918d0a2906a607181a8903f10b432692e1178d08de8838237103d09ce48082c1018609ca104c2890412170a542c35914d11166321845894ff033477e4a7d96ca0ec45c54a759ed20e92538c085010202f40648c6694df12c45744a6d82861972535cf211f5e0a324c5c0c123f526260238ead0a5517662ec8476927b26244c3898b0eda24f23bac775225529a675d901e94bb2e4c5ba8485170129560f5927291fb298c52a8a5d11fa296a4adc64d117613f44ad45ab9512304c2d58c188eb31d643c4805485b7012c16d4939892e371a497cb0315fa24e44978b0a94cf299c5b74a5394c2297c5298a5b14b214cc5214a6796e22dcc3b68afe94af298452f8a5314c6295452c8a570762121c7bf4a4b840e170a504c4951291269e4d38a090bbe2732523cb911732064c5b94a438bae0ec420588c694232c2c5828afd14922c224feca65174a16ac5cd49c9939233c24fdc643148d27e60a18a7f16e11db670a876d0bbd1eb65b88b97173a1eb45be49b394c6296c5308a5f1492294a169c2d3092e26ca497c3b11efd1e463c886570f3e421c5b7892f16cd1e465b4879116ed27be5818b0d16022bf420584e29393125c24589469367123c508492f883e4ae217cc44f05f112c6258892f091e2b920c2c18515322a442428a8893470cc40c340b19846123c4c4406380c602c4849499188522f1a4bed28b0da1257e1ff866c92b749246244957885a2a124a9cc13092630ea3dfc4a50f7d254632186411851089619f84f30f96132419e9053044924e69788b04922f245c243849116f102c602680b08dff25f482140b180c6028c06086fe80430084018808701620f0a480d083051523f62d4819291f716744cd48f9836a37c247bcc41133523ae6a48dff02be377a240c47b072e1202450c46f061d21ce91e88a1006521c61e192a3201504ee492813b149d058e71b81631b9519ce339887301ba35da2afc55f0ac2158c72e455f9c62157c71e47fd8ffa44aa09dc13b1521212e53d83b115291f9672e8e3d0ac639ca3efc59d0a5e356a179c33f0c9e132419b84f300d608941ff83c105e600bc0c347cb8c9e01aa15cc42305720d5c26243198632125c24a8bae896f0fac25b47c795fe2c140c98b0680d3132403440658852193403246058c3a10fa28ac40b055a1f7444a86050a2a0a640d78f268f23121c843469b810a020414745ff8b6a23aa2ecd26508f1146e45d924923e90fc62e79306875f2d8c5bd8b850612447a1d4c5311e310ae62118c050fc909f615c895d057209f424a8bb5075e09f424b82b917ae0ea45f2836d1c922f7a1d7c27d091e2f0415cc3af057224e21d7c2b904fa1254588827d092e123c15c8b131f6e2c5a15cc3f104fa12541d782b9158d0fc615c8928875f0db415c81430c8a19643cf876515150eae47d848711f90c664a9849112ad0b4e480848b11f90ae616982b911ed0b4e15c827d092a27bc1b682b90286191475089f685730ae413e82d312a6255424891df12ad0b4e15c864502860db47508958857309f424b84950c8a050c16982b912aa2ebc32c87a50ee2487c5d8863b030247543ef85df176d0ae6169827d092e123c1b6864502860ae4322921f17a50b4e13e849514d209f424b848f0c8a050c537836d05733a847db8bbc84fb09f458e827d12ba0ae413e89fa857309f4569827d05722f7c2e7863b0c8a223c5da8efb1bee2f3215cc27d14ea050c32286570f3e083c9a0427d857224e413e82b9155509f613e82b9139109f615c814306320b4c58c85cf0cba1e7c4478b11023a) (ReplayFast.packedGroup 6 0x1a8e01890688d3b13ac05985410a12078426a8317263e0a0479f4515927228245b5406983c244943518069065620aa220c7a70ebe1e9433f879f0e32224428a4439888210e228dc4eb0a8202cc284910f06560cc428d46978cce188a28dc5cb059a1f347968dee8a13086405944eb84fa0cac34b89c70c8a14c474d89a0883b0a5446943e5828609f41e3820d10ca0cac4e3404980921ee21e3c0b313b20cdc059827c8573132c15c40df849a037a1b0c53d08390a7e31e924684e70ffc1b04209818a14220c9c0ed179104661d088da80bf0a9402f40df87d2221205bc8c1016d02ce19681430eda064c19580df02320b2c87180b30bde1a72059c17702861db40c9832b0232438c05980df0412146c1a1866b066216ec0478e711c3e37fc3db8837035e0f9473482730a22074c22587b109d508261a182cb0cd6129c8a2869d0b060f942dd8e711bfe39a40d785110f66074a08cc0df0326050c3b69135023217bc09ac317026904660bb81430eda037c335832b016616ec6fe8119106e0c5c54e8a5314c504662dd866b065e17cc1ff88bb12d620dc36283450f7d037e195832f032605dc0a1876d01be0a7c08c90e30a3608246b9869d08020f1c927823d003e00c41bb43c782ee050c3b681930656037c08c90e30166146c104829f1ae61a741e382370f5a19643cf874509be14b43c888fc8d3b0cac19887ab0106020488b9236841305dc0a1876d03260cac06f811921c6146c1a18331016616ec0478e1f19e61edc104823704e5146e26c9017050a09e613c81a284e729cc0a185bb1bfe19643d28a470cfe1a7452b82730a22083c5c642378c9a4b1a104cc37050a4b6208cc17702861db40c9832b01be0a7c05991350f56146c1e38d7306be4a8c2008119062e08dc11182a90412190c32289fb0b7a2cb41078e12846f493c2c9839d0f5d082632c879d0df6496c4f78b048233050c3b68193226a0cac06f829f0f56146c6b98401065e192c1af8237249e18cc31a8209062e02641a588190fae06646e681188f5b19143e34237855208f411b828a8f23245c74d8d2313f1146e1958177028602cc2dd82af062e2a74739851b14c50a7e0ee92330126198c88b8279834e04246c240df86560cc40c980b302ee050c3b684cf1ef6032c0ab87910596438c06f8d730a021eac041904881bf438c1a185bb055e023c6b38dff19e6387c71d8e731bbe1edc6fb829f035a0f9413c82851c8635ec03e803f01be3e4a3c8c1430eda133c195832f032644d43c8864b1ae614043d59233144e024c32f915b0f011e460bb81430eda02cc19587dd1ef616ec1578a73107219643d2867f1365146e53085d714bd09ce0a186590f3e1e943a2867f0a360b7448b87ad0f22348a0c9c0b302ee050c3b68273065619ac41b85d3202e050c0c94273816605dc0a1876d0ba6405c19582730327064c55d427382861db449e827289db0abc2dd84ed1e022a72139c32b104e0cc461b883709ee0c5c44d8272927b02cc0bb81430eda3dec2e990171bee18940358317020a24be2528cee89db16ec27640b3865a050c3b680b30b9644cc91983310adb1c3431140b38ada05dc0a1876d095224bc49e8ab9157e449c059493d8952209c18b85e283272ae40c98ab2816702cc55a492f82ee050c3b6856d167d238693a866c8adb0cb40a1876d224a0cc40f0883709ee0c5c2b6476d865a1db2451c67f171a2e641568b628edb2ca419589c70eda083c432c32b0c8a219243bc49100a9219632c879f0eca44ac4f44839862e2a723b6c1771379122e62f8ce104a632e2058c0b10916125c4bd46c5862e0d2a29dc53b0b522b6a29dca390b5e2bca276c2af10f909ce21c8327088108de32f8a7e8417020c04384c282ef05dc545883882ef0db41b88365023e14ec3b684ed1072173c538860b02ee1b1411b864f020a25c4115831b061e05342a985370416097c71f8b5682ef20e429d86c509da050c08f863b06e229c4139935902ee14da3b6c337023d13b641c86c50a76047c31d90a71fd21fdc31684ed0eda0412276c6c510723fa43fb85b9214e14ec08f81430c7605de31684ed063605340bb46c58d8a135483f8839823e14ec3edc337155d185e89484f30c2d09ce2e78541073a0e8418d8e1d1a8a399c1088e37046f08dc499420381c6080a024c04904e51db60a684ed863613b2362c53b023e0cdc4ec453b865a047a276c63309d911066c2853b186d10e60f084d510c9107617086c4881b1e9433f84a9083a270a1fcc83d069507361ce852a823f073431d811f09b2103208fc11f039a10e422083f907e21ad45868a8b125e2c2228dca111619110613e931d132e0fe221cc1cd0c761354206d18f07f3047c13e832b1551047e35a827d07f2103408f86450872050c32c87a50cfe17d42e78d4d136510e6531931d11c1107655c89bf157e2924558440d839a135431d918f07f309f408f832b1461047e1b683f90fb610341fc85cf1a9a07341fc85cf0c764b6408f8491092a1f6c49e411f87f21f6c08f840d84fa173c6a6832b14cd047e0e6827d1072146c1fc85cf2466050c32286570f3e1cbc7688f6d023e2fbc5fa88a30eda2fcc203c35f0f55047e1fc85cf1a9a050c32286570f3e1cbc28d81cd07f2173c31d89f125b2110421c883905da047c20e8ed1231a101c991824110ed)) (q (ReplayFast.packedGroup 6 0xd7423f8d7501ea38b414c8e3d07b2373a23fce3902a623747198e3507d611fc34a86990d121cac3528e2d01f603e46fa8d37141a26940b28da488ff38e40a988dd1c660d7405e847f1a6e03e407b8e2d1bea0a6414a8e3d1c56373c1e48ec7243246ec2668e0d1b4a37b40fd8d1288ff237471980b501b626a471680fb1bea11fc6d281651eb628324d4c35d053238f46e783c90f0d11fe46e8e33016a38d41f580db134a1a14347874d0e56103c1e4847f094e13a24d2cdf5006e019c06089a91419237671a83eb0182237439287230d121a4c4d28e2d01ea03ec07c8d751bea34dc1e591bb006e28346d289a99eea163471b84670049269614a89a51aea0e4c38089a7964e25ca4d2ce2b1c6a03c469b83931c761fec7bb8e0c91bb38d406d840f079635d407a88dd1c59054e71a8e3907d6054c6ba80f101ea03cc71688dd1a6e015c6fa8e3507d6036c39089391ada05ac2c68deb22ce38da352ce3501b6103c1e486a49273015c39287210d1200340018f1e8d4b11fc71a8cc502ba4e0c71e8e3b0aee42344c8917282a738d471c83eb01b601e40a98dcb00b206d43b086a50e421d5c20783c9079638cc23f84a709ce113c304c3911c6d054e71a8e3907d6036c06280c3017a054c6fa80f71f6a34dc71680370c1201c4347872b11bb4e0c405c3931c75182669b86091c591cd60b48da48c130e4c59342039a6e00dc1018e3482a701e471a8e39039618242258735001a015c69b8399073614a40a98e3b028a237239ac0db0d0a0e4471b83951a6e00dc40546099c7206bc03c8e3507d6036c39a876124521c84253840f07920f2c304473580ae1c061ca8d368c1311fc7194605804a372a2c0c58d02ca118c60a8da4883b00946d243f5991e199213ac2750e021b72150c2a11272165a136cbe906562e7a132c2650519095e2a487350c09076e503828318d9039e2bc82b121f9001e20e852309921354603920f0a5220f46ab80e7018a100c422896f107a04ac1e3908f0b720ecc636893f225a001c6cf8da31b3a36241e584ab17ed039e90785230992355c29484d5107a301c095841d078e198c2fa850b03b61c5430a829107420e4c636893f1b36365c6cf8da11b4634646ce83f501ce1134753884683b7483c291852909aa301c095841d078e160430482a723d6423c1ca8c6d03b6475c06c826d1075076e0ed81b9063608046cc8db31a36095c492441d8a52160402f841c934339a48708e65040635ea20ecc07241e1c5435188e8838313cc2e884d30c521894260806b03820acc20e809724464cdc07d828c933f12f446f477b883e1dea3d4c6410f5249aa2eec5dd076d149e2028526932f0f2c6bd497b843224fc65e495f9812085a49fcae115e924f60a18d54927322147c64917866e09f2063d235018d245655788fd842a084c019467982a219e40a7467583fa19d247cc05d00fe0fbc34f48f3820e0d644014109834e068c0848042877b0ef456748db80a601343dc47db8f2a27d41418541043202cc3ed43b9a21e0ee246bc17f1bee234e3158322915b22b424b8495150123060a18658915b2454248891a913711b423a8eba912301f48a1488d8d5a1c1422b83f5111a4702066c0cd1d75054e0a98155003a030475540d381a62242436cd1d11e6226c43681671a3d226e4798d151a2d224606082d8910b035c7ce4865819202f498c8fe905b1210607d82d890730b8c77045838c5e160a224c39d089120be71883f51c7120ae04291ef11d9208e24186c102091f5e1b883650fae154a3f5c45b0521026e2e7801f042a026c99947d7829a1e443f5823e8f8f31bc45847bf9d76081a3c8c6550f211dee270877a8a370b8c28d47b3841e28f23d8c78d2615186631b82e105c6233c2248619024d1ebe107890c8f230b8c997476d893e0dbc30c45838c6618dc4564207840e240228dc42d1a4913c60428081051913b604180850102445c147441d89a64cc427880d8853f02146954283808209f20bdc17b064501060a1804083ff140499e41d783c220bc41b933709f230da09ec21b12bd0106020836903fd010627581ff00820cac0eb83470279075e36e8f2d04e904f626d829e80830a0c27581ff09b615043c881d703ba44ec18b813d0cca33cc1a387ab0f9a235c2dd835f008104f62758791062e150410c81ff09b644ec0ee81d70506197c2e4813d11ae01041a387ab04420cbc282914b06be146c11b8f910b7613b46fe876d1c8639346218e691ce2359c3d7841c80830c5c26d913b03ba129473685bb0b060d1c02089c28a37053c088851a8f5f1ebc47c8dc08f5f06c40d98ddc8f231e4436247ad8a0217bc6b947918a82086414184eb03fe136c1a187910cca33cc6538cb3127e136c332834319da144c1ce8cee8f2313ac0ff84db0cbe40b404a8edb239e0424977476d91760d7c6c290b112ad146e1af895687731a8c401429f813a174484b81a302124c7c096801f0f710a0e27581ff053e02742e8883705060ee214fc4eb04e220dc27984f709f230dc04a88308507078426d809d0346174425e8eb083ff13ac2a0851b01661424106828306561db431e84d9050e1bec24188410236049410e81ff03fa0a7c30d88c28edb146c059820d05060cac2a08a470f8e191486f46fb8cba1a769a0879e8507150428480b309d61a7480b82831045) (ReplayFast.packedGroup 6 0x3dc69b8e3505ee31ca0a3c46108e6058a048cd37141a3e0c6ba80f50651003622580031c6a03040068e3708c2118c7188dcb028e0e7c69b806f1d7a02420a3c39f000634dc0ad8da502160e02006c0030906051c69b800d02d6058c0b48df5060e3f146d241478906000c3188637028e0e5423e4147800618c431b8307022211cc8db400d800634dc0a3800d1b95051e71a81471bea06b49e7844b0006203490d8dea828f112c00180c50182030c22d8d75141a1a14356806d1b96024640690b51bd501b6001800d860e04447fb4009873e38da001ce35001a10946ba8003001233141f683e907ce38f47188e3308d611c41ec914c801310946ba80911c6e002469b80f31bea05ac71a851301ea38b4006806d1a6a17ec1da406d8006112c2128d7501e637d40048d37001a38d405e8cc5000a00e401d8da51c1a01b471880e51b9611d423688f280db000c22584251aea03cc6fa80f5001234dc0488e37001a036c23983931b960ca40d686f28007024471b80091a6e10946ba80f31bea05ac71a851301ea38b402b800d01b6030405e8cc50bba38c41f481531c7a0a642fd815d028e34d43908dcb000600e401d876102aa369470681ab020e0c346f58359100612ec03645dd812238dc0048d37084a35d40798df502d638d428980f51c5a00341c98e3b16661a3c395815d076910962ee80091a6e1094639454787ce38ca212c5dd017a031400680c3084a37d42a380091a6e024471b8e35018233140b181691b4a0094083847508da0d6440185808bbb003417b8e3488ff33143324425801234dc01b80911c6e003471a85131eea05ac343868b0d261b344098deb08fe0f241e585dc801300241a6c3951c6100260788d75001a38d400482f787920bda004ce3507d203dc6fa80f11aea024471b80c10a1e1c943918f510d2646ec6d2834d00120dec22584510c090d36078847f1ae902461cf84251aea38d41c88e3107d2003406280c3017a34dc0e78df50a8e38b41a6839d012116067168e0d06ba3dbc90c434d879200342128d751c6a0bde1e590771c65073e6ba8d37006e38d41f480db03960d342c082f70d2a1b2c39281cf081e204c1e483cb0ccf37ac2eed2971c65073e71a80db0a16262c23f83cb1c6612f46f581ab039d11fe06d808c884b003407880f501e634dc71682f7084a2ccc23f44259c6a00341c880f51c5a1a14388839d1c7619ac71e855f08491606225846301ca372a274c44b108d11fe1ce8e3a876b19ac71e42f79bea160469b41538cd60032048ce3501b638ec4d385fd217d0036006800f1c6238d471c850d0c11003e0628e39001e38cc04880c10186031471a85111bea116c6ba80f71a6e03ec716850d1c6e1e1c34a8689073a269a007ce350a2237d406080c3018a116c6ba80f71a6e0fac1a783cb0d6e1a543488f510e06211c27083b4801b38e40a98e31001e35d40068df501ee080e0c682031c65063607b8d371c6a0fac06d818d081e1c8c3498786831b0314048c3c920f1003603c805d1c6a0fac06d81af001a064c34f834d1a6e03e471685fd00430e8471d400d801a38d41f5847f1a6e03e471682951c56008439287231ea21c4c34980911c660d3c1e5884705ee0ed422b8deb094e372c190818c8123036c048841d87921072010ce3501b60314662840f082a4e0c1e483cb0bea38ec0108e3288ff003471a83eb01b60d34392840f07920f2c719841d86ae373a1a6c03700ce072c3448a0d1eea02ae2c681651c6e369403ac1070701003602e8e3507d6036c71e834d1c5a03ec07c8df51a6e0034719834f0796103c05587250e4601d438985dc801b38f41a68e2d01f234dc07d8df500ba38d4060800d08fe1b6439287210d121d3450688bf0b1a0594225841c88ff0d3471680fb1bea06bc07c8d371c6a0fac06d80c50bb601d43928751081e13a41e483bf894e0f0a03ac0c11ea21a241fb8075141a112c6e581650839003669b80371bea38f403c8e35032600342fb868508fe38ea1a6c07900ba38d41f580db018a030466282b5053217ec0ae81930e4a1c8c3908df50d121a4c3b08d6d01ee0d740da8deb1a6e080c6e580371c66043c04683c9029e412c1868e171d761f4a007c1531c62017471c8e3501ea03cc7168df5001e38cc03f834d1c7a0a642fd8192869b38e4719834f00fe03cc6fa81af01ea38b402e8e3507d6036c1a68e2b052a35840c98f510bfa0dec71d844d077d0d3671980f501e234dc71a80c3069a0d7413d905c86bb34dc5d593931c190d3671a83eb01b6031406186850d1e1c143958f97082a15742fa85f2801f03d47168e3507d6036c00786850d1e1c14395835d081e05741a683c90aeb373c71e400f81e637d40d780f51c5a017471a83eb01b60314662800f081e10549c1815d079217d471d8e3d004238ac6b086671ea20d72010d08d1b9e40f42ba80208ccf03cc6fa80f11a6e002423fcf75077f0e7471b435d9c6a03d4716815d1c7a0fac06d840f0792423420a85f501e637d40d780f11a6e03140608cc506f61e3c22584570aba372c81e8e2b166a1d4c27484a7261a0efc31c802f0c9e055a007c0f31bea03c469b805d1c6a0fac06d87250e423d441ae800d127235b4007858d1bd60dec225904a86bb03d471680c5198a0a6471e83d907824234333802082a738e40a988dd1c66))) (q (q (ReplayFast.packedGroup 6 0x1a1c35e8693011a432c1e48e33070201d407f8dcb036222340ba92771c7102fe004806f063a3af46fa880d036e37aa051c0bf0146111c71b8e35086a00241b4836307420e4c69b8e31021a35d41618df50a26074c4ba410d80122834345868f0d9a1cac086844d08a238e46e5934b1bea144c409850f1bd60f2c4cf8e32821b0024506868b0e7e1a1435680a9093238cc289850d1bea38e49a5899f021a372a05fc0a3088e38dc71a8435001233142258369072638c40e7812502460e841b18d3700de3af439f84990a2614346fa8e39058606f40c78d751bd602a44068e331b96021c1e280bf0cf1073e22380a3072638c42258e371c6a10d40048003074234dc037873f0932144c2868df51c7206f40f340a39c76006c2238e371c6a0024001836906da073c101839501460e2413f85130a1a37d471c81bd0f5607b213fc985131a16a40a283e50fb6230a051ce3b1c6e0024368897d0146035471c8025089e372a101ce3b088e38dc0048e3103a6050c4bf41d3889a114471c8c151b9505761e5815c839f111c1b4836d1c7638dc71a800901560e9494a81cf249238cc1e58d75058637d42898985130e167c4c641cf92c6259c2cf8964831b3d2469b416b82d64d944c9416b8b3e23ea0b0c0031e9105769248e3282a70b0c6ba410d901a37aa05ac45101534de450640a392f2027e465897e8013002471a40239ed237d2004c02300123c8469b4009813e028c01180091bea000c05481e70a42134c71b82c10e6902a600481bb1be9027e0518023001237d404f80a3021a02a405a8cc50046054c3328287050a38b45d58f4b06b90566251812a821b028c01180091bea043404fc04d013d043666280230146054c69b80e9021a38c41f4805d050e199413f828502b1054e8188ea90cf9028e0868e3107d2017401180091bea06640c8819b1b4a37ac0a98d3702b605a46e58e37014605840ae4163865a05520b0c0091bea000c0dc81ed036638e4196843a82bb34dc0748cc50cca01340018f5d07c2440c84c827f02b338b45d591891c55028e01180091bea06646d281531a6e05a471b80e9032237ac0cd810d1c620fa402e8003198a147c71c8665036601347ae83e12132028c1ae8e2d04fe1a246b08e2a82a73c8401141479c62211c1bf8e33057a157a086c0231e4234dc01180091bea33140868da502d21822086d19f058502ae00184368047008c05540f19a6e00dc0a340ab9aea00246fa80031c5a10dc69b803701e238dc0b181691b4a4d2c0a3810d1c760ca42fe80aa828f112c1ab83551c664104718410d801237d400184371a6e03c471b81691b4a058c9a58fc50caa112c0838d75006e0e4c71890411c6604340438cc508ee200c2c083c920ed03c66ba8003086e34dc01b8e2d01c60e7485e89a6815734dc0048df51c6e058c1d28169096e369471c8147269502464b888f6807f038c696808c804700246fa8cc500bd003e9098dca801b0fb41f58e3d0d7238e2004c003001a34dc0048dcb02b23d246d24009801a34dc0078da502ce0022007c00d1a6e000c3c1400d80ce072c0b580aa8007000c0118d748007003471c80031bea38d428883eb01b6003c20787270d9a074a007c03f1c6a03141e483cb078638ca001c0030d2a030406180c508b635d407b8d37006e00fc71a80db0d6e023471983c90785000e0788da50182030c062845b1aea03dc69b800d1c72000c7a88689141a056c0b48dcb1c6e0444909815d089638c40078847012103c607b80fb007e003471c8003036e37ac0d9805101e207f40a990af0651054e00180c10186031422d8d7500f203dc69b803701f638b471a800d1c720fac3398295061903c606080c3018a116c6ba807901ee34dc01b80fb1c5a38d40068e3907d6036c5d589730ce61a1c14c86931c7a1adc046841d1c6500fe2538e35001a38e400180db004635d401f8df501ee34dc078850d001e38dc718815302ba372c0c692e702c237aa0c6c0371f79058607b8d3700061fcc0c7879902b636920aec11108ce484a0a9c00d001e38c471c8e350a1a38dc00181b3036a37ac6e58307214103c601f8df501ee008c6ba800d040638e2048c18d1c6500fe71a800d1c720fac00180db0182072c28881af007e372c04884e70eae1b3c0e8858d02c20022048c00d1c72115c22786091c6101b602e8e308047000c0608023007f04449b040239c6a003471c80f31bea144407880db1b9616340ea86cb0d8e1a244468091072638c2006c06d1a6e0024011806d1a6e03c46ba8003001a054c6fa815d1c6a3f6c367872b039e00fc1aa83571c6238cc1e5850e839f38d401181531bea000c006815d0a2601b469b80f11fc635d20aec1ad0e9e372a01fc0f11aea000c3188637017a331401f803d1c1a3694085893a8047054c6fa800d000618d431880c1198a05840118dca80db054c6fa8e3500ce05740368dcb035a073c71b8513063a38c41c9809106b31a2c3668fc6863b114407242f788ba37aa0e7c00300ce054c6fa83911c62073c07a8e2d00ae01b46e581ad1c6a0fa406d815d009a0bdc3448d61061b0c7471542f780ce000c71a835d012207f4857415d82a6003400186350c62030466280230b19054e00680030c6a18c40608cc501ee34dc0a980231b96058c0ad851f1b4a111c2524153818a030c060845b1aea) (ReplayFast.packedGroup 6 0xfac2868e3300120fec1ff8e311c7a11342fb83f70ace224c24d85db0cb213941a88d6d0965003671b8e350a1a34dc1f58009000a369401c8f1f0d1e1cac20783c90786129c69b8e371c6a00146d2800900723c7c34286ad10a2372c018868f0e561d3428683eb001a38c422684e4801b00344054031800a36940dc81bf05ee37d2009ce3501c600146d2803d01161a547a8803f1c7601cc0238031020637ac04180130012000c756839f072a37d471b8e310a263f8c1f4837d035e157c1eb8e38807f0e840394031801200c41ca8e35013e38dc05180051b4a00f40048e31007e0f2404681210d561d0483b8e39089a143424c408d9c6a02bc04f80a306ae00fc1e483a1011a38ec05f85f70ae902fe71a8e3107d2038c0028da5007a10547ee8722811b10d471b850b0816024201fce351c620fa404f8e370146038c0028da5007a0024001808d007e1a5434c8f510d521cac090840f0a1e14342428df51c720dfc10d83a11c7617f42af82a71c59028e04f8e3501c600146d2803d001238cc1e5808d0d2a1aa40908009000a369401e8e351c6e38cc1e580a31a6e038c04686990e560f9c207848520820d32057c0af0e0200243cc40af813e17d471a80051b4a00f471883e9007e0f241e58e3306ae415c71a8e3107d238dc2fa8009000638e42868d35086e34da04fc39f00e70024018406f80e60e44037407387b2000c82280052372000c1ec904500e6133c057407380060f64881804d06ae0ddc2e7847e80df38c402683d9000641148818357089600146d28009073e0e7424f8d371c6a38ec1bb803901d20fa49918f1f0252002c342872501fe1c1403781471b96118c96e406f801201bc75e83e9010e000c072880d238237d46f58e390436267c1eb82a5079238f47d58e2c80631e6469b4015810a0c841378aa10f9e007c018907f26ad003600d8003082a4e0c2fb8e2d04d638f2002ce3500e638c400a8009000600143928689001a38cc04f8d75141a063204fc3d9058100160398e31013e043405f8e3707d2014400a80050a1600240b08d3701d20374078840f1aea38cc1e48a0d06ee1a2c1d286cd0e7e155c1e3849b089611342288e391b96267c9a58deb102637d2086c0151a4d03c6002850b01d20374101840e801b02fc71b8f51001a211a04fce3107d20054002850b000604341ab83671c6641146ba80e3079603c42078d370e4a027c7a884e8821b10d471880150012000c092809f1a6e04343928689141a35d41b482c0821b03a405f8e3707d2001428580dd081e35d41e4810c813f10d471880bf1c6e0fa4002850b0012074c24c83a106da1cec71d8705013e0dfa092c445086a38c405f8e3707d2001428580090896126439d873d0e0a1c944238e33026213bc092413190c214a2092c3fd11be45741e48d7501c6103a039c7011c6a01cc6ba80f107920572078c00918e501ce00a80091c6a0e5469b80e901ba1c94344935300e638347a983930651037600a8e3500060b04002850b01d2008a05fc00502b2005600a8d75033237d40ca8deb035601ec002850b001238d407681d10d961b3c344872b01ba38c402e83e91e5202fc69b8f8326a6008c20a82b71c1a0b6c71640bf9c6a037471883e9002a35d40cc8df5000a142c00480ed00060e7c05f8e3681bb1c0400a8d75033237d40ca8deb0356001428580091c6a03b40e886cb0d12000c66293531c1a3d7496c402387920f642a3840e802b001428580231a6e03c46fa8e3501ba002450680150d1638e436687fe81e3008c69b8037000a00240c78deb024a372c9a581311c6a03c405183c907960f147194125815234dc00480b58d0a2832011c0231c6a001405a8003073e38dc2858009039d02fe05f87831b9502fe0d681d508a2050436340b581c638d2054c6bd02e5028e50680dd1ff9003622581d2800b028c02887ef024a38dc0048dcb000a0204043801b1aea38cc71d83a1072634dc05a8e30800b372c71a81251c6e06dc2898df5000a38e4004800d1c6211440f783a11a6e02fc03784a71d7a20346f584bd1c66357c05483c902a507be6e581251c6e003471a81b70a2629d46fa40ad880a0362006ce35036e049471b85131bea003405181ef08960412006c009017202b41f48409001a38c47168393072a38ec1948d37048a2cca101c3cb1ae907be0028e39037a38d4004800307260e542008e3b1a6e006c07480d9052643e46f5818f204a0c9c91041cf872a1e0c7188dcb08a20fa40d681410d8e46aa0a0c7050d5a0dec0098140836f00249ad401581da002401b8a0d0d0e1a2c34986cd011a432c40983c90ccd001605180051b96041c97740059c6a0fac0928e370a1a00240da844f03de34dc0e786ad036e05046fa8005002907be0928e37089e04cc71a850d09be00241ca847912e9073e2278009039e07bc4058e30836f113c0da80090d5a1d346b584e71bd6129c0db41ef81d20fac28686850e421cec03984150b5e126a0e7c0e9036a000444691f6825334dc00480030d12073a092ce35024a37d409480751b9504a61c88e31073e34dc0518128839f28340398d75065221f47ae80b68253039422584a4824b38d40518009000601441cf83911a6e38c409286e5025207bc71c80ff1b96115c21e91c0824b38d469b80e91c6200240cc818f1aea37ac01b8a0d0d0a)) (q (ReplayFast.packedGroup 6 0x14e4495887d0c6a0c443a5800f1021008600990a70c5a18cc1b885c706d605dc4108537147e25a47b98615059e1494421814b15a225da009c36b02ee004c51f836b02ee008431d80230ca228741b8853504c60ac41b280310852008c1318d4d06e218ec29a836b02ee00843288a1d05620d94018863710e608e421680130cc60db400289f10bde451c01e803f01f60b5494a832b08be0e0418b80631b1e31b44cd899912ce324c4c183b11b7100fe216929507020c5c01f8c6d0952018a01fcd991b4e094c68d403d8f562b5a018c7c322b1008e009800500460dac0bb8013000a165c157832d15ad008e16a82a5065a0d0c121887c80270dac0bb8021000a4c8c9ac85cf06e2154c296853504da24cc011808900620a2c48080f5019600f443e803f0baa004c18d403f90fa0d0c150403d954a2a9c53d884b0bae1c5c2df40318112097c13b8597154a2a9c53d92550efa1c7c1e883d3074e212c20590271531008e2e7932326b214d449981770f72008c1958a78804721f419583370621008604280811076173c14740058a323c84002836b02ee10dc07c80f726ba0d2c56b4005808a36dc00240098036021c189827d1cca234447683b1115d0016002804500121d2c7554009800a002407c87148013001400487e100423fc48454021a6760012009ca151f29003e98d808e801b10e44d8400b8c82050c32c840d1361001600480451d5602f429b87e1018a03040618fb10022098c1ca836d0aa60e7c0fe92ef001a3c8431d89910be61e5c1968413062e0014005400d86da00240228eab017a4bbc2a981fd073e0e5429b87e1018a03040618fb11e420044131863b063626442f98797000a104c005c26d100208ac6d740098c760e542a8839f103d001605588a50fc9000e06182a7146d00060108df500060f240008e35001638cc1e58d75107a0d540268009015634dc0028da5007203a478f86870d4e20646f58103024210d44ce8376800700240558d37000a369401c80011c6a03a478f868f0e56002c71983e7072638ec0018e37004237d420784110a1a38e40de803080070e44000c0211bea004c6ba8e350002000c074800c8007002c71980031c62211c387868f004237d40098d75000200146d2800922ea003677f8d36800700846fa80010372000c00781e7001a003c22580211bea00040dc8cc502aa160c00291ed1c6e369400483ab18d90036007844b004237d4000800b1c6600240019213001a044c3728deb1c72131c25588fe801f112c0108df5000206e40058e33000a369400480231a6e00e401e800f001a05546f5803f0a3e38e471a81b3095603a4431403f804237d4001938a807b112c0008e311c6e113471c803d003a071a01ec44b004237d400081b902c600846fa80010372000c225802303da00846fa80010372001466284d502aa054400983a50b0600bc6ba8449133a0d6c1f083768047112c0108df51f5a00060558000802f0c842e140019b9638c40058e33000a36940048d370072000400b8846800334dc0008dcb1c62112c22b84511c7238dc0108df50a3e06f40028da50072002c7198e31069e0fbc0048e3501d23c7c342868f0e0a1c0c39591f9162a0edc20885d7094e4a9c71e40019b96000471a40178e161c3c75e868f10ae4c52000c3c9000a3694080800b1c6638c41a7805d004237d403f800900060f2c6ba804d220620646f581b1004603a40778d371c5a0e7c13b82811c6e38ac7068451000207d400b4023836200146d281011c6200846fa800b1c66008c35786b10d7e23e40ba8293095638e40de845b080a38f414c829d1c5a09dc7154023836200146d28e3100124c542288e37073e34dc01c8f1f01521a12010c03d1c62008471a8511035e00146d28391072a38dc0118d36807b008471a81af001638cc004834f007a38dc22688930e161b347ed403d804238d428880ed035e00241cf839d02521b2c0e8402380720d647ba4021801638cc01083e71c69008601e8e371c72002c71980051b4a00240018e35002603b42898d7501020f5c71e80211a6e00e47ba8d350d0a1a3c2fd804d0dc21cac716802321de0b6c7158e0d03ea42ca010c03d1c6e38d40018e39002635d404083d71c7a0e54718800b1c660d3c01085f7214a3d443928b82807b38e40058e33072238c41a783ef000a36940048003073e0e7471a8d371c7603b401c8f1f00361a14382837d07ae157a018c01b000617f42fb8e2d118a38f2007c0051b4a03fc080800e8017002c0098d74801b043c909400b86ae00146d2800900de0f6402680311a6e00e471a80e91e3e1a1c353800b06ee10d409081010206372c8258dea801700341ce800307b2440c991800b007a013400183d901420ff496e89f0807b0f6483c4031873e00360068395007a38e471b8e31089a20bc00680051b4a00c46f58103002635d4004806f07b238d4286855b0742129c71d8d570abe164c4bc400d807a38e41d3800d1c6900f683b80131aea0f741ed847e8063004c6ba80311c720ff425e915c806338d40098d751c6e0e9c004850d007a06446fa81af06ae03b40e886cb0d8e1b3c39e872b07b21b641e083fb00da00c201ec0131aea0e9c71a800d07b240c2006cd3701d238dc71980051b4a34dc01c8057001238d428683eb1e3e34d4342868b0e7e0034018c74d0e0a) (q (ReplayFast.packedGroup 6 0x43608688f1102a2432086c10d121a223c478410d924a246c45681611226058c08a89250f76050c0864163924a058448988ad0c76171c2d9891f0c8223c432d879f0eee37dc48c85b90c1a1754061892082c317344784159823235320aac53d1179054e26681fe827b1dcc7ca413b88ca254a08ac11514ed047e26a9010822b0cac53140cf987a2ce2061c5332245029e2e5859b253a19c204fc2c704c9017602e806b1719017604f8b91014e0172035c06b1725027e04f8b9300d616cc5c6406b814e01aa04fca5b014e027c5c740a7865a2d4202eca5b12922c145c98e150f3e1bd41b5811f041a2d1408e836d00b9027e5c98b050452353c443879c80d701045a8403f89ae41fa00ac01502aa00fc023c0a504f900fe00a815513fd00560679337225213cc264801500d6077c0c78f87098618bc01f813d008d01ae26484f30a46056400ac01509e61324749401580d61f2c279864f067e44a4264809f008e077c1ff8153098606443e884c9066e005483f8155155d005626484f3098612fc3278617007e1f2c19b8155014e1a8413a8014814f10bc025827511d20a2204fc06b067e05540f280fb066e089490a82f280d7055406184f3099206ec04f806b0c5e189425f80a70682035c7f69078813f06ec0aa80c304fa44a427984c90bd60acc20b870d0a860d0429180f7062a214c0538809048600046369027013e04ea061c161022a030c06284f3099217cc035862f097e41b40c685d120f104560dd8155225213cc0b1811505660ffc1a0920b03c9058e0dd81610306055427984c900d618bc25f8f87213a058c06b81e502ea063436e82890d460f020c6c1550095058e279806b0c5e3e1c0aa912902c603620c1c155225222142a1417583220c0a0b1c0d7108a05fc424413b9b4e346c6c0824d02750586264907f02aa057613e8ad682ab0cac0aa933703c226c20aac32b099241fc0aa87dd02c2057406a8187266e00b400e8819068e170c8ff828882bb1f74894815d02c30cac26481c11d51057626484f3065605540ae84bf078200bc0c380c10f55057621889a282ab13cc2648f87098623842178e971b9d054e28083ff12d5051e5e8814186562e2a098c9c509522b0a094c37302ed048620090ce821b110432e40f185623bda02bc63b0b8e49b402b40ed864e0cd413e40a5866e0cb44ec40858c5e18dc21387b080af04842e385b9021a0e7c078836b024216e4414886b0b8e04a42858715010a02942fa860d054e015c0768131025631b468d41318bea03c41b581210b721c542e3860d054e04a4435850b105202140528057135a09442d982a3000103b66a48dff121605940958db280af05dc0a183ad1f5e39a46a48e431bfe35ec73880ed0db2015c1f581af0e4a1c843448891141a0004475830b100902162dc82cf025602140bb814305b627c44d04085825616e42fa8c6d1b6236b46d983eb00361fdc00e802f01423aac1e280851a3636ac01b83cb035104a638a812586860c6a090c66b0b8e3b8a086c0070c19040653e8ba281e3171c2dc860d210a0376290851d000d02fe31d8646815f24fc65940a98f5e24c204fd04b0ae240aa04bc0970b92027c941817f11a64d1204fc09f099a172405480a7012e19943158683039209a476e9282815312f4053409f8b92133433286290642411a04bc5c9099a02a404f81830cca0f8c05782910516025c00c8610815f027c2e484cd0cca424405480af04f646f2057c3e30fce1724146809707ae1842055c27d13fd027e05485c9099a12f41dd80ab0cca18ac1f181c90646151404b809e815702a41dd84bd010e172417381c90646151429280970522133484891fe8153029c26685c90ced028e0828dae813f1724146829104ce1f4a046c20d0ee9022e1c586510b0a127c46a408598da309a041c32d008101ce2ea877480df053c088895680db08a4157800080c708a4000405f81320a3202ecb6b00ba1ad4606405d865a2eba025c05d15ae012c56783bd12522b3424b86fa80bb2b5c1de821900ba017c18d8e1d158e1254494405f80ba086456b8ad5159e0ef418d8e1d1252123c30d8d3b159101760258ad70946120c32e879f158e12845648dc91251016e26984d5078d012e29d8ad6808f076401fc2b300d5008e0ee87aa8027004c0234021823a2a22009c02300260004131814504da158c0108005001e18ec1288d41007e1f5a023c0130f22003c0108023145623f40a28a3e807f19540fe88a11d75008e025801300020bc40028d49007e011c6bd80231c85012e0028013001e00843c886550c76012c29b87e11e06085c3058ebb00ba0c3a023c01304c6003c01081fb0fad00fe009800f000a0ca41d6803f002600141948263001e0084000805b0c76390c03e829b008e17d402f8dff1cd2064c738889b0fad0176234846f0749011e01080130f221f840098005007a0ca201fc013004219541f9830e807b0cb416a40239f9a25ca010c087003639940408d7b06d63fac73483cb10b9004e007844b03f2004c2ae838b0bfe0bc40108083010e006c7328e5b1be647e43858ebd22aa0c2c6ef40218c76004c29a800f03f217fc97a855280271e34007c0210026429c29c85c724de0dac0bb800512d224ac43e8597001e0cfc01182c90635008e0428081051e20ea007c021000a004c2e3926f214e) (ReplayFast.packedGroup 6 0x9b4327831300d9025e1b585ba811713347e0408986d605da01bc0891eda1cb43a1900709be00dc0458837012e3db4399871d0f0a0cac5d2409786560172045c037065627b2044c141006f2f4491d8f6d0e661cdc38e86bb07a20f34071808902e22fb44ff878517b6135403f81a3034a072c08d816f02da00dc7de817280ff2584195816280fb24dc31d85cf25b2242a032c0150906041403291f3016240a203dc20f022901de085808b024601dc322832b107d01de0458077118101e6034865c80ef042c3cf8777026a05e447380fd00ee049c0b0808a80ef022c03b807b00fe01e403e886f012e1fb4267817f0ff219946349205194232741fe920301da09ec91940fd8f3e1d14045807b00fe062c09e8325008203f4466418b8f3e1d143bb808b031e062c020418f80f601f446688e513ea229c748861d2235062e3bb905b064a21e209ec74500f601fc09e417986561e7c41287e30b9e1d1403d807f202e0fc409ec85f20a221a209ac10b02461e7c445813501160104472808b0082222c3cf8135106a18ec09e92d90fe104f63cf871900fe01e446c83cf06d622a209ac77700fe01f42e2925520de187443a85d5011601043a2807b00fe35cc26f832b096a21a443783f10fc5049e3bb905b10f1048e196810b82160cdc42c410b84fa022e045889c81fb414445b408b865621fa037cc8b190a17ec648405184fa2d6a015c049084218f41b6802b1a7219442c28d21011600b4014866302960d7c0e7832b0f6e292c496402b805603f41b7836306d2108431e864d0216198c3df803300920144037804101fa1934015836306da18f40ca89ec821703f41b7836d0c7a042c947402b81fa0dbc1b6802b0052069a07ec06f00920144020826d0a5e0da40e980fd0f2a048c00d88e311de22bc4688a4311d9048e028849f0842012482a864d0bc20e1c09a40fd8842127c82a805106da1fa40bc8197031e070c3db406f80a2127c024842100de0b3416282cb027a0cac047884280df0144326836d093e0124210863d03d204f4283850500de11f41ca81270246096c07e80930f55048e210849f20aa048c31e804906da014432683630656066452582891d76062a093c64d093e108431e804906da01440f4813d0a0e01bc23e839506de240c0f3810b068a21b2085c1270216255a0f3c051093e10840f4813d0a0e3edc326836f06c60db41b4863d06960cac197883d03ce292c3c080bd22623aec542928f021600ca0f4c05106de0db41b480490f2a0c5c1fc8572831f01441b480490572063c36241d59ef20a420e9ca2500a301443ca89ff009209f2028c36d00a201241b681cf06d2497c13e8beb04da2fb45d48be317a2175c2ce8136839f27fc27589f6838716ec104418b85d229a2063c0330ad24d7a024c0490c7a0db432a8421102d01261b6832d00920cdc028cb5b16a639245aa4049809210841b780c70246014431e884d065a219414f4049818e127c2108049119e073a024c0c706d21954210863d0cc60cdc02440c7893e0da41b680510caa108431e928f06c621ec82a866306de062c34d884f038501260638048839f073c09341c38a7e29a4063c01f040d014602882e105c623241b682e105c601440638f45034f049c0ea928e80a3031c17082df06ea0144029804d11b6198c0d381c2818f0b7c17080c7093e1084467866311b5031e06381d3093a134430c41d385c2031c196876d03d1031e0e9832d018d0756331821d0d35074e171863d225e1344332907f0b96074c512812683a70b8c32a84210c7a0ee453841c3878e27b20c5c655029a073c28d842d187e070c27e83370315073e6a8812b06da18f40a68655085a3a7441c41c989fa0e3440741879b0a22ec0c340b1865a02c400741c785de2acc08e816283830dc41b2860b0c760e2c2da853502aa21ca007c3370c76003c97a8365065a24541b5817716b5003e2a8854d001d06f619684fd00ca47d4195902907060e1c1c690f5078106e602087bc836f321c332419b83360d2a056c1bd015906ce0958f211ed204220d7c20f05de1bdc37c876904ad0656016801d1dbe1f020c9d1ff2189037606e861081633fac42d406980d2064c24180b1032a06bc36089bc835f09f40d4c33716a5065680d8559025102c64ee8a6f111e0b4a034c1950162120c0d4848f15ce284c0348bc0835324d4483806912b9065614181431d42190c0ca833713bd06560a181a9032a3a843218283090601a40d6c337169906560d481950bea15040c983690ba6406a0d4c283066e27220cac193032a230c0d48795032a12c20d4c2d3032b050c0ca91491d4106560c984d1050618f4241833d0cca172c19b89b1104e201a0c9c1930faa0a0c459832512a9064e0ca810503260eaa0cac495091e04145028193902a181a0c6c52120fd05ae0b58995131e16a413641758b8e18ec9a24163929e058c0ba894a82c7253c0b187a111ea249c44781930a2a29b20c1c1450cb1058e0b185cd11e9058e4a7814302c6064c02e41638a16253c4a181630f161d6c0c1864d0f8a250447a8927111e0c5c28a85e300aa25320c1c183129606340c9c8f5102a249a0c6c94f139201744a3857d0f3e1cbc0c68ed1128906360c1894b11ea223c4934183929e05d60b180411281058e1968940821b243c488810d123a24940b0c3250505))))) (q (q (q (ReplayFast.packedGroup 6 0x8c4f2406580822792011d2790116140c28080650f6e008c416408b86560194018832d0082050c045862f0c4a18fc326864b00d2195c3cf89e50eee133c97491af074e02c2045c32b00ca022c0a1832d008200c433685d513ca133c07191450169038e2ea8143002a1eb41ff84fb0bd60e3c0348657017f228c3d240b5899e01041958031002a1eac0ee809318f6046c02e8b0716c6191416e86590f3e1e9437a867f05de0ab4106896f1731022e2668ea9041618a43128153098219b43d582cb215209d49114065865600c41968041157500c61b68015011602fc2e683f1095202d4018808b0c7602fc6fb814306da133c0328555002a173405a80db894a222205fc08b06da005405f84a5065a0cac27e842901b60dac07183311ef60cac846910d183e061a071c32f085213f47bd864d06560cb431d86e71de2060406d908d0be60e1c0e440db8c9a18ec31c8675187d02fe1b6812b01b602fc3e48dae817f0db405f822d0dce293205fc36d116a0db406d81430cba1e943b88f63011602fc33180e310020db406d80130b6a2222071c5f50aba19042998d690bae097c2b58a6b06f2038c1d240db802a06f408240bfa0fe2932045c63b011605da05ac32d12b502c65cc8b950f6a2e5a028c6e700120142055c6e713b200262dc85cf0dce0cdc055929d06761854292836b001102ae19b83f10dce02aa052c2cf26e102864588aa1003e02840ea407d80fa09f45dc407d866e2d2a03cd29d01b21c34152860e80ef015c1968a32809704f419585c7202e26c2024cf03183e10ca018c8b3005e1e7c37a820d0e5e071c0b18621251a2aca009c32d0636004a017c031005e01dc02480b106d21422017c0b100ee0124017804a80ef051432e832d0632051432e8483023e029201ec5b5000900be01781450cba060c320832d00d24ad419b8b54805f0cb40178031828a01e2017c0b1028a19740c1863f00621084024802f159a125c1b483c70fb62562018c14506321972017c63d043d00a603b8f42804301dc786401d80420444089838b0896043c083801d005e118c24f8028805f1574016856f1cd236cc6f98e5b074a39b484783e906fe3ab406d870b1bfe03f4366851303560742016c13519dd00a6087802f21ee044c93e802102220e2c0a680bf0896043c017801d005237cc72d8e651ce212ac8ca8d5e805301dc089811101fe007401683a307aa15bc0008ce919da315c6759037196603a42e040218222044c0a6814b017e00a40168021054e00c406c83ff080a179c3598f610286052c01480d9003a3aac87f83b323fe04e412589ac806300842cd811102260e2c0a6814b0ca202fc0878107005200b406280f901ea03ec11983a5033e16542418463093e09cc4418143145a287c4ff8a0f145245b43db893e80430444089838b029a02fc225855d020e00b401882330002050c0108dad1b52369c1f4837f049e17f42d840218b3601fc01e83a50652127c010403d8b36043c083801d005a3ab4790819f135a087454e4031829600a42f840279b1e01fa009c5b500620dc40aa8027042e0d94009801b06e2182c329863b0a6a16d40188155028a009c08c81c1215626ac08992ed027e0db403f84a5031a363a018c0130036194c31d8535028a0e44013811906ca0dc430590ab027e23f419b832d155d009e0098145003616d429a863b0ca60dc49ac83650f86009c1c88395027e154c1b083370441009e009801b1a9a0d9431d853506e2182c2da9359028a0dac3298155007a154a009c5b506d614d431d8653002600c40aa80271a9a0dc49ac83651076154c305803d84c22712013c5350b6a00c49928e5b02aa045c0134031872216d4009802706d649247328e690ca614d431d858b113200c43f08081132e22ba018c5b50aba0e546a480270b16000417880131cd203a41188e1f0ab20db4736838b0a6a00c402b85e9040a061482e83291c8602dc8a88d7b1e5e02d2018ce6d007a0ca45488a89030a122403e4027802616d429a86530b2247a4013823b070a0dac9248391072a14d42da85910c760dc441580310aa604fe08992ed040201fa009c013143a05aa009c0130a6a02242da8155264a396c08bc5b50022352473481171cca0ffc51a41178aba47e4383870b0d263af418285b50a6a18ec32990ab022e154c04086b71af5045e17880ff0226045c9768ddf1be636cc0d8815b027d004e2da801302cd05ae2da91e902cf01a41c88e6c828f358c6c74141841e06bc30f86210a92494c21f4083a21e13b2035c06b0106051a09ec0571465020e0a0813d0106059c3738175156d059e0a0813d01061b9c4dc4161a2661eaa041c083143205843f38aa3104d05861968041062e26042f18c1b1156300c3ca8aea800f3d3425084f5000d050609e832b171104f648b8b4e80d704f40a3806b122e2d3c035c32b028205845c2806b0b5229640b1820f092e3a645c3416182820cac02e8161041a04ee52c85af10ce2784447836b16d22d84248865d0276110431f811d17f905860bb85cd13c105061958b87028241fc26a89e0828308d45c285311d36296209ecacb06562ada09dc7a70ebe1e9433f8876826b0bac6434127a55604aa091c16b012213fc09d859d04d9028e25280a2821731b40a281da81fb37fc0b38e6c81db0d2c165843681c7155c2dd406d8c96) (ReplayFast.packedGroup 6 0x3e0208037001648d41b5817701960c6c10a812d16962504007811d01450106005802f0f3e1cbc5a5894100d6106c9464037801600c401f800d005e1e7c01b833716961cbc779811d128100fe00a806a806f120c08f80688067135489d40318016011a011c64f0c960034019803f153600c40028015006e193c006864b04da00cc011864d15da01fc020811d185e4abc6164041801a01fc88e872d25020cac587403f806e193c0068033007e0cac5cd403f800a00dc327800d002a00cc3268aed007e01044eb403f8d2e192c327800d04da008c940817d0ec624fc86c8aa4806f193c0068033000a00543268aed0c9618fc01b800d17c6003413680230b3a00f416e8f18806f001431280371d2a00fa01bc0050c9e003400a864b04da00cc011864d15da00c431f803f0092312c6238b47186230d45fc82dd07624af401b83a90f2640342b082f88093001431291d50c9e003401981ce807f193c0ae403d801a2c82019c033000a015c57d8057102a28ba019c03323960012019c00500662be440a8a2c8067001400a864d15da192c136864f0c7e14cc00a804b155a20544eb403180622b8c018800b158d00c6327800d000a00c440a8a0e8063001400a864f0c961934018826d15da2c94609817d151100c6327800d801609f2002c64f001a001413e40238a5e14cc622400d8c9e003459c8a9900620172006c00d25322b0a006c64f007a008c01f8033001a01241f88b650c9a2e04035840b02022cf2024c03f0066192c136864f0c9a18fc2298aed24c6175c299804900970b743bf87930ef21dbc3da85df109501265988b370ef62c8a01fc36b004500f64eb89ad006227b2019c02300663064327805115c500ce325826d0c9e193431f8033022a2d1c61882dd0832312c29987930dfa3bb2019c0230c9e00cc0288ac28067008c01984a9065627fa019c64f00a1008e0118b9b153e193c5a08031865601b2014cb9b06562f8a011c02300522a243268a9105ba0034325826d0a5e18fc89f40298c9609b4326817d15da00a42298a0f0832285a014c64b04da05f4014841916e900a63268b808047192c136852f001a193c3268a4f164a2cc42d0867a801b1934082400b865a0cac01480230062002c83f800509a2205400683171b9a02ec47a40298046001427a84a10a51008e0058031000a20548e585cf03c60cb4011832b1e9a438c05040238062002c002907f065a016c18b881509a204ac7d885211b9a080419588f4801b0c5c07640058062012c011803d000a0e8c0064023807e008c018820d0111008e0a180330096019c195832d0062002c37380230cba1e7c3d2879d0f4e1bd436f867f0e721d7c02e8029168a0124032813b17110126195805d00660124018800b0dce277c5bf85cd00aa2d7a032c2ff095e3b6436484e280532c345808aff14822c0c321868105fe12bc271841f09c211645fe825d035603ac0818409056e00a2019c483065a00c40058069030200361958031001600cc0bb809b0b9e1a6c024832d0dce18ec00686330a72292c04586ec8067012c195832d0062002c31d8213042a00141cd808f0a9e207c17492a50065012e024832b065a00c4005804b00ca084c10a8083090601a4047808b85960cc419787b7108604842ec4083807e00c400586e702860cac011865d0f3e1cbc3cd804b0062002c2e78065016e0d1c1a1832b0106022c08d814702c5022e01880830b9a050c32e87a70ebe1e9433f879f0e5e00fc024832b0046017402a806b1aa62d72041c03f0062002c83f802306d6137201fc0310096002c3738143056a0cac01f888f005601a432e87a50cfe27ac4f1893d13b501960448030809700c4005907f0b9e012c0bb83df0521012e19686c50062002c109832b20fe0d14025819b0b8644c2025c32b001600c410985cf06620cbc2e1828d1d82116a024c03100161b9c316864b001a0cb4326855706da050c03480da801b05dc04b9358801700c400585cd1499002e018817700160194526400b8096008c195800b018a0354006400b8656209c018804b00ae05dc005863b00461d540248797019a26c426a895e8093012c19588270eaa012427a886b13610126018853506560cb40bb800b0c76008c024404b865626c4196804a8093307c024404b804600c40bb832b0286307c005863b1b0a012c80b84d90aaa07ac52a905f088610840348888809700c40bb832b041a012a024c0cd00924502032c559202d012e0a185150cba1e7c37a81c705ba2aa2005c32b1362002c020c669106d002e19589b10062002c025864f0c96008c2548aa9137e2acc0a18ab705ba106c8d28abe8017192c4df8031065626c42e6800a80630cc419680410106019459f803081070cb4041832b0082008c0588143065a0194045865d0f4e1d7c02080230056072c02e83090a2d022e034802b0371020e1958065065a010401880230106022c0628095013a15b40a180b506be08dc1c785d5017e196205ac5bd00d2196c3cf874500ba0ebc5cb40b1960e2e145b6894b0c8a3bea04ac0310656008c13c84db09b202540cf80b30d46168a04ac03100460cac13c84db1b0a47fc059408b8f6e20b2032c031004644940328331106e13dc195860080cb00c489280230a120cc4197832b186e20dc04a8c0e80630cac196806480470cb401880410656)) (q (ReplayFast.packedGroup 6 0x8bc026839101720ddc67083c9090a3f2a033c00300c232c40128cc303e6315401d8adf19be019408a80410aba18f42cd85870462084434287051e5e08bc8b18ce708aa0b742bb8a8919b640ec3c7864908320d4c78c4061804a019408a80410aba000c32f806700d2317462885fd0bf64dd46318c650db601842bb870f052201b662c91f918b501a6020802500ca0454033855d0006197c56f8069199617f42fd8ccf19a201842bb8291198e161c34287051f2e31ac664406980820094032811500ce00ec2ae889726e9019e2ae8025189e32bc65b80df0bfa17ec65a8cbd0aee32fa032c06500ce313c1268cae80cf094c123406580063154658824919850186020855d0c7601842cd8025000604540328c551962330c56f82310b0e24fc32286850d863cbc8b140658aba17ec0418c4f195e32fc06f857719690186012800318ba332c66f8cb715be0934032405b8082157401280030b2e045402d80610bfa31746658cb715be019617d937480c318ec001863d00ee32c202dc63d00b5010601280030c7616ec54d8c6319ca34246678adf052e093408a85fb1a22010481e8d0100c232f47a5858680c33ddc63c89731ede1ada020c63b153616ec0018ce5049a2b7c66b81f700061b8c6724025800618ec32f8223008216ec54d910718c633946848025197a0a2c129893f147a28ec51c85fb0f510096001863b0cbe07e40124041811201b431d806500c208640208c6318ba313c2bc8c650bf61ecc579404180da019403080890c7a01042bc805b801e019a020c63b0432157431386250b1e0e74020805b0bf632fc6878253007624fc3b58cfd090e40ea02dc6250c5204541298cb31972016c23e8301062d016e31e86fe8083342c67b8cb70532094c01d805b0d0a1a3438286f123f2010467f8c6b18e90196044806d0afe162c6318d091a2217ec08a825319e63ce465e4061811201b4001863b0cbe18a40308c6318ba15e463285fb18ae01941ce8c4f0516317c03d82a9188e0c0474e806880c30224036806119ee33ec2bc8cfd0bf604541298ce91e7232d2030c08900da1574001865f00c215e46848065052232f4635803b00b6022c680406181121574001865f00ca0a441458c6b00c232dc67f803b05ea016a030c061197e340c01d805b01173ea47cb40618bf60454129806119650226001865f00ca0224145806119b1022600180651962020e31d863d00ed01b603682fd062d01b60018cd90aba01b404185f90bfa342c2c58cf700ca09640018adf0c76197c65b803b207e33fc63582910a7624fa041c06d04b20452036cc5d0bfa045412a8c4f00cb014c67a405b84a61fd2024c00304a2093c62a4025925a0862001caef000500760308cee80070094001834701f601b40f24003804a000c024801d063618f41ce895519dd012600e863d06920122012c6610c7a016c0128f2102110096092801d0c7a0094007807e804b020c012405b8006016c31e812b00ca01d60078c6c80cb0074330863d189a0e8c25c8c8c80b7016c02a807e80b718f4095801d00b612940828cab02ca323202dc0030cc20732012cca70cc2197c62b805b02ca00940db404983c2208c49740038c7a003c024806d068e012403f86610c7618f400183e30432022c49f8065189e1b4c0d9810918da3202032cca3062e198431e8165011e32040df8149024d000e024806d00fe01d4001806501da020e0e2805a80cb0d0c036404980fe01d431d8065127e0f8c15280d905b20d1c3e4863b0c4e189467980ed194e2a6c62b805b07123e3c024406580fe01d4330863b0c7a197c04a83e3054a0b64032834919e632cc2d591ff01050196152807f003a198431e8065090614ac1024065812a0f8c03f8075003a198431d863d0cbe036404b80b723fe3eec862931f02a201946368088812f0074330863b0c7a32f465c8a9b094a0e242939284812b01d400e86610c7618f410c8003011649841a482c90972162429384a5197101d600e86610c7618f406080c501f203ec25c809705a20b2c04a807500fe24fc6518c4f011e05940128c8080eb18ec04d80a90a76198432f8c63195a34340b2815f07ea01d464d409b997a32cc0a28316812f03ec07c80c1003a18ec18d8cf3012e01fc08685ad12b1025e18d8ca7120a059402d80251a65000e31d86270c4a2b7487f82d700ce000c54d40958c76443c3db8218811f18ec31e816502be31f40c98c9480b7016c64b408b8c7608640574089989a057c63f40498cc2197c0b2815f036e1b5c64b40478c4e166c944401d803a2bbc02380490596101a041d0c5023a06da024c01d0c76086402a893f068632ca00ec04901060f8c32f806d0626011c31386250c520a9440d857b13e619ac9448481003a053a041c3130c7618f410c8cb300ef003c49f406d9212034a032c63b0c7a326c0858c7c80930a940248841008e206c8f3855d089618f41c5831b120a31c46538ced19d20fa4072837f192e1c1c0a6869325de485c69940478c76011c2dd80470c762a6c032834319e5019e31d897a80cb011c31d8a9b063633ca02dcc5702be329a02ac63d001d012e49f8c80808f011c024c3e30c7608641de9260808f0f8c168800b10762042020c0e1057500de00680ab00ed003e018800d006e002c519803700160c6419b800b001e05145a587a316a5) (ReplayFast.packedGroup 6 0x28201dd113013606ec04685cb03da457c079803b051a083412f8013014e00243088073001502860c88ece813b444c2e587cc8137172c06e802c811b004c373800b059a172c04d92150c22166c2ea809d21520234052409d859a172c30885eb02c1026e31182cd105a06ec2e582cd2266026c386408d84be023204dc1dd01e60cac5d087c6805320cc035400b801600a204bc00b0261009e005802680ff002c03f40958016033a048c00b04d9023e005893e8117002c5ad408980162b0a042c00b113d020e00589c480f7002c4f64077801627f2038c00b14b901be0058aec80db002c56b4069801627fa033c00b170101960058bda80c3002c5f6405b80162c8a02cc00b15b101560058ba880a7002c59c404d80162d92025c00b174901260058b74808f002c440404580162d1a021c00b14c900de0058a788063002c544402f8016306200fc00b04e21734014401380162e8c0059262801f4b74035400d884601aa005c043006200bc006800f066e04a4007864f00162d447db8013102a0c6c0428053003d00be0178043001e4ddc01b402f801e002c006804300260da419b8b59001a00bc3d2867f0016050c5ab8b5514922d22021c00d001606a41418337008a010c1078a50808b051434e802e808700bc3cf8765028a010c059820d0a95010e1b4800e808312fc035403b8376150c3f54017851a005c0cf401d83c220b436084d5003a0a149938923070100e65e281ad04f9000e00185a6806b000c96c402d800646ba012c00323ad00862e8801c803f000c82f401d8006199200cc00326fd00467f680038022120c00c801f0006198431d863d0cbe0e841ca860f250a2a6c6888ce51a1217ec4c4809080230064001865f0c2200640108d0f0006338400f863b0c4e189432f8025073634142fd85bb022a16640088cb9003a083c1458af2804b0084686863b15360064687800319c234342fc801f0c4e18942c880111972095408a4021873e007a00cc01f0c76197c00c8045043240dc0fd8a6a8033007c1cf8021004a0bac225811b00aa006431e8c6d020a007c79093270635009602a801f000618ec32f8cb9127e3c841484021803e198431e81b30cbe000c010829100aa18ec02540219e42007a00cc01f0006336400c802119e600941cc842b19da17f4679800319b2007c31d86270c4a2a6c08a859504aa0044659402599de0084679801f000618ec31e8629020a112c0168043020e3a7421581228043007c312863d0c520e6c1d18cef020a112c23e802d020e010a00cc01f00320e846794019803e0e7c0018cd919da17f400d8019003e1984295852301ee02b41588001049e045200cc01f000610ac1d180030856007c330852b1d16148c07b8405003233540128ce9004200042db80f0804b0e6c00f4021803e03dc0018cd919da03bc2fa850b07d2105439486f11f761ba4659401f803e000c32f86110cd60084012801f000610ac01a8039072e22e467740398c4a18a41ce8476806b1894314848080430084012803519de089c64c4035803e000c1ce842a804304cc00f8003085618943148481003e000c32f86110baa10ac2cd863b0072083410c91ff0042015431d8c2d00061984315865f0c5230bc3fe877517020e9c12f88d3103a12fc1468189013a2fc2010c003003e10ac32f86110c7600e4351803501ce00942cd863d0042341c6308ce319f2333412680df007601542b280410cf62a22010c059036a115c010403588063f62010c01f0bea000c67b8cdb18b2331c01a83eb052e09340104039804a007c001865f0c2210ac31d863d0072011c0328579220e32a414580771976115c65a4047800610ac2cd863d0076010402a8a8904da14bc33d40418c7618f454f8a8312a2195c3cf8dc9021900ee00185b7085500e631e8039001e2a4201cc003003e10ac012839d0006122a01ac00315be03bc62a40258cc2120c2918003003e10ac2cd86250c7a18a4082847b08ee22e49b6401f804a000c020855d0076011c00f8c5519a6330c56f87091e5e1a14001863b0c7a161c0388cb1006a00e48ff812d1909007e023803b0082157401280030c76197c0308219125a07c40248adf003e332c14b93730daa1bbc15d401f80062b7c32f863b043224b40f8801f23fe04542ae86610c7a17f40268071007204b464183f500de037c2bb8c88809b1a143468f2f0de24dcc15d82951981012601d865f000618ec0308219125a07c41468047022a01042ae802518ba31442fe85fb26e6318c63286db0aee1c3c03640478076010401280030c76197c0328219051a011c0268c5d18a2315c629804918c60a5c077855d062e0bc48a886db0daa1c3c37782bf0bf631942bb806c809b197c001863b043224b400f828d0d4647fc31e8adf04b209346658001009a064c18d8c8302ca0d14652404d999e157431d863d072631ac4748cc7199202747cb812f0e1e013464140478076197c001863b004a019410c892d003e0a3435191ff0082157431e8cdf18aa330c56f804919ca3cd41ce8c6b11d2338466e809d008e3e5c097870f190a01363479174808f000c31d863d02d2064c642403b807607ec0299036807701042ae8025000618ec31386250c7a197c032811500c2337c62a8cb1198600ec0f980670b2a016c6728291008e1fec10883850d0a16a479785ab1522))) (q (q (ReplayFast.packedGroup 5 0x21ac007c32b0026001400080290072009c00d804f0076003c0128087018e0f048af81a08073002c02a83b100c2019403e841b0f0a1c6c3b3873121b20bb421f4029865600040058013005600a401bc03700ca138401c40378a6200f402a803905ba0ec432488548013047403f400186560cdc18980370012014402b80590b9e00d41b580130082031406a8885051601140488e85000101162f88d728083173c004805106d60efc01a801300aa0ec403080d100c900de02880570b9e00d41b580090026084c02080d706660efc189803700a60114048824100c5010602880570b9e00d4009836b008203141df805f066e014e189805500ca0ec473184e1030200e2022c04500b6014c20583b11cbd017e1098091047e0cdc189803700c600f2020c213001201442e7803506d6004c0208091047e0cdc000c313006e0004031805a8083192c19b82d9062600dc11e81590b6a0ca2000c3130002024404a85330082018c1278a43008901662e780bd019213c419582d880af00242e7832b09be00d4009836b111e01541d8806100fa401c3a480650e3a1e12028c01b20fd010602080c30eee1e24030860300c901062eb80608077009c00d803a803b007403d4017802e0102027c4c100d500ee261806a80631314035402d8a0201aa013c17f00d50096217806a8037133c0354017899601aa008c48d00fd001e0e08180800b00440028006802b0174033877b00990046045808d0111001e04b8011000e00ec02c4007802a01ac00983b1002e001c0378023005a19b426f84ad0e8e1d9c1e488710cde015c005801b1ee2009c895401b89f2015c2cd801b0ce2184c1648024805b00540358013002e008c1d8800700de19bc02b800b0baa17b42f2866b259602443bc8731005a006c2d087d900ea10fc018402d80ae04dc0054027841e00c200bd01b0b96005c03640258432023c18d8e1a802f406c2e580170cde20c405e87c91655005e3348d46800b0014046879500d100162e5801700be0a2c167828f0d36014401d8025011a00b419d8337000a013c189852512d21bac26e8073033a055c1d0802680bf023403480170b96235c0468051041a004c004800b00d6017c0b8807d00aa106c956405f811a01a400b80250646017c04c896c80e70b9c0bd405f80120b9410e40518032014200bc01704ee0c84012808d0012002c02881a3033e136408d8037028201f2027c33b00f1005e0048267004a172c028805f04f60874027801680bf01442e5829101260cec04e403b8b9600d40284025837600ec163808d004900ee046808b0076014604680688077172c01d82ab0666027c7e9805f00a2) (ReplayFast.packedGroup 3 0x19fc0488bbb0b4a010a000c32b000201a2001c02b06da022404180030002003c00285d30069003e000801e800712a4000c3370032008c0158003001e0cec19580130002002c01491c9004e0092014c0370059009626c802b0676472400690770061008e1958003001e0cec19c80010026001401c8027003600b401181a524b2168a011c0811489000e007866906760ce4195800109aa13dc0118829006603640498c7b03460c7c001402389ee02140ec400f8046003c26a906080470004007803f09aa0cec195800b0026001401980230a4619b424185d5004a077c2f8809100aa030c3bc87670e622a347b6802e804b)) (q (ReplayFast.packedGroup 2 0x1ccc3ae807f00120124001888f00ce005454d848d001a231c44a83a709be005a004c11d092644643ef801b20fe002a003c0010022000c02480470086001c00580090281004632580130002013403d80050096017420580670046002c021807724821d9400887588047019c02e907f111e006c0388e82801f) (q (ReplayFast.packedGroup 1 0x136c0108096800701ec195806880030004001832b00d9000e04480018002022c000801d00020134002804b00260174205807b000e024400785330bae) (ReplayFast.packedGroup 0 0x600140008019003e075c0008019003e2aba002c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30911 : (runProg 6 (evenMask 217) (s30911,get4 s30911 0) p30911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h95 h98 h100 h104 h117 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := (R u98 Z1712 98)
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
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4140 u32 32) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z5007 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),(R Z5759 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7469 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4416 u29 29) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5150 u84 84),Z1114,Z1114⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨Z3337,Z7849,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u14 14) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5422 u29 29),Z1375,Z1375⟩,⟨(R u127 Z2441 127),Z6666,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩,⟨⟨Z638,(R Z4877 u76 76),Z638,Z638⟩,⟨Z1791,(R (R Z5557 u29 29) u124 124),Z1791,Z1791⟩,⟨Z2651,(R Z7043 u28 28),Z2651,Z2651⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4184 u84 84) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5037 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),Z5796,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),(R Z7530 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4514,Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5184 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2273 100),Z6270,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3386⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u95 Z1487 95),(R (R Z5441 u32 32) u124 124),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2493,(R Z6754 u28 28),Z2493,Z2493⟩,Z3689⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4907 u14 14) u29 29) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z5581 u29 29) u117 117),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2670,Z7091,Z2670,Z2670⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5088 u29 29) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z5854,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7648 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4584 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u32 32),(R (R Z5232 u22 22) u29 29),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2344 u125 125),Z6402,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3445⟩,⟨⟨Z515,(R (R (R Z4813 u29 29) u32 32) u76 76),Z515,Z515⟩,⟨(R u95 Z1600 95),(R Z5497 u124 124),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2560,(R Z6841 u28 28),Z2560,Z2560⟩,Z3732⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1920 u117 117),(R (R Z5621 u32 32) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7178 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4384 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5111 u29 29) u84 84) u117 117),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2220,Z6018,Z2220,Z2220⟩,⟨(R u126 Z3205 126),(R Z7755 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4667 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5273 u22 22) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z6518,Z2402,Z2402⟩,Z3517⟩,⟨⟨Z553,(R (R (R Z4836 u32 32) u76 76) u124 124),Z553,Z553⟩,⟨(R u65 Z1704 65),(R Z5534 u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6894,Z2620,Z2620⟩,Z3763⟩,⟨⟨Z800,(R (R Z4971 u14 14) u29 29),Z800,Z800⟩,⟨(R u98 Z1969 98),(R Z5640 u32 32),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2848,Z7276,Z2848,Z2848⟩,(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5016 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2038,Z5769,Z2038,Z2038⟩,⟨Z2911,Z7484,Z2911,Z2911⟩⟩,⟨⟨Z247,(R Z4446 u32 32),Z247,Z247⟩,⟨(R Z1123 u94 94),(R (R Z5155 u84 84) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2246,Z6142,Z2246,Z2246⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R (R Z4748 u14 14) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z5426 u29 29),Z1381,Z1381⟩,⟨Z2449,(R Z6682 u104 104),Z2449,Z2449⟩,Z3645⟩,⟨⟨Z647,(R (R Z4885 u76 76) u117 117),Z647,Z647⟩,⟨(R u100 Z1797 100),(R Z5563 u29 29),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2657,Z7054,Z2657,Z2657⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4203 u22 22) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5045 u14 14) u124 124),Z926,Z926⟩,⟨(R u121 Z2121 121),Z5802,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2952 121),Z7566,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4539 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5208 u22 22) u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2306,(R Z6330 u104 104),Z2306,Z2306⟩,Z3415⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4771 u22 22) u32 32) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1582 95),Z5475,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6793,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3694⟩,⟨⟨Z705,(R (R Z4914 u14 14) u84 84),Z705,Z705⟩,⟨Z1873,(R (R Z5606 u32 32) u124 124),Z1873,Z1873⟩,⟨Z2677,(R Z7130 u28 28),Z2677,Z2677⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4338,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5096 u84 84),Z973,Z973⟩,⟨Z2185,(R Z5866 u124 124),Z2185,Z2185⟩,⟨(R u57 Z3034 57),(R Z7691 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4614 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,(R (R Z5238 u22 22) u32 32),Z1217,Z1217⟩,⟨(R u126 Z2377 126),Z6426,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3470⟩,⟨⟨Z531,(R (R Z4819 u29 29) u76 76),Z531,Z531⟩,⟨Z1649,(R (R Z5510 u29 29) u32 32),Z1649,Z1649⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6846 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4953 u14 14) u32 32),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1924,(R Z5626 u32 32),Z1924,Z1924⟩,⟨(R u126 Z2812 126),(R Z7205 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4391 u29 29),Z155,Z155⟩,⟨Z1060,(R (R Z5117 u32 32) u84 84),Z1060,Z1060⟩,⟨Z2225,Z6038,Z2225,Z2225⟩,⟨(R u127 (R u95 Z3256 95) 127),(R (R Z7761 u28 28) u104 104),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4684,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R (R Z5283 u22 22) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2425 u63 63),(R Z6542 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3525⟩,⟨⟨Z561,(R Z4859 u76 76),Z561,Z561⟩,⟨(R u100 (R u98 Z1749 98) 100),(R Z5543 u29 29),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,Z3780⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4975 u14 14) u29 29) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1984 7),(R (R Z5645 u32 32) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,(R Z7302 u104 104),Z2858,Z2858⟩,(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4166 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u22 22),(R Z5022 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2053 u36 36),Z5776,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7500,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4451 u32 32),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1128 u94 94),(R (R Z5163 u84 84) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2254,Z6166,Z2254,Z2254⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5433 u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z6710,Z2463,Z2463⟩,Z3661⟩,⟨⟨Z680,(R Z4891 u76 76),Z680,Z680⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z5569 u29 29),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2661,(R Z7077 u104 104),Z2661,Z2661⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4230 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R (R (R Z5059 u22 22) u29 29) u84 84),Z941,Z941⟩,⟨(R u121 Z2128 121),(R Z5814 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4554,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R Z5224 u22 22) u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6358,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4778 u22 22) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5479 u124 124),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 Z2512 57),Z6804,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R Z5611 u32 32),Z1879,Z1879⟩,⟨(R Z2691 u36 36),(R Z7134 u28 28),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4350,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z980,(R (R (R Z5102 u29 29) u32 32) u84 84),Z980,Z980⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7719,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4644 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R (R Z5242 u22 22) u32 32),Z1228,Z1228⟩,⟨(R u126 Z2386 126),Z6446,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3495⟩,⟨⟨(R Z541 u76 76),(R (R Z4827 u32 32) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1674 1),(R (R Z5514 u29 29) u32 32),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2596 98),Z6884,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3753⟩,⟨⟨(R Z780 u14 14),(R Z4959 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5630 u32 32) u124 124),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7236,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4400 u29 29),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1074 u117 117),(R (R Z5121 u32 32) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2232,(R Z6062 u28 28),Z2232,Z2232⟩,⟨Z3318,(R Z7766 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5296 u22 22) u124 124),Z1341,Z1341⟩,⟨Z2429,(R Z6558 u28 28),Z2429,Z2429⟩,Z3550⟩,⟨⟨Z599,(R Z4865 u76 76),Z599,Z599⟩,⟨(R u100 (R u98 Z1754 98) 100),(R (R Z5547 u29 29) u117 117),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2642,Z6915,Z2642,Z2642⟩,Z3789⟩,⟨⟨Z811,(R (R Z4982 u14 14) u32 32),Z811,Z811⟩,⟨(R u7 Z1992 7),(R Z5723 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2869 127),(R Z7359 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5030 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z5786 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z7524 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R Z4460 u32 32),Z290,Z290⟩,⟨(R u7 Z1139 7),(R (R Z5176 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2264 u36 36),Z6218,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3380⟩,⟨⟨Z436,(R (R Z4760 u76 76) u84 84),Z436,Z436⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5437 u32 32),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6734,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3672⟩,⟨⟨Z689,(R (R (R Z4899 u76 76) u117 117) u124 124),Z689,Z689⟩,⟨(R u100 Z1853 100),(R Z5574 u29 29),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2665,(R Z7085 u28 28),Z2665,Z2665⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4244 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z5067 u22 22) u84 84),Z958,Z958⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z5840,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7594 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4568,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1201,(R (R Z5228 u22 22) u29 29),Z1201,Z1201⟩,⟨Z2332,Z6386,Z2332,Z2332⟩,Z3437⟩,⟨⟨Z500,(R (R Z4800 u32 32) u76 76),Z500,Z500⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5492 u124 124),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2542 121),Z6816,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩,⟨⟨(R u71 Z736 71),(R (R Z4929 u14 14) u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1898,(R (R Z5615 u32 32) u124 124),Z1898,Z1898⟩,⟨(R u100 Z2704 100),(R Z7158 u104 104),(R u100 Z2704 100),(R u100 Z2704 100)⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4371 u29 29) u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R (R Z5107 u29 29) u84 84),Z989,Z989⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7751 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4659 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R (R Z5266 u22 22) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2393 126),(R Z6494 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩,⟨⟨Z547,(R (R Z4832 u32 32) u76 76),Z547,Z547⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5518 u29 29) u32 32),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2605 98),Z6888,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3759⟩,⟨⟨Z788,(R (R (R Z4966 u14 14) u29 29) u32 32),Z788,Z788⟩,⟨(R u98 Z1957 98),(R Z5635 u32 32),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2828,(R (R Z7252 u28 28) u104 104),Z2828,Z2828⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4407 u29 29) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R (R (R Z5125 u32 32) u84 84) u124 124),Z1106,Z1106⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨Z3323,(R Z7835 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4740 u14 14) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5308 u22 22) u117 117) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 Z2437 127),Z6642,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3569⟩,⟨⟨Z629,(R Z4871 u76 76),Z629,Z629⟩,⟨Z1765,(R Z5552 u29 29),Z1765,Z1765⟩,⟨Z2646,(R Z6997 u28 28),Z2646,Z2646⟩,Z3805⟩,⟨⟨(R u65 Z840 65),(R (R Z4986 u14 14) u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z5750 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,(R Z7447 u28 28),Z2885,Z2885⟩,(R (R Z4123 u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4146 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5008 u14 14) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z5762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7472,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4434 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5151 u84 84),Z1115,Z1115⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,Z3339⟩,⟨⟨(R u1 Z392 1),(R (R Z4745 u14 14) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R Z5423 u29 29),Z1376,Z1376⟩,⟨(R u127 Z2443 127),Z6670,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3620⟩,⟨⟨Z641,(R (R Z4881 u76 76) u124 124),Z641,Z641⟩,⟨(R u100 Z1793 100),(R Z5559 u29 29),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,(R Z7048 u104 104),Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4194 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5038 u14 14) u117 117),Z917,Z917⟩,⟨(R u121 Z2115 121),(R Z5798 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7548,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z296,Z4524,Z296,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5185 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2279 100),Z6294,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3388⟩,⟨⟨Z473,(R (R Z4765 u76 76) u84 84),Z473,Z473⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5462 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6760,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3690⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1864 100),(R (R (R Z5582 u29 29) u117 117) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2671,Z7092,Z2671,Z2671⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4318 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R (R Z5089 u32 32) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2166,(R Z5855 u124 124),Z2166,Z2166⟩,⟨(R u57 Z3021 57),(R Z7650 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4594,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z5233 u22 22) u29 29) u124 124),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2345 u125 125),Z6406,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446⟩,⟨⟨Z517,(R (R Z4815 u29 29) u76 76),Z517,Z517⟩,⟨(R u95 Z1637 95),Z5500,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6842 u28 28),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u14 14) u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1921 u117 117),(R Z5622 u32 32),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7186,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3994 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4386 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5112 u29 29) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2222,Z6022,Z2222,Z2222⟩,⟨(R u126 Z3207 126),(R Z7756 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4668 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5275 u22 22) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2408,Z6522,Z2408,Z2408⟩,Z3519⟩,⟨⟨Z555,(R Z4853 u76 76),Z555,Z555⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z5536 u29 29),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩,Z3775⟩,⟨⟨Z804,(R (R Z4972 u14 14) u29 29),Z804,Z804⟩,⟨(R Z1974 u104 104),(R (R Z5641 u32 32) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2850 u63 63),Z7281,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4067 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4154 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5017 u14 14) u117 117),Z859,Z859⟩,⟨Z2044,Z5771,Z2044,Z2044⟩,⟨Z2917,Z7490,Z2917,Z2917⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4447 u32 32),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1124 u94 94),(R Z5157 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2248,(R Z6150 u104 104),Z2248,Z2248⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4749 u14 14) u76 76) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1384 95),(R (R Z5427 u29 29) u117 117),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2454,(R Z6686 u104 104),Z2454,Z2454⟩,Z3647⟩,⟨⟨Z649,(R Z4886 u76 76),Z649,Z649⟩,⟨(R u100 Z1799 100),(R (R Z5564 u29 29) u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,(R Z7058 u28 28),Z2658,Z2658⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4211 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5049 u14 14) u124 124),Z935,Z935⟩,⟨(R u121 Z2123 121),Z5804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4543,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5209 u22 22) u32 32),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2310,Z6334,Z2310,Z2310⟩,Z3420⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4774 u22 22) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5476,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6795,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R (R Z4916 u14 14) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1874,(R Z5608 u32 32),Z1874,Z1874⟩,⟨Z2679,(R Z7131 u28 28),Z2679,Z2679⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R Z5097 u84 84),Z974,Z974⟩,⟨Z2189,(R (R Z5869 u117 117) u124 124),Z2189,Z2189⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7693 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4622,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5239 u22 22) u32 32),Z1222,Z1222⟩,⟨(R u126 Z2380 126),(R Z6430 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩,⟨⟨Z532,(R (R Z4820 u29 29) u76 76),Z532,Z532⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5511 u29 29) u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6866,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z758,(R Z4955 u14 14),Z758,Z758⟩,⟨Z1928,(R Z5627 u32 32),Z1928,Z1928⟩,⟨(R u126 Z2813 126),(R Z7217 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3999 u32 32) u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4392 u29 29),Z158,Z158⟩,⟨Z1070,(R (R Z5118 u32 32) u84 84),Z1070,Z1070⟩,⟨Z2226,Z6042,Z2226,Z2226⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7763 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4711 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u26 Z1296 26),(R Z5286 u22 22),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2426 u63 63),(R Z6546 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3545⟩,⟨⟨Z564,(R Z4861 u76 76),Z564,Z564⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z5544 u29 29),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2634,Z6899,Z2634,Z2634⟩,Z3782⟩,⟨⟨Z808,(R (R Z4976 u14 14) u29 29),Z808,Z808⟩,⟨(R u7 Z1986 7),(R (R (R Z5648 u32 32) u117 117) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2859 127),(R Z7322 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4170 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R Z5025 u14 14) u117 117),Z897,Z897⟩,⟨Z2054,(R Z5777 u124 124),Z2054,Z2054⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7502 u28 28),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z287,(R (R Z4454 u32 32) u117 117),Z287,Z287⟩,⟨Z1129,(R (R Z5168 u84 84) u117 117),Z1129,Z1129⟩,⟨Z2255,Z6174,Z2255,Z2255⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R (R Z4757 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5434 u32 32),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,Z3663⟩,⟨⟨Z682,(R (R Z4892 u76 76) u124 124),Z682,Z682⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z5570 u29 29) u124 124),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2662,Z7078,Z2662,Z2662⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4231 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R (R (R Z5060 u22 22) u32 32) u84 84),Z942,Z942⟩,⟨Z2131,Z5818,Z2131,Z2131⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4562,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5225 u22 22) u29 29),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6362 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z493,(R (R Z4779 u22 22) u76 76),Z493,Z493⟩,⟨(R u95 Z1590 95),Z5481,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u57 Z2518 57),Z6805,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z5612 u32 32),Z1885,Z1885⟩,⟨Z2693,(R Z7135 u28 28),Z2693,Z2693⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4358,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z982,(R (R Z5104 u29 29) u84 84),Z982,Z982⟩,⟨Z2200,Z5982,Z2200,Z2200⟩,⟨(R u121 Z3059 121),(R Z7725 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4650,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2388 126),Z6450,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩,⟨⟨(R Z543 u76 76),(R (R Z4828 u32 32) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1675 1),(R (R Z5515 u29 29) u32 32),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u98 Z2598 98),Z6885,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3754⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4961 u14 14),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5632 u32 32),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R Z2821 u117 117),Z7246,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4402 u29 29),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1075 u117 117),(R (R Z5122 u32 32) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨Z3319,(R Z7768 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R Z5300 u22 22),Z1355,Z1355⟩,⟨(R u127 Z2430 127),(R Z6562 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3551⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4866 u76 76) u124 124),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u98 Z1755 98),(R Z5548 u29 29),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2643,(R Z6949 u28 28),Z2643,Z2643⟩,Z3799⟩,⟨⟨(R u1 Z814 1),(R (R Z4983 u14 14) u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u117 117),(R Z7360 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4112 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4178 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5032 u14 14) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2089 57),Z5790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z7525 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R (R Z4462 u32 32) u124 124),Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z5178 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2267 u36 36),Z6226,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3382⟩,⟨⟨Z440,(R (R Z4761 u76 76) u84 84),Z440,Z440⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5438 u32 32),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3674⟩,⟨⟨Z693,(R (R Z4901 u76 76) u124 124),Z693,Z693⟩,⟨(R u100 Z1854 100),(R (R Z5575 u29 29) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2666,Z7088,Z2666,Z2666⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4248 u22 22) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R (R Z5068 u22 22) u84 84),Z961,Z961⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5841 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7595 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5229 u22 22) u29 29),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2334,Z6390,Z2334,Z2334⟩,Z3439⟩,⟨⟨Z503,(R Z4804 u76 76),Z503,Z503⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5494,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3725⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4930 u14 14) u22 22),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1899,(R Z5617 u32 32),Z1899,Z1899⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z7163 u104 104),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,(R (R Z3977 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4372 u29 29) u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5108 u29 29) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2213,Z6006,Z2213,Z2213⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7752 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4662,Z334,Z334⟩,⟨(R Z1234 u84 84),(R Z5268 u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2394 126),Z6506,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3506⟩,⟨⟨Z548,(R (R Z4833 u32 32) u76 76),Z548,Z548⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5519 u29 29) u32 32) u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2608,Z6889,Z2608,Z2608⟩,Z3760⟩,⟨⟨Z794,(R (R Z4968 u14 14) u29 29),Z794,Z794⟩,⟨Z1959,(R (R Z5636 u32 32) u124 124),Z1959,Z1959⟩,⟨Z2832,(R Z7253 u28 28),Z2832,Z2832⟩,(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4408 u29 29) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z5146 u84 84) u124 124),Z1108,Z1108⟩,⟨Z2238,Z6098,Z2238,Z2238⟩,⟨Z3326,Z7838,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4741 u14 14) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R Z5310 u22 22) u124 124),Z1369,Z1369⟩,⟨Z2438,Z6646,Z2438,Z2438⟩,Z3572⟩,⟨⟨Z631,(R (R Z4872 u76 76) u117 117),Z631,Z631⟩,⟨(R Z1787 u36 36),(R Z5553 u29 29),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,(R Z6999 u28 28),Z2647,Z2647⟩,Z3806⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z5754,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7449 u28 28),Z2888,Z2888⟩,(R (R Z4124 u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4147 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5012 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),(R Z5766 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7474 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4438 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5152 u84 84),Z1118,Z1118⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u1 Z398 1),(R (R Z4746 u14 14) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1378 95),(R Z5424 u29 29),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u127 Z2444 127),(R Z6674 u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3642⟩,⟨⟨Z644,(R Z4883 u76 76),Z644,Z644⟩,⟨(R u100 Z1794 100),(R Z5560 u29 29),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,Z7049,Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4199 u22 22) u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z5039 u14 14),Z919,Z919⟩,⟨(R u121 Z2117 121),Z5799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z7555,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,Z4526,Z297,Z297⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6298,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3390⟩,⟨⟨Z484,(R (R (R Z4766 u76 76) u84 84) u124 124),Z484,Z484⟩,⟨(R u95 Z1580 95),(R Z5471 u124 124),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2503 u128 128),(R Z6783 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3691⟩,⟨⟨(R Z703 u94 94),(R (R Z4910 u14 14) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5584 u29 29) u124 124),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2673,(R Z7097 u28 28),Z2673,Z2673⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4330,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5092 u84 84),Z969,Z969⟩,⟨(R u98 Z2171 98),(R (R Z5858 u117 117) u124 124),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3022 57),(R Z7680 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4598,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5236 u22 22) u32 32),Z1210,Z1210⟩,⟨(R Z2346 u125 125),(R Z6410 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3449⟩,⟨⟨Z518,(R (R Z4816 u29 29) u76 76),Z518,Z518⟩,⟨(R u95 Z1638 95),(R Z5503 u117 117),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6844 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z4935 u14 14) u22 22) u124 124),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1922 u117 117),(R (R Z5623 u32 32) u124 124),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3996 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4388 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R (R Z5113 u29 29) u84 84) u124 124),Z1051,Z1051⟩,⟨Z2223,Z6026,Z2223,Z2223⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7757 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4679 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5278 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2422 u63 63),Z6526,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3522⟩,⟨⟨Z557,(R Z4854 u76 76),Z557,Z557⟩,⟨(R u100 (R u98 Z1741 98) 100),(R (R Z5540 u29 29) u124 124),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2629,(R Z6896 u104 104),Z2629,Z2629⟩,Z3776⟩,⟨⟨(R Z805 u76 76),(R (R Z4973 u14 14) u29 29),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1977,(R (R Z5643 u32 32) u117 117),Z1977,Z1977⟩,⟨(R u127 Z2856 127),(R Z7285 u104 104),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4158 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5018 u14 14),Z864,Z864⟩,⟨Z2046,(R Z5772 u124 124),Z2046,Z2046⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7491 u28 28),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4448 u32 32),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1126 u94 94),(R Z5158 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2249,Z6154,Z2249,Z2249⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1386 95),(R Z5428 u29 29),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2459,Z6694,Z2459,Z2459⟩,Z3649⟩,⟨⟨Z651,(R (R Z4887 u76 76) u124 124),Z651,Z651⟩,⟨Z1805,(R Z5566 u29 29),Z1805,Z1805⟩,⟨Z2659,(R Z7063 u104 104),Z2659,Z2659⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4214 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R (R Z5052 u14 14) u117 117) u124 124),Z938,Z938⟩,⟨(R u121 Z2125 121),(R Z5805 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z7578 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4546 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5220 u22 22) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6342,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4775 u22 22) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5477 u117 117),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2507,(R Z6796 u28 28),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4919 u14 14) u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1876,(R Z5609 u32 32),Z1876,Z1876⟩,⟨Z2681,(R (R Z7132 u28 28) u104 104),Z2681,Z2681⟩,Z3868⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4342,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z976,(R Z5099 u84 84),Z976,Z976⟩,⟨Z2194,Z5958,Z2194,Z2194⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7695 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4627,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,(R (R Z5240 u22 22) u32 32),Z1223,Z1223⟩,⟨(R u126 Z2382 126),Z6438,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3472⟩,⟨⟨Z535,(R (R Z4823 u29 29) u76 76),Z535,Z535⟩,⟨Z1659,(R (R Z5512 u29 29) u32 32),Z1659,Z1659⟩,⟨(R u98 Z2589 98),Z6882,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3750⟩,⟨⟨Z765,(R Z4956 u14 14),Z765,Z765⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5628 u32 32) u117 117),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7220,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4394 u29 29),Z162,Z162⟩,⟨(R Z1072 u117 117),(R (R Z5119 u32 32) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2228,Z6050,Z2228,Z2228⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7764 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4716 u117 117) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5290 u22 22) u124 124),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2427 u63 63),(R (R Z6550 u28 28) u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3546⟩,⟨⟨(R Z569 u28 28),(R Z4862 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 (R u98 Z1752 98) 100),(R Z5545 u29 29),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2635,Z6900,Z2635,Z2635⟩,Z3784⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4977 u14 14) u29 29) u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1987 7),(R (R Z5650 u32 32) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2860 127),Z7341,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4172 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5026 u14 14),Z909,Z909⟩,⟨(R Z2055 u36 36),Z5780,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7512 u28 28),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z288,(R (R Z4455 u32 32) u117 117),Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2258,Z6178,Z2258,Z2258⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R (R Z4758 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5435 u32 32),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6731,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z683,(R Z4895 u76 76),Z683,Z683⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z5572 u29 29),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2663,Z7080,Z2663,Z2663⟩,Z3837⟩⟩,⟨⟨⟨Z35,(R (R Z4239 u22 22) u117 117),Z35,Z35⟩,⟨Z943,(R (R Z5063 u22 22) u84 84),Z943,Z943⟩,⟨Z2136,(R Z5835 u124 124),Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4566,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5226 u22 22) u29 29),Z1182,Z1182⟩,⟨(R Z2321 u61 61),Z6374,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3428⟩,⟨⟨Z496,(R (R (R Z4780 u22 22) u76 76) u117 117),Z496,Z496⟩,⟨(R u95 Z1591 95),Z5483,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u7 Z723 7),(R (R Z4926 u14 14) u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R (R Z5613 u32 32) u117 117),Z1893,Z1893⟩,⟨(R u100 Z2695 100),(R Z7153 u104 104),(R u100 Z2695 100),(R u100 Z2695 100)⟩,(R Z3918 u29 29)⟩⟩,⟨⟨⟨Z88,(R Z4362 u124 124),Z88,Z88⟩,⟨Z983,(R (R Z5105 u29 29) u84 84),Z983,Z983⟩,⟨Z2204,Z5986,Z2204,Z2204⟩,⟨(R u121 Z3060 121),Z7727,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1230 u84 84),(R (R Z5244 u22 22) u32 32),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 Z2390 126),(R Z6454 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3501⟩,⟨⟨(R Z544 u76 76),(R (R Z4829 u32 32) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5516 u29 29) u32 32),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,Z3756⟩,⟨⟨(R Z783 u32 32),(R (R Z4962 u14 14) u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u98 Z1955 98),(R Z5633 u32 32),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2825,(R Z7250 u28 28),Z2825,Z2825⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4403 u29 29),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R (R (R Z5123 u32 32) u84 84) u117 117),Z1103,Z1103⟩,⟨Z2234,(R Z6082 u104 104),Z2234,Z2234⟩,⟨Z3321,(R Z7825 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4737 u14 14) u29 29) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5301 u22 22) u124 124),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u127 Z2433 127),(R Z6566 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3564⟩,⟨⟨(R Z625 u29 29),(R Z4869 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u98 Z1756 98),(R (R Z5549 u29 29) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2644,(R Z6961 u28 28),Z2644,Z2644⟩,Z3801⟩,⟨⟨(R u1 Z817 1),(R (R Z4984 u14 14) u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R Z5728 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,(R Z7413 u28 28),Z2878,Z2878⟩,(R (R Z4114 u14 14) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4180 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5033 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),Z5793,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),(R Z7527 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R (R Z4463 u32 32) u124 124),Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z5180 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2269,Z6246,Z2269,Z2269⟩,Z3384⟩,⟨⟨(R u26 Z456 26),(R (R Z4762 u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u95 Z1484 95),(R (R Z5439 u32 32) u117 117),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2484,Z6744,Z2484,Z2484⟩,Z3675⟩,⟨⟨Z696,(R (R (R Z4904 u14 14) u22 22) u84 84),Z696,Z696⟩,⟨(R u100 (R u98 Z1858 98) 100),(R (R Z5577 u29 29) u117 117),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2667,Z7089,Z2667,Z2667⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4314 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z5070 u22 22) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z5845 u124 124),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4578,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u22 22),(R (R Z5230 u22 22) u29 29),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,Z3441⟩,⟨⟨Z506,(R Z4806 u76 76),Z506,Z506⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5495 u117 117),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2548 121),(R Z6829 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3727⟩,⟨⟨(R u71 Z740 71),(R (R Z4931 u14 14) u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1902,(R Z5619 u32 32),Z1902,Z1902⟩,⟨Z2735,(R Z7165 u104 104),Z2735,Z2735⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4380 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5109 u29 29) u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2217,(R Z6010 u104 104),Z2217,Z2217⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7753 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4665 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5270 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2396,Z6510,Z2396,Z2396⟩,Z3509⟩,⟨⟨Z550,(R (R (R Z4834 u32 32) u76 76) u117 117),Z550,Z550⟩,⟨(R u65 Z1698 65),(R Z5532 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z3761⟩,⟨⟨Z798,(R (R Z4969 u14 14) u29 29),Z798,Z798⟩,⟨Z1960,(R Z5638 u32 32),Z1960,Z1960⟩,⟨Z2838,(R Z7254 u28 28),Z2838,Z2838⟩,(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4412 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5148 u84 84),Z1109,Z1109⟩,⟨Z2239,Z6102,Z2239,Z2239⟩,⟨Z3328,(R Z7844 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4742 u14 14) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u95 Z1372 95),(R Z5420 u29 29),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u127 Z2439 127),Z6650,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3574⟩,⟨⟨Z632,(R Z4873 u76 76),Z632,Z632⟩,⟨(R Z1788 u36 36),(R (R Z5555 u29 29) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2648,(R Z7029 u104 104),Z2648,Z2648⟩,Z3808⟩,⟨⟨(R u65 Z845 65),(R (R Z4988 u14 14) u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z5755,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,(R Z7450 u28 28),Z2897,Z2897⟩,(R (R Z4136 u29 29) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4150 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5015 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2033,Z5768,Z2033,Z2033⟩,⟨Z2905,(R Z7479 u104 104),Z2905,Z2905⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4442 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5154 u84 84),Z1121,Z1121⟩,⟨Z2245,(R Z6130 u28 28),Z2245,Z2245⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1379 95),(R Z5425 u29 29),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u127 Z2446 127),(R Z6678 u104 104),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3644⟩,⟨⟨Z646,(R Z4884 u76 76),Z646,Z646⟩,⟨(R u100 Z1796 100),(R (R Z5562 u29 29) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,Z7051,Z2656,Z2656⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4200 u22 22) u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R Z5040 u14 14) u124 124),Z922,Z922⟩,⟨(R u121 Z2119 121),(R Z5800 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R Z7557 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,Z4531,Z298,Z298⟩,⟨(R u71 Z1165 71),(R (R Z5190 u84 84) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,(R Z6310 u28 28),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4770 u22 22) u29 29) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1581 95),Z5473,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6789,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3692⟩,⟨⟨(R Z704 u94 94),(R (R Z4911 u14 14) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,(R Z5598 u32 32),Z1871,Z1871⟩,⟨Z2675,(R Z7118 u28 28),Z2675,Z2675⟩,Z3863⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4334,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z971,(R Z5093 u84 84),Z971,Z971⟩,⟨(R u98 Z2177 98),(R Z5860 u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3033 57),(R Z7690 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4602,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,(R (R Z5237 u22 22) u32 32),Z1212,Z1212⟩,⟨(R Z2347 u125 125),Z6422,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨Z519,(R (R Z4817 u29 29) u76 76),Z519,Z519⟩,⟨(R u95 Z1640 95),(R Z5506 u124 124),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6845 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3737⟩,⟨⟨(R u71 Z749 71),(R (R Z4952 u14 14) u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1923 u117 117),(R Z5625 u32 32),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2809 126),Z7198,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z3997 u32 32) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4389 u29 29),Z141,Z141⟩,⟨Z1054,(R (R Z5116 u32 32) u84 84),Z1054,Z1054⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨(R u127 (R u95 Z3255 95) 127),(R (R Z7759 u28 28) u104 104),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5281 u22 22) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2423,Z6530,Z2423,Z2423⟩,Z3524⟩,⟨⟨Z559,(R (R Z4857 u76 76) u124 124),Z559,Z559⟩,⟨(R u98 Z1743 98),(R Z5542 u29 29),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2630,Z6897,Z2630,Z2630⟩,Z3778⟩,⟨⟨(R Z806 u76 76),(R (R Z4974 u14 14) u29 29),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1981 7),(R Z5644 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,Z7290,Z2857,Z2857⟩,(R (R Z4072 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4162 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z879 26),(R (R Z5019 u14 14) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z2052 u36 36),Z5774,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2926 u128 128),Z7499,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4450 u32 32),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1127 u94 94),(R Z5162 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2252,Z6162,Z2252,Z2252⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4754 u29 29) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5429 u29 29) u124 124),Z1391,Z1391⟩,⟨Z2461,Z6698,Z2461,Z2461⟩,Z3651⟩,⟨⟨Z679,(R Z4889 u76 76),Z679,Z679⟩,⟨Z1817,(R Z5567 u29 29),Z1817,Z1817⟩,⟨Z2660,(R Z7072 u28 28),Z2660,Z2660⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4226 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5054 u14 14) u124 124),Z940,Z940⟩,⟨(R u121 Z2126 121),(R (R Z5812 u117 117) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z7586,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4548 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6350,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R Z491 u90 90),(R (R Z4777 u22 22) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5478,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u57 Z2509 57),Z6802,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R (R Z4922 u14 14) u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1877,(R Z5610 u32 32),Z1877,Z1877⟩,⟨Z2684,(R Z7133 u28 28),Z2684,Z2684⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4346,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R Z5100 u84 84) u124 124),Z977,Z977⟩,⟨Z2196,Z5974,Z2196,Z2196⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7714,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4642 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R (R Z5241 u22 22) u32 32),Z1224,Z1224⟩,⟨(R u126 Z2384 126),Z6442,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3475⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4824 u29 29) u76 76) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5513 u29 29) u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z6883,Z2590,Z2590⟩,Z3752⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4958 u14 14),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5629 u32 32),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7225,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4399 u29 29),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1073 u117 117),(R (R Z5120 u32 32) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨Z3317,(R Z7765 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R Z4724 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5292 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2428,(R Z6554 u28 28),Z2428,Z2428⟩,Z3547⟩,⟨⟨(R Z572 u28 28),(R Z4863 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u100 (R u98 Z1753 98) 100),(R Z5546 u29 29),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2640,(R Z6907 u28 28),Z2640,Z2640⟩,Z3786⟩,⟨⟨(R Z810 u76 76),(R (R Z4981 u14 14) u32 32),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1990 7),Z5717,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2868 127),(R Z7358 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4100 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4174 u84 84) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5027 u14 14) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,(R Z5781 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7520,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,(R Z4458 u32 32),Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5175 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,(R Z6194 u28 28),Z2261,Z2261⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R (R Z4759 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5436 u32 32),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6733,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z687,(R (R Z4896 u76 76) u124 124),Z687,Z687⟩,⟨(R u100 Z1852 100),(R (R Z5573 u29 29) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2664,Z7084,Z2664,Z2664⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4243 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R Z5066 u22 22) u84 84),Z954,Z954⟩,⟨Z2140,Z5838,Z2140,Z2140⟩,⟨(R u121 Z2963 121),(R Z7593 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4567,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1189,(R (R Z5227 u22 22) u29 29),Z1189,Z1189⟩,⟨Z2323,(R Z6382 u104 104),Z2323,Z2323⟩,Z3430⟩,⟨⟨Z499,(R (R (R Z4782 u22 22) u76 76) u124 124),Z499,Z499⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5486 u124 124),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩,⟨⟨(R u71 Z733 71),(R (R Z4927 u14 14) u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,(R Z5614 u32 32),Z1894,Z1894⟩,⟨(R u100 Z2698 100),Z7156,(R u100 Z2698 100),(R u100 Z2698 100)⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4370 u29 29) u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R (R Z5106 u29 29) u84 84),Z986,Z986⟩,⟨Z2207,(R Z5990 u28 28),Z2207,Z2207⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7750 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4658 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5245 u22 22) u32 32) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2391 126),Z6486,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3503⟩,⟨⟨Z545,(R (R Z4831 u32 32) u76 76),Z545,Z545⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5517 u29 29) u32 32) u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2602 98),Z6887,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3757⟩,⟨⟨Z787,(R (R Z4964 u14 14) u124 124),Z787,Z787⟩,⟨(R u98 Z1956 98),(R (R Z5634 u32 32) u117 117),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2826,(R Z7251 u28 28),Z2826,Z2826⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4404 u29 29),Z194,Z194⟩,⟨Z1105,(R (R Z5124 u32 32) u84 84),Z1105,Z1105⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨Z3322,Z7828,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5304 u22 22),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u127 Z2435 127),(R Z6634 u104 104),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3568⟩,⟨⟨Z626,(R Z4870 u76 76),Z626,Z626⟩,⟨(R u98 Z1763 98),(R Z5551 u29 29),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2645,(R (R Z6996 u28 28) u104 104),Z2645,Z2645⟩,Z3803⟩,⟨⟨(R u1 Z823 1),(R (R Z4985 u14 14) u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z5730 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,(R Z7446 u28 28),Z2884,Z2884⟩,(R (R Z4122 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4182 u84 84) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R Z5034 u14 14) u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2095 57),(R Z5794 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),(R Z7529 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R (R Z4464 u32 32) u124 124),Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5181 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2270 100),(R Z6254 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3385⟩,⟨⟨(R u26 Z460 26),(R (R Z4763 u76 76) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u95 Z1485 95),(R Z5440 u32 32),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2487,Z6749,Z2487,Z2487⟩,Z3677⟩,⟨⟨(R Z699 u94 94),(R (R Z4906 u14 14) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 (R u98 Z1859 98) 100),(R (R Z5579 u29 29) u124 124),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2668,(R Z7090 u104 104),Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4315 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5071 u22 22) u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5850 u124 124),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3018,Z7632,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),(R Z4582 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5231 u22 22) u29 29) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2342 u125 125),Z6398,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3443⟩,⟨⟨Z514,(R (R Z4811 u76 76) u124 124),Z514,Z514⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5496,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2556 u117 117),Z6837,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3729⟩,⟨⟨(R u71 Z742 71),(R (R Z4932 u14 14) u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1919,(R Z5620 u32 32),Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z7168,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4383 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5110 u29 29) u84 84),Z1023,Z1023⟩,⟨Z2219,Z6014,Z2219,Z2219⟩,⟨(R u126 Z3204 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4666 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5271 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,(R Z6514 u104 104),Z2401,Z2401⟩,Z3512⟩,⟨⟨Z551,(R (R Z4835 u32 32) u76 76),Z551,Z551⟩,⟨(R u65 Z1703 65),(R Z5533 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6891 u28 28),Z2619,Z2619⟩,Z3762⟩,⟨⟨Z799,(R (R Z4970 u14 14) u29 29),Z799,Z799⟩,⟨(R u98 Z1968 98),(R (R Z5639 u32 32) u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2847 u63 63),(R Z7255 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩,(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4415 u29 29) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5149 u84 84),Z1112,Z1112⟩,⟨Z2240,Z6110,Z2240,Z2240⟩,⟨Z3335,(R Z7848 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z4743 u14 14) u76 76),Z387,Z387⟩,⟨(R u95 Z1373 95),(R Z5421 u29 29),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2440,(R Z6654 u104 104),Z2440,Z2440⟩,Z3579⟩,⟨⟨Z635,(R (R Z4874 u76 76) u124 124),Z635,Z635⟩,⟨(R Z1790 u36 36),(R Z5556 u29 29),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,Z3818⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4989 u14 14) u32 32) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z5758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7451 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30911 ok30911)
