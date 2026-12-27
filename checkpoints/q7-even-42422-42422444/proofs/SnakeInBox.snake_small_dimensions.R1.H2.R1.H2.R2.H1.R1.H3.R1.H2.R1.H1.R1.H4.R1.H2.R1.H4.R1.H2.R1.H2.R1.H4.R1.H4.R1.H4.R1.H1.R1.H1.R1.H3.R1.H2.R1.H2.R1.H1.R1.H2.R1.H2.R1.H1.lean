import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 123158188490896) (lf 1144008871808172056) (lf 123158188490896) (lf 123158188490896)) (node (lf 106115691421873) (lf 1008926169741606984) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818512) (lf 7453340366678639755276) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9740205143287027277830) (lf 3375457) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 7822194192156302082076) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 136354475212896) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 1044936278686892054) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187977) (lf 126452897726488) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 7896071249239915102252) (lf 16040583343) (lf 16040583343)) (node (lf 44535388905489) (lf 134701986136112) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986667575) (lf 936853188446388286) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 963886874261880843) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 12080463924) (lf 106115288719541) (lf 106115288719541)) (node (lf 16644833494) (lf 855785093397463048) (lf 16644833494) (lf 16644833494)) (lf 3293443))) (node (node (node (lf 1597573) (lf 3326271) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 954868679756480536) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 954875278302806092) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 8486322014807327686684) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1103463281693196296) (lf 120410416439491) (lf 120410416439491)) (node (lf 827437) (lf 882790194058133530) (lf 827437) (lf 827437))) (node (node (lf 10403111059) (lf 10469212167) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1103496271471706186) (lf 6107603027) (lf 6107603027)) (node (lf 25233924200) (lf 1044949475108126800) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279038238836817932) (lf 14630838362) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819259547) (lf 116560447045686) (lf 12819259547) (lf 12819259547)) (node (lf 990912328639266970) (lf 1044909887320539144) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260685))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 963886874261880856) (lf 15369281669) (lf 15369281669)) (node (lf 55530505183301) (lf 119860995244116) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 7674701299961603538964) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 3020201997) (lf 116558702215196) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 1103478675124649996) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144045712428351662) (lf 828759099599880230) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117108525670547) (lf 954862082686615563) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 139649520484396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 7010429355525432049672) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 1044957166320730182) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 15301640203) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 9371981917422762115126) (lf 12685058205) (lf 12685058205)) (node (lf 53332690001951) (lf 7674512144379207122956) (lf 53332690001951) (lf 53332690001951)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 1026943867054456856) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 14362165334) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214755541699262988326) (lf 693636810684973078) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695879) (lf 94560952975371) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1103478676735262756) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1044926379994955814) (lf 1728691) (lf 1728691))) (node (node (lf 47830836387863) (lf 1008906378532012043) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 8412670159695316156468) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 828747002958528520) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1148553160883421374)) (node (node (lf 14966579355) (lf 85766739034136) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117047) (lf 9150611986836148224064) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612375) (lf 8781343810401557757964) (lf 140202699612375) (lf 140202699612375)) (lf 3473693)))) (node (node (node (node (lf 548871) (lf 3326257) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 1026919677798285336) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 1144037459110920264) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 8781559983183671934988) (lf 17248821471) (lf 17248821471))) (node (node (lf 106507) (lf 3514795) (lf 106507) (lf 106507)) (node (lf 15637880997) (lf 6715425576528734748700) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 15301689444) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257893) (lf 8560172038198548529174) (lf 15638257893) (lf 15638257893))) (node (node (lf 1712273) (lf 139646432641035) (lf 1712273) (lf 1712273)) (node (lf 1369121227842879504) (lf 918828887084433452) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 134703329247300) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130743) (lf 936856486981271620) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 936849886690279432) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3449251))) (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 112155286896664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570617411) (lf 8412724216084984234060) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 828759098391920660) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479126669) (lf 3391859) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736874783047434250) (lf 105563585773596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981896882577490058) (lf 1103478674856214536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 747687702794911780) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 119858310889516) (lf 1482931) (lf 1482931)) (node (lf 5839151171) (lf 5534653800828964536328) (lf 5839151171) (lf 5839151171)) (node (lf 17249018089) (lf 882809985267433534) (lf 17249018089) (lf 17249018089))) (node (node (lf 1279038238836817932) (lf 1026943869403299936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466222563482) (lf 963870382929657910) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832853197) (lf 8560289124092278980616) (lf 14832853197) (lf 14832853197)) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 14227767320) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 9371972926716181774420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 7674728321559367811092) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 963856089278496796) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1103509461450686476) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 101166210400294) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 8486322028001467220020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531270608053633044) (lf 7674512142180183867400) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 8781695128555888640080) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2080595991) (lf 15436144742) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 12885491776) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 5682272791614206427148) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424537))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 125351439925272) (lf 127005875298467) (lf 127005875298467)) (node (lf 56629748359235) (lf 8486529214475047567450) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 7674584207470803320854) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 9060286488) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8412526040109193527340) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1103496268921569316) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 936849888971980842) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 954868679756480523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 9150539922645040398388) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 6272631650169745866760) (lf 14430134423) (lf 14430134423)) (lf 17249018081)) (node (node (lf 12953313437) (lf 85769020735512) (lf 12953313437) (lf 12953313437)) (node (lf 12819292319) (lf 1144019866924957760) (lf 12819292319) (lf 12819292319)) (node (lf 140202699579599) (lf 747674508655378444) (lf 140202699579599) (lf 140202699579599)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1116991671687872536) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 1117018059967332424) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305041) (lf 675621312663830548) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155211) (lf 3228009) (lf 1155211) (lf 1155211)) (node (lf 15637815433) (lf 8486313007608072929308) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 15435907174) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1044917583901933590) (lf 7449960523) (lf 7449960523))) (node (node (lf 1812111379) (lf 864776894657298443) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329751244) (lf 134702925660222) (lf 123159329751244) (lf 123159329751244)) (node (lf 16577781975) (lf 111063023042630) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407060603027) (lf 981902372551442443) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 12214403126) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287405265141786) (lf 855758700689211400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3359043) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 589848) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 125358016593996) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 855785094202769428) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 1116978477548503068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1103492968507588616) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 7010555471708161441828) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29139004465171) (lf 1026915279751708683) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 828739306377019400) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 999906875724578884) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861595) (lf 15033491552) (lf 12684861595) (lf 12684861595)) (node (lf 1581245) (lf 119858981978166) (lf 1581245) (lf 1581245)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 1008923970718318616) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 1144030862041235540) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 999880487445512212) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 100064618266635) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1026906484061798428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 1103489670777962516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 1044936279760633894) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519248530) (lf 1144013270459334708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 954862082686779444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916693) (lf 6051207670890045292552) (lf 14295916693) (lf 14295916693)) (lf 141304358887615)) (node (node (lf 6375596055) (lf 136348770959466) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 116561118134336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195735) (lf 675616914617319436) (lf 123710025195735) (lf 123710025195735)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 15435874328) (lf 11208532105) (lf 11208532105)) (node (lf 98530627489893313900199942) (lf 136354072559706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 6494019608349008805910) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 116553869885451) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 9371756731943835041836) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1103489671985922086) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 936849889374634032) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 123154362794056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505322647) (lf 1008905279691817012) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 7231871349203642138632) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 15100780689) (lf 810742494416699416) (lf 15100780689) (lf 15100780689)) (node (lf 140200551833775) (lf 13690830920) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161194654) (lf 828759097855049740) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3162431) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1026920777309929496) (lf 12013887651) (lf 12013887651)) (node (lf 141300197695665) (lf 16643981384) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843409) (lf 6493992585651732906004) (lf 1843409) (lf 1843409))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 1044931881714614408) (lf 9371756723147742019612) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99740291233317385788735498) (lf 16643981418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876645) (lf 828753601236353050) (lf 876645) (lf 876645))) (node (node (lf 10134659219) (lf 963856087935844363) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329751184) (lf 134703730999366) (lf 123159329751184) (lf 123159329751184)) (node (lf 2039929) (lf 130854232637510) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 14362001419) (lf 14698111123) (lf 14698111123)) (node (lf 12819341483) (lf 8486421108292781178934) (lf 12819341483) (lf 12819341483)) (node (lf 120410684874907) (lf 8191237149027105013768) (lf 120410684874907) (lf 120410684874907)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 981896874993221656) (lf 11611185285) (lf 11611185285)) (node (lf 1017928978064244931) (lf 136353133035596) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6778560549) (lf 999900282278887444) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8043735265026314502172) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1103463281961631756) (lf 5436448781) (lf 5436448781)) (node (lf 139654017630382) (lf 855774093852000292) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 864790088797028363) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 126455380754476) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 5534689829625983565832) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 936859778536783942) (lf 2007261) (lf 2007261))) (node (node (lf 10537312397) (lf 1144037459715145824) (lf 10537312397) (lf 10537312397)) (node (lf 12953559221) (lf 125356540198966) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (lf 3293461))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1008926169741606936) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 119861129461846) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8191291198819703324692) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 126452897726475) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 9371981903129110954012) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103489670912180246) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7674728331454972461094) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 954863182198259723) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1144013269854912564) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 7231799291609604079624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153061708850118878)) (node (node (lf 1564831) (lf 17046683659) (lf 1564831) (lf 1564831)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862871) (lf 7010456379322219577356) (lf 140202833862871) (lf 140202833862871)) (lf 3326235))) (node (node (node (lf 9739988966106397196292) (lf 3162463) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 16643981336) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821735768159698950) (lf 125359358771296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 882806692101259286) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 119852807421963) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1103478677137915946) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 999895880608301104) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 139647037456456) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 125356405981236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 828759097586614280) (lf 16711950549) (lf 16711950549)) (lf 3227907)) (node (node (lf 123155906789520) (lf 1008900880973791256) (lf 123155906789520) (lf 123155906789520)) (node (lf 175926223028272) (lf 1008923970718318664) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 101164465569804) (lf 1843297) (lf 1843297)) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 819754091852234776) (lf 1335331) (lf 1335331)) (node (lf 12953575613) (lf 14630469704) (lf 12953575613) (lf 12953575613)) (node (lf 23623114832) (lf 7674728317161321299980) (lf 23623114832) (lf 23623114832))) (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 8412490002516081475612) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 139653010145376) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 855766397270605846) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456905) (lf 1105944) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 8412580083304722071596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 1103496269726875696) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 1044939579503476798) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404098780955983101962) (lf 981901273039798283) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 136351522422836) (lf 12416639157) (lf 12416639157)) (node (lf 16644833492) (lf 882806691161735176) (lf 16644833492) (lf 16644833492)) (lf 3318163))) (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 1035933474257109016) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 116561923440716) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 747678906701889556) (lf 7181492323) (lf 7181492323))) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (node (lf 58826892337187) (lf 100066027552796) (lf 58826892337187) (lf 58826892337187)) (node (lf 8043708269824413548682) (lf 1103464381204840456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 630829) (lf 7674728324857902694426) (lf 630829) (lf 630829))) (node (node (lf 12013723795) (lf 10469212171) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 9371900847131911159852) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 1103509466014089296) (lf 5704933443) (lf 5704933443)) (node (lf 141303956300009) (lf 1071971072872398928) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1279038238836817932) (lf 14630469643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819194011) (lf 9371900852629469298742) (lf 12819194011) (lf 12819194011)) (node (lf 999919527894007962) (lf 7674755336560062316552) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1026937269984591896) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 123159530176596) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 8191210134026410508308) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385035) (lf 3359103) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 9150539909450900865052) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 134702523580428) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 792724798580326438) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 963869282075574283) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 7822239241346715402292) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 7231790284410349322248) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 1071984262045827142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572181645) (lf 15301959780) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 12214681654) (lf 12684992669) (lf 12684992669)) (node (lf 52232909938767) (lf 8191020978444014092300) (lf 52232909938767) (lf 52232909938767)) (lf 3293463))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 1035951066443415576) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172895966150788) (lf 139652339056726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777123) (lf 6272631657866327261206) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 98965106622488) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 810742495758942252) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 134702523777060) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 828759099868315690) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 8486457135990288580660) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 7231817306008113594376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249067257)) (node (node (lf 12819095703) (lf 963856087935844376) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117039) (lf 1035933474525855808) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245099679) (lf 828752500785184780) (lf 122610245099679) (lf 122610245099679)) (lf 3490077)))) (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1035926877187244056) (lf 11208532131) (lf 11208532131)) (node (lf 12953575601) (lf 1035953265466703944) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 828744804740546580) (lf 1843423) (lf 1843423))) (node (node (lf 221195) (lf 3539297) (lf 221195) (lf 221195)) (node (lf 15637717129) (lf 7084360458003596869660) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 136354743648356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 909809593067552790) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027202705) (lf 774704900767711243) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430800) (lf 963864884029227052) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632502259728) (lf 16443179078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 999906881764573252) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671595675) (lf 14227767307) (lf 10671595675) (lf 10671595675)) (node (lf 16711622839) (lf 864791191127326774) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 999900281473581064) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 116553870278680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6644359235) (lf 1008918473831350348) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 7010555462912068419604) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 954848888547246108) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 134702523547656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833839) (lf 828755800930730020) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 963864887317676076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 8412724198492798189612) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 6051162634893771505672) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185273) (lf 936853181466984510) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 156132597465100) (lf 1026943869671735392) (lf 156132597465100) (lf 156132597465100)) (node (lf 104466222497946) (lf 117659958689846) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853149) (lf 5534689831825006821388) (lf 14832853149) (lf 14832853149)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1117009263874179096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 126458065109076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099004218327990436) (lf 8560172037099036901396) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 8265123215508996046876) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769924) (lf 1103472078591655956) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 679987) (lf 909828290939273254) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 12080021515) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 8191020976244990836744) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 141304358953199)) (node (node (lf 4228112411) (lf 15435874315) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 1116998268757803072) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664186910) (lf 6051207673089068548108) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3490073))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 15301640216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 125358956118106) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 828753600967917590) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 112159246352408) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 810742498040643628) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1103509463061299236) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 1044936280029069354) (lf 2007221) (lf 2007221))) (node (node (lf 118209782145171) (lf 12885426187) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 9371900851529957670964) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577716439) (lf 6493992579054663139336) (lf 16577716439) (lf 16577716439)) (lf 17249018049)) (node (node (lf 15100797085) (lf 10469212184) (lf 15100797085) (lf 15100797085)) (node (lf 17114325175) (lf 136352327729216) (lf 17114325175) (lf 17114325175)) (node (lf 140202699579551) (lf 828755799320117260) (lf 140202699579551) (lf 140202699579551)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1144013269854748696) (lf 11476983971) (lf 11476983971)) (node (lf 12953559225) (lf 126450951569480) (lf 12953559225) (lf 12953559225)) (node (lf 1843421) (lf 7674521155976508391444) (lf 1843421) (lf 1843421))) (node (node (lf 1269899) (lf 3309929) (lf 1269899) (lf 1269899)) (node (lf 15637880969) (lf 810733701947621404) (lf 15637880969) (lf 15637880969)) (node (lf 58829979623499) (lf 1144040757645885542) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960491) (lf 1071939182068809750) (lf 7449960491) (lf 7449960491))) (node (node (lf 1812127763) (lf 85766739034123) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 8412634126500250615852) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 134703328313412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781943) (lf 114361557975110) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 1008923970718318603) (lf 14698127515) (lf 14698127515)) (node (lf 16711688377) (lf 1116992771199664182) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 882780298453483528) (lf 122610379350171) (lf 122610379350171)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 136347495497752) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 126457528238156) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 882806691967041556) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 1144000075715379228) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1103496267042521096) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 882806693040783396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801122323) (lf 11543085067) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 1044942872669372484) (lf 2105589) (lf 2105589))) (node (node (lf 14832345243) (lf 15033171979) (lf 14832345243) (lf 14832345243)) (node (lf 1548469) (lf 8486511180285328752694) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 117654858416152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 136353669906516) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 1044916484390305812) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 112159246352395) (lf 1433745) (lf 1433745)) (node (lf 846773498580123788) (lf 125354795368476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 134700107087892) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 1071957877524906022) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 1144013269854748683) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 1035926877187407924) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 6124994647185017716744) (lf 14832804037) (lf 14832804037)) (lf 141304358756543)) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719620923834398) (lf 9150539929242110165056) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195727) (lf 7674521151578461880332) (lf 123710025195727) (lf 123710025195727)) (lf 3244315))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 15637733541) (lf 1144040757645852696) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 139652607492186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999206) (lf 792716002487304214) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473609) (lf 117656804573208) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 819749695013699628) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 134701315047462) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 855780690921766960) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 126452897726536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255893) (lf 747672309632122888) (lf 15101255893) (lf 15101255893)) (lf 3187075)) (node (node (lf 15101075613) (lf 94562832187416) (lf 15101075613) (lf 15101075613)) (node (lf 140200551833759) (lf 14227767368) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161129118) (lf 7010555458514021908492) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 1035927976698888216) (lf 15235113123) (lf 15235113123)) (node (lf 17248559289) (lf 17046683720) (lf 17248559289) (lf 17248559289)) (node (lf 2105569) (lf 828752501322055700) (lf 2105569) (lf 2105569))) (node (node (lf 80999653353768227677749252) (lf 3506539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936279761125512) (lf 7822239228152575868956) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 113813212455107) (lf 17046683754) (lf 113813212455107) (lf 113813212455107)) (node (lf 876621) (lf 882806692369694746) (lf 876621) (lf 876621))) (node (node (lf 10403094675) (lf 981870486713761803) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 123159329734800) (lf 134704133701702) (lf 123159329734800) (lf 123159329734800)) (node (lf 206716307161192) (lf 936859785516154954) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8043492070650799079562) (lf 14362435670) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819341467) (lf 918834386655871030) (lf 12819341467) (lf 12819341467)) (node (lf 999920078253867210) (lf 8560172030501967134728) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1026932871938015256) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 1044936278552674324) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7527046286980976582794) (lf 3539321) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 1103472078054785036) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407076245678) (lf 7674728330355460833316) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 98960878764043) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 11543593004) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 6124985639985762959368) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 999910174259494982) (lf 2007229) (lf 2007229))) (node (node (lf 12684861589) (lf 1144037459110920203) (lf 12684861589) (lf 12684861589)) (node (lf 12953559213) (lf 9371972910223507357750) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 7231790286609372577804) (lf 53332690034775) (lf 53332690034775)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1026940568519524376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 123159664394326) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65427854647335) (lf 8560226080294565445652) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695883) (lf 85770966892568) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 10469851164) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 134700241305622) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 909818389160575014) (lf 2023603) (lf 2023603))) (node (node (lf 30238247673875) (lf 963870381587218443) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 8412634130898297126964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 675614715594063880) (lf 1761367) (lf 1761367)) (lf 1153061708850118846)) (node (node (lf 1826975) (lf 774704900767711256) (lf 1826975) (lf 1826975)) (node (lf 12953575599) (lf 119859653066816) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 693631313126834188) (lf 140202833862863) (lf 140202833862863)) (lf 3375389))) (node (node (node (lf 79791760533807327459983364) (lf 3277151) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 17046683672) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 126458870415456) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 101165136658454) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 123154362794008) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 819749697295401004) (lf 16040452267) (lf 16040452267)) (node (lf 44535523156041) (lf 1103509463463952426) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 1044931877553094704) (lf 8523800631) (lf 8523800631))) (node (node (lf 153933305790484) (lf 963882479503720524) (lf 153933305790484) (lf 153933305790484)) (node (lf 9076626847213796245654) (lf 9371972909123995729972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475983060) (lf 7231916385199915925512) (lf 136354475983060) (lf 136354475983060)) (lf 3252619)) (node (node (lf 123158188507292) (lf 94565113888792) (lf 123158188507292) (lf 123158188507292)) (node (lf 21475369022) (lf 1035945568885194824) (lf 21475369022) (lf 21475369022)) (node (lf 193520556818512) (lf 936849886958714892) (lf 193520556818512) (lf 193520556818512)) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 98960878764056) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 1144034160575987784) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 936825693676290060) (lf 15101321437) (lf 15101321437))) (node (node (lf 79174032212100) (lf 3440993) (lf 79174032212100) (lf 79174032212100)) (node (lf 15637815461) (lf 774704904928591900) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 126459138850916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 882787995034877974) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14026940553) (lf 196619) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1103509463866605616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 107764488126532) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 101164197134344) (lf 1794139) (lf 1794139)) (lf 3326211))) (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 105560230330392) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 117661435084876) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 7674593213570546450452) (lf 6913024067) (lf 6913024067))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 7822284264148849655836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 927853687049044106) (lf 1103472077786349576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 936833390257684506) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1144000075715018763) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 117659287601196) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 1103512766159634536) (lf 5704933395) (lf 5704933395)) (node (lf 141303956299961) (lf 1071978769453793374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 156132597514260) (lf 14630871130) (lf 156132597514260) (lf 156132597514260)) (node (lf 12013887643) (lf 8043744286519220420662) (lf 12013887643) (lf 12013887643)) (node (lf 15101305051) (lf 8191291192222633558024) (lf 15101305051) (lf 15101305051)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1035944469373550616) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1026937270387376212) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004484) (lf 8781505944386189901844) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 385031) (lf 3383707) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 9371900838335818137628) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 134699570216972) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 855785095410728998) (lf 974899) (lf 974899))) (node (node (lf 99516339626117) (lf 981883680853491723) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 8043600170231632674868) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922681647172) (lf 666607516339306504) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563640414) (lf 8191291228506517274698) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8117414155484147122316) (lf 1117018060974129252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 8559955859918876213260) (lf 69825364451415) (lf 69825364451415)) (lf 3326231))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 15033171992) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839556) (lf 8412724223781565628506) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608643239) (lf 6493992586751244533782) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 100064618266648) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 7527082324569524437036) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7010555475006696325162) (lf 2040053) (lf 2040053))) (node (node (lf 84022336846697872777953286) (lf 12214255627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 954862084163272756) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248573974) (lf 693629114103578632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249067233)) (node (node (lf 14966579351) (lf 1026906483658555416) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117023) (lf 126456722931776) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 7010501415318493364236) (lf 140202699612367) (lf 140202699612367)) (lf 3522845)))) (node (node (node (node (lf 286731) (lf 3391797) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 98963160465432) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 125351439925320) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321425) (lf 7010438369321756573716) (lf 15101321425) (lf 15101321425))) (node (node (lf 352267) (lf 3391845) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 810733699665920028) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 139653278580836) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 936831191234428950) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 810733698323546123) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414416) (lf 94565114118188) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085573325) (lf 134704134553680) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783959) (lf 1044942878038360132) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194837147) (lf 1144030862041055243) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 105565330604086) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224209946) (lf 1044936277747367944) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3383707))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 125351037042712) (lf 11611185315) (lf 11611185315)) (node (lf 97322144410151951708749891) (lf 123158993305676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 792714902975676436) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 85769021095964) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7010528450110397169700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 963864884028997643) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1008900881645305900) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 6272523563778688778248) (lf 14430150867) (lf 14430150867)) (node (lf 17249018041) (lf 1044939574134489150) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361557) (lf 1035951068658057312) (lf 10537361557) (lf 10537361557)) (node (lf 103366039781530) (lf 8265123229802647207990) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101305045) (lf 5682263784414951669772) (lf 15101305045) (lf 15101305045)) (lf 3260687))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 1144030862041055256) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 9371981933915436531796) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099005867796758692) (lf 909808493555925012) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1187979) (lf 3539327) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 8486484144393913319452) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1103478675661520916) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1666396739890462770) (lf 936849888703545382) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810733704834072708) (lf 12080734260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 8486367063997741006900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 186922681532436) (lf 8559955857719852957704) (lf 186922681532436) (lf 186922681532436)) (lf 141304358953183)) (node (node (lf 6375596059) (lf 868363) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956079) (lf 112163071557696) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658228184424664121374) (lf 6272568601973985820684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522841))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 1144039658134208536) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 126458467762266) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 747680006213517334) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 112155286503435) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 98967589650476) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1103478676869480486) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 882806693846089776) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 117656804573256) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 117659824472116) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038103) (lf 828752500516749320) (lf 14967038103) (lf 14967038103)) (lf 17248821441)) (node (node (lf 15101075615) (lf 1116978477548142616) (lf 15101075615) (lf 15101075615)) (node (lf 17114325167) (lf 139650862661696) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 7010528436916257636364) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 954863182198259736) (lf 12013854883) (lf 12013854883)) (node (lf 12953559217) (lf 15435874376) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 693635711173345300) (lf 15101305041) (lf 15101305041))) (node (node (lf 1400971) (lf 3342697) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 98966515908636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 136354877866086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 8560226081394077073430) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422740499) (lf 918820090991050763) (lf 3422740499) (lf 3422740499)) (node (lf 12953460909) (lf 918828889097732140) (lf 12953460909) (lf 12953460909)) (node (lf 114912791199888) (lf 1103496271069052996) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577650871) (lf 122058139484230) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579283) (lf 1035945571099918422) (lf 10671579283) (lf 10671579283)) (node (lf 1116998273120780468) (lf 1144014369366540342) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245066907) (lf 7453367386077380771848) (lf 122610245066907) (lf 122610245066907)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 139646433034264) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 13691076684) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 101165002440724) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 918820093004709916) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 1103503963624030216) (lf 5436448837) (lf 5436448837)) (node (lf 140203773452463) (lf 101166076182564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 11543863340) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 630578719320277000) (lf 14698602707) (lf 14698602707)) (node (lf 2105565) (lf 8191291225207982391364) (lf 2105565) (lf 2105565))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548461) (lf 123157516910646) (lf 1548461) (lf 1548461)) (node (lf 14832803997) (lf 6493920523659648335884) (lf 14832803997) (lf 14832803997)) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 14362001432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 139652204838996) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 7674755343157132083220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 117656804573195) (lf 1695889) (lf 1695889)) (node (lf 846771849111306380) (lf 1035913683316555804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 1103509461987557396) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 855775193363628070) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 100064618414134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 12080185396) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803989) (lf 6493929528659879837704) (lf 14832803989) (lf 14832803989)) (lf 140204310257855)) (node (node (lf 1302683) (lf 16643981323) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608588390430) (lf 8486466149786613104704) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 6272586616372495335436) (lf 140202833862875) (lf 140202833862875)) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3490139) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589991) (lf 868376) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 8486529217773582450784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108013067185963174) (lf 7674638250666331865110) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5435957257) (lf 117653515730955) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 7527091331768779194412) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1103496269055787046) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 7674728336952530599984) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386419851398) (lf 1105992) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 8486529193584326639668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868629) (lf 7674593206973476683784) (lf 16711868629) (lf 16711868629)) (lf 3195139)) (node (node (lf 15101075601) (lf 918828887084204056) (lf 15101075601) (lf 15101075601)) (node (lf 9371810785588483047582) (lf 1144030862041055304) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918370892693662) (lf 7674638245168773726220) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 100062672109592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248559281) (lf 1144050653250650184) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 738671707447132180) (lf 17248821457) (lf 17248821457))) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044936280432230536) (lf 8043600157037493141532) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120410416455883) (lf 139654620758136) (lf 120410416455883) (lf 120410416455883)) (node (lf 876589) (lf 101165405093914) (lf 876589) (lf 876589))) (node (node (lf 12013707411) (lf 1008892084880637963) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 954857686116761644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 134705073340486) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1044946176573243466) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 1144031961552699403) (lf 1286173) (lf 1286173)) (node (lf 12684976283) (lf 112162400469046) (lf 12684976283) (lf 12684976283)) (node (lf 999920078253867162) (lf 936823494653034504) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 112157300195352) (lf 12148056197) (lf 12148056197)) (node (lf 46734143692867) (lf 8043744303011894837332) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 1071957876316946452) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703013) (lf 8486457122796149047324) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 1103473177566429196) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017433774) (lf 936838887815823396) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 83418980732527781374738436) (lf 918833285130780683) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856916) (lf 1116987273641803820) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 999913472794427462) (lf 1810621) (lf 1810621))) (node (node (lf 14832345237) (lf 15301640199) (lf 14832345237) (lf 14832345237)) (node (lf 12953559197) (lf 1035927976967716918) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 666609715362562060) (lf 69825498701915) (lf 69825498701915)) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 14630469656) (lf 11745419427) (lf 11745419427)) (node (lf 954875284410613892) (lf 125358687682646) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 8781587009179482718228) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302663) (lf 85763786211339) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1144000075715657756) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1103509462121775126) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 936839987327451174) (lf 1859795) (lf 1859795))) (node (node (lf 47830433718291) (lf 981884780365135883) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 918833287144243252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 7674521149379438624776) (lf 52232641372183) (lf 52232641372183)) (lf 1153061708849987774)) (node (node (lf 10671579287) (lf 819740897712504856) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 1026926275271098432) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 7453178237092054122508) (lf 140202833862815) (lf 140202833862815)) (lf 3391773))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 6641602571436743295004) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 15033253984) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 936849887629803542) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 123151744958475) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 100067101294636) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 134702523875376) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 882809992917844030) (lf 7986798679) (lf 7986798679))) (node (node (lf 153933305790472) (lf 981896874993221643) (lf 153933305790472) (lf 153933305790472)) (node (lf 9076653869361651826838) (lf 126455917625396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034138836) (lf 792708305905909768) (lf 15034138836) (lf 15034138836)) (lf 3260675)) (node (node (lf 1008911880251736208) (lf 11543085080) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 21475369008) (lf 14362001480) (lf 21475369008) (lf 21475369008)) (node (lf 23623114846) (lf 1044936278015803404) (lf 23623114846) (lf 23623114846)) (lf 3244331))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 963869282075574296) (lf 2885984291) (lf 2885984291)) (node (lf 12953575609) (lf 15033172040) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 8191264172823892541452) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 12416491657) (lf 94568469331996) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 9371981942711529554020) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 7674728322658879438870) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1450129) (lf 136348502523928) (lf 1450129) (lf 1450129)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 134702926594110) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 909834889216999492) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404368998033136959498) (lf 14227767303) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 909828288926007304) (lf 52232909840411) (lf 52232909840411)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 12885426200) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 119860458373196) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 6494019607249497178132) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 864776897476165660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 1103473177297993736) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 828753601907441700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 810742494416699403) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 9371909854331165917228) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 16712130793) (lf 1071984267011932264) (lf 16712130793) (lf 16712130793))) (node (node (lf 156132597514252) (lf 1144034160575987723) (lf 156132597514252) (lf 156132597514252)) (node (lf 104466222563498) (lf 8486466144289054965814) (lf 104466222563498) (lf 104466222563498)) (node (lf 14832853205) (lf 8560226073697495678984) (lf 14832853205) (lf 14832853205)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 116555346771992) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 125358553464916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867797004452) (lf 882786895523250196) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 8486466129995403804700) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1103496267310956556) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 882806693175001126) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 1035926879402246196) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 8412535051706494795828) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681647124) (lf 7453151213295266594824) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640382) (lf 8560289163674697580624) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 139650191573046) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418639) (lf 8781316788803793485836) (lf 69825364418639) (lf 69825364418639)) (lf 3408153))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 1144037459110920216) (lf 15503646887) (lf 15503646887)) (node (lf 47833655337027) (lf 123159932829786) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726957799) (lf 738672806958759958) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695919) (lf 105562176487448) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 7822230229749414133804) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 134701180829732) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 101166478835754) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 12214951990) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 116560312827956) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038163) (lf 7674539163777948139528) (lf 14967038163) (lf 14967038163)) (lf 17249067201)) (node (node (lf 14966841503) (lf 1035913683047514136) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 12885770304) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612319) (lf 828753600296828940) (lf 140202699612319) (lf 140202699612319)) (lf 3195173)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 12080021528) (lf 12013838499) (lf 12013838499)) (node (lf 17248559295) (lf 15301640264) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 7231799298206673846292) (lf 17248821471) (lf 17248821471))) (node (node (lf 614411) (lf 3457383) (lf 614411) (lf 614411)) (node (lf 15637881009) (lf 8412526031313100505116) (lf 15637881009) (lf 15637881009)) (node (lf 12101532530700077023300) (lf 9372063007504822370404) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080093924) (lf 999881586957139990) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1543675923) (lf 819740897712504843) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 11543314476) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 134705745166440) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783927) (lf 1071964475802632260) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537361555) (lf 981902375571374166) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 100062672257078) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558295504352788506) (lf 1071957875511640072) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 126450682888216) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7674638249566820237332) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 3375481) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452195) (lf 10469572636) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 134699301781512) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538449985582) (lf 828759099465662500) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29138736029715) (lf 1008900883859898412) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499315) (lf 123156845821996) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 6493884492663606050824) (lf 14698586323) (lf 14698586323)) (node (lf 16712016057) (lf 936856480001867844) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361549) (lf 123154362876000) (lf 10537361549) (lf 10537361549)) (node (lf 104465551409306) (lf 8412697182392592056374) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 981902372551442456) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 14227947604) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 936830091722801172) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 9059893259) (lf 1187975) (lf 1187975)) (node (lf 846773498580123812) (lf 119857237147676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 134702523645972) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 954848892909928580) (lf 1116991672695062580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 8781316786604770230280) (lf 14295916741) (lf 14295916741)) (lf 141304358887647)) (node (node (lf 4228112407) (lf 1138794) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 8412670166292385923136) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658223678075989245982) (lf 6493929530858903093260) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 126450951569432) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883331) (lf 14630600794) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365787996386) (lf 7674593214670058078230) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 3288473613) (lf 116557292929048) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 9150395803058917769260) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 134702523793446) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 101166881488944) (lf 8523817079) (lf 8523817079))) (node (node (lf 819742003734659206) (lf 119852807815179) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 828753600028393480) (lf 122609976631447) (lf 122609976631447)) (lf 1157564758855778496)) (node (node (lf 12953297041) (lf 1144000075715018776) (lf 12953297041) (lf 12953297041)) (node (lf 17114325151) (lf 112157300195400) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 7453250294686092181516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 981884780365135896) (lf 15235080355) (lf 15235080355)) (node (lf 12953526449) (lf 868424) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 6272631656766815633428) (lf 17248821457) (lf 17248821457))) (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 1044936280432230564) (lf 9150395794262824747036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99740291179273090748661770) (lf 139653412798566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 8781695096670051434518) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5570224147) (lf 954848888546885643) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 112161729380396) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 1103509465208782916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372063017957162926262) (lf 127555697705030) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14698143899) (lf 14362402902) (lf 14698143899) (lf 14698143899)) (node (lf 12819341491) (lf 8412634131997808754742) (lf 12819341491) (lf 12819341491)) (node (lf 122610245001371) (lf 7674728314962298044424) (lf 122610245001371) (lf 122610245001371)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 954875276826345496) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 936849887495585812) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7526974222789667537028) (lf 3473785) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 112160655638556) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1103509461182251016) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630414) (lf 936849888569327652) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 46731190542357) (lf 1116987274648551468) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 7674476113383164837896) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 8560226106682844512324) (lf 2105533) (lf 2105533))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548445) (lf 1026920777712959542) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 828743704692031500) (lf 14832738461) (lf 14832738461)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1144031961552699416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 9372062998708729348180) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 8560199058696801173524) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 123154362793995) (lf 1302667) (lf 1302667)) (node (lf 846773498580074636) (lf 126454307012636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 1103478675795738646) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 882796791127900198) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248516) (lf 100060390408203) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638307581975) (lf 1116991671688036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295802005) (lf 828744803935240200) (lf 14295802005) (lf 14295802005)) (lf 140203773386943)) (node (node (lf 1302679) (lf 16644137080) (lf 1302679) (lf 1302679)) (node (lf 11732696719070564040734) (lf 963875880487796800) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025162959) (lf 828747003226963980) (lf 123710025162959) (lf 123710025162959)) (lf 3293467))) (node (node (node (lf 40133852274697) (lf 3539291) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637129) (lf 139646433312792) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768226848774) (lf 1026943867457142880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365787996326) (lf 855785094336987158) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5436219409) (lf 119855827861528) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 8043600165833586163756) (lf 11745452199) (lf 11745452199)) (node (lf 1071978771065200842) (lf 1103509463195516966) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800679) (lf 936845484885590064) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026205551422750854) (lf 1138760) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 1026919678201331764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950551) (lf 6494019600652427411464) (lf 16711950551) (lf 16711950551)) (lf 3219847)) (node (node (lf 105563720745104) (lf 954857684640038936) (lf 105563720745104) (lf 105563720745104)) (node (lf 1581121) (lf 981902372551442504) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 882806691430170636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 12214255640) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 8412670172889455689804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 7674584206371291693076) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936280432214152) (lf 8412535038512355262492) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410282221763) (lf 1103458883646619656) (lf 120410282221763) (lf 120410282221763)) (node (lf 827469) (lf 936849887898239002) (lf 827469) (lf 827469))) (node (node (lf 14161191059) (lf 1035913685262712860) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 134705744511046) (lf 5839167571) (lf 5839167571)) (node (lf 25233924214) (lf 999913478834339920) (lf 25233924214) (lf 25233924214))) (node (node (lf 15944730714125) (lf 1008926169741606923) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259563) (lf 8043735279319965663286) (lf 12819259563) (lf 12819259563)) (node (lf 999920078253801626) (lf 999873890375745544) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 13690830872) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425509) (lf 855765297758978068) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 3288702989) (lf 954848890023739420) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 1103475376589717516) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 828755801064947750) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516339626131) (lf 918833289358835764) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 136350985551916) (lf 169328347742228) (lf 169328347742228)) (node (lf 8043744303020015894674) (lf 828743704423596040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753864720572) (lf 1044949469739221062) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 12684861581) (lf 15301927012) (lf 12684861581) (lf 12684861581)) (node (lf 12685058221) (lf 126456051843126) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911)) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 1144034160575987736) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878448541828) (lf 126458199326806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 8781695095570539806740) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 94567060045848) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1103475378200330276) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 999890383050162214) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 1008906381149601846) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 112162266251316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 8559964864919107715080) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1153061708313116862)) (node (node (lf 12819095707) (lf 864776894657298456) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 125357211287616) (lf 17114341567) (lf 17114341567)) (node (lf 122610245099727) (lf 8191048000041778364428) (lf 122610245099727) (lf 122610245099727)) (lf 3440925))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733513) (lf 774704902646890524) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 1117015860944126048) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 999900282413105174) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940557) (lf 125353386082328) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 9371765739143089799212) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1103489672657010736) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 104465953243198) (lf 7986798647) (lf 7986798647))) (node (node (lf 153933305774088) (lf 13690830859) (lf 153933305774088) (lf 153933305774088)) (node (lf 9076653868811560468630) (lf 9371981916323250487348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644751572) (lf 7674638242969750470664) (lf 16644751572) (lf 16644751572)) (lf 3285391)) (node (node (lf 123158188507280) (lf 1116987273641295896) (lf 123158188507280) (lf 123158188507280)) (node (lf 106115691421881) (lf 1144031961552699464) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818512) (lf 1071957875780075532) (lf 193520556818512) (lf 193520556818512)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p34161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x411404f47b791421eda854c08d2099429e41c878ea14b1f4441d50a3833a07da3d4c0cb10921ea2842c427210940a681480caa0270b8c809502b821640aa84ec83b109322fc424502b812a0bbc07444a7812e129a41ec10703f11eae065902b02cd1e9e06587a70f5622f4456878f107a427423844ab812e12aa850c07105e203a284fc4890a09426e0e5808b21354276003807ca03f0d5c80f509b822642661ab904ca12f00ec04f509389ae01942139092a12b0194849c48308e542464298506a0334064065508f85f61af2846c0e501a241f23d8c7b10195422e3a183d6a113032c3d388bd0f1e01f2843c5570b05421634a8498a107413c42b5081890a1dee032877aa0ff1e9c0655015a02a095240ec81d019522a646088a90d9941f630c8518a0f7019483d408180ca020283dc03f00f141e632786c0a06b0194806501f80ca40d443e87f504a60044002901ea06b01943cb87c3206940a6814825887ab1d0c1ea481d8f5a228440e50778f7e1f4a3bbc01701961ddc3ba47ff90fa1ffa83ac0e70a3141ce03781e50ada05c241ac8ad106941c610682d29087208c4215045a08a032a837c7a901951dfe065877f030541b654983fca0d7413c3cf4b658a4e16ec2c542a5811a0a9255fc85910461e923d1c7ff10fa1e8a549c8b310511e0e3c18858941b291c5068b65026e2a4a523ca47026a04e455f4a47948e04ec4f4478190fa1e02834c52120091e2e3c588628a37146c2fe50678dde1c72463c8c710e3230443848b3916a22ca3d7c7af019521b6436888911952176460885ca0cb09b41bb50639ff20cea830c6f90b7e1d2282fc8bb1ead4176409882f11761c7a805c0fb2015416e27786bc918723144618ffa8f6b1ed445f8790a0b313bc074505789ea17ca3f6c0f90fd9415603781e306ca05ba829c407020207da3fcc8bd0ff14146104865904b51fc645687f0a09f22b43c9504980d24122826c067019640ac0b448039ff21c723fdc7fb10060c22825c0511efd412601e80788f3b22fc3ce500fa01e0c22823c8bf0ff540a681487f0a07b01a481e50458f4e22f43cd502581de0aec18447ed8122013c05a4787809e01440e2478381961e1c3d847738fda1fd43b987830f1e210481250438f56032a3bdc0cb0f4e1eac3b9877b0f1e20f4812d02500f94106456883ca07f1fd443e8840a07b082412a503b884e157423c5039821218640ff503794e229ec3538a74a06b01e40018164a067026c18390318f3a200e45f8802a05f025c816c4eb01d1409e81380ca8f7f22b43df502b8f7e40a645687aaa04f1eb47cb8164900f1e0c4035025800e11ca805c0910372402a3ddc8bd0f75403603c80cb201a1e3a3eac8a10fa9407680e87eca04722f43f647d1917e1f4241cc8bd10711dfe3e88777917e1ea2004c1850fa21f543bb877f0f52213406580090929406680c87aea04304640b747c18f8222843f9501f82ca01e43dd901d917a1e3a80dc8bf0f693e3e04b8f8ea033094c80bc7830fe9225e4608896a02b1fd406587830f5d404e1048252a0230c1c807c0cb1002403645e87a6a017015c05a50099ebe1c6a803c23f1f4d3d8e3778f62842f085410b86e2a00b151c801c8630e3e1e2e3c588b8a0031bbc7fd878d8f1a230a7ffc0a909a53ff637886810e353fee37787489ff322c4406c8c110193fde458871e9fe31bac7f8486790ce1e363c688af0e3d3fd628f85469fe71bf4236855e9fe30c9c1a54fef825a0cf27f6c6cb06793fae377871e9fd33e4401b4fe78bfa147c4428fe590be151a7f1c6fb0e9120564628814901f217446088828f13203c1fd878910513f8646188c510153f7e190833c9fbb058c1ae4fdb8fbe217e45a885e90df21bc46287da9fb31c0c3ad47cb8f161f2a7ebc85b1fab23144374fd38f12205c1ae4fd190b63f3e46288669f9b0ea41d5833505613f2e7e286e29f931f7c7e3c8b5101d3f1601880330c653f0e10d82fb05613f0638081630ac13efe1de873e9f7b0bdc1584fbb8b66114c2654fb98bf6146e45988b51109144628880d50a35191637386449f6f1d8c3984fb58a3e15127d9c01d006611727d8c20f041a0eb27d7c3a9075a025410682f905613eb61ef83a89f571cd439e85af03f607e40ec841e9f530d0c08e814c9f4f1bac1c683b906913e9608c814c9f471fb445e88009f430ed41d64819917a20627cfc7671f3b0eec39f4f9b81aa03940fc4f99907e3e5e45087c09f2b0ecc19483489f27036c07080369f23083c10886e29f1f13c42554f8d8e5e160a7c5c10103ae07da7c4c4f501d13e1e2d784ce9f0b13b47c1c1db0bdd3e0608081d703f13dfe080808580da021243cc8bd10f13df608c814e9ef716bc2694201819e03740fe41fb840203440fd4f798c1a3dde27685189eeb041c18e461d8a0a20e445e88528c2b187430a873e9ee713b428c80d10be53db6375823f0c9917c604b842f1ed917b62f880e50bd93dc60ed860d09da17ca7b7c06d020a02127b6c4bd09d6128a7b5c249046a00da7b4c5b707861cfa7b3c5b70e7d2236460888c9ecb16bc39f4f638e3a3d863a38f5f915e3d7646288c29eb71bcc38f4f598252066a7abc6f50e3d3d562988533006d3d4e38f86c506753d467a8869d047e2e027a8c23b047e2bb27a7c21305ee09aa7a6c5bb0a4e16227a5c46d091d) (ReplayFast.packedGroup 6 0x15628c8c62d0c5600da8c7c6c50e3d46362a2843b09a613e4301518b8a5e166a8c4c6e70e7d461e1da873ea30b2a4c1fd41eb83e207ac074518382920d3a8c0c3010d7545fe09d81a8a2fb0f141fd517b841a0ac28bcc315083d45be8b787dea2ef1d541d45175811602240d3517396ca45c6439916f91661c7a8b6c4f30d7545ae290858ea2d31c343b0516780d2210482090172086003412a5165811e138c4445163812203ec07451618b5216828afc05b016d457625384ab085e3dea8adc79d107537d607a80ed01e637d28acc427090a455e2399155a14e01f2855c1db021242aa8a9c0670aba22847cc8168a2a30104079848b00f9013e02780b6a29f0484862514d8bbe452e29a859aa29316547ac51478ca21ab28a2c5690b35450e0e7835702c94506321845ea27f14d42d285d10b3544f60788047096e027a3fdc2b5040e1fea89dc1bd0376436a80cc08b00d20ba40e59018a1fb075c20581fe859344cc80581b900ae0b2c16481fb21fa1ba430a51398c26436a7a2c1d903fd3cee0df873e9e733cec26d84e51e713cee7a284d91e7544de31986e2a26b1bac39f5133882a105c083900b0372015c16480b721fa16cc3749120a26307040df90daa25f16d439f512d85e60c72895c84308e11dfe04682e50efd44a61e08348a24f16bc26551258c321442891d04508b9448620e84150e7d447e102907b203b4074129511d8dae1cc288dc327069144663c784db1111445e03781e301d1183630681fe8823104439f45d98e1a1d942ec875ca22b00ec24484b700f641ae835809ca2270bd418e511185660c72880c3f5076e4402887c3150fd942ce03790b2a21b038c0fb510b85ce410a884c7670eb5441e2d9873ea20b072c0c1510387ea440619783ac87bb0f7407450ff85e6079c8564f8983ce3e2287ec14f02ae04741a450fb884611c287cd04508c143d627a90f4a1ef0dc41b686e29f130c047c450f58eae43aa879c4b701391df60b38f970ef9231607d88c4859b0b3439f440988121cfa878c03508bd43be0038470a1db15740b4509191124242875c3010d7d43a609f822f006d439e2b68174a1cb0d4c82650e38eae17da870cf910495437e827807ca1bb1bac3728394a1b7186c39f50d98e1a1d6286bc1e3204143560ec81f68ff70b6c3fd82a6a13f06fc05a509b8eae0c041fa50978c86118284ad04f010142168278078817b015c0ab814d016a02f401880ff1f76092a83fc10903f1414641683faa08b10cc21886e28ea30c043a883f48c1f183c39f503b8eca1c342ec8758a067221c2fd502985ba22fe0778045057622fa80ac1090a253eae46081709f1703bc16e8045040a0aec12987ef20461e74400809b060e06741fb8f8a918b185428c48c18e2a0dda1bed0c103fd0dd61ba86db06f900260478008917f022481948bd8112411245ac069202922b603490288ee701ac3b948ab81ea427a453c08f21092296174909a914701ac82848a189c240ea44ec5b71f55226626c9094912b022484b407d80ca01f203cc06500f101fe032807e80f7019403d41838116060a129c06904a5027e044809e8143022405042a7811a0a9a0c2c08b0309061e045818688eb01ac23a447380d611ca04dc0890135125e047849688e301ac238447980d611e223bc06b08ed095e034825684b701a412d425980d209620b4c06702d1059e033816682cb019c0b24495811e125204ec08901390aa604682a88933023c24c486b916a21aa40bc8b5102d1f2645a87c88fbb23043ee4779915a1de2448c8ad11211fa645687e8911322f483f4771917a1dc2423c8bd113920be45e8846905b20bc4164813905e204a3f2c82f0fc91f3641787cc910f22244434875911221d2431c88910c51f8e44487e29127229444c488f914a223a428c8a510a1211645288448f0b23143c2442d918a10b2411c823114521fe411889490fb208c43f48599046216241bc823106d21ee43e88928fd721f43f54833914221ea3bac8bf0ee920c645f88328fcf22fc3f346cd91561b323c2c8a70d9910b6418842c802f1e1400b477d8efa005a3bcc779002d1dd63ba80168ee31dc400b50d383960b941e8501380d2404a829c1d920a53f0e04a8fc29f7b02547de4fb78dca3eda7d4c05d1f5143460848f788947025c25140bd812202f205cc0910171191e3738646869b1bac1a6434f8dd60d3a252c097094912a604b84a884d701c413542b1812a0ac20b7c06f02dd05d6037817482ef01bc0bb40b7812202da05ac091016902ee04880ba82e701bc0b9417180de05c2326c6e70c99192637386488c971b9c32545598dd215621a5c6eb06950d46375835086931bac1a447318dca1cc27acc0931eb1066e049819a9f2b1bac7ca50cf80aa3dfa7a7c0711e9d43363b2873ea197075c810c06f204143262638514a18f1dbc39f47938f2622b4402830aa09303cc82450c580de075c0b750c3877e0b3a860c41b0e7d3e163068f84903b20741eb50bf83b6182c0fc50bd8c3207ea85dc60b03f5206e3df881aa17317cc2fa85350b41207e43e881ea16f1cd439e841e909f208c42747cf917a1f3a3fac08901de0aec022809a8f03005c3c087f4a16b024c0f090aca167075c07450b180aa3dba857c04f01f2021212ac06904a91eb630c81f881971eb406550ad821642ae27680e8a08b)) (q (ReplayFast.packedGroup 6 0x39f47898d8911d205e471b85571e1207fc23f92b912da058c4aa48e9920223a423688f2a58f0914962d1c306914b0e038806f064e0dea4b9c7031f6e00a400c868d08c20384067851900e225cc76652c180e24afe314867492e701b46c48f1301c2037c784847f0d1625cc32c86bb1e454af678f92bb81c2033c28c52b980e201bc1f083749fa3147c95b8fd11f814ade09c8ff4a56b1e5441f848308e2001c03d52b385ba22d23b9c77304a94ac636e86e104394abe15892ad865e4aae1da83a8a5530814953c2eb04a9437e28290df10ad4a9607280d503fd4a8e06a80d30eae1b02950c4c3085e128a94fc60b03f94a76088819f03094a6e387875a8f470adc94d8183000600443d1529b8fae1f543ff87a1054a001404d5299816a02e494bc3b71ecd4a562c38186a117074c176908a8f470b6c3d152938392044c0b4529180ce07443d7528f8a6e4a3621b86e2a5170b8c12d5185839e05a24cdc5a9093a45324b3d1850e411b0e4cd85d920760c0437a83eb12ce258c3788bbf0d661b0c0f58aa28d87266c37a85d907be15cc1f58ba1171a0f143618a1f026e0fec2a3885f10514a2634d8b9ca50f30d43518b3a98671a6c61952858d362c5a8edc69b18452aee34d8ab6951f13cc21b84a493371d9437886f30dea1bb45d589971336317c5478c590baa1d743ac83f107e61acc0748c610b4a1bcc38c869d164a1a6434d8c5d184a143c05584d308a615fa547c6f30dea2eac1f586f30dda1bc462f899b132e1d943ae875b0bba176c35a80e918c21a6c612850f18c2161434e8b25015645747c34a098762476a4f2ca09151e279409c8aba951f04d409d8a4294132824547813716c14a0e0378171005603a2437c86f034d4a061d8873ea4ff1c2c3ac527d8a5a49ee38a86e29f3b1db47ce52438d861b1492152398e1e0f8491c52798a6a15c28f9c1d923e549de1c99266a38b191c3228061238949d630b8f7aa4e70cb40a1834ea4e316f42c442d3878602cc169526f87960fea936cd6f1d8e11fc764526b9d7e3b2c34a8ed2a4d31c14933c76b0e61498e9318934a4cb024404a824505a9498e0488095062a08dc1685261846e0d4292fc09701223e1a92ec1371fe9496e1dc8348a4b30aec6f55257812e024c2d5859ea46f036c0668097012248da366c6cd10c6151292ac6a11355494e2db84cea49b169492652518272417682e833ca49f08ec1684eb1864204d419e4df385720ad46f94de59bca0adc758524d812e024c2ea859ea49719ec32352498a42151a923c0970126169c91f4fdd8e023f72922c5210272490e2a39241867a204c432523f8a5e168291ec091012a0b5291cc7670eb9198e33186e2a2b30efc91c49cf89be456249ac9cf0d3a24d291dc31505a5270e4e18699139d48e611b82d49fa73f4c46451a58dd6469291bc519099d48d62de858aa467016c05c42c1901a0b0419f42198432086c37152318e6e1ccc19a86e304360eb2917c8830bf948b604682db0f5d47268e483c3016d126626f842708f2427424c522b8c1617d23b8c069040a1dc2271c4e3084e196423c5229894a12ac2d48156a44f023c2708888a44b0ba40e99042844f0814113522381fa0b1405c52218dee1d1a90ec107243707640745215820e483e0ed80e8a417105c2038ef29ea70fec4138829101a22cc7a9475180a60212307d20b03b207fc0fb920f0ea2183c90a870d23d948560ec839506520f041e283f501b2037c17e82f9075a06b40c7834f047a08bc11b823f006e485490b921b192e4874642921f8d06305290ed067117620b41fd8be4a4374864378871d117620b490d83fb17bd486e35083fb160d4866340867d181d485e64586a1167d4856388862f0ce1183e1ca83c10dd616c43075213918622ba8cec53523391d460ec920b072a07dc0ff85b107821bac0ec87510e7d484603090f8a41f482c1ca832903b207dc1e086eb03fe16c4144834f035a0eb417c90cd07e948368c28f56a41707640fb81ff241316c43728769240f0edc39f5205918e162a00bc84f002d480e08480fb1b813a4e7488e930ca639b28aac4d90906455423b5201856a0a928ffc58709291e8e15b87a2a3fb01740a951fb8f36026a3d1c09b0f460a928fcc7690e7d47de0e48113030547d68418506a10b42143cf51f3812a0be407451f18eea1e423d5c0670f5541de0e4818320ee059a8f7c061006d47b63b28758a3d718bc8f4c7130dc50a9e16d8207056a0a9a8f3c4e70ca211ca8f2d0310611478e0ee812102ed478619383c10695477e2b9845ca3bb06f439f51db87b20cbc1d351d99eba1d128ebc5fd110e232a8eac2370691474e3b5873e82af14d42ce415182ae00740a851d18dba19128e7c2f907e94736346864488cb02cc16b445b88b6008423251cb8d1a19328e4c0ff0171471e02d84c3238b10bc22e51c38dbe192a8e0c5bd0bf946fe19483ac8b2317142c851bd8a5e15628ddc245069d46e6194834ea36f16a405991b5832607128d9c4530ab146c638a8570a35f1c541bc51ad8b7e17f28d5c3b9047e0d428d4c32107960d728d3c6dd0c8e1914030843108b946961dc873e869b0c9c1a651a388a6192a8d0c3c50751467e2d5919d832616728cdc62d006d46662de858ca32f022c047916b232b14847f2cfe510e521564188854a31f463c19e5193828e) (q (ReplayFast.packedGroup 6 0xedc0a64e51804a0064972913502a5381601480191c0a120c30d8e41135f155c4d74e418c323cd2702c02900323cc469ec55708ba186c0ad49af82b611724d4c3450e7d24061448eba860f0c1c4d848d78e2a25ca1acc8b1101a3f7a1aac8d706aa01b46a283591c9e12347298e350e5e25c466980dd019e160c2a992df06f9235e1aa860b1ca1196e42e854c86b30d54728860725750d561aa830706b24aec24180dd019e01c40378e131c6e38940ff8407070e39041ab895e86b30d5424183588acf0384067851486b3182c30c8e5886ab24041aa857711d10d56480806d1a960c1c2ad85670ad6182c03680711a7634fc47d89b5257635247db84d909020d644d483550cb61c6c45c87cb02fd0d5646b8355135926a606e80cf00da03dc69e841703fd0d66037806d1a72037406781cf260235021aac06d1a7e10ac0388d3b00de34e4650806306aa0d646a7831f0cc524060368d4b0c163ca2215c06d00e234ec16e8429851e34f21acd043208211e4009842b085241341ac88fe86ab19641759043208211e4009842b085241341ac835511ff1c6c3c288ae8c0318f44d48699135d0c1e07080cf00da17e497d83070c02221628c8d488c0317e418392fb01c2033c03686010a3236723e4c47d1b2d195e483871f1ffa1c8437689010cf61a0c9664601860e4bec4748601110a22cc3e4817f1c0a19ec23e86570caa241c48086830e3e23fc37692c09c0b0c1c47492fb0c0222143e4817f11661c8448346778c52191a32bc07100da421c6b8415b804a00640a98117829e1bac965411585ba018c83787af25661dd480b865b0cae045408b82530f0a056c457871b120d0c1e97d9317060e19dc98d8e0508fe23a484390289c07037406780711db24ae40fc84171c0540a607080dd019e01c428c8ed9051e4ae40fc8e0383723bd41fb819d2052380a702c0e101ba033c03885191dba0a3c95c81f903723bdc1fb819d2052381298dd3170cee4bec98d847f0512038406785191d794c6e18388e9210e4bec07080cf26364c5c1448676a637146475d531990921fba98ac2e9203d19de18392fb0cee4c5424588e901c2033c84385191e5d4c5607080cf0a323cfa33bd2fb01c2033c23f84850cee146479b4677860e23a48434307a5f6038406783070cee121497ec5191cb52716406833e8cef4bec07080cf138919ce33b86d70ce50c1e97d80e1019e0c1c4e2c5191c9d0c1e98b92fb08fe4c6495d8e4925fa154c18389c521830a2470f49c58cf623a495c90c1262a0e344e250c187764302183c0711c4a23a406e80cf0c6a114c3218e1f007e081498d82b304521fa4402828f1c5e03cc16e830707ee07fa98dc67b019e006405c8dc126360aec98ec28f1c5d4c6e98a8936a63300a400c86e90dce11846685317a5f6038406793170a3238da98bd2fb11d2160c2ab9310a62b3ee43905313a626122c23f8f16a6273c142428f0ca6234aec987cf13261b11fc78450978052006484b530b801e11e297dc8e900da274c97d8d8525de4c2c8438e34a617274c03692fb1b0a01bc73d817912054c26842809c9f6b1e2c7da53078d961b142af4f2991d21602750cf29114a3a8297dc8e90b061ba406e80cf03f24b7c97d51b38a5a16cc8d953058dde1d12981c0b309a54c0620381fea5ff081495949d391d2274c24092f2a5fb23a42c152fb83fe16d486052f9884e12524e2c937129e088c4e252f7901a0cea97ac6e925014bce28d872091a701b4044808f11a634c42618d86a5e3233c3d552bda5de3612474c8e92573037406781fea2af01b46c284811b193ede0368d4d090235126a1c015000a455a4dfc75706fd2626037806d1abe12046ad496d8e063eda474c8e9120525562448e8491d31dac37280e101ba033c038806f257a1cbc393895525720dec37088e90ae225b42f9497980da360a4b8c97109061224723497180da351423d8d4292db07e496f92c891d315f403792bd0e5e01c44aa8375078a4ae447480e101ba15d42fa898912e225b44bc91d720c1262678a806d0906362a4aad2bd0e5e23a44c489bf12aa120c244806f1cf63c140bc85571c6925564c48575257a1cbc3b586e501c20374037895512da058c73f85ef0b4e3efc06e80cf03f126fe4c48575257a265c4b181630e5e01bc0368d5693134af4978802900321a34230872f12ea01b44c489bf0886360a978c8e9257a1a34397802900321184977897482b7057c0ad8776a5df120c2448f04a5db456c04e52bda57a4bae384838924cd4af63b592eb072623a40368731257a3c546d4c483090236a2975c95525d601bc93b8393257a39fa975c16312da1c1c93b52e982721532973d07b0f1e094444452c38e120e1496152e3878a0dfa95ec0e101ba1c1c38185f491d323a495e92df25c54b960128019029e0f040a9494784b61f040b4491f928e4b2c48f52e381c203742f986e5019e07fc0fc876b25914b860bc8e7ca57b037406792db25794b7e06e80cf25bb07fc1de81f8a5b70e4c0ff52d99b1639fc0bc8e38a3b3476444052d78d7a19da819c7492066232a96ac3cb1fc64b4e1fc92d1905a2332474c0dd019e1c0c474872f24ee07fa967c80d06791ed609e87b500f14b3696088fea5970f047b352c98b561cfa4b9c32f06fd23a64b985750e063edc07080dd019e01bc036868b0a32) (ReplayFast.packedGroup 6 0xa3c08a44118c320df6241847f02b64c4420c913501ba033c1a2901f06f90d062088485090611fc183815b01c2033c2348341261e14642ae84e508d5106695d8e4886830c1c0ad847f0906121420884690aba139407080cf08d61464724815b08fe120c24280e1019e0c1c272841108d2157423585191e6e16e4479932106821062235c8f303a217e42bb8573120e23bc39088b110ba1524292852102ce172443e87c4868344d4990807100de1c442b886750aa21cbc1a0878b120d11a607080cf00de009400c8e7919b23a1c70785190b5e185c2349207029911a666c89a88683009400c81530afe23bc1a093210e22152428e86e28823120c23f815b060e0384067806f08d21044479855d08d510460ad847f09060384067806f082211ae28a8e86882301dc234841108d61cbc241847f060e13940ad807103a2157446a8289051e159c76c81159d763bd4102811488d7120c0ad80e1019e14549874469890611fc0ad846901c2033c28a8e4888d31044241847f02b6159c78483471c06240220cc72f0d1e0a243254347890611fc0ad80711db23c242ad8025003215cc0a78153068e3aec1028307090611fc0ad806f1d0e0744784872f00e23b6427281ad03720a3c7518df51dea022c08ac11508d24aca208c485090611fc0ad80e1019e145479b415b860e0384067802900324b2c70e815b08ba155c20884190906121472d842b8c32144a20cc06d0052006422e85570aa6117c1aa80e1019e01c40378d391a763edc6a6855d1a92195428991df0af2185c4ca873f258218a41d887130c8e08fc1ca4411805200640ad845d0aae0c1c70e80e1019e01bc208842b0906145420c8e128857104400c802902b601b422e85571c3a0c1c0378d39083315744cb4411803200a40ad845f0c864b2c397845d0aae154c2a78e1d06aa0c1c2dc80e101be033c03785730ae2144c38887150e1a10ac1ca84110d7e11ac20c89c888d71394038806f0906384c7128e1f1c5e39740e8820501e60b7432c88d9116910ae18385b900de00a400c815b08ba153c2b886db0aae117c321842987660d3a20cc07100da34ec32c8d4e82b74b2c20c8557004a00640a983470052118418385b902b6484c323415b8aae4c840ad872d0afd106670e8429083210ac23584850c32396a235c06d08d510ae214841900da10ac235c6191a9110ae965872f060e38742148419085615740e884e500e20a3c2358509098e130c7128e2f1caa023c21381148a1318646e0446b895a10ac0e8828f0c3211ac717442b80de1864709441988523874183806f0832157495d8e12883310a41838e1d09ca4b2c038806f08561214284872f2576384c71281d1083237042618e55084e0a3c717808f022b0b74079848500c63ca482180752082045423c8011049e413220cd2bb095a11ac98e441188321042235c0ed007601c4712806308d64302284c0e1019e4bf2215c06d01c2033c4424429860e387427292cb00da120c2408d4d1c5a114c21485f91f1910a60368e3f085601bc69c81d1095a018c28480f7085114263c185089c7f02240478d270986351a716ce1d090601b4183806f1a721574014801908c238b44d88573132d38b6014801908c2154c96580dd019e17e40ff841b25e938769658355060e0374067806d262e4c6c7278d45091a394c70e85f903fe3e3496f841b1c47154c39f4e1d80da35142468e531c5a1cbc0378e1103a2136c07a80711c46018c72692a120861fa43f88e3f0d1e193c1448255040a387271fc6350c86387401f82050456094c19c835306ae0e542038e3e9c9b16140368d45091a394c716872f00de38440e884db01ea0d542dc80dd019e018c72690430f621fc443e85c90ab615fc2c085ad0a9e186c2ce91411eca104c0d881f6a28301b46a2848d1ca601bc70880711c4600a400c89032282058c70e9323840a094a726c0cf00320224047808b1b7a393470a81af098602da716c0711c460b741478e2ca5430384044808f1b7a4a84726478b8f161c82990c06f263f1b7436b8570a6374b2c01480190aae117498d861b02b54c6e843872d02b54b2e965931781c2033c83e52cb80da4b2c2ab92e59a7e4b3671a84831c6d4b2e03692cb259a38dc6c4848524263c82966d2cb00da120c8ab92131a7d4b2e0368e351b0a3c4c2468f17242700a400c845d02b6186c3948582a10b1b8436d8570a07b1e2c2a2501f81ba033c0de81f89e5303cc16e88890f561e3c00180789d53346c2448d129cb3082445a4e5185c640f26f4c0f300e23aa46f4803f0576421444a4e05839e407a69ed21320cd22f62d7845c88d70b7410282bb117a027c235879f0fe2095265ac6f5135f200c7ef43558052006437486e708c10c1e183835500da38144d786070c22185c6c5806d196a4b2a0adc55702b526be702830706aa01b401480191e5226bc6d2847b1a7a36624d7c355060e381479486050c12396423d806d0052006472889af1b054b2e1a2873ea26b009400c86eb22690d160128019068944d637481529cb30c1c304860506aa38140368025003232cc72c8d88a053064c19783a89e53381403683070c16367a702c3071c0a122423f86190c163cf2702c30706aa381430486070052006479489af25de3c22794c355060e381430486051ca3009400c8e510dd2396639f8345868a)))) (q (q (ReplayFast.packedGroup 6 0xd140b2841125de1892208c34502ca038406784111e2e1234312d07d1e25104608a806f02ca39ec1a28179007a4c5c78980f5082205941a2811500de39ec0bc810f262e3c4c07a86250c163c540e884db117e186c3098d0b019e00643e7873f07360edc1da8e9d016a47dc0cf8df88c4b0d140b2811500de39ec0bc93171e2603d408780711d92018c3128f1503a2136c45f87b51dde0b74824878f111202340458ee707463a723dac165068a04540378e7b02f2043c01e93171e2603d43128f1503a2136c45f80dd019e102c0fe819d118a059c2ad88cf0a821ed2467c02900321184346857a918b0d140b28115007a01bc73d8179262e3c4c07a810f0f7a3e5c80d8795027a41ec2a090971d6922fe0378e7b00e23b2403183751dfe0ba41ab88d1204d18961a2811500de059473d8179262e3c4c2dc92fb11f5170e15e822889f7033c0148019016e11740ce88d8844f0d5407080cf0032231426391c882cb25541aa8115068a240401e812d00de4c5c2e1872f051205940bc80771d1a39cc73384fb1d06089c6e888cf0c4a06bc0888e60844f01bc03881791cda00f4067806301120aec247819d026a42fc1138e8f0fd2136c912448f8576081416e88bf091e0fdc3cf87e90fe2089c129833906a60e52312c06f00e239b416e8355262e3a3406780630032233c0d786251cc21f5c3ea808b0396201c06584d706123a2c15984c30171233e06e80cf003207dc0fc80b50c263e72312c06f033a06bc8828e6089f701bc0388e6d0512399c10282dd0e5e0d5406e80cf080e23940fb8353033a094c3f7879d091e25c46e8448f8576026a0b2c345022a24044aa93170b860a24397803d025a01bc24780f500f21e3c3dd84fb0c4a39cc087914324163bcc95c88e50c160d4c77c81d102c913ee98b85c305121cbc480803d025a01c40378e6d1d86043c03780711cda03d4467806300f21e3c3dd88db1daa0b7c0e7888909f6135c4758de909863b6a46dc06f00e239b420388e525720d4c305816503a23b7a312c0f5120e19ec01e812d05ba41243c787910f2e1eec81187e7100e0a2447183530dea1c6c45b88bb111e20b447288e70c4a0fec1854625a0460b741028255119e01bc031835711ee197431286210ee208a41158111057604c47308dd1035e236a47bc30b09ba0f2444448e780de399c75c810f2285239606e80cf080e07dc1ca83b72371238e03788e5223e094c1c383831cce004447388e322863d4a247c115068a255498b85c30e5e241c33d843b120201c476e8ef7091e0b740798845116e0a2438d8ebd0dea447a2e1c90101ba033c0388063132a05e408788cf1362101c95c81f70c1606744e4848d1dba3bdc79e82dd01e641240e8878f0f761f3c44481670b86061447b81931d4927260bc807100c63b8479f8efb1e820b7407a904903a244624d8c99500e226c47708f3f1df63cb416e80f51c0926c6038848d1dba3bdc79582dd01e638124cac06f1d1a12347484955868a255498b89a892ab045409680dd019e1cbc4aa8f8d03f2056e2c085b502b525561a28115262e25540bc8ea901ba033c309861b0e7e104c0fb897107863dec46f86a311d5255603789551d1924064ca828f120126a64d4848909163cfa4d4cf2f091a3cca4cbc2810c8d265620b92b90c26105c06e80cf257207dc30d920692e3037406792b9226207da480c3551a3e122c68948d98a8204f246ac55308b9219e37988670abd0d1603681151b0a0d1446a42c7819e006416380b491af0234104877491ab01b40378d5b021e32bc07080cf11aa235c95c92df083623646ce8f670a25236695c806d00de356c2038d91039e01c46b984171afa0b741ab88d501ee236482688a5011235940d78d3491b313f44d848d780da01bc6ad861b021e23542d8806d11b12356038806d1ae601bc6ad80dd019e42fc0fb81f91b3e105c203861903a235f46c88d9d05ba03dc1ab84db209a234446b88d4917b00a400c85ad11790d161a286130c3601b46c288d9995e221606e80cf0e7e104c1db81f68f9319143c5c6dd0ab10d160368d850ab6037406792db0b01045607080cf068a146408a47838b061604183c5b302b714b42ac4115822a056c03683071b0a360c23d8d88860f056c08a83070acf01b420c8d931b3a121c6d0441988d2366c23d8da6860f0c1c2dc806f022a056c20c80dd068a033c0ff840703f206b496f872f1f1a16042a885710db60ea22a4c47b1ae9142669b847b1a650d1e6bd847b1afd0d1608a815b0a9218642848347068a10622a4c11502b601b46c28d8308f618646c4452580e21c4433a4509804a006430885ad0b62053c20c446b80de01b46ac847b1ab911a624087c8883301b44b88d48868f01b401280190dd61ba40a98ca0822b045430c92bb022b0d1c2458489022a056c18385b900de3c4c7278ea91e7e1cbc1448419068a160c2c08551264215c432587110d1d0d161a290da8833009400c8555029e16c42c144118f1e01e21bec2bb013d0d1e08a815b060e3c147238d13262e0d1c1a29138868f3cbc2468f330e5e136c07a85810ab601c476b806f1d0a037406781ff03f2101c0d68ea0868318a4322411582b6120c1be81150c324c3a08ac37d068201dc242848308fe0c1c272815b00e201bc2088e871db2392479b81d10aba1cbc1a388d50512) (ReplayFast.packedGroup 6 0x26a235bc3ad05863eba32bcc112432302a07cc20505d2094a027c0f9009d1726297859c8acf1b8c82285258c6200da284c6ef20121d12235c2131f79112602684870c6e112220cc4f10b2e17ca209c3bf258d0d56105826a868b1adc07386b8844f016c05a416580aa021208ac1f91f3a07da031c659254d0066037806d044e018c0b281150826006465193170ffe0d146ae89891c463e3200cc0e1019e00a400c847f06aa1064289834508ba1ffc711441988fe10641aa88be8833037406787ea8827045496f435580de0d5466c41158c32089c0b2834506aa22f430d873f076a089c2098165068a0d5445e806f00da3574240806313121cbc08a828f1aaa01c46a982891aa2081430d873f009203dc014801908d634a415d893711be106449591df0ae612b4230837d0c6a123e3cf87e9045111ae0678019213d1066379871b11721f2c0be441382ca089c1a2806f00c6045401e8483090a3a54397806f117a0d54144861b1cd20a3c73a80f300de01c473780dd019e1cfc20981f712e206742478dd2868b01bc235847f09063a1a113c165110a0d1423f84830832182c72081d1044d10660318165068a11fc2418485110a4c5c79b872f022a05e432b43478b661562113c5f9022a0d140bc8165090a11fc08784e50aba104447987710f8a15dc477887d120e089c2e44345910a045403181651206149430c8115025a0594031888512061494462806f0c160d1436986cf0ae10d160368165110a045403189030a4a182c1a386130c3604b408788c50ab610641a243479b3211ec6d2434589ca07441a2856701ba033c036873f051e104c1a381f712e20b741e08509072a022407790e4918b1064036857f0dd216b42ac852f0c32182c468847b1b321574462898f08f60384067806d005200644bd84a31b2a12c42c385091ac6234e0d780b691a3182c07080dd00da00a40128da51b2e15744c788c512f6128c6d185870966359c28481af0335231630d873f1ef6104c4b84525883214942c0441980da1cbc98b84188a4b04b406e80cf0a4a160c29685590b6a07e2292c0e1019e01b4372872f0e5a15d447484190b7213e428993210a4a2312467c5210a892316038806d118a233c32a93171ae9233e4c28139026e247a462c06d262e369a32bc8fb0cae080610088b88f1b1e343a2488580c622141aa80dd019e00a400c81f925be1ffc4628e2308b923161aa8f66910b018c45e861b06aa221245fc73f0fff106c95c47eb8b6e07e23dcc6070f6b16142f74601851e265a2a4c597033513ee15287ff24590d16038806d0a9235c2165c6e71f39089e390852120790806443860280c70454031806d02ca01bc1008d5709064c5c9704201822a018c0bc820100da05944bc847b262e3622100c063022a05e406e80cf04024ae40fb861b117a01b46559206840300a400c82cb044e11742a98200859701b4031811502f232ac45e82c78c364a02113c0dd019e07e42db820180e201b4031811502f235bc655806f25be1cfc20783751b020d5c4b1406382ca0454037806d0402355c08793171b1213648ab82c703a215741a28d79044e180425684fb00da080408a806f1aae043c98b8d8902ca136423d8d83058e07442ae83451af20b2c3de901b0f3a455c0388d6f1956037c06780630f6a425c6b682050eea109c6c384c10986448469880f12222027a3dac06d00de355c08780dd019e150409e819d03f21dc62b988f28c0301b4100811500de355c08793171b12059426c847b1b060b1c0e8855d068a35e416587bd2036455c65580dd019e00a400c845d08be15042a98643224235b402490a3027913ee16587bd203608040368165262e362423d8d83022a01bc6ab810f011200044698d31095a13ea1a2c06d00de355c0388d6f05ba03dc97842c7840201b40b293171b1211ec6c19157090201c46b7806f1b16182c4e988e9136a0b1c4af8375078a34f44dc87570eaa363c1bd86590dbe19e44d642c791d226d40368d8b00de355c0388d6f06ae0b1c6c042cb840201b40b293171b1211ec6c19157090204540378d57021e01c46b791431b0210446c5860b13a623a44da82c79a7a26e43ab87551b1e19644d686010cf1089e02482851ad908060b280e1019e120c24282c701da08049898f21219237f2100c2c701e603b40b2848308fe08047788eed044e37c2100c0e1019e41f40b28483261e0b1c0768dfb068a04540378e7d021e01c47668d0d007a037c06782851d6e08143b89121063a02cc16590db04011dc606780290032117c05c84fb0c6a0acc3dc87eb04510d16014801909922352163c115007a01e40b284850906045401e80e101be033c038806f00c6009c3c8879d058e4c4c7688e811e4218640878513095a12f42638f1d1bfa109c04f88d705660ac477542c78f1e1eec3c8816509060454038806f068a4c5c73e8ecd021e450c78082c70ee2182c2088f1e8ee304540b2848300de39f4087835520361e7401e802900321ed422e85410aa61dc409e47b5895a13042618dfb013a1dc60ce82010c4b103c94042c7822a0594241806f1cfa043c0388ecd0f22406c3c7803d00c600a400c8f1b011e109c3b888d71d6e3ba484b86430a82154c22f813d033a0b1c267441183a215740b3434582ca120c23f8f090c32059423f848325763c220b2c0e1019e)) (q (ReplayFast.packedGroup 6 0xcbc1f383a6972f1a6c5cb51b98b4e14bc03091a180ba15627fdcffb030246828dbc6e5065e1c243715195a32a0ac28d5c32f075d467618283fc9fff16dc7ff41b7836e0b528cdc1390a8d46563168e0e962b025c24888b1117621c4416916b07f2060458a519380c211828c6c8cb0e8b1a9c37b8744a2e30c844548ff69667099c599516f82723a8a593c0e7006a0ac257fcaff164e058c500515780620ac28aac0fb0169284e09b8a12a2a71b3c368866ea093066c82483aaa29315746e148f387be23ca8a3d2410a99450e43d8840a2831c241c48376a26b11b43409134a273065c1f7859d0db21d7289ac71f116e223c32e513186421bfc3c24c458c9a191c22b919a96372c6c89886a1188944c634e8b1b96361a6458e4c37876e16a4851849d0326240c2ce86dd0dc23ebc1d4864b05f2115c1588c37004e47ca88fc6df1f5d446619791158e260dea4f0c13913c12b4654286a115a140f681e8f5695071a6434e8a82986f02a461b511188d623aa575c46b15d5442604c81aaa207490495b4b7783020692575c38711d52ba65748aeb0d422dda87ec38b0e612ba634c869d15d143ce3818758a1d30c8419d49038b560edc48150e5886a4a3258cc69b0d3a2c62572c3b11c59258e34e869b15c924ae495893712c60edc0c98c3782a6071258ac3c51f992c4e5898b14985f0ec419783d907512cce38988ea962b2ccc350869f16292cce59986a3185d2cf659e86a3186d2c4e34d86990d3a2c4a495c031006624aa5aecaeb0d462d7286fc13b1d45307e34d8699183d3a8e9218ea28f130f2c3c450c9a19231dc34f8c2aa1931a6c34c8c28a18310dc31950a38a7a06642ce509f8db6261284dc4eb0949425e04c82d69fdb0fac387875c8a973fb42a54fe78b7e3f9a848c7110cdd41de19791ea96b72d6c5bb869f16b92d6e34d869916b541468319066919b4144466506d84760b3a824c19b220523ce479875ca07b0c84831501f886a04a47c984aaa013273434c89c0a00b1c34371500389d614627fcc315010a0a62702c3bb1c093f66736871e9faf050401b4e6f9cde3d8a724cc9b18de39246304fbd9ff21c827dbc4ab09d6134a4aac097006e05344aa4fad81ca0fd23a5c4f30e964a342554f8d8b6611548c94f53870e0dd2797c3bb1c593cb62ac8f2b8236053278ecc170d32303a6f9cdf319313bee3b18d6c9df30f2c9064ef79836325c33f8c8c9deb03940b74ef3806600840a94eeb8d323232773cf5717853b5e1e180b31af100a60148ed69dc31b948fc4edf8a6e00da76ed06d0e3d3b6e09c90689db31bec1e587469daf03842554ed5886e12aa3b0c3eb0ec13b0e2db88b111722174443918c9d7b1d9493f48ff8c461bc447f47618e1e1d8210dc21b041a191a75dc6ef22e239a275cc3791d4b0774090819a9d471c7c750c8b1101a21746aa4e918d96151a747c1090a313a3683187209d1745bc0d247898f123f7a6b8c3df1ae13a1e21d854a9afb1a346be4e85a32a39a21a0c687068135e618a8d789d071a9c60a4e798d4e31ea73ac6a7189527be09d813913dd39ce21a80330dca1c1c2b8928f065e05ba737c6a716f939b64e288b09cd314849384e67806e0cdc730c5390dc539362908e4d22d539769388e4d9fae1512724c5c51a79277e09d813913bd391e07b909095270ff4549871c9bd3147c6f44bcf8d322f3a440cfd51101390609b90689c7f400c2a64e3986320b5a6b8c7671ae138b637291d29c47038c0ff4e1d8c461a9c34b4e0f841a192a702c31505ad380e06f80369bd304ec6f44dfd8d12191a6f9c699191537a637990049bcb0184269435986b23d5a6e9c8131fbd374622b8da3848e192a6cbce311c7a1d0c71c4d959f8e0cf26c8c1d501d135fe7e38fde9afb08ec3264d7b8476191a6bcc23b05ad35d609d81a51fb615326aecd5d15b535ce6b38be69ae31d7c3ae870b118935b6381875c9acf1a645ef4d6583aa07f26b1c31705ad357634c8ad29ab31a646234d5796fa1a9c5c24d559fda151a6a9c8b30fbd35465bc86991701350e07a90de8f470b7c3d14d3b847a43a23bfc1cb0efd34d607a92b49a6737cc6f24d3180d24892694c0f522a9344e0e8915299b3139c8a346b989f21ae2651c10721f90df6022837c88d312142344ca1839a4a52608c6e924f919f633e921e981703c487949d385e648724e4c1db245526e608990768b23149c2c849b5876e46da453c0f12229228e26f88a685cf0b9c45148a180d62282483c5ab120d23be2d388ee8833078420c454983c215224d8c5b7260526b60eb8170932f0f2c7f1499583ce426a4c7c5ab233926261c691aa912b03b444a498587623eb2472c76711c9238e19488e292f70efc932497983c245224b8c7631fb1258e48089370171257e25384a50a5e25562178558926f007c010892b8562039c252491f8cb21dca483c1930b3d240e0c9859d0dc20eb2480c0d301aa0ac401a84a491f713d417d80e891ef3f2419e48f38db60e9a477c1930b9123ae197837691cf1a2c4b648e587c24a6a471c3b3074d237e386910891b703ec84f48d98dbe19d246bc0f30ee52356370837a8c1f101c30748d186520ecc1d448c589e60bec35d47739a861dca45fc209251522f62f08156910b1d943ae47ff80ba05523f5c77119121a7c61a47718d361a6461846b98906) (q (ReplayFast.packedGroup 6 0x48c41588e0f043148c61f5832f074e473407382fb0ec215b42f7522d85de0ac28cac52d23293f363b383df1f9a0eac90ec2fb0eb5380e0c983b7165e127c3a687532462380c7e651d1887200da8e6c32f07d61c3c916837ea32b1b841d383a903c2465407385eea3970e9c7e186e2a0a31d9c1ef875c9c1f1b8436e83eb1c1e0e9a157cfef055e14bc2da81930b4223bc278911f0ab20edc9238c930bea15ac824812d0aea2cf490c831f20a1230e90c86df093e191401b867b01be419c7e688af078a230a88fc453218f10bc25250518dde4172824c6e7066a18b437142af855e3fbe64d869d16810abe1578ec388a62c5e943869b0d3a2c5a248c4ff182d0abe75182af167a124459fcc6f0d3a2ca2248c5b50dce0edc39f8d75028e24d42de8490967b326434e8b3e96332c6459e449191d239748e642af9d4612442da83b70dce1c6439f876f1d860abc7ebd2870d36309a157c5b5055e1342773c69d15f9268638982670c521a2433842af815e02444d082af1cba41445d84ec38b6a0edc2de86ef0e3e22c4457880d10e23d743a483c5164e162c0c083a90dc21b7c94c4b278a3a1b2c5934ea395d631f2742c3c51cd34b4c3a34e5d8b6a1b74316862b1fae15626e9c645223e1932157c0910b6a30bc50481b5232a15641578f549aeb156439491d089230edc04b849109e210642f98c9381c6079c7e6449186721242597c6e7252d2c5676c83cb25a5124624888ef19262c546159284962b324c5a08c93092223bc2da83b70dce2cfc8638b1515fa2cbc9424c938d3a1242615c5b5076e1b9c2298b2d0e7e1ca43224b279fde156258aca09162a129c59384a8965f4144596c6dd24152c562298029185e28240c7919501a6039c15784ab086a146490e4aeb8d3a2cba523c709065e0edc1d383a908d6062c0c7928a926f0f64504871515d5232e34592688e970cbc1f583a889830cbc1f583a689233924596874b1196124421d8c4f148e2c543b1854d1fda21946e98bc289234a1c465874b08762cb424884c118fa313c64d8c2b148e2b6c6ba8fe70302055c63048cb8e9610bc59688cb18fa324c2548903126e1172649c42f0dce130c94b8c370ec612ac2798761189e31bc64c8ee70a423b0a465c74b085e10ec5968491119630dc63e8c2b989e326c63785211cb924ae41383fc919712a42d5892b12051d2e596874b119641246278b1595b6437c64c48cba50e232c3a58b2d0b522c5464c8ae503f52c566278a471d45232e3a58b2d092231f464d8c4f148e3a14637474b965a0edc465874b0b56064c615859c8e974a1c1db86e70b6e1cfc62790490dce32646378b15095610d421b86450c9619ec10f8e8d063e0c843a5876117852c564798be71676039c279876117863b9c4588b15101a0af487448cb965a232c63fc5ab120630dc49548cb965a31fc9438c7d076e1b9c2db873f189e232c3b58c989197326c3b78341076e12446378be7192216f473486f710ea232c3a48997078a2f0c197870907520e9c0c5818f08d646541bf80e702e239cc2554c7f965a31f42488c4f18de3aec64d4c2b8dba1b847d7864a965b39246498b2d18fe169c29788ef0b3a06048248adb193215640968c2aa2db1a344b64b2d965a3922888ca0907b24442796c135067d2cb65968c7f88a64a1a596cc9b192614bc2d38559025a23bc2ce916d165a060464c8c7f0aea1f94630888b235931fe0d28ada965b169c2978c7f165a114c79691b9239545b67248c9311de169c851928718fa169c29784530ab2326c377814d2372015c32684d30cf613e4100871c9927324c8b68e48a5432034434516da2da114c94ac42f095145b68b68c9920930d04824516d98fa31bc2488c9919360d042ba85bd1922305c63086f708da149c7a6855f21e721ac43950638ec643ca824c7630e0635b43ac83ed22d9324e6498e489ae332243418c1691e70ec46b8876711e5392664486a11675324e8248e49094e12a40728033086a10dc21783b10c96191410f867b05120a1434492990b6a42dc0cd83df1f5e0c7c83190670e3a1bc46494e498b66114c1d88e490ab204b494a920b8b66114c2ac80290dbe18b421b92190956046c07284eb243a066a724c6e90b664a043b3845307621b7437085310a5a1914255867b01ce46541d383c51c91412690584a70952039c07284f3006a00cc21a8437085e0ac494c87350e7a16d4325904903361d6436d8faea52b192c94a8644a41716cc229920b095610d421b92998ab2192c322812d252b087c33d8fbd9f7a0cfa905c4530b6613ac269849b01aa00a43748097252a1564096805724164a6405a8141036a48c401b529588a616cc27584d30052025c36e864b00b208c47aa528d80ae02d2828c32108a6468c322821f0cf64142745c67b0c892b460b7857094d322c44068ad114d21a846cacafb1d6227ea534cbb71d6229a2615c1a51d1636543ef4b2d98561a8c5964b058d422c126a9cd5303494a2e0b8837ea4ff0f2c830527d826a1e22938c2770ce5499638986310dc548b623583a6a44b16cc057921f88aa134a90ec5b3012e3e3401b842f09a606d42ac5219875a0ea417c82b08bf713fc2fd5213865e304247bc321026a23dc0d4520d8c5a08c43234d958d8a3652905c6d70dda468c903c71f043e39b28fcc7110dc5474e0b18e7aa393) (ReplayFast.packedGroup 6 0xc0417e8672a1e714dc8f54bdd8d3a2f7259dc6a10d322cea7ebc82f0f3513ee16d84fa9fa31bd48b845458e02058c2a2858a9f830cf495085609f271be429385c5240a1d2273cce7919053d861908139067939268eb874891970e4c465402980522cd6724869d0d322cd2751d1d90bf93a1e2de85bf18b1374e4cb8fe121d1293e2de85bf149d35d624f8fcc986f20343e3472b8ec625c427a8d6c8a8b43cc2b0453f806a14fa157c5b5032648fa06fc12d0a99037609c9146805300a40c982af01be4acc61b80dd01bf2c5c0148193076e0ca47d78f952432009c2a28b2f01be1cac59e4c939ec21c7a014c029162e2cbc3b192b298ff1bcc8b94c2b8a420d3c325812d1d0d037606e89629843039c17d89fa95d713d42f749fb8ece237c2f7875e91d304940b9451781ca145a463d0f31e99151638c92b2870b13c4253402980524aca10dc5370dc5037e1db8329258e063c5688c93232a1914323844f1ed500a634680dd13f6231c2db928f246e00a422780df15d60abc95a88c70b6e48dc014843b167e14842a2885b1faa3fbc2de923511d2060495d40df84360edc19488e3075a077c0c78c211f2a31141c2802701bd308611a8c7f1ed5231e06e896313f60abc2be83b706522b4415788c70316063c6498f93184230ac0138c7fa586037a615c45d1ed61922610c5371841037e1db8329192600dc6ba80df07ea238a610c6e70e0e3e4c3714ad1828a09241a749fb81ba0abc3b58b2f12c61dac1c783358e621c1c2be40dd86724acc06e876b15a1037615780dd066a16ac0c988bd0af927d602d81c48adf149c2dd8fc0866b4acc06e82af0dce15bc3b18b2f066a3f5c5888af50d361a74190924513e90cd606e92b3055e1b9c2b78763165e2bd41908b111fae0cd43518b0d087e233c4328813067a04e44fd4335864228f409c9241184214842a381391479037695982af076e4b8406e85ab032631fc2dc88e925760cd206ed2e11856037458b48c79fa248647d7801f006a117432440dd918e4b84751918d055e4a3c6e980dca31b231c9708ea3055e0edc19792c71ba706048c64029a51e16dc01491950c89231e9708ea3118e4aca615cb1725661c1431485b7251e191491b8c2a918f473c58b82af251e03740c092b51fde2cfc2de9235118e469a06ec3b71ba64aec22780dca39f2c5c1db832f258e06049478c93055e4ad47f78b3f0b7a48d44748873232a217c322843b119d47361d691cf0751463695a8fef167e1a7491a85bd167221d48c651a79786265c5f351038d1a49da523c139220515be3b183b7065e0fac8e684c11fda25c45238fc30ade401219acfd1234d037606e80df07ea0cd2970c68d256530de61b85b911d21a3495dc5b7076e374c22b923725754b7e17783a69d1b0f7c74651c589e2129263fc1930b5631fc2cf51a7a38a469c2d052db827249227dcc2610ce92e6e106922c96bb16e43ae48c38e1a4142430c5891186163a428c85110c12bd657a86a30d362bea57acb9b0d3a2bd258ecfb90e3d2c4658886a30d362c72588cc210d3a2c424b1c96316b902e60e280fb01714b4e00f803508b94b2e02a8298a58f3f447d78646a3d31b9c31491e89d77124c75d52358a4248d28cac62d0c564652960c5e1131d30ae2278c2aa5770edc7e886450c8e113c7d89194a573113c3254c2b8d124b046158646a56b313c34e8b1ea5670abc2c1528f8b6e008405784571f6d3e4e0c7818b0326024c316862b1f264ad48ca4fd18dbe18b490c4335876e0ea41d58023066a35d261bcc37120d3b0e27885f49cbb12ac26740238126008c94c421b843635d2707cfcd074d380e2df8fd09aeb4acc8ca4c93812600b490c4c2b846246525b8c1091ffd00a60678028965b1bbc37a86f1178103860b88374805303840148519099515ae31682310c950abe761856b055e1d8c568cb2f162d254627884f320c50abe2da856b1c060abc58b48c383024a3a157c56b1c1e0edc2c088c3165a0aba461d1b302821c3429685b51f761344054851901ca17a456842afa3460abc7a8456b855e16d41db8b710a5e491c47781930ab216e42d08c930282051c0a484f10bea15d42b5904911862c5a4a7c6750cde099435e48c3a432127c7e689511186253a5b8cb71162e16d45978c2b1aea3eec26881470152146439480e11cba19125b8cb170b6a16042968559165e1dbc80581ef09a2134c7db849b0a312bae5758b70a56b17cc99052b381be0ac2953c3b7250a07641d4529987520eac04a8fcca51f16e484f528b812602541d5528789ea3e0a934c52d2009482e06680d703fd46561db8fcd006e063c90c42af9d860aba7e6c335066e00da3a6c09301220712157c5b5055e1d34701c52f248e23bc0c985590b4205040a38e03162d1d363a68b169d1b0eac1d480950db63f323a6d269055e0edc597874d0ec61d4c8ca8e8d0b0139762da862b1cba02447db4e8d8b6a156482483b71d1a06d49454e8d8dce13447db920b251e468c322831f1d1949a69348b169deb129c77a8570a13f427c82852698b6a49a42ac8141055e383c1db8b2f0ec616043869049250e4a2e90c831f0dbe468c3228e8d843e19ec7468b3ca50f062c5685285838a03ec0ff5269962e0abc2968b2f0ec616027dbcfb709a148c607f85189c1f0edc373832f07d61c3c3a583a70316))))) (q (q (q (ReplayFast.packedGroup 6 0x4e52a0ec7110e924f5c01b491f89ce247aa0dc0ed00f950661a286bb09ea1d72a0bc76707ca1d721aec81710d60d74968c6cb0ac549be968926e891f011415d848f06f95056018814c82cf044c0b354139cb6120c72950c7897a431aa08c5850335503e1748888a81b00ec03d540b8d32305a863c4eb218d501600e9404a81307940ba54078c824f72a02c03308bd4bd63b685ad25e9500e16d830aa80312f428a53ff8202075c0ff53fd8c521a1c323528583ae4a129b1c12126c54fee0288fa4a7f301440a953f7820207fa9fac17502e603449f9c01d010921fe32992a90fee21fc34253f1a2ce11cc9f7c00f116b005445a46ad8d3a1ab29f6c42f238937f63148dfca7d7019c034835ea7d342bc14a53e78b4a17542ce53e583c605d29f1c139259d4f861d8859d0b4213c421783dd25314f7e26b8506a40f481c32653dd80c2092a88ec391047e4f6c1a48737223a191a9edc6df0c8d4f6609b854ca7af18bc33a53d5829247829e9c6dd0b3a168421b91c4a7a313c425153cd87724f329e7c3b9047e4f327f8c3811fe14f361c0911aa02303dc26d9010a79701844104fb59f6a3faa9e4c6590ca63c5a46bc2dd11ad4f1e1558028a05b0754049810920594f160fc81f70b5e448279dc1c11e754f0e07b8506a11301948445373830a4dcc03d53c1895e11229dfc09505ee03a29dec4df084e11c22a4c1210a9143b60e890ec8b93169c2e453bb8ece4ee61de93b78dd244ba5aec3c516b94ed6079807c9fa71be47e99060a2ef1b6c36c8193233e0edc8bb425184a2197a9d9c19327630edc1d453af8e321602800c3c520013ff619093909e6f147c2af497588fe3cda00cc01912e9146e28d8ffca75b04ec2a653ab8dbe1b5c1bd53a99ade19646c253a78b4e1cfa8f8d1f100f94e963c5864aa7470bec10c92ae8f0308143c080f89af30eec6bc4d3589b234d279cc5b91e714c76059931ca5e316ac9784ad187822b421bec0ef06f935b63b18d6ca4b3169492c53178b564c5a411c3b310454b9e08c89aca3bb01a4973502780ce409a81fc3bd23b924ae32c84e3207e096218cc489008201ea15fc2bf058224aa188c319062203a29d0c05f1f66053a6b6c7030eb20c046b6539f80a202128eac3bf23a94e7638586b50eb54e6e1df873ea733017c22e5397865a0d2a7fbc6f31fed4e560849058a7271d6c17d91d90756049c0cd5391826a41729c7c49d0b354e3617a921487cb0f941f180e8a717326434d8c389c73029c71c53898122025c26853878126025c2d0538582d60dea9c1c37904de0dfa9c0d3411cc14dfe36c86db02554406229864480470edc049809501ae03648808022a6fb18a438982670ce94dee31584510c891e8e07787a2a63716ac98d53798c9a191c315845ca6ef18b4118825f066208729bac25f04394dce3e887908cdb19b4371531ba63616848a681e101d14a9e7e692a6a67b116499e52a78b6a4a9c01b53718c5a08cc323536f823e07129b6c0d31c454dae02f8152a6d300dc0c792988a6f14dc21c421b8e2a086a2c5c5bd0b153dae1248f6aa4b317440ab4ee588a6134a771c4510a621562756c093012a0eb2755cee324b23aaa6f6cefd1e161d0c7874d339a663b946f682bb1d59208604b8820a6cf079c1d445f589da17d29b2c6d90ce94c5e0c89316a4f714d493d50b9a172167a28bc0d10a2d4d8e0ee8170a6c301843224c0b808e302a411c3290695208621780368d5f1abc4118820a6bf043c0b34f3989c23ce29aec37b06ee4d6e0f18170a5c31b8436f92e08bef03442fb4f6b87823daa9accec30b4106260c481d7025546a637d91a8a6af0c9c93d5355893e132a7d5cfab06e94d3e8e285a0831b06342ce52a78282063c9534f6b9ed64d149a753538e264d04371535185e219c29a7c13f06954d361bd8f47824a1b8a7a0cf411b523d1a9a5c481091a3612730c7151cc14d2632386df0c5618b41a79347827e00da9a2c32b065a00da99ec3c108a24cf29a0c33126814d0e06980d50d814d061998036a67f13b42894c938dde324a3c6c6ef0f193ca60348f28a67b052499c533b89fe180a99cd273069e0cac01b53379e461d0c780533582920d42999c7150a720ccc37153318166494a527ca4f14b217145284a5f94be295e2dd8a56a65f05b48d8532d983613fc61d532b902e2322994c70926494c9e08e811f0dc53f9e09c8fe6a64b0ccc1bb532183b617d298ec5b709a14c6e2d5859aa62f14f42ce531396be13fc5aa43dd87b60f72988c53b09494c3e7c3915d09363e3a6bac6e11f1a064c6ba5303971628940b18bd6a5fb1bbc3798c62a5f71bbc37a8bc6a5e3064c2d052e381a603441fa4d758dc2491c6ba85a0a5c310e47e652c7853a1d4414b52c38cfe32522b0c6f90ac14aee596871aa34b1db48d252b3a2e60d22950c3cb07f149062ea919e931f17444c7523f84e60dea91ac3cb243b233476c45458a4e15122fbc0d50bed0fbe1db83ef03160ea290cd209005148162d88ee0a3b30fb490e83a6a39f143c28680e89f270f2c7c94ef5870a3bd27dcc7110dc6149631785248e9318c47dc45619f9e3d7429385c50ac21d240ac92e2a34f064c1d451958b8a162a7fdc44d0ab121b637c8163132e21b42b0458b916222bc4388f5d1ff6162a8c6c3b70326263c2f191cca2e708bc11e8036a2e3) (ReplayFast.packedGroup 6 0x142e26a80f7212636fc2798dc70b82142a8a1c1012406349ca4c803f2941406601f89ce82ef05dc6d5487b9532196442090172551215621384df277a11cc42a8dc70cb209fc6d848558ab6215480c8dab03ae21ea80cc55b020215746e190cf0c1642fc7c1857d0b6a46f243dc10102e24d8c0ba9283003a36b41a982f506020bec17f8f6f1b6a36e46d98db11b8203dc104901890ab156c07284f51b8615746d581710d0b00747bf404d8846526426c8d2b23ce527c31b8db501ee450c32a8db105fe0134238868509e636fc9ef885527811a16080806d216603a46d581db2291013631b804d084620ec41893c11b7e210c3cc884110f65264a508d2723ce527c2798db5292e1a12a50c0f500f9525e3288dc70caa36c417f807110861e648208d2b09b201ac07b9151292e349c08080e9038e076482182df1b71450e8a18472a3cf433c6dd84231b8e1ab46da828323cd527e1468db6a93b03dc285549b8caa0952a4cc48308f6349c8678dbaa92f193c0478dbf011a36cc35688c51b8d202615a83088d630d9c6db45c18906139c44c909308ee20246df85c10d62370a8f3c6511b7651c423e91e72287450c342549586c636da72cc08d1cb1211e44f8846a9270054031489f81ee0bac241891e9123023404588539b660e8c6d648479a4e1d3e1438db68a931d5c4e44419997243d46dc81cb039e36b46d5854903e24a5c3a784188d631364358889f108e410442984732786108425691c48d63071c17080f709b21ac43a0889108e6410442b93c30a1612b42fc91c5083200cc6d681cb039236e46d5836f02dd22460e38cb9084247147c785a90b2e36b40e581c91b7236ac17e862506de0fd2404c4231b76001c00784d901ee0b8486790891a4d1ab617080f710120c2432884d91122227c356489185c203dc40483090ca2120444886a10d092026328848105c203dc26c880510022024820884710b2479c23b86b12786142c21084270b7e12b46df91c51b8533666da82e101ee120c48f8db119b252461378db699b336d4a488dc509060b8426c80f71b5e00fc03e878f0f32211c42c8cd90d364f0aa48c2e101ee120c48f8db1291f09f46db4e65838e431409081751b5a07346e7c56d1b85372e0318dbc95cf0a4c6db4a998cb2108c27384788ccf182c2b846638cce198a540c9db0d4227921aac355053d29f61da8a9893ef27dc15c82b51b9d27de6e582b71cc927c64f78a4c93b7276c4f88a81027229f24f8c135026e2b9a4edc9f713b604ec4f8418d8b560632a46c2df2111118e02d86e70dd2118a0aac05f02a9118e2178462a7bf12bc9ef4abf957e141aa45c6190b052af6009847095333e840ef83a69427279c55e8139152127be4f78a1315313f962908fe50b1142e62f990b901d15226082939ea90f120c23d8d9aa90b007c01a8460a90736942428f3ca90314b48fc547d829251f2a3fc267053951f61e085b50e9951ee11f8dfca2b3025c04a809307560ebc39e86e10b410246048809522b151e62d98453271149be2d890cca14b101c8524997a4de265a85cc0db01ae025c04990b8a8ef024404a873705a9386615c82b71c3151d636d86df0cdd51ce0bc8e30935319ec24289a8a49f036c06b92470af215d42f74d6b865e3ab2697c09501260cbc7d040d981b2033418e4d2b819a03646978d2b24760c72697c9c3012a024c33d8d7b0dbe3e82695c9c3249e24d24e8c9d11ad634ac15a8d2e9ad70adc15c8d6aa49f024404a924e91b31b6c46c54719b5e18dc6dd546f8b4a1682a36c09501260fac8d5546b8aae1182a34c27525ad519e3899466a477024404a8935077648ea8bcc3bb22f1519e13394658cea1b7c1bb51bf812a024c1da83aaa14b025404983b1075535de04a8093076646fa6b4c8a11a5b429465049d19a5a35a415d8d76938f274434c89c68f1716cc229878b2345487e05583b505aa0b5c156810b243e00daa31c3b528c20ab47075461806e066494c4d758dd2064c6ba86250751174e24e85d30b35368e22c8da2a8bf0b5407e80b6a8bb18b411991a2a8b7114c4d8931d09d6516c76a823b2345516e22989b121a223ba86cc5e121b104c619281310679516665b92f71a45339e0808750942b093414a4a038906339a4eeca03142a04ec4ee54578cf21a3aa2ac6e50dd215fa97bc4831a3d22360ce92ec8c77223497b86c90c75514e2cb8f82a8a303d40798d028ce3428433848038dea200c874544f80fe429e85393bc9f1734146758cc91f1633daa26c20528970b7412a5449996e0a24655461d89b218749de44638986118aa23c4c722bd51163109130a5db03c49de84b125d9510e0e7935e863303d418c5441841a4f2a561c6d50e763ab254bc683188d297e1c3837694832b0c09c8a96940f05bc018826a93c7281c4f1813b1481293e5278a5f14cd50fe389837ea87b075441e543b83b6075484f512f8dd20f0c8975439a64e00daa1bc76707760f848bc5435855a3e82878c01f21e150ce079907aa86304040fc5381a70200da9c6c4f5271943f638490fca6cf07849b34d5b80ca356aa17c3230679356e033806b1ab5500e0799402a85b1cbc8434027806a00b4013801f076e383a9d3c6e9274d50ae83190ff12e150a62de9304a84f16942d8819aa84b046c08f859ca84716d42ac54218706446aa0fc09505f6)) (q (ReplayFast.packedGroup 6 0x1af2060c02b004a013433680e901d603046dc82571b6201a40908dad01160494061810d00661d5c6e181cd1a5a36fc27080cb0faa3282336c66d018236e4026908d1b8221fc69380f31b6a102c81c466d818236e43368db706ca3992336c4d504ae36c403481211b5a022c061801d01961ebc82187d5202e41043368dc7106613ac6de8dc10cb2524c06a88990fe520ce0908dad0116030c26a82571b6201a406587d50cda371c821904101aa043400e8dbf1942370c2768dbd1b82196484987f3810a349a336c10d0cd903060908dad021a03043f987d5106619b627a84f30cd920ce3f987d5018221340908dad078a095c6d8812300623e643278dbd1066072c061810d00663964915c18709be478e2c290e3895636fa7ccc6bb018134b625584a50b5216723f9c123018204846d681cb0116030c12b8db100d2213406584d50fe60f1401886bb0c9e3944419484d804a00ac02680eb211a03a42778dc0818304846d681cb078a048c0868025005600c40268dc71a5a03ac84680e91b8213b42758dbd1b8636fc3a185870182213445188338ef636ca060d08d1b8213b46e184eb1b7e161c06087d5106606142e6819d0bf23e6a696cd2d1b8d22d645a84789a5b095c6d894ad024236b40e583c504ae36c409180c300621dec6d994ab1cb11dee95582b084af1ac412b447389ce251c6938cd9090609e43bd86511b89095e6de8cb9024a048c018826b0b82371c32781211b5a030c87182571a4e3e64273810d211a03cc6e08db509d613b413c8dbf1b86371421384851a5a11ca7ccc2571f32349a871ccb9024a048c018826b0b82371c012802b009a03a48718d27128e04146e050e38056009402680e901d60494091803104d604846d680c31f3140ae1398daea033485466c4f99997217046e384e70c9e022c02681750e221b8c3328dc5090a39943bd46c1809a43b40b48dc30ab648aa062cdbd04d609b4327927104f236bc69390191b89030e06180c51b8e0b84a54466d9b8632846df43738d8205a2062c0c305b2043401880c509de13d42798dc11b7a370c6df866d04d60d4ca4c83731b56157487686c19f324ef21b9c03101860b64336826b19720484092837306de36e49d194c08cdb03146de84f31b7e109c27a8dc309de370406180c9021a00cc00e8025005632e432786691b8a1204239883b0fa23f3465085c1025236b2062c02b05b200940618033003a32e47e680c50d761706335866c818b00cc0158025003a3f3406182d9021a00c402681250a7a04a429c8dab095636b46df80c50c9e36f41718d6921c6370a171d2ab08d60eba062c26b0d820fac95791aa818700940158db105d20b746dc8db513a636c41758dc709e636fc6de842709ea370c012902b1b820b8c6d982dd1b6a0ba46dc80c9018a030c0868033003a00ac7e683a3073236b465087d320821adc6d782050ef200fc693829123c61702815c2eb1b8e0134277902a8f830bac2ae86590f8153061728db2a97f193c44c8dbca0b30bd482c5271852249c2a5ecdb3011a0ad480754b9a02e22faa5bc8590a09423607a94b0809b36f402694b8914b11ec87d404da11a370426c94b71b6201340ea81db03b2349c6d68dc31b7203d42ae88a4a97719546de4ae795ce349aa5cc1d71b5552de0e3887f03aa076c0ec8d271b5a370c6dc808b1b6e09f413a826f1b8a36d46d780f305be00fc6de848509ca4222a5ac5191b8152ce07994b190fe349aa57c2e1061552b632c8dbca957139c6de54a9a94a36d2a53d48f1b89529613a8db6a93f03d48445471820e42ca4a3c27704fe36d43568dc490ff013412bc27b1b6d01366de804d1b86433c6dd887f1b622b9c6e28d2b020201b432a847d0846139423988412082405c42b8e511b660bec12b8dab03ae42cc9ca84f31b8236fca4f8db501ee4f7a12bcdb115ce371432a90cf1b7611f4211804d1b8613942398841202e39446d9883f1f2e21fc12b83571b6e36e4143828d03b236bc4a38db484af095c00890ec90ff433c6e38dbb15ce37146d88ce710fe11f46de487f9b5e51c443f541f851e36da4a3c2fb012a0404036941f1b822154074425b839e019c1ab8947208641343f8801104b5251e005800d128d3e8e07b82d905fa0be46d88db3108e36bc7288fa310114a4e16c82f105e636c46dc820906ae1f0612d87c12525528e6d5836f1b713d1e0918f46a92f05bc6d5520185b648020bbc55b0aba05da503c1d1039a281a730c2fd197200c409394970dc63984388826aa92f00c417e866b292a09aaa46c839292a3d3c6de864f0cd211dc2428dc4a78336dc1378dae8e9f1d3c6d752838906181c6e05227811a0b94821502b85ba0b8c6da902b1b6547be82291eea29336dc1b38daa809b433c6dd860b1b7a04047bb8dc10ea236bc0269148a3cf07940b851e3890245265738dc490ab081416e80f709ea13cc6e18dbf011e1364035949910aa210482090172086094c0e881cd06a6281e6d5914f1b59215621388550b8311cc32a8dc48a1752640358db501ee00fc03e878f1072408c2858db105ba081444f82531b8e0d4c27a84f31b8636fc91393bd03a207342ad8dab23c636b2285d4991b6a03dc01f807d0f3221643c7883909aa142c3278cd91b8e13d42798dc31b7e023c9de855b0aba36ac503936306de36b46dc81cb2919) (q (ReplayFast.packedGroup 6 0x34b2337cdbd296621343378db50f82371a202c3d11b6236f4012802b009a1d3c20280eb211a52cc6e08db520b20bc46e3866f0f83194413c8dc4880b36e42028dbd021a03046d5874f21da1f1442187bf07a236c40e8855d00c636b40938067018600c48269227001e36cc23c82f70c9e173c1358dc706f246bc3878743133910163a78dbd021a03046d590ed0f8a210c1e88db103a215740618275080a36d423894b3001e41323a7c3d11b6203046d581d11b7a15740618353294a36d46db94b304f609bc2028d271b5e00fc03e879919424224421864f2615101613e827b1b8a121469343d18f82371c3a78db500c636b46de80c11b5604340c783d105e636e41ab908b103643b21e8c74f1b6a041c6de87c11b8e19640608dab009a0f4433783571b7236dc20281f68f831d3c6da80c11b5607446de855d00c636b4061810d009a0bd442685cf209a0d5c6dc840b020e063c0fb45cf80c636b401985ce8f731964154474fa9660f460608dab03a236f42ae80631b5a030c01982a90cb219546e38dc507a2173e0478dbf09e6066425543d1818236ac06181d11b6e36f42ae80631b5a049c086904d06a60d5c3978db9080e0e5414484288553459c9f7847880c736f40608dab00ce030c04581c907a236c43dc8db50b9e52cc32780631b86157427287b1108622d2031c02b0f7236d41548025009a52cc3a780e91b7a018c0c1c4d92405018e0318dc7030636e43ab802b0f7236d41548025009a52cc3a780e9018236ac0e4808b0302019c061810d0066007483787d11f9a061c09585850a7217da0c1c7b91b6a0f446d880c11b560d5c0c147b980c6371c012802b009a0bd4426874f020e03a23a7c0631b8e03046d581c9011636f403380c309aa13cc27a84ef0f6236fc6e18dc110861d3a2e7c0631b8e03046d581c9011636f403380c31b6a52cc3dc87b11086173c27984f509de36fc6e18dc10e9f109c2ae949908e1173e6de80c11b5601340318dc71b6a0aa43a783d11b620d5c6dc87c11b861574015802501d252cc0e480c30116019c3dc87b110fa00cc9a187410b9e16142c390e28f8300ac01292a301d11ee60608dab07a236c43a783571b7236d415480631b8e36f4012802b009a135427280e92546370a3a7cdb5055236f4012802b009a439c6da81831b7252cc0318dc7018236ac0e4808b1b7a030c086904d0aba0b9e87a8dc283070aa4a5981831b7a0094015804d21cd0aa6a5980631b8e0f446d880c11b5607246de80c3021a00cc073830105f636e46d98357055248ac85d406387a236c40608dab039236f4061865909ce018c1738db52966344c1ab8f991b710b9e03180e71b7a0f446d88659018236ac0e4810d009a0bbc1798db31b72082494983570f82156c1738d131b861fbc84687d11b821ee40c340639b7a0f446d88659018236ac08680250056013403180eb211a03a46e084ed09d6370c6b48dbe80c736f427383d11b6219640608dab0392022c03380c30f5e1ec480b88431a26411c6da874f00c6349c00a800508f2058c8065047818236ac1e88db11b6e36f427381c90186022c03387af202e196414092a91b5d344e6de84e7018236ac0e480c301160f446d88659115919be6de80c11b560434012802b009a03ac84680e91b8213b42758dc31a2636fa1e8cdbd018236ac0868025005600c402683d10cde03ac84694b31b8236d417890a120b242b413584eb1b8e370c1a982791b7e37143288d128cdf19bc0608dab0392022c6de80c3208e371c6db827d04f6371469386512101411e04580c11b560724061806703020f4433780cb1f2e36f40868031009a0bfc135835306664134876812b0ab6370c29e84f50c1617ba337cdbd004a00ac02684e709b2371c6e082ff27290f4633794a6830736f40608dab0116072408680c3209a15746e180670f5e207c83787d107a2411c0c150bb9b7a03046d5808b03920434061904d0aba370c03387af103e41bc3e8910521a6411e0ce83f7217519be0c08dbd01820094015804d0cf619bc17f904721cf135426c920301d1411e06081810cf619bc17f884d0c9e03046d581c9011636f40618db704f64204693466fa6fe51d433786dd02553e6617982f91b6a36cca598e589b9703046d580250056013487f810b1b7242841ab8db09a5b0e8c6d94ca181863d3c6d9808d21111dfe3bf807c90674ed43bfc00504a519b6a528db085531f4c3f8820904af0d5c12940c18182095c6e382fb0602048409183ae84af095c3f780c10cda36d41788db105de36cc1048dca84af04846d680c10cda36d41778db305e236c4104825701ce030c0868033208e1f4415481870d2a478a336cdbd0cda36c443f8d2700ca04846d680c105fa36e417b8db32966095c069808b0186043402684e70f5e1dfc403819d10660fdc0fb4833a96652ba336d4b30cda370c27488328e9f52cc32c92ff0e9d20ce12b8069024236b404580c3208641043d79017009a36f432c8063115a00541a984790ab605d2336d4ab2966095c0908dad0116030c0268dbd0cb222b41a990e684af030407380d3024236b40618025005602fc0e681cb1b8636e47c4887f13a60bf46e38d271b6a36c46de891f113e4a0ca5a40c18182371c0158025009a19b407482571b62030c6de80eb10fe480c3f9d499123e349a060c0c10cda) (ReplayFast.packedGroup 6 0x40e41fb830a861b10140e89496800701c4061887f1a4e0134a478dc51a561234074830d1b7a1ab46e3841709ea13cc1358dc31b7e0d4c20291490aba0dcc9de800310861e64094430d9b8a36f432784d510fe349c24680c3296601343568dc709e636fc84988412082201c42b949d0bf207fc1fb9403061a36cc159846a87330b6c40440c3818636d2094c4832941030e094866d2976006433683991b8e21fc69382eb018636f427384850ee50e66695887f1a4e013406082f51b8203a484684d509e613d46de8dbf1b86424c04788412082405c4e7803f1b5e09b46d88d311ca236e46d9839907460e7c35b4177a0e6370a093cdbd1b62049c6d784191b8e227c35686c0824f0b74035908d09aa018c02688471b8e13cc27a8dbf1b86023c2139499024e4fc43d788892086195480b878f20823714238817706a61dfc3a7412780c601340e88dab10fe049c69393bd1082210c80b879907a21dfa20cc30501ce013442a850b1a4d105e6e384f51b86080c035908d09aa082c1098daf1b660ad427d8a07080b07440e994a287a30d4c0b742a7807e0b84a59891f00fa36c43c780710ff2013417082a7123e36cc9df8db085f323140478dbe84b70424277907c8253507c6e2412780c60134062c55b02e1030ea598db5211a37040268db7082e40e2060c10b20b1018e0198dbd00c636b406084d509ca137c2fb8dc281830094015804d07a2370c093825b1b8e13d40749203024e096c6e385cf07a2370c2028129018a36c46de80c11b56019c0618025005621fc9c694991a4e36d43d382f91082210c80b87991066057c04042f99b7a03146d894990056009412d8dc707a2370c9c68db510fe349c46b864f018236ac06180670252049c20285cf0f4e013427a80e900c636b401993bd1b7e165c20c84a284b7049c1e88dc3004a018c6d6825b1b6a42d46e08dbd018a36c420280c310fe1fca12dcdbd018a36c41e88dc3024e0094015887f2156349c44f8dc0824f04a40628db11b7a03046d580c3024e17bc24c8dc70cb2096c6dc82f305f236d46d98fa31ca237043fb884309c62a646df85f11b7517be0738129018a36c41e88dc31b7a03046d5810d017e4234a598dc11b6a372c17a82ef02d2371c6d987c30cb252e224cc129018a36c40608dab0186043418082fb1b7236cc0e783572151049e09480c51b620f446e180631b5a03046d580c3021a165c6df808f024e12646e383011b72073c84c4499824e018c6d683d11b86165c6df8585025203146d88dbd018236ac061865904b612646dc869505f236ca093c0e702520f446e180c11b56043405f908d296637046da8dcb05ea0bbc0b48dc71b661ef44248126825303146d883d11b8636f4026855b02524234a5984051b8236d407386071b960bd417785ef1b8e36cc32c88bf2632049a094cdbd018236ac2ad80c51b620f446e180631b5a00940158129039e36e443f860b0a92349c6e3866f2156370444f8db5242a102c952466f8c16034c07389c91f060f8c0c88d64825319bc0608dab018a36c409481630f8236e46de80670186410c8278755018a36c40318dad0186396469647558caa11b404086c195ce3712094c7c11b720f446e181290d82371c2e784f50eae41e43aa47c19b7a03046d580c51b62019c06183570d82371c2e79043209e1fc43aa865508da371407c877f0e9e36ba3aac0c3018a22b46d8474f8516349a360c0c51b6236f40618659115a19be1e88dc300c636b4019808f1b7e11ce278847282530f446e180631b5a00cc0738129011e17de6df84738b2e12aa094c0c51b6203046d580670186410c3f881291b8e0bec8098db2825336f4061865904b1049e0318dad1b7a16142cb88a31b7d031643f8d27018a0bc417e82ff1b8e039c06983d11b86018c6d68dbd009a42fc3058cd9032207fc6e08f7111be17ba062c3d11b86018c6d68129024e03046d580c3021a00940158031009a32e420280c508e6371c2e085cf09ea09ac0748353209a073c6dc87571cc206642fb44738cde1d3c6938dbd294a3362062c66f07a2370c20280631b5a36f40608dab0186156c06281610d82371c30587d11b7e023c23946c1818236ac062816102c60f446e1840500c636b409481271b7a019c061810d004a00ac018804d197217042e784f504d6222406580e90f1e3e5c36087570e1e4e0c8a18dae818b0314a58474f928e36f2062cdbd018236ac2ad866f07a2370c20280631b5a030c08680310f821d3c0e78db90c161f446df85491036035406281990bd903161e88dc30c16018c6d68129024e00c40268cb90eaa1b8c062826b11ca07fa062cdc71b7a19bc1e88dc3080a00c43328dc5292a1ab40628db49037156c6de85491b8e009401590188a9313d42a447d189e2514a3e0cdbd09060f446e180631b5a00cc026808f000236fc03d84f10b2e128c3cc85ef095a21643d8c5f90a091d3e03390270f6240d41a98843000e09ac32788988cdf0f446e18025005642ac6e04405804a00ac02680eb211a03a42768dc087a30f446d88405296652a2202c0631b5a1014337835300620f446d882fd04d632e409481270b820e8c6d9808d1b8e193c0608dab03a236f403380c3004a1ec423988431b8222848168dbe8cdf0f446d8840505fa03046d581d11b7a15740318dad01860434337904d011a)))) (q (q (ReplayFast.packedGroup 6 0x36c48a193c0800300046de8183000500060028db1000201346d5800301d621fc69380651b6e0d8c1378407020e36bc9718db5001a002c6e1800f072a418c6de91430aba1e3ca4694bc801f0ca4214400b800200146d8800310fe349c0838db706c6101c0059202801b21fc693804d1b5636dc1b18003080e041c90181d11b86002e4ca82a71b8d001643f8d27000a36bc102800301d60004005878f2046094c00787f9001a36d49008db304aa01346d58891074647740e48dac801f00146d7820500161e3c81182530002000c075887f1a4e01940af88911111002e00580058006033c43f8d2700c601c4901807d0f1e01bc6dd80050fee1fc4421800f011a023c6d994411b7d003e43f8d270006480c0758065208605dc6de848321de04a2002c003009a36ac038920300fa1e3c002825302be058c0628dbc800b21fc6938005001d01f6000887f1a4e01346d58071000603ac0329023112222240af81c92026214a038c00301d600346da807107ee1e4c03e4071801a36d4000804d1b56000c43f8d27112201c40e481d11b5a370c901807d0f1e408c6de889f1b8e26541a990131a5901f6001920301d621fc6938081293236f2038c00d1b6a01346d5800301d621fc69380651112410c8068f290f1e1fc4002808104aa11b46de400d820e000a000c00304b2000c075887f1a4e01940268dab1b72073c00090430fe222243c7800d1b620d5c98a8833041201d4007c1291b7900360268dab1b72073c43f8d2700ca000c075800111121e3c6db826f00170aa46d740019b7201346d58003019e018c046808f001a36cc6df80011b5e08349e58dbb00161e3c8118257292236c2005c00310fe349c0379202800301346d58db9000600046d8835701f2408c3c781268003000c005920310fe349c0468db3001e00040758f4f1b6e09f46e2848d00fa1e3c41c94be801736e40388db10186082c6dd8063011a36cc109808f1b7e000c06793cb1b5e022c6d6800b06a601346d582a90f1e1eec8c2855b1b7a43b46e182e78c161f42154c1270005082e001820b04b3041c6da420b8186023c6df808d1b66000c901800301d621fc693848904161e5c3cc880710b2141c18484ad05662402105c87f00de349a061c04d1b56073c00180eb10fe349c03288890f1e0824061806f1b7508269018002818701346d581cf10fe349c032800301d622243c780cf019a018c65c8db706c20da40618daf024f450c6de40c3841647ba038c353009a36ac6dc81cf000603ac43f8d272406041c6da8dbd09060b9c000800d203a4ed2026c003020e36f46da81271b620b74038855b009a1e3c41c9023018609641048255002a11d212cc0710ab601343c78839018636d40938db105ba408c0318dc109b211c400a825306a64312061c04d0f1e049c6d880710ab621fc69384831b8208242b680c31b850136031804d02de36d40938db100e2156c1a98dcf05ba21fc693800309ca480ca4c81291066001c89587f6818b000c075887f1a4e019415482091b82120c062412780c60134358816e818b1e9c00081288187139441c800310fe349c23b8483240501e632784768007000c6de407180c601340b8406f80821224a50400380c6013400180c70189000e031804d00f20d4ca4b812700f201c46dc887f1a4e030c0018db105ba01bc6e0820929661dcc02681d11b8636dc941930082bf0d4c031804d02be525a03cc12700de370443f8d27018652cc0018db105ba082412d8dc70ee611fc6dd807902ee24ac6df84eb280105de031804d0ab605841854079800636c40378dc1041221fc69380c305ba0964811878f0fee210c09394b300c6013403c800708f2156c0b88dab03a243446e1412780c60134062c177018a049a104c6590411049e17b84df09ca36fc0938dc285ef01bc6e080c3000636c416e94b30f720822093c06f1b8213b443f8d2705ee11fc941812685ef01bc6e080c3000636c416e887f1a4e52cc48f820882ef01bc6e081770413096c6e341778186000c6d88dab00de370416e94b309ce1ee42ae8f791b85049e6dd84bd0a2501be06180031b620b7443f8d272966013444f8127090613646e387730c9e05dc6d9809505f603a40378dab04120be4173c0651112410c84487a70f1e1fc4002808102c6094a104c1cf05ce36e20bbc0031b6221fc69380c305ba1364a5984830ee6193c44f8dc7024e018c17b8db9060208241738dab222e024c6d681cd02ed0b9e0e882e68413000c6d88209011a136443f8d270906030c16e94b300ca018c026888920861e9c3c787f10ab60204129816306150bde0018db10412023426c887f1a4e120c06182dd29660194031804d05ee410c3d387f10ab6094c1ab830b82e236aa17bc4d910fe349c24180c3000636c416e8063009a073c6d5807104a61fdc811878f276a001c0b8855b225501c60e78dab06a63992001c0c3060a21fc693800305fe371c0388dc1054f33646de407180060bdc6d982ff1b8e030ca59887f1a4e523c6e294911b5e1fec1cc8695100a36fc82790c722a236ea001c071009a000c6e0902f1b7e36f40018dc100e201341858dc309da4efc0748db304b6371c34a8d2b04b6371c6e284ed018621fc693851925060a9c815430b800637040618063009a096c6e3830d05c252cc43f8d2700ca4594400804d05c2) (ReplayFast.packedGroup 6 0x3b0c69d9420a04b16dc269501fa24e013a6b8cd71193136460498d90a03b40746fd80f71be1407607780f11de1378e15a8de2a0330ed416b4ddd8112023c6ee5017876a0e9a7f2c4931fc9404e7aa8558a01b086c9c04ffb8eca4e727fbc53d0a7600da55dcabb15b53fc6083840b06391ffe3ff81550c953fa634690fc9fc313248af4fb598f231742df8c8c9f57181c2884d81a8e636027d1c3bf24c139e673c8c7c894b13cc2524f5f914a456c89e48fb812a23ea5ffc0d101ca1462585c5bd0b762ffa579c6e9220d2b8e7ab8f5f1db101b60368051287129fe2f1815693e72c2c4f98af315c6139c53f4f999e4e4f247684f71861227ac09d8a0e9c8f13747234e199c320002794c75b271a1d72775c10b0a31214e4298c9c9dbf36d484e93bc9d870e0c8f04ea381663eda746c3f1273939c61be9031204939961fe8edd104e1b149674e638eba221c510c5b90bf91dfe3bf8a209cc3476c6274e519106209c72883fa9cb318a43254e5196ba17f2562caa9169e04d451349f18d362d7a4f7c9ef13e22b1409a8b6a96d305ac0954a4b81623dea520c23b0fd528461168239006d22ce1fd882710522034459918e93db27b45208137026a2da24f6ca4b13da04ec50842f785ee29e271cc7190b05373e3468d7a9aff35fc3ef4dcd9dd6326a6e5cbb90d322f0a6e3ca6b0d3229d26e2c2e905ca3afa12bc2dd040a201412b4dc395a62de462390df1915370629385c50abd2206084888087ab074c1ea465f8dee197a214c3330851095e17482569b7f1204a434dbd8dd25202306c1db0c1936ee26e93c29b730ef471c4db78dba4d925fbc0e317ed1e8e0e587a29b6b137c97c48a589b22292064c3bf019136ce0eb90389b6316cc7fd45d38b4a174a6d7c387286d084610894069b5b03b4a064dab8076506a6b4c71127ad34b6279908e804700bc01147558eca1d52693c5a7231513ee0dc84fa9a271a3488e4cd981fe511a1f6c3ed272532e61e0934899430edc9b44c378a6a4c6a610c3332699301637991348c1f07c43074c01a58246325fbc3e31841008e00d802296c716a49aa4b058dd64d5a573c3b11d19179e2f39138954b0cc49324a998b32407a522cbf7180a16fc6004a1387624a621aac3550539282e07d915e91a703ec4694a0780ba3fa20b3c1c902cd27de16e949a881b016c21784c308bd0f5617683d488031004206873e939f0bec8bd409b81de479404d48d58db223524cad2bd1e25251e2298d7c902f205c1ad492b850e193248fc5bf23ae49fa2cac6e10db241442ca898492030e1c360439f82c60e7a46bc5bd206519de382867704de4afa10ec269043922fe15683ac916b098c13386ba915b16bc86648a38e1e1d2c19783eb1d71228631491a281bf10ec06f489f84ce3d4a44cc6e71ec922462d79186910313bc02644998462126243fc3bb062a41b242ac2fd1e9e0e9a429cc950d4e3262427c5a9093e113c268484d89de1462402c7f1100a4092423cfab02dd210634c8b048cbf188c353865e9067178c0c6481b8aae1ac2404c05f28d51ab635689f71b99201e31491f89003041c0ff47fb849a0c1414b44e782c6139a3fcc05f0aae3ecc0a947f3a0e63bea3e0c29505fb0bf413547b98b5a3b823d7c3df0d831b0482847a789b2141a0bec06700ca05f23d0c56d26c51e5e0a3855723a11e4e2b694088eff04d409c8aa48ee70c2c3198fc5003e05323abc10727891d5638585db0e9f1acc3ac46c18ece107c9c6875a86d313c41b446b180be3bcc23046ad813227dc73182bb1ce11a5604c82b71d5519f6069910c8cdf00c401a92d3188a1182336c145027e149232bc05f21f1192634590fc8bef284c2fb81370276282a2fbca45026a2d8a05dc0fb017517c6385875c8bdf13848ff411f823e3b7a2e7c39123a916268c882450c9515261df82452671142e08d819a89f703ec276c057016d139e09a817b186e3f7a271c69b187513562de8ea2894717f444085888007000c25186830d023212251d2c3191512668c88648892b509c8664437886e12a2121c145048511d60a2800e88530f646178121070e0de220cd0e91fc23b6220bc3bf268a0d3a202c455068d0f4639a84d2873f1c840bd87cb11710d861b086ef18e50e661df91ba87030efc11b942086e70ee419393cd0702419420f4369885e12aa121c243001d0d8e1f085d886c31b0c633430d8bd64cba185c03300420532184c309026e04e454a4309958204d45b342f9812e13c490742f795be04d45c142db9cfa38dc0bc8d88855316ec63142a798ce3a1c639425983aa50c2129c6d90dc20de2105c76b25d6450413c841e841307540fc41c3877e0cb409f91ba830b16a40c1c6eb2735033e19780ce82ef3fac0afc527232904a61e09182819f0edc067412788763ed2067d19f019e4bc207cc32127c63fda067d3671d850326121814b069d031601b8f55089a508a061c0ff016902061db93b680fb1cf492d8351023a015c0e180b70b66053a038c23b1bf9018e26d81d311110136180921a801b043c1ab87808017136c07884b10b0e06143ec87d5109e1e8424a8007013900161dc8ff08007195c33e8c188003000400181071b6a0b7c6dc82db1b660b846e382dd1b6203240268dab10fe349c6de80050f1e52342ad855d0a92370a002c003020e36d46de800105ba)) (q (ReplayFast.packedGroup 6 0x4a4e695867b1bfa48341208036a50f19ec32652838c5618b4761524b99221a7459c44098c52492a1ffc3ff0811483e3148459241d49fe7618548a44f489c503c67b26f61b9c69586450dba1b5c5035271890a12046a452658282508a930d1670c8948ae08c814d00ba489e695867b0c9a191c8f8c45922cd42264ed869d141931162278644966319342278c4483fb035407281fc8abf1c3c1f985dd0eb911be34e8b30879f3d6c45d882d07f60f3c1e688b90f9622bc7e788b1101a1bc409a9391026205fc8158fd9285e1b2c01f91f1211211bc2e3855ea2fb45f4814521f8b4a1cfa90dc52d0ae120ce29a8832a42b1ba429786e2a41f1ba47aa917aa4070f9c1f480e8a4030ed416a4ec382963b0a8ffc32f11d643bc1714b1d8dde16f458e4a07940e15628f7c06125952fd63418c1a96b32d643418b7a96072fd43418c48946b29b43418a34908321045814eb98d32313a6e1c6c325f9009601285618d063c721bbc32f07b23ae461740258e32000c2b08377004a1c642b991ef1b8500962b08377004a15cc5bc8c4714d604e45148c8d0dde41a44c78c6a8ac315848ff50018b8a1bcc7ae8fcf260a19446e04561a3e629ac5ef856115a631747ad88bb105a0fec1e288b90f961c4c197826716660dfc1c1815916f204d40bd4ec3828600da2b0c7190006158438982671d8536de3b285d51fd915861338c8d18ba1c4c33d8f5b115e15846358db7233e40a42dc90008ac3323419785609d870cbc1db874b07d6354e9b1837e9a770fac8144377a3de354a012c71307820c9c695867b1d8600941c1942104ce34ec1bb837b1ad24d6a6a9cd5323ff1c640014d5396f247cc1338d531a5619ec53593af1ad245bc62386e90a5a2a943f58f8d22791ace35a86b301d147e67c68bdd828200da581cbdd160547ce1ec83871665354e8f78d529fd71f745bb92aa9aa72b4c5bc8d2b03f60ec461789010302323453581351aa63faa8f7c38116693ebe610935c9f4f16fc3c6466d871a208c1948fa7045e08f484986eb023e47bc7dc866d02863eba8f7c11f23f13ebe19483b11f4e0e3411e8faf104647b608d814ea1c702b422f509386520e348ea50318b6e438a0f3c193076e0ca4818909303ce47325fcca450b7a17145fc4fd382c63f4a8f2c31527d238120c1c5af0305478e230842f1f0d478619781e503c20b8c1bf4ea59d4a0dfa8eed12f005121be437858ea3af0e4c3d751d1a8321d6a8e7c70b0f5d46f62968fb8a3770c3c18b80e8a36b075c0ba51a781aa03940fb519d8bd203a28cac5871dbd1d3e38685e90e9d25d61de890092bf1d74943875a855f16d40c982af12ea257a24dc49b1dd54646874821f2319411e19490469ff70fc47fd4fc18e023f028c7d11706f546368ce8464a18f098495850138786431a14bc29b052e0154081808495d74d8c94249e1940a2782479c3df0ece4144575875a8b2b1654479859a92f325e40cd8337239512562ea84948033006480948fb803223ea6c8c0191b213fde00c8ff68f5f00643d7500d80324032503c019140d3ca600c8f28942300645084a138032284a440c01911011b0600c86c08f2f00643cb45498032152220bc019082d162600c858885f3006417c466f803219ba08fc019023d149600c85249f7300647dc466d803219b2817c019205d462e00c91eea30b00649e540c180320302026c0190099031600c80c4a3070064a31517b80324d4a8b9c01928c135d600c8d74a2cf00648c850b9803242e28b2c019243d399e00c8e66a2c70064a0b515b803250aa8a8c0192839383e00c8e0e8623006418843e580320f928a4c01927c140b600c902ca28700649c64ca1803232828a0c01925c130de00c8c369973006465c513d80324a9a410c01910413dae00c8f6a87bb00641ee513980324d12895c0192679449e00c91cea23b006499c511780324d02886c01922e53f3600c8fcca20f006494c4c45803231124aac01912a9159e00c8566a20b00648f949d38032274a87fc01922c507ae00c81eaa15700648554d3b803234ea7c4c0191f1142b600c90ac81d300640744037803200da7aac0191ea928a61f585d8940b04ec09b8a04888b111451450efa6c60de2876c5d527ce4c442cf48bd830222f2873cb0f0d3a305a871c019016626c498e902d038924063878900a1a7087c702490180320f844804fa3871a0c5411b8fa2a18f02cc16a4fa39f46412c14f453f806214fa85dcbf10d3e303a85ac0fd063942a63888580a13f04b4007509d876e46d284cc5d523d9424e1218902a11b00649594495a0a21b3c1d8909f0332065c24a50818afe1c340ab914f24f1126600c8498a0fb0ab42db80b320fa10c421a84d0a0fb00641db8ca1006e0e8c9b749038032240c8cf82ad1fed41e600c8145268d3d1e7a38170a0df16c48d250598846111a122c24505ad0d3e82c834e8253052409486e128453f060b183211f8141b62d391bca0530edc8145065a4de160a82cc6e10ab141362e89278a08f08dc09450358642291a819c763225d11961e18464817f02fc03d50318652469a7acc1490782508c370834a93eb017c4fa4f3f8a5e3d623d7c3b107be4a2c3d749758bca172235cc6b91b4e25d479f4dbf84e6515a35cc6b91b7e3682815cedd01e605fa813c79327ca3bea3e4c4530b661f22012c033004a) (q (ReplayFast.packedGroup 6 0x32245ef8c470ee22de2097c12f102a058c7ee835f040a0ba412a87ef0eea189c29487849fcb0c5458b42498e6e0b3a11ac69b179904a60a481292846092411a4fa3991232146468ae38d4e2b8a7abc5d51ea31d5475e86b503d5355e6ab8b809d171d9c71fcaf30fd5365e6e38d731aba372c37a8d75026e35666ac8c4e9aeb1c7c76e88b1060a1f7488482d6974f2e9c7aa4cb9984e1a6c6374c3380e22c5a5fac5d9230240ea5f7cc250d3631825d3c2ad218d2c2603887ea83c707940f1875c832b0ed4019801d1c1e441c155819501d12bee3788ba695f31b7493291668d07051411e822f0d0505161e0912906a2051489c4683878241e489c834a8cb7196c57c869915f5196e34e86a1176d03e638c8d2b0cf603e434180030cb62c2437a8bf526e235ec7b686df0c5610ec1cc812d1d8638fc5f9465b81f21c640018683004a34ac33d8681177e2fbc9b88d7b1eda1b7c315843b07323d5c0968ec31162196c6254ad19972191c36f8ad0974f1bcc37a8ba68d0703e433d8d750d063c746cb823b18661932207c3c3031e32840e28fa1014e186c20792a52209365e873868381f21a043418c851aea19ec5f7823b0c9a114c3e44d7581f219ec5fa8e8b1e3a365c5f9823b0c9a10ec7a88aaf1aea0c1418a8bc916121bd476e4d75878635d27a8cb0906423b6a745cbf501f219ec3418681190a2df411d864d08763a2a76dc13b228d3a2e0128bbf0dea312c38f88b110ba4ba45384d7588ca0b5c056937897eb439c5f7c68101f2492a584c025172103e65fa807101f23c7211ac2351ea926f64de8b090d362c324dec69d0d462fba07ccbf500e22fd407c89bd0b5a1a0c37480251aea36765ef8bb91df2049c6464d75804a2ee4361867b14d63e8c5bc8ffd03e62b4a6b8c5d51ae11b0e36192fa9ae30e844424bf597ea2c5a4bcc1e112f12fd633d80f9166a2e563149100937b26f4038867b137a03e45acc62922022c5a58ec45106563b0a4dec683004a2ee463c8b35163a2f7c15989bd13820f1a1e4d18d0fd50f1e7ab88bb105a22e444386f507f60f1c1e48edd0c06140c27e900e963b1a0c0128bb90dea19ec07c8b1d191a3e8c5bc876714d63ff48978ad2963b1a0c1dd802517721bd45358f571172221c8498b791ffa2b4c2da8b1d186235d48e08c6a963b13fc2fd8b1d0b7223bc6354b038dd246f24d4d0af053111a64d484691b26121c6ce4185a69636242428f1281f303e403881848ac31b9c45643e58bb207d41f24185830a087c07c80251ea2102681e8ee71785061620480f9804a1c640c28f1d0d0635c462e8c47177203e45ef8f571162217459a877116f208dc84f8ff481f33c7434180251772311c0c28c5d0cf62cd47d18b7901f229aa0c2c5611e3a1a0c0128b35188e2ee437a8b03046e1bac71c87650652003c096906918d614d42d281851d164012581cbb90dea2de453590df1db62b4c9608c6a8ee33d5c86f903d11762b4c10f882d231a1dc251ac1391fc915865fa8561146a2cd40128bb921263be45ef4a35a1b22c0c5ac8a35172a00947c78bba972b00943418b951f1f1bd47c750d98dde00942b090d897eb2fd464650d996f22ee46238f8f14d540060f980289f1f0c8492849738b5a049e3b29186804b049c1f581271f1e1d9495e80250e1e47443ad826305f625cc8d54f8f804a4eba4b9d36312e53d6e1e191889ad31c642bf434d81aa0c7205ed327029d009601292931ad202f41a68d969ad314b43738d2b0c5235a210dc03722ce086a503c9f1170102f60128a07252602f4619c4531eb61f266198c90817b0094949812706721c3c800823b162e19ec18385b30f924dec915921b0bc23e3c05e8fb6a0034a1c0124e8b8f1a2a3c86c4d69954a3a2c228920e940f35a4012478d8bc2452a093c78d024e009433d834d26fa365a1a6c383047e0d342ab823f250d1e3609380250f1a114c5038f5b8d024b0a503c78d024e4af4648900100491e369578127004a281c3408c1717fa306c3538fa70f1a301c2dc85c50b5a300c8369425244d281e95792fd1eb64af409380250cf632449038ad718661f262da867b0f9219340a08a06a55f3d6c093802525661a043788c17255e114c96552c3a596305a957c1270a5a0094695867b240e4abc55752b3a57a049c0128c9120023d6c95e8c970dde049c29680251a5619ec9038ad7255f508c0a0814722ce484a903c135240d3d6e95e8f5aa003114c6194f5b94e21a045184127804a4abc01281272566365e5be868116a90f3e34e8aec824f4b0c95e8345024e0ce49498c4b18aa261c4c58c4f1cea30fc7ad86811f4e22bc6218c930f1a40041e285b91882365c5e883cf20522b026cbc38703e605441848d96a58745bc0934fbf8b623efa093d2bd2526049c625868117e5049e53d92c30d022ff40938c16a5971a6c5f84127804a19ec34e8127161d4b0e62f80250cf6492c093c23b024e19327dfc76d1f7d4af601292b38cf64df2957c383047e3e52954c23f28414a4e01292a91ad24abc3408c1716aa0e0494952af96fa0e0492552a9804a4aa40128d690cf6193421d92af0d021bc4518871f116221749748bf2a55f312c8b78a70a55308ec953d2b522de4a8e53a869d13f9124e5af8b8109262dba949c69d161d35a6373867b0c52099c6b4933325254a661208231006d) (ReplayFast.packedGroup 6 0x3e8c53586610d4a0ca40b1824d1d260fbc0ba42af831206340938b5915f60abc4e580f90e3622bc62f8b7d154e29c2157c1290d3211ba0c4c18d024e2d6457d80f90e361c64157839517020d64096818924950abe59a8129847e04a20c6c18d179206340938b5915f603e438d8c17115e2054458880d15f63c7411d8129025e188c5188bfd16aa058c7ef91a92262516c0968c1b0a4e0abc601412f93962d4c517812f17f50b8e4e586c71699063638c80f916b22bec38d812705c60e7c2b18395115e3f3c5a7832110aa23fc28e8bd908da149c5138bdb02c615942dc818d262e05c473d485596b22bec07c871b024e0b8c1cf8563169e22bc4e586c794462a9c5ea4563846e04a46b3439f95f603e438d88af1f9e205438c8a2526062f5c5f1846d05d2158c2b283c50d8e16e489a86a50e862fa432d875e85c71c6409383c30b6a1ba417185811df2433453d42e3873e1c645ac812705c6411c1ca86230b6a2bec07c871b116e223c38c8855115211b460286612792516c34748a98c462db434c8a9108a6317242ac0f90e3622bc7e78bef08da058c2b185650a3a149c2dc869b233e309a1cfcb5914e20e7c5ac89cb01f22bec38d812705c6411c0978b7c8cb71d942c0412f9162203445790e9025e3f7a1cfcb5918bd0d3e16782d71e9e4fa2171c12716b22bec07c871b117620b4458880d0e32411c1ca8b8121d23f7c10f812d231a1f240c4cc6108da06240b18a74831322bc7e785630a3a39ec0b9817502460622093c34f171a2d6457d80f90e36049c5298719072a0d3c55188b1073e1a6c4068b4b177e188c32d8af50b66114c59388a9063e0c8c50f863515f603e438d88bb105a22e43e588b1101a1f744b3813507fa0f1419f817f060a123c10f807303420a540c082e2873f1c641ca8afb01f21c6c45c87cb116e223c458880d17022ef450e8ba9171e04d49c8846d067e2c240bf86c90cc2087c182807314290d3e38c858116b22bec07c871b116220340938a5313ce0d3c34e89f2869f16b41a78855024e294c5ac8afb01f21c6c458880d13ce03e438d869b073e492c3118a0f21b22a421cfc71b115e3f3c458880d1d6228f42298b7d16da11b40b1839f025a158c28e8346947b22c44068eb116bd279e5c08a8514d240f41ac821f025a1e2c3518a3c90ab1c642c085ad15062d6457d80f90e3622bc529885513ce188c5508453152a2a46458880d115e2c9c89849e793962a4456389e7154f40f409783589543049c58b4a8396b22bec07c871b115e21540938a8290ab1c6455688550b0127a68d1947913d1294e093834f047e286e49a8b17234627a6941878a90ab3f3c40a8aa713d22b54564816308da15942b182e90b721b1c1e283cb180a2b7435287650ebd0d3e59a81278e3216041a78a5316b22bec07c871b11721f2c4578fcf1b3a049c42a862317222e345a58aa31756287c4b2846d226a259c9c88135260e1aa484586ab02f640ac40f929090ab1c641ca823b1692286c5508b89026a1a6c9c8817f1cca2e6418f8073060a0ed4a2e88550529049e2d680f90e3622c440686e91eae0c8484e88ff024e3ac434d8b2721b3114c51f412795523be40938ae0a13b29c47dc8ad69eaf2d3c77c8127170936765c08ab5978629d47dc8ada947b28f47dc8ab4869f294c38c834f0b0103261df92730b12192c36f80c8869f08ec2d6834f0a93114422c85570a910d3e1df92730b12052c1a74a6f92f64dec9b8864d08b249fa529c6e90e3216042d68d9d0e322d643478f57072a3c746e5869901f22e041ac8a5314de11b478b4a6f95aa04d45374a53959204d45294f579b961c642c083bf0dd216b46ce8699219a2f9c77c8dcc86bf1b841af4dc1a49a3d5a0cac02b032935de1f491e08cdb35dc3364903a4ae240a337c6f91b8111d6016866e825311d40944a378db628da094d47d02513fc62d5909c9bbb0bcc7f8460d821218322afc7650abd31163158c449b63022c6ee45318a6236c23cbc5510f2d431e16e880484170e24105400d80d200327fec0cd22c91e0603487809c8f4e1c8a4470185c2391a1aec70106b90fb607183ec8cef1a1c33b454992f615227dcc6f51ff91a5618286948cdf007c337400b839a002a7b5c48d25ed383e8ac91728b1325ec2c44d95a37e460a5d3d28b1c1d05167b58144972b1a245ca422d8b6a0f0c8c680b3047208b40e2818f018904be024881506424fac0974b5996b235a2506c9e50d322832534c0f914d21c825accba7166a1a245ac4a859b2a2a125d3c7190b021ba42d6861b230d2e2e7868f1708f63c82584cb8106b23b745c54475a8fa44aa09fd0d9046e1bac38c8d770652003c5848ba7029211d4809813f20fa3ee42bf4d718156358a5d3d0d9046e2e9c849838100e235c26cbc0210162017c7db4d71877e365a5d3d0d9161208dc00783291aee0efc03886eb24e6052c5818ba70a4a1b8c3858237077e2bcc1c0800f0b6604b484986eb0e321dbc6e38d9d01f21a645e190c717cd28de3708d7127cd11062218441146d43ce85782d696132c2486cd47b1669431e4b383cb073e318a84fc3c1266941a619387130706099c1bd86eb02d643cc8864dbf8796259a3c2c3690ae11dc66df94748c4f3b0c8868350847b0ca437590f90cae08f4007435f86563b0c202913885d3058c9688fdc84ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e0078dca81230b7c808400f817203e437a80910e3622c440681e70386003c1108b81027e08d4116823da34e2fd2116c23d01f21bd438d88b110ba313c116851d0a8e29d409b8ada847b14b42b9822c846b03e46df8c9a845b03e437a871b117620b445c88871df20fec1e286eb18fa326c2fe832911c616e48028fc322d1003e0e181e7076a08b411b823501f21bd438d88bb105a003c1fe83fb060a0f1416b88d100ae47b211ac0b90ae6070c0fd422d8386024407c86f50e3622c44068b81044329d47588ada8387024405c8221038611bc59a823f0052313c07c86f50e3622c442e82348387088404880f90dea1c6c458880d01722e042378c4f1ec229d206fc1c30486003c06f85888443088411b822d0172024407c86f50e3622c442e8e39189e08d6007898f025a49246374221845a0ed40f3809101f21bd438d88bb105a22c44068719072a2e04874821f04421b9c038834f060a4a842c1926f18a23d8453b422181f21bd4048871b116220340f38b81117620b4110422da08e16d405c83b503ce024407c86f50e3622ec41688b1101a1c645c091911fbe04b42b9874d0fd644bc11e876e83cf02445f341299f8a4012048c6f5017203e4094871b11621f7404881e7045a1bd434e92b525462c5c5438ef91c8204dc7f78b3f034a16a445e422d812209520f3c22d03ce08fc50d809181f21bd438d822d03ce08fc05c83b505d222c4094809110ba04fc34d8ef909c638e411a84130c960a3c36f82450732015c0968589023649641e3924918e6158461343c78a5615847304235817208b40f3813f01f21bd438d88b110ba02441da812905d2138c71c8ef9087608d41e3852b27b229ea271c23f1af63db436f843b073204b42a68d7515810f1e09f8235078d0ba604880b9045a03e437a81e7047e04a471c871b116221745548a2717a2390409b8bdb0a9a174492c843b229e192c36b9278846b0ed411f86e717ea433406a8fe1048a0a3c7ca4091845a079c04883b5047e032422c84510aae44720f3c129045a02e40f380f90dea1c6c458880d09c603e437a871b1162203434e869b046a2bb20f3c1e701f21bd438d88b1101a04a4116823b076a0ba437a83c11fbe35d454a43c19ee20c2452442e981f208b409481e7017208ec1da86f50e3622c4406869b046a2a544f88d75025a46ca11acfdf025a46cc55b8135147d079e07c86f50e3622c44068129169e2b147ef4129817208b407c86f50e3622c442e823505d204fc0f383c1025208fc2958029001e263c096924918e62b8c63643c181f202e4116823505d204fc0f3823f00520efe29485d883cf04a411f86f50e3622c442e871901220efc0e183c10a563be40f383290486459c61541e783ce31ca174c0b905d203e437a871b1162203423784e28a5731545718c4a89c71a7495a92a31ec22bb2174c719072a08d407c86f50e3622ec41688af1eba22c4406822d017208ec03883b5069e0c14174852b23224a84271452b9aae3b645c242e98e320ed4373926f0b060ed4373926f241608f6386823c846b03e411680b9046a0ba412a45298c1e3e52174c129047e0f0437a871b1162217438c82e90a022f44294828f258a037c1a84529838604a41e08245015a162421d91c7119e44fc5ed45018252160a1dfc12907821b9c8324235846a095634e8b06846b08d45e88a271f1e2d3a11ac22d047644bca3b818908a608d211ec52d0312412422c8451227908b659a8d670d32095409f8fa304aa08dc09f822d0a8202e407c87190e1a3c74347858320762fd406a84ef001e08f49cf86b884ab1a64116854104a908b61168b350dea03e438d88bb105a359c09f87190d1e08dc1df83fd060a430c16b8f4f13510f1e5708ae315ad08b61168b1b045a02e442086991e3a2ba407c86f50e3622bc40a832127d615cc34e8931078e2caa237c573005108b607c86f50e3622ec41688b1101a08b45e7869916c243a47ef821f13ca463460f422d817208b41f7c57303f508b66b380b901f21bd438d88bb105a22c440686990fd615cc9058b791fbe04b411643c98bd646721d7d48908fe36321cfcf4f05290ba64bd8ad085c728144f08a8c817302e46b442af85e209aa128c1371ae9093e3bd83ae844343a410f83c8831b188c3558250824f0ab495840b981722e4405c818d0442049c6e58ee70c4616d438c83c3175630143538bc70cb64622110c0b91785063605c8b59177d062611d812f8b6a192c9d2856b0c56051c5ee40b98e322d64093818d0312088457d80f90e3604bc1278f1d0c4616d4458880d115e1ba405c8b54849f2bec07c871b116220345868b810d4240f47ef8c0d043e04b43c589bc825f04bc609422182523c720c4c18d024e16d45ac8afb01f21c6c4578189073e0abc17183ef08de188c38d88b7111e11b4330824f00d244d435488af1f9e20544228b4f144e25ac583913102c60ba481e8221152214ac29485650ef210ec2298d311e9614045e6446f9ace0e7a1f7c69d16010abe0948d66831311bc38c83ef03120abc311818d024e16d45ac8afb01f21c6c45788b1101a1ba41e780b99fbe44c4548812d0a3a1164229845100520edc3a680b91f9a063c8b386e3219a1c5a237c18d16690fbe0c482af024e2d6457d80f90e3622dc09486990c46223c57d80f90e321a3c62e846d180a) (ReplayFast.packedGroup 6 0xf2c429921c8d0751ec036800f09360e446f9466d8d422d02333c00f1be5195e1d383f50c5f0e9c0ef83ac8c4f1c442bf4589821644b496f831c8a930f2c64745378d5a05e44e8452ba41a0aba222ca2b088a28b2268c8211f0d128680184d089373e5411f832923aa2cd221cc0e71f59104e95289c88773315473a8c4e873f003c9c5438f84e206121c6c6fb0e8e205c464437ba90612346d48d9e86e7517c167435f809e0e7a157c29f055e0a6a03ec07d13f90d462d78ee0869b18542e8434b8e0a42a21a1c9f308710cae073834c864f040c16b423781c6034418e422fa29e435c1d4414b837213420a2d3590b3904fe61c869f191502f641984a1186d01f63508a6a80db01b403e83b9071a07d43a8808500a20d42036c38d00da3e5411b802880db14ac03e86eb24c6401c11f89890db61b7c195806d00a202f4228864a80fb0ee4375807d027e16c43b6873e827f04fc1c7871500fa0e349ea86eb000a160c3b58373037a189209fc07d20de498c0a2807d071a0ee43418237062a00d484f813e828b2cd4689807d071a2cd40a28582827f15242c1411f9b0239da03ec11f279e047c9e6838f0e2a0e34193807d027e0dec00286eb04e615cc32b861905523c7209fc3b9071e0c9c2b98588823f04fc11b807d071a0e3c1dc81ed140a047c1a586e10db6199a08fc07d029624d409f805d07720e343b681ed140a0e3c2bb823f045e047c1a1868f0d710d0e38886668297052c1c68822829704fc142807d047e01741c78573029e00cc23089bd1e3904fe03e838d071e496c36d86e107720d44865866680fb052c689838d029604fc59a83b91e5e08dc7028d7100f9052e0a5838102960ee49548b3485d31a3c0c2414b8b0604fc1c6838f0772498c17487830286052c1a1823f045e4434347898f06260c6c42a8bff1eee05bc817921b0dae14da1a1c3b9071a498c174838f0a5a496c4f486df06560d7c78e868f0872263c24d8468829719b41c7413f871a0e3c1dc814b279a0c9c38a813f0aea4bac2c4923e865b0d141a1413f82960ee4954813f0d1e052c00283b9255214441968f1c827f0ee495493cd071e41a409f89c6869339f478083571d99052e1c6814b071e15d42888d130691052e0a58582865b279c234414b871a052c189832d0826189c11f851111c5189e92d829b065609aa209d26308261a3a196c511065a189ca3d845b10a9189e288838d0d120d2622d8930865b498c0a5838d071e0ee43178dbd065a0cac3138021069209b4142915086930ee41c6851106a2155c72c89308687196c793414b8b060e34411838d02960cac1a1829506921dec135434982960e341a1829f0a221a2478e85570ba1052e0a1814b24c60e341c783b90692401c581822f0d1e263a502d0cb272e05ba4f9cef5006612a24f3c557274126564ca8d5e93c300cc23049df8b6a16dc22d49bd8c3211a24cace9509123a224c7c6b906aa1db43bd497ba6c60dd245ec8bd14c9128625080e8915322a46b7454382f239ea1c7c543071e16b48d249318ba23c721c7c581071e150a471c1851e39196e32d8c16917b13fc51f46558b661342329c5ad1f39194632886530caa3c62328cec90ca23b4a2a4c76b11961522454cec909063b3242ac4691e39211602f84609083185483f47c19d4e379c15c8ebe8a87150c2bf477f9a262cd23bdc0d301c607e2161c2c317351d365fc8a451616302238bc03d0076000235cc29d05fa107a234c4690d7115263e0841e85531524154848d090e360a154cd8d09123c320c2c185055117464ca85d1261a3622174c557089a0ba2209c3b9131208fc20992c48d8f114c28846a9840a431ca2542a99b1a3c842418f16854f0aa4153462f8dbe18bc3188ec3069519862d290ec8cb73a0c60d460f89fe30e2153cc5b1906171415342a99d0e0aa415345d1a5de11ec6c1458986920d2c02e8f7c8827190c58e925a871f0e3c3b583b90825158e7cd8e8e8a933c846c4848b1e11104e71f841315e62c5a209c5490825150e689852ba1262cd2294d167222e304228ed47908a62be202cc78b28f2114c2d98ee31f6e016400c945d016a035407f84ab1f7509462978251085e1682280d1eb0a4a45ea17fc2ff0eb5138e3c5845328ba091c00c4417a4922dba1e3c0f500f50efe30f85431fa10e662ea8ebc869f114c83642e986be0d2a128c52f269e1722122c699172d090e2278b62846b45d449141459eb251f42288144845b277c3bf4221828e05048b341c38f16468c0a3814128f2459a06fc6d9110902e64d888212661003e00780b917850326038823b069d02e60078ee7019202e400783b501be08dc0e18b8d0d36287c55186c3173a27a46ba81371741079e09a8d74819303240078ee68193003c05c83b501be04fc11b81c3171a03245518a1f177e2e843788250819325ec11b83b524e629bc064845908a244e4846942d082d037e00780df00e2372a06fc0f901720ed400787211162203406f8b8d1696287c5518bbf026a1bc46ba40df843e08ec34c8a9f168e3cb450c40b9801e3b9c05c81e7044204fc00780f9046e0efc95d88b110ba372c11b857301be2e82110c00f03ce1c642808dca83cf003c773800f03ce2d2c50f916f1741079e0f385730171079e38c8583241603e400787211172221c0e1818908a62e445ce933b1769)) (q (ReplayFast.packedGroup 6 0x485a070d32901c12b769b1814483cb099c56e936303ca2ba638486e515c71b743708fae95bb099c88c4ad5866604645624aa18e1e2a82568d34322252b1e2d38ac68c1f32043078c18959308641b94195a4060652356c5b30d5a1952563c52f02892b16133911495771c3c1f591fe86530ca488a4ab7865e140229cc53916d1009e1568026956b1ba446c918a955b006c017846127112aa631a8d72954f16bc9c385d301d12a861f588ea953f0f644754a9180620cc412f935c951b01542304a858b6e02bc6f24a83801e29be061865381f2194a2f2c52f0bca4e3a329ca6f0dd22cec329897314d216dc537872111622a142268455246e1a644b98a690b6e29bc3748b3b01660ef454181c522420b4c232820d031e00da541c12d15052a164b98a6916764c744d884eb1d1d2a0e0598b8121a6271253ec68f08d11d6617c875894df1c64537858294ef04147ff4a6f83e625ca534c6350fd529168a7816f066e4ec24b9c973001d28be7208a0e92e703e4061869912e628bc5228a690b661ba47cf86351b9929a65c086351aba437c6274a45948a25cc3368a2f0ece1ba42d99280948b29143508a53963e105c5434a458d422bb24b9c69901862e0483388b1101a25ca521cb6f23822dca517c635018628ba51dc033033528be5ad869f145a087c81e8b9c8c73099c319454b82760cfc31c854a945b04bc3f544459476290c21f8a2c88831104222489f870e099c44f932523cd25ce53a8adb0f933ac45e146ff86360c4c91d80e8817b00bc05e42518b4e09420c6c6ff031918c61e19030805b007c016421d8c6208723cbc6e924d1103e018840e8d8705043cb457b81864382006c049001912662d98ffc8403025483e402d805a1262067cd3b019d079e1de92c8825f30cc011c2010936079c011857b162e1b0c905912f025e116422883c309820ab437a40238af6079c24d82010d8616d401180288d871c642bd858280471b9c1978023230e04bc22c84510dea18b415693748cdf0cbc6a983a88af7079c58b85b10c363d6a0f3c57b03ce4eba2bdcb170af628bc373897283cf03e439088b9110e28bc2b9849b01862c5c50387c90cde0ed43788abb179a079c51f457b8af6126c07c8a2f0dce1b0c61d87c9162e1c643b78721115e3d7452285a7230d291661a86a7185a50a461346c38af603e439088b9110e19be34d8c17267631f22bdc57b187615ec51785730f9230d431186a717de30145f8457b8d8628bc07c8721116222bc7e787dd0ae616b458b87c90d36305c56d8bef08da19bc637857b0c964e949e9812d16ed15ee29783b50b5a1164228857b06e60e8c6ca4a3d876a0fac70788a2945f030c07c89af9cc2281c20b8aba84431b7411094228d731c5435c493788b21144294449b9fca126a235c32f07620f64504846b0d7115eea3793ed0b390876198821c8937126c2bd89af162d15ee24d8201162e0eec16b83d9070e42dc50584fb2749126e100849b077a2c5c16b81af185d126e24d8719126e15ea511d32523ce0dd249bc49b04020ec4617893705ae03ec104449b83e6126a50cc16b2099126e51182010dce193432586df0dae18b43b683b107b210a424d8a19143609f420f4a2383e6288c58b449b865e0ec41638c2f0936509a511c3bb14160b5a360c3e10e1e1b02064c3c3062a0322100c201077f4a245e1420184022c5c0078a2f077d12462488c7c877f0efc4d7d12f28ee04bc22884590dea0ab443f46f59f9a16d401b8557081d0efe37a80c301f21c74458885d140e26bc0618a071cc2288c21d83bf0c9528be58b8201001e16ac6dc83c303264f4c32589f504a211742188e4687c71d3c1f14a239cc2233c65c46c38d36326a20bc13b24863a8438d44078bc2230a100c7190402160c100800f162e0eec06180f90dce28641e086c30e3622c4406885d080e3f7c19e8e911741101e20b8b668403003c58b8e05009e0c54038887f1e9e0a5406180f91446080420392fb156a4a2434d8321156e4e4451f440780e221fc1dd86e71f3e1d9c2d38bf7080d08065af8b7316aa1c8427f8200880f0f7c8e8870d080d28962a98f9e94471b9c3294a1d8e7a0b5a50dcea5255528663b6921e942b198c42a4a05a08a1dfa4f3c53f042d2746016802f0c65271e38780e307e647424c4c6dd0e1a15c2203d43b0ece194c9d38f9b080e23cc38586ba91c729f40cd477f9f2244da00bc427002e36d21f1c3c922c50d3e3b383e3273901661a780588b9f492495a44078ece101c7cd8f830ebd0ece2db8ea2865304649ae40c381860ca42e7877e870315e4230423fa24e3e1a061c3b301864aa41c08988818708fc0618df287233f6c92e423f87220ecc471823f0ac2160a11fc23f13d126f62368e7a875f3c5c78683af1715263e18290969313030c90b497b9ada1aea49ac0cd01090ba61748f1c926309c41ba41e58b3a07940a2475989e61d62471c7eb0186344c9c541298a7204a217fc26b05fa0bfa45ed0f110674114319482383b21d72341d4090eb9030e03680c30702003a1c1c8bd1461030e59a823f0d060e0c7ca40b59f6e015c06180b50996035476a48178e1a15fa3c1ce191c2d1ae64bd83a88d5b030c26546898f9e061a341c06d001d142ea098d4c875b0eb4317850a8937038c158862e87231a0c24d839100da003c5f58c9d178a) (q (ReplayFast.packedGroup 6 0x86e373821a854305dc60d8f1d0dce20540618b5506b22abc60c8767077a3d9c24d821f173205dc60d8359155e25dc4ba41779e3a05dc5e48359155e1b9c7df82a106b22abc11d80288543205460c812f06b22abc2db84ad0dce05dc5e49067115e3d7445b888f1162225c42e86ef0e820b1c603858b0c3e18a460a865b182e00a432e94291f4e404c76f82a10d2d162e40a8c19025e01b45aa91a30c962fcc21d854d027228c20bbc81518320d6455789770b163c7435183c507962e4419783b720520e9c9d8818f031605dc09789a121cd2c3e8b392b91941268615582ad251e449c05c417786b22abc1e283cb17220cbc9d8818f2052300c1db83a70dce205460c8977041a439c1239167201a05dc5fe46a39e3a205460c8f63182e205460c86a507ee3a0c4d0800e8b1720541fb87410ede301c60c9067117620b4458880d06b22abc78e80c316aa1a8c587833b0d960c7c1db917d0b16300a587c81518320d64557821f165e04ba351c3f7102a003c60c435997ee205460c8359145a2fc434f86a3181e08ec5874359902a30645c48bf3082e205460c8b89004a0d645c84b89902a306407c819d2816303c5c483c5102a30648738059025a32d45c8872111620cbc7f54b89a816303c0ce8815183225dc87380f9177a01640968cb51722259c5e4838717122f525dec815183203e420b8bf29733200c5c8435997e604ec40a835918312d762b98bfc902b3c7440a8a30904b1c145de481597ee205460d8c0d180e2fe41058bc916ba0f141fd88251eba41845fe8b990c52305432d922096bb30346038bf904160cbc5ae88151836304c5f98139101e300c9d981fa98271c247f487370aea2d1a5fccc0d180e205460d8b9118262fe41e58bc90ed615d45fe84e727722aba5fcc321102a306c7e98bf898272e4440a8c1b181a301c5ae8bf30272380c5fe87070f122f24346926686b71bec1ad932b1fc530363b4857917e615dc5fe90351fd22e425aec38b16b92e66197881518361b94909927b17e6300c09c880e96bb205460d8b910cee0e4c32d9235179120565fb8703102a475c5e44815981a2fcc5cc8b9106421c0c3b18a3118123d8409c8c07101615dc40a8bfd1fba147c5ae8fc0981b2e645c88763146215d45fe84e701022aba604c1391ca22f8e406885d17c52e665cc8f1c97f315d45fe4bf781862d522a5c85d101a152a5f1c33d0d96466a5ccc7631fd12dde1c58b3296831d542af8ffb01d124d600d8934954b091c6ca4717848e08cc01b42698e2e01ea093caa504d2049a55bcd6b156d2ba66c38d8b0b0e358255ec0b3109e14bc271945d23f12ad626b84af11551e9e23d87a693c31eec41c855d09ca2af4208453f8a7e3e424e3c1d903b63bea419d2a52686388c35f474d96ee071239ec01d13c10ca69528e8e85530bcc4b8425381d242cc0ec825284c70b745f142518ec619220f2c1e504a22a820f2c2510b0215f413186490d161cd40f282a911b20ca2154c6490e6e1cd4345870915222ba42ac8297156a00cc1999405222a4d8c35b829d258e42bc85880d51cb9098e128858115d21c242be82630e7a0aa42be90cf28451cf613185810e12094439e93fb00a20c2c8c7473da15e160438488330e9a1cd439e873105220a2c16b48338e9a15f42d98b128e9b16042be8ae90e122a443728559065e20cc8db426397aa09442c087090afa302413182a982820cbc9ae42638b6a2ba415483c315d6098a154c5b516820a5411b880084c74eac8db425184ce098c5ea8581166a09443b1896d04f209cc95281fb07860b5c4e390fe84a3160438482510e621cdc606826704a215f45cc851117aa30245fb881b0aa20aa4067874c97ef16042be87090e621cdc39a8aeb17ee14bc06742518afa2f545cc827f04f209cc0fd825104be051c7aa80cf17aa099c5cc827f04f209cc0fd82510a22206c5fc42518afa0f0c2da8aeb17ee41b416b81af04a12fde2f68bf7054e4b625ccc26304be2f545cc8c08981b09dc13890f2973315f42c087090dca30340a3814110362e6401b4c0d8afa18c42988455227930265ea81fa97f71cdc39a81c503aa4fda5fcc5d10e992fde2f685110706293c78f4bf586663f2a511c70f07c2288c91c402380462fbe229864c97d31e2c0114be3a18e4c8a0a2c5ab02892b8e36c8ae2827f28b409f4bdd89ea19e25ebcec909ca3b3a5eac20b0afe4bd41058580979f38dc719847b1c691d362f683450cb61d347924bbd8d0e1cc25d4c2ad04392e7627885f297371dbc8974b99a63a0cbc872497b92f6418a5cbd371006e091c5984b8f8dba368c7aa480f901e47025c4cd7901621b9c38a842922ce0cbc93d837696ef0754400480f901e4922584c71516112da637287631ed114e6199853896c31c243b4873096b31da47f44b538dee39221bdc37b1e812cae24f8b2a969b09e45504221a3e208825a4c63d0441095612a8be6968f0cbc87783a896831c242ba8a9115d2092c9ee91a0899f20842674b2b8a762d8c2d485f50b350ca63898328964f0ed43a54b1d9f9206aa360c3bb0d8112862508510961b000470c82bb1c4d2c2e2b490f688d7444438a846a95ab099c0618ad523fa4fe414d4b0986664e12580c16d03b6094c8d8420b865e0f641d8820a95f70c2c2984af9a1ca12a24fac5b5028e27d4a114af5862a) (ReplayFast.packedGroup 6 0x7ec3bd84d900d6001427c8cef1ade22a407a81791c4213ec8059133095a3e7c760870105be3b4c82186bf208201e2005cec909b2001427c8109037206bc0e08e211d3200546b788a902f200f473581d7001607fc115806e81c3075c839856d0f26049451180e0845704240eb81ff039a072c7678ec520e615b43c983e1024a038656e85ec80df35bc0458cef0c4a44847628ec105be527a005c005037e07040054015a15e001600a8ec7000a08ac735806f03aa3a640ed8ecf01ca379c27c8ec9115215740708ecb085e48a45fe422b802a054e8678ec681c312c48ca406f802a3b1c0a980051cd6042467781651ade05e4710806f03ee44ec400406f8212005476380051cd605946b781791c42155c03781f3172101be0a9841d000a39ac6778109002a3b1c0b28d6f02f2388481f81f8801733bc86d400582a600547638de709f2042467781d7000a4b9c0ba817126c63884015810d1d32067c86788a900de03842bf85810b5a182c30d8ecf00163b2c26e8ed304560dc43878ec50e860204559422ba64a102c0fb83b7038903860eb8171006600740ba872701c23084651863d070101be00a8ec702a600148678d6f09f222a46f381d702e200ac11581091da201bc76584dd0ca219cc60a406f896201ba002cde703ae00148108e210086453c74c819f02a605bc00e855b09f2042476482f31d964bb404288a885e7075c8a7816f0066007408482f3148a284c0fb42f383ae05bc01582f30816274c65184390e1a1d943ac40058ab6054c00a8ec71bce1c5458484471c42010c002819d099a3b4469580250662274c65185771d921834240874925da325476584f30ca10cc62668de7002a3b1c0a98447000a067471080431612156c0eb8847066218367688d2b02123b2424092ed1d96208402a8d6f1a52194426ec2f509e642ca266cde7002a3b1c0a98447000a067471080430ab603c404484f9021233bc0b28d6f00ca15a42b68ec911523b3c5eb92ed1d96025c21784cd09ba3b1430681d31b8a018444487c123f513760eb8ca321ee15cc31e806f095a116a266c715099a0e8c47544cd876e07142d88ca311d5001671081d7021233bc41e81f70aee15cc00289ed004a3b441428757145911266b7803b00be156c27c8431086610bc5828ecb1d9222a44468fa4888f005476380c3023209720a9c0151d8e433c0a942fb81e22afc04e4153802a3b1c14e82950c8601846b780470186379c084881b1c4205e473581d71d92136403784ad09622d5422f406f807652843c8879d01e202746a1819d0bf207e2023c4f9021205944544015802a11ec76440159bce12dc023843b09f2005417d844900de025c76584cd084a111c06185410056006c49f815302723882037cd6f096e03c411591f500dd112600a8d6f1bce20dc5bb42fb802a35bc7608de716a212dc3cf8857112a0df46dd82b3056e3a9c76989cf1d7d014e17d82b0802b379c26e801b00a601447538e210f4a3b4431b84b7008e0424963822b177a1fa441a8449002a112a5dec4b701e21e7c42b8c0b0a0a06740cf85f904b23a625ccc9ad1cd51e9625b804701e20a44760837d0f3e1e94820883510b23b2426c9059114a14142a0855b0bf215f226ec109010908ae26e84db1da6450c7674015802a04e41154b978212059476393630ab60a2c1488ec9215e3a9c7608de705763d7a5c8c0c302a112ce2598eca971312b45164b778f3236aa5aac42f1d950426084817696a3413c6d54109821204044544b3187463afa58ec56d1cd52c3e66a873e961b1b943b19296957b1bdc7424aaf878a2dda555c6e71ecd2a7e1ec841e94630d147934a2b847604ba4d0c9c703fd230662292991661189e382862685c70b8c5158aab026a2d42095d1a70cfa3644859812a91330ed4373823b13421934460811d113207ea460c3bb062a23024d0c68d076a22645798582802f01ac047801691831cfc26482d68c1b445c4604191855a00da08ec11d0dce0f0c30d8f66823b3b5c2db9237254a064408e8b690c1a12ac55e85828c1b02cc2db80350066008422780b916e2128208eced70dce04743b79296823b3b5c95281910d1a311408e4191a66204244d0411d8b6e48dc0c88ed7254a047425541918d1a2e5a08eced7254a02cc2db83c30dce064429e9317038a4c8430681db023a1c1c4d888010dc6190423249a18a324cc24c7c82d0fca0ff44c781aa85431f7c3f18fc710560a8419f40a78786029c6b14977826a2c747584975897a14442bc845a90ff279454189ec902b39641a247fb8c86116a36ec0c31701165e2cb93d08967109425985ef1fae027232bc6dd0dbe04aa12ec55726d5085612e82150cad1e0e1e78b808d73153c23045378a6e1abe58687828d47007ca0a465b8e32009453783948ca70234885461f978a194c5dc458b8b0a17b224dc2ed09d2422c3a186ae86bf0f641d8832f0d722a7a064c07110fe35e418a823b01920d7a1acc3bd0dce1d9c7b342bd843e1fea0bbc177102a03e460c42a1857a0ff20bbc2a102ee306c78e8359155e205460c8977093604bc00783b70ac20fac3a584c11a76063c9478b0f055a00a224dc359155e0edc0bb8c1b1e3a1b9c937817718360d64557881501862d5460c821f10062e4469d8c03076e1304106874b031e06041978f1d12ee301c63f8bfd0482)))) (q (q (ReplayFast.packedGroup 6 0x35ba020c55b0022010476340b780c601e68578de680c7004476380071c42018c2ad80791d9202dc76680af01e212dc45284d908f606740cf90411d32215c3d88258816f13ac0c1407980c602646b780ed1ade156c0088ec7000e38840028ec924da09a43c788390f7643ec0638bd726be2c72031ccef0212001c71080631d32067c00ac0af0c32160403c801480c702240088ec7000e388400293631cd6043c1738ecf03a2018c81682d91d922f5c208855d0f8a1eac42180ed01de43ec6b78ec108fa0a447684063a6c639ac1738ecf000e388408780111d8e00147668ec908f61364009c4110aba1f1442190fa8023001c71080050022379c0098ec900c63b3405780f1033e3a648678d6f115209a43c793631cd627841738ece8023016c08484c3016e48cc217845d225e004476684eb0c2e144a008c109098648cc02d80b7085e117420686350a82001c710814b1ade00f40ce8ec90566025c002848301ea01ec3c8901b0fce04f408680110e2e08a475341838c323a3a0add0a700f5045e076930881370aec170809a815f045c6b78ecd000e38840218005115202ba08bc14b022d053e27f8176822f3b3476380071c42010c76484d9096e11ec17d40af897202ba009c0131d9a018e25e81168027004c023c14b1add004e07880471d9213640038e21008610bc2ad80051a6a01ec3ea878f0f221e6441c879d10b211c4009814f1cd615b476780631d3207340cf929d013a1614256929480c7156c2178ec9008e03c400280071c42010c03d879910b213643c7883908e2004c0a78e6b03ba15b4767856900d6022404b8109229e056c27980e9009a0b640318ec482b73b2426c855b000a001c710804301e201ec3c7883908ee01ac0448ed30ca23b440ad8ec505da018a0adccef21ee18f478e414f800a34d47cb84d902ce104474c8ecf0b2e12b4283411789d6042428a403b8632420c55a400b80a20026061814c800f0424003939f1ade17e476481171d9a22a426c80f500123b1c2ab803b095a141400588568077002476380f50076001c2fc80050212457c9cc8de7085e36b47658799096252da08bc619000d002601d80070bf200140048319210622aa01dc03b0372379a01dc14f1ade00ec08b8ec700be06740038005035a3a640ad8e6b21964b9c30c8ecd089222a405784ad23bd056e30c81531ade00143c788a91b59054e3e791f6829f045c0a9414b8212059208bc007033a0014084939f1ade229c30c8ecc815f36b4076906a801735bc00290948013042425684b709da379a003c009000a04240038ec7273e35bc2be855b00163b3418c878f008320e44528ec8801702bc004857d0ab6001c7638109273e35bc0208ec900161e3c41c90fb21a22f5a005c005001502be084939f24da001e004857d0212059400380050a220e0c76640078ab6056c7648009000a35bc0038ecd098e12f46f38ecb015e1214768858300be1ca408b936a800f0014764855b1a6a3e5c07a848309b2056c02f8009000e053c42181b90f3236b46f34007895a056c764805f0012001408493bd08e23b2c2108007238e2084422807b1bce18b43c8814b0f3a3a6404e8167033a3df4735415b8306002439e8583021233bc383939f02b5060e004857c82b74c9c31e86410535052e08d81ad1aca01b43ff400980123b340a580091d9a155c763815b0a820014084939f1ade010418c87911062502c225415b821212249cf8d6e8297155c25a8ec68013002428840bb800a17b45278ece815f429c6d6400b9b5a01ec6f380f305923b02004c5b30aae3a3c275814b1f35001608480051d9a1864005819d000a3b3430c80bb035a06ec0de8e9902b63b1c0048de7015e35bc01d80ed000a3b340848f770a323b3c27584b282b718642ab85831c5a0ca205dc0051d9a18640578d6f1c4205e47358db301760ef40578d6f1c4205e47358009000a3b340ad81c506be453a0adc4c50a2104565ea8174817700147668cef0123186404840af800a3b340848cef2162522430c8015012301e40ad858280f3186419485110ed64a5a00ac61900172ffc0fc4009800a3b340058079015e00247b78d6e801300147668079097e3b2c2568015001606bc74c81b91c4204440e0819d19de05e47358db30456038431291211d9e3b1476084e10b0e0b7c079800880f3005400285111d99005600581bf000a3b3467786148017001476681090f5a42bc6b78065000a3b3466c8ec7038e07540ed81d903ae3a647678ec51cd6022c0bc8e21059213ec76084ad097e03cc16f8ecb084a13843d485ee800b0424002800b002a01e46b7804f0fda16bc44e831503f501e600a800b021201e430981f880f30054005800503b2075c0488e6b03f605e485b91331c410056084800b002a024403c81f6812300148578ec903ae39ac0ed8ecf0aba002c00284f91ade22a40bc861b1c4213ec805818316ba054203cc0150bf2002c76484d9000a13e40848cef03da01bc6b788a901ea01e480580bb22aa3884256801d00b605e42828ec71cd6215c21181712082156c238407999de0424005801503da0452037c1150fd900560058ec900d6001408481f903f6071c0ea81db03b20fdc74c8ecf1d8a022c00a87ed221e0acc0488ec0802b3b24084800b03f2075c73581db1d9e15740ea8e990116076476281c71f36) (ReplayFast.packedGroup 6 0x2dbc1e783b500f62e1437789f100d628bc54a407b9aa21b9c45689f080f3354403d8079025d01ee07c8b810b523544373894d00f60b1c9408b7300c62e1483388af0d3a3d745768091169602bc5b6807f032e29fa03fc99b07621b9c2d482c700fe028404e815701d20c442dc80ab1fc60b5c1e28aa4815f419c45c8887235902861d882ab07b60eaa03fc19907621b9c2d482c700fe02746ca871708020e8c167409d8b52113c121849f1656213c8a6923081231b9c2d482c7065e30bc50483d90332065c156807f1b2a086c2278b2a80ff091c0588e0480f735445c085a90dce1c644a6800f079e461c031876f170a01ec0cb83e9255901ee1da832f00f6405c15682ab224e090c7078457149501ee19780f9170216a437383c507ce34f473791270b7218a48f48243214637447fb8717024d01e611d896280b3281c6a8806b00b22e0407c85b30dd20f3c7ce807880b30164096845301f22a542d98b7315f61c8497988b10b721f740d281ab030202642e48fb680f32d3c2b98dc3152a1c7445887dd1702003c1e785b3129a138c09681a512ce06041e292ac80df13e412140639292252c3a087650ece2dcc5a7806306a6009439088b91176221c41685fd12ce180c1fe81d305be136c07b881c80d72e046a8811d079d018e3b3800e8097259c39083c51cc622e2023c057023606d40a64043a752363a020c3eb0cdd00ee0ec9430802b07ac009c5d521320c04442401181ae078432b8036800f034c17a8670800b001c677803b008200148588090800b010401d819d0026075c0038e21021233bc6b7803d000a49b430c903904b64b741fb8ed3002200546f38043095a131404e80e1038a18943cd8ecf229e3b1440c835307a9010e8928040802b1864031401181da02da002c0071c4200f400a80111d963b24002944e8083005476480111d96001c71080051d9a01049de88430f32010c6b7803d078d010e01d819d015e01e2020c03b033a02bc6f381bf038206bc45487871efd00ee00a80131d92004476580071c4200140208ecd00763e046b788a9007a03d40ad403b80823b3400a801303ae3b240088ecb000e38840848cef0bf200ec0218de7015e03c4258861d033e120474c8b971da1010e027806f0992407a01dc0411d9a00447658ec909be35bc454803a8083186400981d7021207e201dc0111d96001c7108005007a03d401d807b1d8e1e6442c8505095a12c45058de6802b00542ad801303ae001c08489ad005604940918115025500562ad801303ae004476580071c4200140ce80151ade00f44d680c726c604940ba8e990082182c30c8ecf1d9a22a40e6858701ea4dca020c10903fe288c0a280ba802b156c00981d702124fcc0b840139d92042473580130082156c2ae8ecf217e0674857810919de00546f340418026011c0038e211cd6043c0088ecb1d92109c26f806b011e01043de88490f3a36d424b858500963b3c2c38e9900fe06740d78de70086027407780a10eea3b041598203054648b475f407f83aa1a140cd404b9d920044765842709be39ac023804b08f201043de88491b6a16143e1881f0f3a193c08481db017e23ec75f80f300fe43d4762810d1d32066c00e803307622e9a086c2e507ee193c0e483d30e820d12079c19d021a03cc74c410d833a001c7108093035e450c6f38ec1008603bc04e40f3800a26e205fcec900223b2c21384df008e01043de8849092e1a44769407f83b6042494f404180223b2c7648e6b008e012c21384df08f2004c0038e21021e01ac0478005021210440b394431d9e3a6476280931f121944768828b1d4e0124020849710961de41038b30808304240498f8900220102025c0071c42043c0088ecb084e137c0028109107620fc4248f97092e10440b394431d9e3a6476280931f1201061d1926a802739ac76480111d96001c71080051ade00f40098041017e4ef2020c013000e38846b7803d008e39ac08780111d963b2421384df00d6023c00288a904b63b4c0208ecf03a210443be87bd0f8a080c4248843092e11e493586ab0f5603cc0768ec11bce0b149164013802635bc0238e6b1d92156c2ae8ecf00964344454404b800e388401e80111d963b2426f800500963b3407a91f500f5012e76480111d9600147c2810d0b0a131c6da8de71096413c6d64013800e38846b7803d008e39ac08780111d963b2426f80051d8e49b4009804b1d9e156c0a58ecd1f0a16146da884b209e01fa0a5c0111d96001418c80f50f3221649ef410d8c16042499f404b809643ec05fc83f10863e5c3cc80bf26bd011e73580471d9a12b48924047895a004476584b1095e379c763805b1416234c0ce8e99021a03d4023410d89f2001c7108005219e35bc454803d00f6054c3c740b79bce018e2638510808304247bc40118212018c6f3801109d612fc21540119d9a3b2400280111d8e02dc6b783190f32216482780f500ca01040318de70212043473589ad26c6075c0ba801d1d32022c0a581cd03963b3c76284f105f20fc44e4414b89b2004476380970212410c16c80e909e63b4c32982e11d7e1e9c76084ad2445043626c8041018e00140088ec7016e35bc18c878f0f76413c07a806502121044767860b0fa20be474c82d90116072482140c7800e3884086810f173101060088ec7000a01043c78319016e)) (q (ReplayFast.packedGroup 6 0xd9c82a80e1255a405c2d380b7043243948608673094a060c6964147801215cc1da810d028e15b41798221064e4c74196c51110a90c9e19787150dd20c9c0598af8864f05ac08683b50a5a1ba49009213156e0ab48604221828e240a004c009028e05ac1da923d021a15d4197852d0dd214043474009821a15d41108009027e16cc6cb400982d60022110c16b065e1c541da852d0dd2169c2b6859b21ca08840a68d9506ca446a110c6e90e2a0cbc2d3852d0b3643942e49215021a0ed400f80570c66480416b83a3051e2cca086c32f076a3044315810d047648f4193816b0a5224dc326822100ae0a3c80c4221865e304411d83b5247a0c9c0b589370442043482a83670e2a41b40704327865e14b405d823b064e2fa48d9857527150c9e1978573076a08ec08685750e2a155484391890c9a09f41c3837f06330fac3b7410d8aea0ed4296823b247a0c6400e84590ae6043419391890ab2015c7029019169a1dba193c5750e6a16cc0dd938a86330ed411d923d065e3044315852902d646bc18c85b30b6a15541b983a30a710c66197852d0176304431583b5047648f4294857302d646bc58482f30aea462418c82790c9a008c5f785570c1e144416d8a78863308ec91e862b0c5a0a7c5a483d9147a1dba188c6330efe007c564430180060eba17dd04b0ab10be6001868f06590bd6143893085e742bc193808483fb1c5421485d703f90bb63a9876e85d3009c01442e787c20e1ca3342e59be64e2c08e8b3c85c721fc10742d9807642da107cccf0e7d0836107820d11c63ec2164c0d320e90afe230805b05ad01a6034940e80f3277403c8a9b02722a22154c031003a3f1473342a393a63ca2134c67f02ed02d657d80b484b71d942ee882284b3036c2928bdc84570bd41544229938e40e210dc9c727ed06de1e181b681df37d407b80ef1a6d082620d81fa840f030c1ca4203887e05da0ffc38b018615d40f241f78e1e178429a878d1fda0cbc1f58761118a1ccc39b9017239507d621886b883e307645804013a8f2004a016c031005907ae0258b8283bb00ac20741d5826a06920e6cfd30d9621b20e5c33f043e263a0e0c12f271506fe0128720837b087c0968dfd17d106ee11d8899025d06d61c39178833f105c621419187121b020c1c52f0b66179437483b5164e130483b8199032e0aac24c80e882cf1c1434392be82a725b45184127870e099c8f24107862a0eec61783d9070e107c702876d01f606bc10440f38c320ca2075c99502f2396c2448e4a813b0274055849d240501360bc8d8c802b1cbc71b40138b66138a005c7650baa002c2f8804d00261ba42e4839b1ec9004e00984950baa1d947f6800e802703ac00a80c301e627b424a8015001617543b285f1009a4f9c00980c31b6e0e6c1ca8ccf1ec903ce00a85350afd013600a84951b6e0e7a009c00b1b82002c009862901861c2c51b921502a1004e2d285d5284a030c005839904ba01340758a37029a054402886e90a5e004c50a40eb9b82002a026c5a50baa030c693859f03260542009c0c300160e6435a85d50eca17c492693e703be449c9208012802b0054128800a802b002c3aa85a50baa1d942f88015024e198200ac00b0b4a1d942ea83990af249343aa86b5009a03a4083870b002a17c444090ff020228dc2bb86e502a6409c473872f01861d2485180eb0e8217e4256918711820ac478e846906f643e4908803923de170407989fd02b70f0435740f38b0a14dc4ed80010a16027c3cd87cf105e21e4079859902b607442e5815d0aba061c70a415b9c26123469c40f39e7203cc2e68db503a23842093c39b1dc101363b285a50bcd004e185909a801749342ea87650b4a013400581f1035a4f9c2cf86d900261d6400a400b8b4a17540ad870d0dae01346db81530186509400584950c320e540a8825d024e1744174812b17fa2e4c5ab8a3309ce2ac20adc495002642648d386ba82a715e45c840df93fe2bbc09c8b20809b36dc0a9804d0baa3bec24a8666809b054c06f85d5009a034c06a810112f6125406183950d1e0d52026c1d9092a49342ea816702b601320b3c1d9092a060a06fc495249a041c06f81d913a6059c0c1d09922ee07da0b3c1d9092a17540adc4f3120e07da06fc1070baa1d942d288850ebe1b6417a859b09e6037a0a9c6e70baa1d942d281530b3e166c36c875d0736487a0a9c153092a426436c93e702ce056c88f906c82cf064c8d3415b8baa054c83185a52101054e27981530d75055e1168a8a81bf49342ea8d91009a037c9f3415381a6004c36c93e7092a038c0c981f682970afc0d54145918e15ba095d1a3025d049e297859d20da46e479541158e06205a086c64d0c8a18ac94c410987ba480c00740f585c617dc23689e281e7395c72a848d1a8d03b69b0864681c30cbc50d40c78dee39a205fc6511f3102ee3738806816f4d8c3d09144815f1cfc36a83a6813b0ed48b086e1117e3fda048c3b505ae0924058819080ff07d40f6834f0eaa03a203dd3e50d0501e609b81351685018e08e8a2a80972e04025807b01f201e46a887211172221c03183cf14862e143b3889880c7016403d80f90e4222c4438804b16e62d9c03c8b6f0a422d7c2498ebb10c22e12025c07b01f21c8445c8887001e2d3c5b9807914862e143878063009501ee02c8b6700f2) (q (ReplayFast.packedGroup 6 0x15d44c54141811e149c2dd81451fe6082c4ab41279302020448c40c5a32e03145078137121a0ef4093893d0b6e38b2093c08f0116393421f893a818b023c045916b10e6217c96d8904817b1dac3728089128a23e406289910aea260c4b781390416257405e897712fa4a5c48d40bd811e022405e40c5928a23e406289830ed6082c4ae84e72772246a062d2b710ca204c1058f6112b902b605189b7133e049c4c9808b041603144b0870320a216e4056412780da15d40938b72818b26ec10580c312c22dcc06289930aea049e62188fd019304e48cb40c581161714056c54511f9028e4ea80a301861dac37280ad03ce2372056c3b10ed62b949d385a9141e262c0458089027645fc3ef885f0a9a080c47640a38186082c3b586e5011602240518ae503ce16a405680c5026e068c3ef8fc710be4f642a386cb067a24ec21f893c818b023c044890d1226245409c80bd89fe10fc2a68851097502de4bb895a815b022c0448b7312c223dc48e40a38186082c1d8876b0dca4e9c044894112b225dc0f3891680af232c4e540358dd2160a010c0b7004216d41da8035038a02cc0048057019200842da83b5006a071405987ea80af106c89740358aae15cc2da803516e203ea01ac1410aea14b41da802113ea00d405189d700ad028e2ba8573006a183c2888557076a16d4010852d13ea412c0a48141025a028c004802f017a03141a280ad10a63d249138002818b00bc3888525068502f605e82070ba2031205ec1ef014202f201ac5730a22049c01780210aae0ed429689f5209605042ba8035160602b409fc46902ed00d60108009001e07bc0508127017a00bc01a852d0db61b7c4f986c2824f14b41da802113ea16d400486e9001e0ed4312910681f702cc25089b0818b2f2c60e8b930f122d5a056c1890d1d029e08584a0804306b42969423014e10cc0108033016e15cc004914f014602b4062834b243607846de83a103260e942f9905704b251d418a827d049245e2062c0ad014e14b4a11802108a202dc2ba80090d1e07bc0d7831505a23d3c7fc40ad8a5a508c053843308a214c405b85750ae600248a780a3018a339c05640c5a29e0d2c90d81e11b7a064c82b8770815b144434780031e3a142c0568a6f257622e44438c79267630c2056c5110c1e369c74a817914f1029e05b80930b6a0ed429686e9031e02b47c680b3018a448405340ad831e02dc2b980930b6a0ed429686e901f602b40c180370e2e0ab41748401059d03ee05b8315031e024c1da8a1105ad02de2ba85731736028e2ba8009076a028c007876715e628b411d80090146003c1da8e8a81470b9405b801b076a0fbc3b3870d118617842f585e904720fb407480a31c0902de1da83ef0ece2bcc2b9852d0dd202dc46183df1f5650ec0fc943101f642942f0838511be35e407e8127130a28948a041278e1a066c1d280330552501450a40fd974e28ec1d540b787de1c343d740a7a0e20b5a02bc0371f9a50d2028c20d006d0026004810d0aea0cbc38a83b50a5a1ba40288011014e304450289d128460e1c480868f00ad029e00880510012043419787150a5a1ba46088f91140a43042b99423263a029c82592a5202a11a485d40a7821a01442ba868e80af0c0417c401187de01440368009021a0cbc38a852d0dd230445028773076a14b42ac873500210146004823904ce14b419786e923d60ed40288af300ae029c3748715065e05ac1bf85b316120ffc1f740a78b660cbc0a081dc80af01442d9832f160615cc91b4051821a1faa008c387062a2a7a004c051024e00240088575060e28b49c540118aa60ed491e8051065e002438a852d0dd2004416782d700b6159c133805680230ed491e86e9014e1cfc02882c5043a0434206805b01fa02dc19780090ae615d438a852d0dd230448f5856708be05ac26380b3027e051c0dc8011214219ca0dcc32f263e30420a3c1fd09ed04fe38a866b0ae226fc3b740a78a5a00241da923d016e014419785730aea1ba49008c1123d61cfc053876f164e11cc4c4876102d605b454784990d65029e05382670ce5029e33580570ede0c343598b270f1a029c0cd40b780a20ed4004810d0aea48f405b82cf028e04fa0c1d0e32845051e1978c110cca1c5429686e9060e10142b3828f161102de1da923d00a20cbc60886650a5a04342ba800900ae2c0c202813e80af1c540b5853907460dfa028c10d0aea1a3c0868f1d00a20024183852d0dd21c54298810d065e304431982192402131c80983b515e61014179857304120612028c3b5001215cc086852d0dd2015ca118f1d00a2145c4204057821a0cbc38a86e9117a3042028c10d065e1c543748c11117a0cbc6088009021a1c541da852d0dd2508c23482f300420c42004c0b7003e008408683b500ae484c31982d724020aac028805f001248f438a921b1aee42b442a8665051e4eaa05bc10d065e1c5429686e9182202dc0a382170c71051e1978c1100121c549d5837f0ae615d41da86e90aaa1cfc1ff8318816f0cbc6088009076a1c5437485550e7e02dc9d5837f07fe1c54197837f0ae615d4176921a816f1ba41da832f0e2a0bcc87285570ae60434061830b263a06e41da82d704f20cb2004c557028e00242b9816d02d60ed491e80b72236053402b883d05ad02de1978c1102d6043438a852d0dd2) (ReplayFast.packedGroup 6 0x35043a18d4a834f0e2c2bc81e48347508c77186f48337008c5a4812a8333099c9b1943e831f063c5c7419195c2105c62a418f84662ea20c4c5af0595022692a892e80d31d9c38683b111862b9c1ef840700520fb42f5819b22ae0222013c02700d10036013800c8307009c3c0416b804e1dda0a4c0271a61032e01380ca828f009c4444145804e1de20a0c027201d04ee2c080090b0503263a080c8826f077c0f08efa824f1cbc2e840fd8182456a068d10314b5032663980c918ce03441c58a291575034606180fd16dd0326639876301862dbc093870301a20322093c1270d422ca2093cbdb18e6030c5b789a5032203f65d8832102ee0344620844301ba2972068c635134a15e40ff857518b229745d88c7301862dbc2738acf0ec644bc59f40c99882302452e40c5a1be310205eca29076a1d9438783eb1fda19bc94d85db116902de097928f0a3a04aa056c13917c502762b488e8811f023c15c82bb19f1023e66f82b719c10236755869505723aba045c711257d02260cd801d01f9011e93a8609008e1722043c77b2155009e01386991399009e4e0802711621f744e6869d12661a6c4bf811d0469009e013872101f2009a02bc00917a900ce11d8106804f015c4b58033010e009c0618926804f009c02b81fb010e00cc4ea80270af215dc05b8928810f2414061894b013a022c044813505420682019c033004e015c0fd403393aa15e44ea808b011e02343ef87db1f8e3f54019916b0b1e149c2bb89808067275404380c30066009c48d8945130604ec7ef83b512ba0e2c451408d818600cc013808b0112023448d894522fe260a046c027011602240d380c3121a245c06488dc810f00cc013808b011e022404389a7124a0234056898c811b27540438027124a00cc4d3808b011e02242ba899d0a4e21ba043c08700662754045808f013a02344cf80bd188603143ed8fd50b2215d44c940c5a2ea027205ec99f0116023c04480ad8a4221ba046c033134627543b4808d113621d4372808b011e45ac4c585ad230d023680489cd011e023470e80711395021e043809d804e248a043c03313aa022c0478089010e269c43785210a4e26342ba899c810f00cc045808f22ea1f6c7ea9199134500ce019809d010e02744ea802700ae030c005890d127203445b9409d93aa015c0458089015a02f40628763013a0ed49d3896922fe04ec6bf409d815a02744ea80c501a345d43f287e3111620ac037c3fb078a01ba04ec0c5017a02b4045808901a220443f1809d0351034604e8fde818b02f40568033011225dc48440bd806627644ea87630dca0ed48c380bd12c902b601989d5004e24943b183b5274e02b205ec74b0b263fb2056c057004e24440198925001624744ea87630e06245c60488dc813b002c0618b73026a23f2043c0c312a501be5108efa806702b4019853d0a7602f2019c741018a01bc4ea85a9076a1b948c38057010e022c0448031003a00cc19b81991c1e4d9c8e6809d0e5a375a037c0c50b7227542d483b51dc2009c4d989cd046a02f43f286991116270403785fe818b16a4851859b093e02f64ea8027010e023c04689cd046a1f8434c88931382387438b8126804f275402b9209004d029e09c878880bf04e46214027805204dc05e80c5161a050402f8b9d004d017e58681410b6e034407284ab085e03ea013c0bd026e031458683c3028216dc0458089011a009c6ea8ddf038a0aac6968d971bc2376c100805f07ea47348658dd9210a37243a1855d1339017e8db92a51da9009e06286e5252e02f4044808d004e0e8c3968dea804f009c0c780bd026e031458681410b6e017c06993c72026461407d405f831e02f409b80c5078616dc05389b101722a1402f874d08c9029e58681410b6e1b9494b84bd09d640bc53b8631014e1194169805d074a0ecc76a8a9921ca46dc38287230e4a0d520a0c08f011202349298def1b620aac1d1905b1c0238247b98140818b04dc06280bd028e4a9405e8089011e36c40468def074638040c581370289051e6d883c30dca1d8c0d9873e828b0224047808d1bde423c2f98e090283381c3a189d8818b129c072895109e210dc25484351ce646dc09b80c513b104de05e8193254a050481981368283021c0c98db1011602340448dd5055a0aac0a280c3010e3fc40c98db11de647140a041458b56064c7f88b0d023a127424f9079026e05040ed90ab217221147ff41418b560f0c0c98ff1262e16748fe86e105ae274c95541378aea17240ed8ac6824f4ff44e540c592d6022c4d189651f26266205ec0b3015b25fc34d89cc80af015c05689d4816f022c044890b11c224b41c8917e815b01b42bc808b011202b44a088f1018a245c10588f712b102b603685770dca02b405b8fbf121902de2bb806d015a02dc06288dc816f15dc03680ad016e21944098f61017a03161de9204817b082c48740b78272465c2bb86e50eda3fd44c881e7123102b605687df1f8e217c05b813b1aa902de507925d128502b6045808922fe06a4051c137141d015e05680a313aa030c04580bd018a02dc478857511ea05dc29385bb16ca21cc4358ff300ad02de062894b011e022c093858d0b723d348cc8089028215f44ce93bb247202dc48c41418b7215d438390511319049e3b5808b10e621dc43587e503aa232c4e58141024e))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc2ad847881cb03642418cf3090603947b582891a15039608180d90182001c37386e505320a54347816d0c9e120c0039451289a1fbc3f890230f3a1e3c83d8ea90dce1b9437486eb08b61cf435884ad06fa334c662817908c615fc66d8d190ada415426b8d1d0292344206cc0c101b20394110827d02a905b65018ce882ab08340bb40d981ca0362081c0c1000e340c6548d0101cf120c0bb40e581ca03040bb8485091a346a072c0c1196605dc2408cae811f001c0478cc119760ad465f40d9996e09f465540c18dca1ba4a4540af890a05da01fc47f02ed00d60bb87390dce1ba46918cb708f6345c22d873d08ea01542674007a8aa001c36786d5006a00fc52f840b000d00fe01a826703c100d60608007063609d413c8d0f1a5607841898035195609b4671803f015e193c2ad86d11a164244694905b1a19030601a81e10da21b3c0bb80d901b6039411180c10ce9036600386ff000e07b411e4035800e1b9414680d903e600d206cc7390dce1cec39986e50dd21bac0a882e2815f1b3c39983e2800f1b5439d80af0b12001c11a817681830a3c10e4007815e078406c8237000e0c7408180c102da05dc86e8d0f1a1a123465540078da21b3c0738006818308dc06c86d10d9e042c0609351063902be0b681e10e6602bc56181d9061e46ec3a783f4815f02bc0b690dc815f0c3c18b81e10e6602bc2f883c91a5607f41428d0e815f05b41198d070e721b5439d8733001e0ea405782c50316083c0aa823d8dca00d2107c6e70dca15245f0418b8dca1ba45e983cb18ad055639c86e70e761ccc37286e90dd605dc2218d0908b61cf40c5815513da083a0c5c73b0daa3ab4187816d0d9e1b4c600818b047e453c3c24233801e1b945e2416d846605b407280d703c21b5413389d3287d08ce0f086d10d9e099c0bb82330cea08d61478291043908ce39c86e70dd2042c11180db155a1452111c6d10d9e030433c41e183c21b94373868e83c31b9c372822315ea088c0f082350dca0d1411942358dca1b9c001423390a634920f0cac30dce1b9411985d92076000c68781e1051a0fcc060822084671b9437482230d9e1ccc3758c5303d632045f58c0914f1088e37480bd0dce1bac07c83451a4a08cc16182ef19d608d411c8a8306a6343c34f86991702088c13a8387051a33dc65b82eb26461fbc3ce889519920b1485a423999121a9c64642358dce321434c8c9084671ba405e80f9068a34941dc80f919f61a4c3758b8122de29d2110d45902ed0876655820d9a1a120c68541fd8e7648f406c41d3825a18c20ded31316e506b640181bd1969067e004858081ef142c93881ac80df01bc07b811523ad03de05e8c9880df313c31a80bd1be6030c5c086351aba35cc63e854b104e220c03740bd83aa06fc45d882d1172221c0cf80bd00d2012c5e88c4301f2313c62589870d3a1bc41fd8a9305be05dc28d860303a6136c07b8140809707f4061820d009645bc4f5420d81f2030c20b804a84130ed48ec91d0833f1c6406181eb02ee02f403481d503f206fc45d882d1172221c07c81fd0412067c86f8bd10bfa0fec1fe860303a60b7c28184fd130e313c34e8140841303e456d869d00e2294a103c0c300950806542824a83fb030c0d7806303f3030c0f4c71903d6371c8b78d58817b02f40ea41e1840e343a05ec0bd01860784953806b12c507860f080c303d2012c0fc869d189e030c025916f13d6030c02581d5004a105a0fccb1f164a37a454341e9945207520f0c069018607540128d69135e0ed42b081e703c208f20f3c5af155907863aa87651d1a157c0058b41224e02ac8ae823e83ab01a400741b993ce0bfa093c12708d1023638191030fd50226755808d1bc637c2034c0690ece06ec04441af8e324a9c0f540b5914204ac2d98be908a602d2044c069162e0d64044876707be1d6c82886e7076206bc4bc8ae68113030c0d7870f01f21bb438d88b110ba1b5c03481b3167e022410f812d0256173a044c8b110ba1c3c36b8069018606cc58b821f06b21e2c325843b037101a603481e9166a07540448a6f00d206bc3b380c307be03e40f781e713f607843ae895f0b7223ec01092f3135607e479482d283f32dcc6328c2914c231dc51a8c4283c306bc0ea8089018603e4537871903c1079e04481d507be030c07c8a6f035e1c643b381df03c31c3439088af1f9e31e430f8a6b18d615bc62e41df8eba13d43ad41d583e601a2044c1bf1172221c91c85b900d20ef46d7890103e617f4044407fa3260afa034c0c300d229bc03f87190006187c56980c300961c84458880d1d6229aa043ca6f0e32012c30f8ad31f7229aa034d23903aa51b40438069004a3c741c38185219e2e2a0eac36317a901fe4e1807f166a030c3b381df14de0eec71c8af303a9077e173806983be1c2c03483e1247223943348f530ada227a034c1fd03c2077c38581af03ce0ec4a1d88f303f235c403441fd94de030c0ea41e183be078451681e78512473a0f0d23b0e32077c2d7875507ca15fc3748f9f1669077e38c868e83ab28b410f8b5b207a07520eec0f9145a087c40181d5848a2eda0dcc719256a07ac0dc93ad0d3a2b6a0dcc719256a07ac9d68a8683671c6420481ea835f06bc38c800b0b0506be0058719035e17842c041af8b4e16520d6ce4f1a8a123472941a99a9e) (ReplayFast.packedGroup 6 0x68422e8515024d068644c81e6831b08ac381825b01d1013e0278a1d0319013e0bb818d0c2215dc2d885af009e16b40d0845b024d068600587030ed21a345ac8071000e0a620c6c76901bd062e2bc8a0c800f001c0dc4187800e0d320bfc0070a7d05f60038ae282f3001c5fa416d800e2c2a094c007025105a6003857a82c3001c7a3415d800e462a0aac0070cc505160038e668267001c7b44131800e3cea08ac0072665041600391228207001c99340eb800e41da070c007252d037e003918681bb001c30a40d9800e085a065c0070431032600382cc8183001c39f409f800e1b8a036c23b001d012600780c300da087c11d81b2801f01b4097800f009204ac5f7947916910126036812f001e047400bc0c3035d003e0ea806d025e005c4508b2d01f21c6c4578f5d0e3204ac36b86df0f16003c06181eb009216040d68bc3177e2f1c3a283b1045e16e490d4049800e04bc2d982c6802f030c00b871903d62b045d08fb91491005e061806d01f204bc2568dfd03aa2cb438d88b7111e22c444b871903d6105c56d8aa315ae2b844908321100632d4311818d0d4e197c47f80490266197410285230a42051400b87fd0d3a0a9434b408f8b520032036c00f00da2cd2043c0071f7d01b6047806d010d023e04787190b0600842c0408f8eda023c0348a6f03b9023e537806d16f1022e384873080ef05dc0458511071d01d62e88176801b023c635800d00ea2ca408e8cb880eb0acc59f407384ce1c4c3374065888605da006ca5d02ee00340328c70801b2b3c060813501b217e41b08073001a3f644598edd0e3e3ee49c8821f05be22c445788b906460c945c487dd1f9e1f2c0be817f02f6123c03a8077039e06840c387d30fae1f543df8145103e032c0b4846707ae171c983400d801a2f6a039cacf018204d44b981bf116222e43ee880d0d4227143e58131043e08945c4817f02f601dc0d581a5013e0724344879a80cb030406c85790192030c0a88577001a03743978065187a02b43e3817b02fe0564039838b174a0c848a3843b091642f40754065801a030c06c857902a2030406480dd0bf20384032807500ee0e2c06f87c7104e21a40bd816302ba05845c38b9f153a4adc52392430a3e216c43286c906461f940d281870fa61f643ea814510fa119c21e842d1e6e13842e680cb079a0fea070c00d018603642bc81510182032406e872f0ed205fc3e390fd01bf03244068fdf10ba4adc5cf40dda17a4b3469f90cf179d03660fd800d801a2cfa034c0071121003600680690eda0f640da406998ce01a406f8c6e80d303742fc80d918e201a415340df801a036463881bf115e3d740348c730e8a47cc63640dd801a1c541c3837681b3082c00640d1815a220a064c13502722ae2062c1150f5d003600680c518e225cc63540c5801a31c40608bb1159e03e40d680c48183030c5b7400d81862dbc006857718b2297406090351761030600685791881003600685750e0e030c52e8b6f0182440c63540c182ee2ec4620832108860372006cc59001a31cc81380c90e06034463980c90e0603048818bae818331cc064870302ee058c4658393220626f4634400d8e8217b406180c10b7e00345a280d9141d003606085bf0e8217b42be800d14ba04d454e80d982c60e4c8da8e7e801b05dc0068a170b7e3f7c40888870bf628e42d98ae4801b16fc37c817701b22a740b18fdf10163f3c2b2846d001903662df86f909ce46b47248883078a1f7440681a503560cf40c082c1063e4aac57b40c181862dcc5658bad09ce2962047c69918dd00d638a80e0801b232c566400781b21b9c372800d0d1e0a4c13f828b0c9e001a006c00d01b201cc37386e5215e454c0018d1f1a1e0a1c0608034803f007c0bf4053820a3de2003c0d9000e42bc6718cfd000a1aa4661401f815a1f1a006c00d02060364003873b0dca1ba43758101050e412c04290af003e015414982d702aa037c029808e82ab001c39d82d70e721b9c39986e5161e332c6668cd1000218dc15d8b36801b040c06c80070e721cec39986e90dd602f4143800d02aa412c857829305ae33246828ceb161e0aec0b641558dd202f406c80730dce1bac012865b189229b45bd8bbb027205fc3e6905e801b1a940818c93078a0364143810102ee412c04290af003a00e402a829304f605e486e90c514de062c3408155001a3394060848719d1003600381e119fe335c6668ced087a00320f0c2df03c233c465e843f1ce10786102944b0fde1f9c2e1418b800e33246828ceb19ee095c66e417981b2001c36786d506a600947c5837e82db2804591813915e1055637386e9152d0526082884c8207040c6868177029212046854149800e33f406c86e70dca0524687410381b2001c67e86e70dca040c0a4c28b0d1e338c13f864f000a1aa48578cc28207036408190b11a11040e687817708fa342a072ca7b0272315206cc1770206036406080070dce1b9437480e51966329c0aa8cad02da0a64652868f040a193ca2586a90fee327c4218463195e32c426c8427029105b607280c1196632bc240944882ab03040728cb308f632ba072c0c101ca055468a847f1a35055606080e51a3612146918155051234320aac6e70dca0304691868f0c9e346c06c8cf502061ba4674944d0d521fdc663884308c6348421384df0293)) (q (ReplayFast.packedGroup 6 0x8e46424057801e015c048c02108dd015e9d7803500ae01b60258b3480c714bc0064057878603744d8404b806a003c02480250186015c229821f0462090400c812d1f7a016201ac7eb00c62c5a00bc01300920e1c019846a8027012459a800f0a8200dc009400f802e07e411d806d020e081c00b81f90476003c458880d00c6012c055833d0d8a02444578f5d01f2030c0a8806d00e202f438c8345077206443a38e3d1cbe0f1413e80350afd02ae00b81f900c6030c1e04091802e07e40dd80bd0e32018c3b780ab01860c2400b81f900c6012c05e8071047606eca3b812f07720d1439b80f90186054403687191c7a397c147857f01ba1c5450c8243012102ae0fc801701f2018c1038a49082e27aa02bc0b7025e2284923819a80a341b4006403794d200dc10383390c6a07a201bcb3b1506081c0df88b1004a014421d863b043e041c59d8a831a5e0ed401281bf1162081c028843b0c76087c01b82d7015611345798091032a14cc26384c30c6a1c6402b81790e1e1dbc1a2860909ed00de59d8a83037e0cbc45d882d060a00dc1628a0901d2405a01bcb3b150634bc01281bf1162081c028843b0c76087c058869908aa11341da86350e320b54156803701f603dc0828d5c81ef0ed40bb810d05e64b9414780f6821b037409d40fb860a2cec54181bf117620b408d8c2f255a03a61e283f9155102c62d980fb08c901462d98b3b076a2a0c028811d016603a2028c207150606fc4588b3b00a21194169821f0556074c4e240518b662cec1da8a831a5e081c0df88b1021a087c4e2812d0a6241b41a38fb70a6602c4028410d96760ed45798a831a5e05dc10383390c6a1c6416b82cf016202ac1568019273e0c2c04881950276143402b8a7c81d3037c19783b51a5e1c6408e80b101560b147d0862f021a3cfc265834701d20eb208ec65509a613ac06e8eea81f7037c1da9013055a01044d880dd021603ea020c44d0081043619784c11412472431791270edd00662d99389003103a65b18d95093a0422067c59b001902062e4800c80df04d40a5404188aa1bd2009c0130082311c1da87eb15e6002462e806f18f2030c5bc819f04161d8c5ef8c8d1f6a0204006852f019e29ac56981350bfa220c445880d0395020663c8527094631e437c869109a901be3f583b50c362bca020c01300820ed4061806f00e2020462980f9037e02f44588c5507721f747308f63023a0f1456092ad03020f040d2408186a2476a037c041006607ec08e8e60808308ec083806f021a0ed4040830501d2049c147860104ea008c36b8041192a2fac64e8853157a19ba093c08101d2049c0bb813b076a061c22981c082b305dc0c280dd0b01049e1488277051a0a5c32640e982ee251c3468b591afa0e2c288829704ee0612040c3b505ae42bc040868d07160a7a040c3b5021a0704579861b0b01004e6448c4f00260ab49bb4013821a31840378c910dfa0d4c0408013128e04b40bb80c3193207ac82e846d01f21b243658c0510ce00cc24d896717cd0206037810d076a02043dc8c9118c205dc2368c350a2212441c58f12810334bc64c80c303d604bc10f824701d204b40408adb020b04d453a4081971e02042da81a281d339b40df406f9a5e0cbc0c791e880af0ed431a869900ae0d4463e806f189e38fc004876318c2373437c85bf155e3922037c699076a015c1a88c7d0c6a15040378dcd01d229d2037cb0d00dd03a638980c3170202b409c8fe70f8e220c0bd880f18c217f40ac800d0a6a01ce2dc857080af1a6431a8df300ae313c6e3916f01d1015e004832f00ae2c9c1f5819880af18d46e380c303d61a640048c611be606fc1da832f1b9a057c0068057025a04d44da8ada80af0ed431a8df30d320024630832f037e37340af800d0a5e1bcc06181eb1c7e3f6410f82cf00ae01cc6b882ab0ede0fa455340e981863542007c1bf001d03260bb843f1875013e7858f070b0e3a6a003c04f162e186402780e901a6482406482271f0e0324003800b06d1032690480c881d3186492f80070bb6177400580e9020a02a498741058af2186492f80070bba176c0748605009e0414093872f0106030c0a8817715024b92093c0c30af2041430c925f000e17742ed80e90c0a05dc0418151141a03da041d0af0106478c2694105800e18640bb8579009e002c3468105215e4c3a082c0c302fd032630c8177009e06ac7bd4007800e18640bb812702b61a34003892b12d9001e309815b0d1a25b438185770192221430c8579009e002c3b48ddd219e0684082826f1bfa001a082d1ef020a0e5c06041a182ee030c597817f82a2422407b415b8e0641440bf896d019235b438188850c3205dc2bb8579009e002c06187690342206c22d925f04b63774867816904de001c23a80f70eaa3d4415889db21fe056a0b4d1ef053207d40b441a1809e48640d041ab8fda049a0d0c17f12da1c0c442861920a621520bfc00b0e5e1da42bc8703019215dc3458007110a18640bb804f018637740bf81270202486486a417fa19e0a540bf93dc81931da47f6404f809e0324143828b12d9032606487690c22037a064c04f001615dc381857902fe05dc3b486130192049c11d818d88b6018439e84d0809f013c18b804f0c260634381876903be3b8420183c3234d06360bb85790ed2063400d802f126a) (q (ReplayFast.packedGroup 6 0x2c45da8a652336216c465868d18f6511463c40a18196036405080ce802b002c0f9876b00760cd407080330296030c64180c901ca30ec0a780150ff23c2202fc05f228d02c60a591c1101e220c09c885d016228fa0b3c13900ca451a0afc68d001500ce00581f30ed600ca016c4750059056622d815882b7082c00541598a2201d20a6c8cb0015052e0a5803b004215f20a5c00b01861c1c8818d50828734fc0738e34825f16f405b407380161c1c039405f80be2dca01dc00b0076154c572405794d609a4538403b8762002c097814305221cbc02b85790ed600ec20f4143801604bc02b872f0af2158c03a412f801649dc36d80570af204bc20a840b287a0ea2097c00b00ae15e43bd92770db2232c1c992eb06aa0b6417d4127824e0424083811b1b25049e0938d9b023a3682093c10d01ce3cca02bc00b0ed64ee2027c057009d00fe01f8d991b4a04746cf403f807e04340738f30807f3cd401f8f3c823301240318d848007000c031c04900c63c5a001cd8d1b0a000c024408f811e3cba00fc139003d03fe5b68b4f170a04ec5a540bd801602f41a040f9801625b464b8be518be16fc09d86f9177e1c240458737168e0f1472440f782ce002a05dca6314e616fc62f40998046295c53340238b8a008a036c08f01ed018e0848f1280af2ba401f80568067038428840238b7a294200bc68b0015004e2c58f1e8023018c036400f811e03e2005c0110026005c019800f018607ac6bc80990046002a058c203119d02463da81df0b15017607385431c69011e0238ae901ce015e78a8e9d0b0e3c42024c049015e046c6c44049825e3632021c0371b06039c7824037823a04346c24033841600cc00840138026003c0fd85af00ae005a01ac0d9001900262ba8009002100666a48e5b015e393a004c575001246cc0094009803200dc22980b100ba51e493081190c8a1b5c90d81430aea02440058009006900de05880911f52006422985750a5a18fc1458797051202ec0248345006e09cc0a58042803315d400c823b016302440938575001205344f491a300161b5c90d803581fe02c404c81eb0047008c4bb803481ff15d42b981fb1eee03fc6bc8016829b15d400941278aea003c0048119229e435c81088d101c61a8c0a684592386093a004c5750012005a074cf091b1200fc78940dd8196049a067c0b7001a037407490b8808f033c78d4021808e005c023802082973c3c01f8f18812b384469c80e71c25020e04a8444808f15e41c980c3008e020c346808703e60542043c0871c75020e0f98082826b34fc01f8e34810715e41c980c3008e05440438e3b010638cc09a8619002904d608e8e34810715e406181510726011c0438e3b08b616bc71a8619002a039c69f808302c9021e0438e331c6a02bc08d8d3f216238da043c1051c69011e04380c30782021c0618579008d033e78f85871d3d02f6695854f0c521c1422884591f9a027a001c0bd0006232c07940bd8022114c0018071003101b605e80ce800701b409a86c7000504ee2df83cb039903f61ae88c880db04d428885b315ca04d4363815901fa01b409d81350d8e3bdc37d85110b6625d45ff84f90a9e15d42fa814b019e149c2e288d710da2992036c13b06a604d436385110b662ffc695867b00d903f609a86c702b204ec1a985110b662ffc695867b07963bdc036c70301fa1d8c2a790b100da037c0b4415997ca09a45ef414b98be09a462e413b826a04ec3638bb904d22efc09dc1351a56144422981fe826b15e40018453002504be0738f20825715fc3b4857f0c4e1cc2093c0b700b2003208ec47b02ed046e2408176821b12240bb4109891a05da083c48702ed041623e817681f711b40bb400d8b3a003207cc59f001903de2d0800c81df168c00640e98bbe003206ec5e3001903660c9800c819716ac00640bd8b4e003205bc5350019029610980a48137001c10d406b80d6281a022c045013502d600389a0816316cc77240ab860a03ba052c25f0429025631a844080db036417f40598bc2003202bc61b01bd012e477800c8017002c53c404980163252023c00b05ed00de0058852806b002c56f402380162f12010c00b002606246f9401980162c6200bc00b1679004e005938a8023002c6f9400f85ca002e00780c3002601240df88b1101a011c229856b0016087c1208019025a0cfc02c400b801e011c00984530b66004401080c30f1602d400b803515e6002c772928d014a236a005c047001e004c22980210022030c05a8017006a2bcc3c585510ba615cc09586d7001620545ca802328f200dc02440178042005c0fd400b8026011c0078b950b660124008802101861c6402580b5001607dc2c0404b8026012438783eb008e003c229856b28f216cc19780110042030c120938300321ab47aa811912a9011e0088b16806f143c30381090b9247fc1ce819704fa0a3c1819126806b003c83680c3008d00460088a41145900962d980de8023003c2d980df0c36003c024802100224eba010c035001e1c640368021078602cc01282d305aa0a0c140828502b100960368025006a003c02b844d08aa44bc01b854f019500de04a86f4804b012438a87130e1e012c0128177006e1c64347834501563c9c7a1836b1d2e02c42368c5c8163012438987150e1e012c012803718be321c2ae85088157) (ReplayFast.packedGroup 6 0x30c0f080f1000e021c0468079011203d40c14089818603140f08151000e028c08f4079818a030c0f080f100f2001c4f78087011a0224002810703c2001c0c14089a15e030c7a7827104ee022416889da8307028c77f41078bee03ec32c921d024903c604380c3018a07840a880071c62028e0c181de810f030c00380c503c2002c0a880871c16028c0a186190019028e857800105160a4413f8e1b1c52095c002400b93de01e41e581a10016028c08b4051818a0142013c11d020e39ec6fc8f151e2e073c0788c0b09b609fc3cd8027000907b677e811d1dfd029605282fc81f303e463d41eb80aa42bc26741e99e0a05946c24039830600e207cc0f914e1079e2dd85c5190500b60af82310059055e09880170e9103fe0af88c0802b005407f40f9802a03e2005c01502ad001e003800a8317062c005408b8116002a0d3c1a700150786904800a826f04dc00541df802a43520eec0152179076e00a936c83af00543a641d5802a08a4005409b802a026c005415382a6002a079c01501e5074e00a8f74839b373c00541cb961a002a05ac00b002a02d2052c0150149072600a8328838f005441941c192f6002a0dfc9c7001506ee00a8bfa83732d8400541b584a2002a0d9c825001506c600a8ad0835f005412a41ad802a20020d5c0152415069600a82368347005421c41a1802a08b20cfc015234d066e7f4800a833300546b941978cee002a0cac7f30015064e00a867c83231924005418f802a36ca0c4d24f0015061e00a93fe830b00549424183802a4b8a0c0c72b001505fe4a8800a82f7418c00541799afa002a0bbcefb001505c600a903882d725b40054169802a4a920b0c0152225056e4b8800a829b1d8c005414b8ed2002a0a3c709001504f6383800a82631c14005412b8e06002a092c01517b1045e00a8bd0822700545e64111802a2f7a087c0150639043600a83f4820700545134101802a2d3a074c01517cd039600a8b8c81b31cbc00540d78e62002a067c015160d030600a8bec813f1ca400540998e5a002a00cc00b001a00643978e5a803319ec00c800d04f638941438e1f040a026471782dd0526396c8578001100a27dc7274099801a0a34147801881070054195403b80762b0203ec03b1535011600a8412807b075c5224039802a3d12015c67322e21af2009d02500aa1cf4a42882124a5003600a800b001a030c0158e37002600e40fd857700a203d47894039801600f401c868d007a00340098f09010626c403e403d802600ac71b90cf1b1200f400590cf1b12067400680450e521a3422d84ad0262045c6fd4051801615dc345812a80270054005802b001215e404c805100ea026c0094099801600542bc80090a8200ac71b800d0aa601143948727219e362401e81fb033a026474f8111027a1ecc3db87cf0f2a027c8fb8e7c813f00540fd920b26da4a9400680c303ae51c457581611de20f0c10894331d6d02660d880c0808b3c4c86780488027003404c80128057030c789802b008a019e8258074808b0974022881a8057412c024400d818600346c4802b05b603a412e881b00c6011600587270c7a040a015c00b005615dc004801f001a362407480630e520114070845a808b002c0068d890d1a018a015c0150016075c0068d8902e246d4015812506661c2404f80450af207ec0318b4903fd011600587090666027c006857d16c203a431e873c80733c2479081051e250036005801500721c24080809b01860114952936d27ee4ffc6c880d703b607641298f1f06ea0de417a826704fe0c7c9ed883321fa07fc99b873518aa00349228b84808b002c01c835316c2339c857827f05223adc6fd800504c63bc201cc00b020201142bb91b519ce4e7c857808502ca39f475b8e3700723c24033810f0c163c7c0e88f13020a108c2728f2104fe0a440028ef1203a081416e816a808b42bc080804500720212022c00b002a37ec9ff8e7d00ce4fdc0ec8f0103b63c7c952810126da364474f81c703f6067404d80cf000a09c413b8eb71de240743fa804505be1e8c3cd8f231dd2051c6968f38819f00549ff8e7d27ee076478092a502024db46c88e9f0226433c78480cf0ea23ada067c3570306108c78940c983022d9406c405f98860194621805f16e503162bc800a807700540fd80c9018a00ec005800701862dac5d184e7149900ee06180c9002a2f4401d8b668193002c064876916b2311c350869f163e01a461140c9818a156c2be40c5987e023e00a800b0aee07ea046c577001500ee524927d174100861c5800a803f07ec00ac00b0726002c0ad803b0042053404680150296030c3b58151066a1a341e0801f15822b4c56b8aa315c21a8403286f70c420c845438e330d9a116c290808e803f002c3b5802100760cd4346815b029603245358c4718f22ee40628321003e043476d40c980763ae4032869914ea00ec06180150782153443288130296056c3e440c58296034430140b1821a007a050d16d0015023601d80c4802b002c1de8015011a2da43b58aab166900d62dc85bd019600d2019c6f70df2317a00ac00b0076005462a820b17421bec3b581f301c2308c6218033077a0cd42be814f014216f446b8f1f078a1e4c20f8279069102860f781f30142400200ac00b03e600ec2be876b066a082c07081ef0296400400a80a10a42)))) (q (q (ReplayFast.packedGroup 6 0x8c00180c3126a00b400b90af0006022c56a81ba805b00240f240239bfa09c407b40138026339c00f8013004600240168075023200c4321873c805b00b40114031818601d408c87fb0c860184a4280b90495004e0118013006200b408c40318026027c011800902be007c07081588027004c018800304fe061c9d54031a15e000c045801f209606ea009c023215e002400180c300662c249fc8013011606ec01b401380460024857815f0062116c8588013003d00c60118033000a0a4401b80411dde00c47764041833a00fc75a8eb300630474018403f85ba42bc2ad800306a64c8c3f7879d0fea37e46fb811d10f600340a48dfe8003000c1a98e290002098c70d4037811e008a019c27f004642bc00480030186022c08a93f90376007a018c00d005b000c0f88170804b000c061893503c9008e2be8025005a03242298023003e339c0e1402d805a009401880fb02be03e2018c02d006216fc0228f14806300941a28e7902be054c78c80af023604146c7800d21623c3a016cc5b18c6317c019857d18c21a9c26a801f008a012a013c0f30019009600180c30356079200ec04701dd000e001801d004a02340c3402580064fd400ec003003a00940b5814d0256078c04e879300f605bc0bd812302aa04a200ec003003a02348da401d8006432c00e83b50006453c3c98025003e06142db80cb13be032486485110b7a00fa012c01d000600949fa8179039a08ec00483b500aa05943158d7108b9009600e823b1bfa057c295401d800600740a5808d27ea05cc0ba803101c6069459a81b304d6057c14e401d800646d4001801d030e008e0e48074803b000c004801d0e7a431200ec15f0006063c0c38118800700742ad802302be014400186290c8a0094363857c804b008c0af8003004a03dc13881188007008c012823b02be01440168003006e0b2401340378092003401b806303d1000e016801d0ab601442be8023004a08ec0af80d306aa028c0068003008500b667380258046057c6fe920d00810076011801d024a00946fe8056804f028c1aa4025804608ec0d7801d8046057c00e86290c8a37f40988051004a2e5405e8557257e01e47408e3b04e20132012c01d00a215f4011815f036618a46fe823101da1cd4098805100ee311491b8144803b030c00e8c5f001200945388c4b177e029c5be40258046057c0b58c96803b008c0af816b004a318c011815f02d60144004813d005a035c06487350e6e311491b80ff003a009c02b805d00be3d3c17e8ba680bf05ac14e81b1017d01760b5808504e24d0c05f40578046057c004802d0083193414b82af04d6034c0b240278046057c11d82f3055d009637b80270186008c0048051004a287c5d08b4b176a02b4039922e804b057c1e580570082009202bc0c300ba2dca020c15f02d601fc0398e78804f008c0af80c317562db401286a718c1009619083cb162a106415e838c8047008c0818023004a01440138a1f14ca01cc4cb402380a201045da8041004a009c01180730bfa220c42e80c317422d2c5dc806525d101060208027004a1bec1e5805700bb01cc724405780a2008c02f404180a2009c00f81110d42033c34f80b30225009e028857d004700940288009004e01e42d98023013e287c53581030d42010406f89f88083247c52a4023804e040c50f8051004e010402b80250e82030c5078009079601fc78185b90176008c0d190eb010202fc1cd80a4804f00943a0804100a2030c01c80f1004e206c0334027801a002400f819d0e82011402e81c7011242bc86781ed004e37b2044d2d9023e1d0c6c7402580a20304054808901a200240a68c5b18ba053c3508c25004a2c92044c0c1029a04ac04480510186034400f81cb070606f402f814f1812308a02fc0c316e62ed463c832100be2992029c053029205ea054c0a90182014403c81cb003d02a6060855b015203ec028857d013607546c2800d00ea155c02e40c1815229ec07a80c1178d03d664680510192318c047866d016700241da80b28193320c288932d001902ce0208051018616dc05981c903b6134c92994850e7a206c867918504d6075c14a40c181f6474a054c04114e2010402880c301522f046438b7f0642030462f800902ce3132060c0c316fe156c0b184e70afa2b640228e7f03ce012a054c089008202a406480c100823212064c0c316f903060288c7b0012317c0a6812b00a23944350880d10e22efc59c84e71fbe2b5c09681db037e05a487f80c9076a16d40e240a9811201040288c4b029a04ac06180a918ea30245ba40a9818601945be814d025604e4604914706422eca044c051018204440a686a10d3e033c00f8133022501fe19083cb1ba64b5415e835a80831fac098801701ae1cd40289237011201fc054815701e201044d840f180a20722054c1c9002e4894054808501ea043c0b082f10ce502a60698fff219e042a03fc0890262005c06b8051018603c427c807f020e034c0548fff103606ec085c1d301e9041e27c80170186041ca4293dd02ca0a5c07a826503a5041e27c8131002e035c1e890af024d03d600b80c3053a0a7c130820080ff04c400b80d70e6e1cd405989b1266210bc03f880903ad03c602880d183920032051c10b021d0226028801e810f03442fe4073825e01ca03cc51107060032028c051018a) (ReplayFast.packedGroup 5 0xf2c41483fa80030364000401181320002005c017000200840088193003e001c00e81dd02620314007801308b6497c39e90cf033e184c046860b02ae46d404c8019129e002c02d8524801706340054019800204c4008801f033e001c0c9946880170004003802101861af406f8d5b02a20ac400d800b0d5e006404a8aff035204240738e52803b0764086401b82a234cc4ed8e451c8638ac70684e905c207440558140802700040988011003e07740cf80070326000c13d92d680230044009800f0fd5004e00080990265004659a800f832e0002006cb4b02020f2c5c2400580420002001c00101b204fa000c00102d6057c006801d000a006c008873d0002000c007829506de0652006c001029a000c0a3801b03c6004c00280110e7a521422d800d000e05748c286e106da01b40bb856d0121007600d800500221cf4000800700062a342be8195086605b2007c001029a000c0a3800f001a0a8a00dc00100060fac0008003001e056c45a8374801f00440008007001e17a42be400f800205fc00980050022116c007800102f613bc06a817f000a059402340138002000c00983eb0301004e0008013000606d40e0401380020014008845b0e7a004c09b81cb2821004e0008011000e01642be4011801a000c0618009034d00360028001000e024c00d802f012e033406d8519001a07d423080090312009400e400d81420002002c005001200340028093012e062449a804f002100360008007029a000c061819b03c900160008007000615f400280750592004c00683eb000205ac0ad86690d7500360008aa10005001600080070afa00040b5828b052242bc006827f00090036000800700a60034013811d0045009e0008007003e3acc776819d007d008e00183531dde3ad41318df8802717a4277817a8003008c00180130296066c589802b0002030c00980c502a20f0401340018186004c00180c502a206e48578291051609fc00283c1000100ae009814b01c1008e00180130296066c061802b0316004c011814b000600b404685af006203140cd80c302a2051c5488e330e7a00cc013c143004d00ce85881ea8063030c00180c502a2052c0cd81b900ca279409a90af05220a2c13f8001000900b600980030046052c0cd802d00ca080c618402d8026000c0a5819b018a116c0618151141a38ca011c013018a008c01d802b8026052c001819b02661faa011c0130296000c062819b1635004e009800304ce005c01188d91589008e001801304ce00b40c88737002e008c14d947f00620db46b580eb0d6e04845088083005500c6001814728c900b6001817d0ad22352011c013003e)) (q (ReplayFast.packedGroup 4 0x3c0058003170a2df45b6800901f6058c07e92208027003c1a9800316e6002c01c801f170a00545be8b53007a01ca007c0051695001e00980c3000e003c0a58069140d004e00380c300d6007a007c0c30f06001e0078007000a0392007c007001e004c0a58019002e001c0028bab0036372c44c83be80372bf400d81e11545006e92e8fdb00dd0066008800f000e310c002801103c201f2007c0070032005c00780071fce00145d54019802200145d040178022003c00b808d000e00145d08087101e02dc01a801e802f02340038013800a2ed2007c007000600145e340078022001c08b8321228e10ec0d781790331001e3c48011000631547ef881110c6221c19092b7228e000c003808d001e029c641400f8162180a003c003014e318a001c007003e0044003857d001e037400880b5019a000c0a6800b000e06fc0d6809b08760014061812b0396116c7d992d305fe0a6410f823b02ba0c7c00988cf10ca204c19d896280270044588400f829a03840088003000e0534095845b00523d6c0078d7b047606dc36f83a30411000e0ea809b0005004600880c523ba007a004c009000a1a9c5e1400980121a9c36e400980121a9c07440098d4e193c3a08013001229d409d8f611cf203141dc40139f8e004a004ca7518c23d8400483b88027) (q (ReplayFast.packedGroup 2 0x30c507800b0012001450f807104760c841e58a71206e031c1c68305049a26a480c400b800e040a004cdc7000f030c0028011000e003409c800318aa004400680070272003c5d08011000e003409c8117119a3b64004800b1895003e008800d000e04e408b83cb17410036001800f000a0032007c013011a) (ReplayFast.packedGroup 0 0x400180072545000e003800314f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34161 : (runProg 6 (evenMask 217) (s34161,get4 s34161 0) p34161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R Z810 u76 76) 80),(R Z4783 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1634,(R Z5680 u100 100),Z1634,Z1634⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z7003,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z166 u20 20),Z3758,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),Z4927,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1824,(R (R Z5850 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2674,(R Z7255 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4030 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1175 71),Z5238,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2043,(R Z6506 u99 99),Z2043,Z2043⟩,⟨(R u57 Z3034 57),(R Z7736 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4555,Z599,Z599⟩,⟨Z1421,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1421,Z1421⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6839 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3612,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,(R Z4828 u76 76),Z881,Z881⟩,⟨Z1659,(R Z5713 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨Z1023,Z4961,Z1023,Z1023⟩,⟨Z1908,Z5958,Z1908,Z1908⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7370 u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4109 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7761 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4638 u56 56) u120 120),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u93 Z1485 93),(R (R Z5470 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2346 u125 125),(R Z6867 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z4859 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1724,(R (R Z5765 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2596,Z7140,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1095 54),(R (R Z5018 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1955,Z6058,Z1955,Z1955⟩,⟨(R Z2877 u117 117),(R Z7578 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z473,Z4275,Z473,Z473⟩,⟨Z1317,(R (R Z5311 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2136,Z6739,Z2136,Z2136⟩,⟨Z3211,(R Z7830 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4683 u56 56) u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 Z1545 126),Z5502,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2408,Z6896,Z2408,Z2408⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z4883 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1762 u100 100),(R (R (R Z5811 u56 56) u117 117) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2637,(R Z7181 u99 99),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z329 71),(R Z3983 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6358,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7616 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z500,Z4343,Z500,Z500⟩,⟨Z1369,Z5376,Z1369,Z1369⟩,⟨(R Z2212 u44 44),(R Z6769 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z746 71),(R (R Z4739 u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1586,Z5641,Z1586,Z1586⟩,⟨Z2439,Z6931,Z2439,Z2439⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z4793 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,(R Z5692 u100 100),Z1639,Z1639⟩,⟨(R u108 Z2486 108),Z7026,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3763,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1011 84),Z4937,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1831,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1831,Z1831⟩,⟨(R u84 Z2696 84),Z7270,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4047 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5247 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),(R Z6538 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7743 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z626,(R (R Z4578 u56 56) u120 120),Z626,Z626⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6843 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R (R Z4838 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1674 1),Z5732,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z7118 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z288,Z3835,Z288,Z288⟩,⟨(R Z1049 u29 29),(R (R Z4988 u56 56) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1922 u117 117),Z5986,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,(R Z7494 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),Z4215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5289 u56 56) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2097 57),Z6714,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3114 108),(R Z7769 u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4650,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5477 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2382 126),Z6881,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R (R (R Z4865 u56 56) u76 76) u120 120),Z910,Z910⟩,⟨Z1735,Z5778,Z1735,Z1735⟩,⟨Z2610,Z7147,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5025 u117 117),Z1114,Z1114⟩,⟨Z1968,Z6094,Z1968,Z1968⟩,⟨(R u57 Z2946 57),(R (R Z7590 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R (R Z4301 u56 56) u120 120),Z485,Z485⟩,⟨Z1336,Z5322,Z1336,Z1336⟩,⟨(R (R Z2160 u44 44) u58 58),Z6743,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7848,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4698 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1559,Z1559⟩,⟨Z2423,Z6901,Z2423,Z2423⟩,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z4890 u76 76) u117 117),Z958,Z958⟩,⟨Z1768,Z5823,Z1768,Z1768⟩,⟨Z2646,Z7210,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4002 u76 76) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5202,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6382,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7647 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,Z4431,Z519,Z519⟩,⟨Z1376,Z5380,Z1376,Z1376⟩,⟨(R u108 Z2219 108),Z6794,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u80 Z787 80),(R (R Z4747 u76 76) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u93 Z1591 93),(R Z5649 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2444,(R Z6964 u99 99),Z2444,Z2444⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4797 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,(R Z5696 u100 100),Z1643,Z1643⟩,⟨(R u108 Z2491 108),(R Z7046 u99 99),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3795,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1015 84),Z4947,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1871,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨(R u54 Z2722 54),(R Z7276 u99 99),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6574 u99 99),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3058 121),(R (R Z7748 u28 28) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z632,Z4591,Z632,Z632⟩,⟨(R u84 Z1435 84),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2321 u61 61),(R Z6849 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3621,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z7128 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z3859,Z292,Z292⟩,⟨(R Z1072 u117 117),(R Z5000 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,Z6006,Z1928,Z1928⟩,⟨(R Z2850 u56 56),Z7513,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z446,Z4231,Z446,Z446⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6721 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,(R Z7800 u99 99),Z3119,Z3119⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4662 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5485 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z4869 u76 76),Z935,Z935⟩,⟨Z1746,(R Z5785 u117 117),Z1746,Z1746⟩,⟨Z2619,(R Z7155 u99 99),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),Z3915,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R Z5043 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),Z6138,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),(R Z7595 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4310,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1340,(R Z5353 u100 100),Z1340,Z1340⟩,⟨(R u108 Z2166 108),Z6750,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3246⟩,⟨⟨(R u7 Z723 7),(R Z4716 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u29 29),(R (R Z5614 u56 56) u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2428,(R Z6910 u99 99),Z2428,Z2428⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1787,(R (R Z5835 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2661,Z7227,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z338 7),(R Z4011 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5207,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6418,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7692 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4486 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1386,(R Z5399 u117 117),Z1386,Z1386⟩,⟨(R Z2241 u99 99),Z6810,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3317⟩,⟨⟨(R u80 Z799 80),(R Z4768 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1597,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1597,Z1597⟩,⟨Z2450,(R Z6982 u28 28),Z2450,Z2450⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3606,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4807 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1650,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1650,Z1650⟩,⟨(R u108 (R u80 Z2498 80) 108),Z7084,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩⟩,⟨⟨Z247,Z3806,Z247,Z247⟩,⟨(R u84 Z1019 84),Z4951,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1897,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7322 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4087,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6630 u99 99),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3071,(R (R Z7753 u28 28) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4611 u56 56) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1475 93),Z5459,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2339,Z6860,Z2339,Z2339⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u84 Z902 84),(R Z4851 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1706 u99 99),(R (R Z5750 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2579 54),(R Z7134 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨Z1082,Z5013,Z1082,Z1082⟩,⟨(R u54 Z1940 54),Z6030,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7532 u99 99),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z456,Z4263,Z456,Z456⟩,⟨Z1288,(R (R Z5304 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6731,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),(R Z7818 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4670,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u126 Z1539 126),(R (R Z5496 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z4876 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R (R Z5793 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2632,Z7164,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z3955,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5050,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6202,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7607,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4331,Z493,Z493⟩,⟨Z1361,(R Z5362 u100 100),Z1361,Z1361⟩,⟨Z2187,Z6756,Z2187,Z2187⟩,(R Z3258 u125 125)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4727 u56 56) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5622 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2433,Z6923,Z2433,Z2433⟩,Z3449⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3750,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1003 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1791,(R (R Z5840 u56 56) u120 120),Z1791,Z1791⟩,⟨(R Z2665 u99 99),(R Z7249 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4019 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6450,Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z7715 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z548,(R Z4510 u100 100),Z548,Z548⟩,⟨Z1390,(R (R Z5405 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 Z2280 108),(R Z6829 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3321⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4777 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5673 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z6994 u28 28) u99 99),Z2454,Z2454⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z4784 u76 76),Z811,Z811⟩,⟨(R u80 Z1635 80),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z7011,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3759,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z4931,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R (R Z5851 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2680,(R Z7258 u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5241,Z1177,Z1177⟩,⟨Z2048,Z6514,Z2048,Z2048⟩,⟨(R u121 Z3045 121),(R Z7739 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4559,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1422 84),(R (R Z5415 u56 56) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6840 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z4833 u76 76),Z882,Z882⟩,⟨(R u1 Z1663 1),(R (R Z5714 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z7100 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,⟨Z1030,(R (R Z4963 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1919,Z5962,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7372,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4111 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5276,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),Z6682,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3102,(R Z7762 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4639 u56 56) u120 120),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u93 Z1487 93),Z5472,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2347 u125 125),Z6869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R Z4862 u76 76),Z907,Z907⟩,⟨Z1726,(R (R Z5771 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2602,Z7142,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z5019,Z1103,Z1103⟩,⟨Z1957,(R Z6062 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z7581 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z476,Z4279,Z476,Z476⟩,⟨Z1322,Z5317,Z1322,Z1322⟩,⟨Z2145,Z6740,Z2145,Z2145⟩,⟨Z3231,(R Z7832 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z696,(R (R Z4684 u56 56) u120 120),Z696,Z696⟩,⟨(R u126 Z1546 126),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2412,Z6898,Z2412,Z2412⟩,Z3428⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨(R u84 Z948 84),(R Z4884 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1763,(R (R Z5815 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2640,Z7203,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),(R Z3986 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5196 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6362 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7633 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z503,(R (R Z4358 u56 56) u120 120),Z503,Z503⟩,⟨Z1372,Z5377,Z1372,Z1372⟩,⟨(R Z2213 u44 44),Z6771,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z748 71),(R Z4742 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1588,(R Z5643 u117 117),Z1588,Z1588⟩,⟨Z2440,(R Z6949 u28 28),Z2440,Z2440⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4794 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1640 80),(R Z5693 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7043 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3764,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1012 84),Z4939,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1834,(R (R Z5860 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u84 Z2701 84),(R Z7272 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5249 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R (R Z6542 u28 28) u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),(R Z7745 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4579 u56 56) u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1429 84),(R Z5439 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6845 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R (R Z4839 u76 76) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1675 1),(R Z5734 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z7119,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨(R u93 Z1051 93),(R Z4992 u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1923 u117 117),(R Z5990 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2838,(R Z7502 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z436,Z4218,Z436,Z436⟩,⟨(R u121 Z1270 121),Z5292,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z6717,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3115,(R Z7777 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4652,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5478 u56 56) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2384 126),Z6884,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R Z4866 u76 76),Z915,Z915⟩,⟨Z1738,(R (R Z5780 u56 56) u120 120),Z1738,Z1738⟩,⟨(R Z2611 u118 118),Z7150,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z3885,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,Z5029,Z1116,Z1116⟩,⟨(R Z1971 u118 118),Z6114,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2947 57),(R Z7591 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,(R (R Z4303 u56 56) u120 120),Z486,Z486⟩,⟨Z1337,(R (R Z5324 u56 56) u120 120),Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),Z6745,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3242⟩,⟨⟨(R u7 Z719 7),(R (R Z4699 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,(R Z5596 u100 100),Z1560,Z1560⟩,⟨Z2424,Z6903,Z2424,Z2424⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R (R Z4891 u56 56) u76 76) u120 120),Z969,Z969⟩,⟨Z1771,(R (R Z5825 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2652,(R Z7217 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z334,(R Z4006 u76 76),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5204 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6394,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7650 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z535,(R (R Z4459 u56 56) u120 120),Z535,Z535⟩,⟨Z1377,Z5381,Z1377,Z1377⟩,⟨(R u108 Z2221 108),Z6795,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u93 Z1592 93),(R (R Z5650 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2446,(R Z6972 u28 28),Z2446,Z2446⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4798 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1644 80),(R (R Z5698 u100 100) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z7048,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3799,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1016 84),(R Z4948 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1879,(R Z5865 u117 117),Z1879,Z1879⟩,⟨(R u54 Z2723 54),(R Z7277 u99 99),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4075 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5262,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u100 100),(R Z6602 u99 99),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3059 121),(R (R Z7749 u28 28) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4595,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1438 84),(R Z5452 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2325,(R Z6856 u99 99),Z2325,Z2325⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R (R Z4847 u76 76) u100 100),Z897,Z897⟩,⟨(R u65 Z1695 65),(R (R Z5744 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z7129 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1076,(R Z5001 u100 100),Z1076,Z1076⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨Z2868,(R Z7523 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z450,(R (R Z4243 u56 56) u120 120),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R Z7801 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4663 u56 56) u120 120),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5489,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2391 126),Z6889,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R Z4872 u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R (R Z5786 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2620,(R Z7156 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z3931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),(R (R Z5044 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6142 u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),(R Z7596 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4311,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,(R Z5358 u100 100),Z1341,Z1341⟩,⟨(R u108 Z2173 108),Z6751,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3247⟩,⟨⟨(R u7 Z725 7),(R (R Z4722 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u29 29),Z5615,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2429,Z6912,Z2429,Z2429⟩,Z3445⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨(R u84 Z1000 84),(R Z4897 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1788,(R (R Z5836 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2662 u99 99),(R Z7241 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4014 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5210 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z6422 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7698 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4494 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1387,(R (R Z5400 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u108 Z2269 108),(R Z6811 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3318⟩,⟨⟨(R u80 Z800 80),(R (R Z4772 u76 76) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1598,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1598,Z1598⟩,⟨Z2451,Z6983,Z2451,Z2451⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4808 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1651 80),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z7085 u28 28),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩⟩,⟨⟨Z268,Z3808,Z268,Z268⟩,⟨(R u84 Z1020 84),Z4956,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1898,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7354 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),Z5271,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6634 u99 99),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7754 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R (R Z4612 u56 56) u120 120),Z647,Z647⟩,⟨(R u93 Z1476 93),(R Z5460 u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2342 u125 125),Z6861,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z4853 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,(R (R Z5751 u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2584 u58 58),(R Z7135 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z297,Z3864,Z297,Z297⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨(R Z1946 u46 46),Z6046,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7541,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z459,(R Z4267 u100 100),Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7820 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z690 80),Z4671,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u126 Z1541 126),Z5498,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6893,Z2402,Z2402⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z4877 u76 76),Z943,Z943⟩,⟨(R Z1759 u100 100),(R (R Z5799 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2633,Z7165,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z326 71),(R Z3974 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z6206 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7612 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z496,Z4335,Z496,Z496⟩,⟨(R Z1363 u28 28),Z5367,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R Z6757 u99 99),Z2189,Z2189⟩,(R Z3259 u125 125)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4734 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5629 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6925 u99 99),Z2435,Z2435⟩,Z3451⟩⟩,⟨⟨⟨Z163,Z3754,Z163,Z163⟩,⟨(R u84 Z1004 84),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,(R (R Z5844 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2666,(R (R Z7250 u28 28) u99 99),Z2666,Z2666⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4022 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1171 71),(R Z5218 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2031,Z6486,Z2031,Z2031⟩,⟨(R u57 Z3031 57),(R Z7716 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4518,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6831,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3322⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4780 u76 76) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5675 u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6996 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4787 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,(R Z5686 u100 100),Z1637,Z1637⟩,⟨(R u108 Z2481 108),(R Z7017 u99 99),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3760,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1009 84),(R Z4933 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1828,(R (R Z5854 u56 56) u120 120),Z1828,Z1828⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7265 u99 99),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨Z2052,Z6526,Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R (R Z7741 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4570,Z621,Z621⟩,⟨Z1424,(R (R Z5416 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2295,(R (R Z6841 u28 28) u99 99),Z2295,Z2295⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R (R Z4834 u76 76) u117 117),Z884,Z884⟩,⟨(R u1 Z1666 1),(R (R Z5722 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z7102,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R Z1044 u29 29),Z4981,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1920 u117 117),Z5974,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R Z7378 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4119,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R Z5282 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),Z6710,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3104,(R Z7767 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4640 u56 56) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1490 93),Z5473,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2377 126),Z6875,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R Z4863 u76 76),Z908,Z908⟩,⟨Z1729,(R Z5775 u117 117),Z1729,Z1729⟩,⟨(R Z2607 u118 118),Z7144,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z312 7),Z3881,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z5020,Z1105,Z1105⟩,⟨Z1961,(R Z6074 u99 99),Z1961,Z1961⟩,⟨(R u57 Z2941 57),(R Z7588 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z483,Z4283,Z483,Z483⟩,⟨Z1326,Z5319,Z1326,Z1326⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6741 u99 99),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7834,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z703,Z4686,Z703,Z703⟩,⟨Z1553,(R (R Z5506 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2413,Z6899,Z2413,Z2413⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1764 u100 100),Z5817,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2643,Z7204,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),(R Z3990 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5197,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7634,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z514,(R (R Z4359 u56 56) u120 120),Z514,Z514⟩,⟨Z1373,(R Z5378 u117 117),Z1373,Z1373⟩,⟨(R Z2214 u44 44),(R Z6772 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z749 71),(R Z4745 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1589,(R (R Z5644 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2441,Z6950,Z2441,Z2441⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4795 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,(R (R Z5694 u100 100) u117 117),Z1641,Z1641⟩,⟨(R u80 Z2489 80),Z7044,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4940 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1837,(R (R Z5861 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u84 Z2707 84),(R Z7273 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5254 u100 100) u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2058,(R Z6550 u28 28),Z2058,Z2058⟩,⟨(R u121 Z3056 121),(R Z7746 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z629,Z4587,Z629,Z629⟩,⟨(R u84 Z1431 84),(R (R Z5440 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6846 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R (R Z4843 u76 76) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1680,(R (R Z5735 u56 56) u120 120),Z1680,Z1680⟩,⟨(R u121 Z2542 121),(R Z7121 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u93 Z1054 93),(R (R Z4998 u100 100) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z7503,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,Z4219,Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5294 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),Z6719,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3116 108),(R Z7780 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u80 Z679 80),Z4654,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5481,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2386 126),Z6885,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z4867 u76 76),Z917,Z917⟩,⟨Z1743,Z5782,Z1743,Z1743⟩,⟨(R Z2612 u118 118),(R Z7152 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,Z5031,Z1119,Z1119⟩,⟨(R Z1973 u118 118),Z6126,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7592 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4304 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1338,Z5347,Z1338,Z1338⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6746,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3243⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1562,(R (R Z5605 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2425,Z6905,Z2425,Z2425⟩,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R Z4893 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,(R (R Z5829 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2657,(R Z7220 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),(R Z4007 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5205 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6406,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7689 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z538,(R Z4478 u100 100),Z538,Z538⟩,⟨Z1379,(R (R Z5387 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u108 Z2222 108),(R Z6796 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 Z794 80),(R Z4749 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u93 Z1594 93),(R (R Z5651 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2448,Z6973,Z2448,Z2448⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4803 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1646 80),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2495 80),(R Z7061 u99 99),(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3800,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,(R (R Z5866 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2735,Z7285,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z401 1),Z4079,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1219 84),(R Z5264 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6610,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3060 121),(R (R Z7751 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4602,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1443 u76 76),(R Z5453 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2334,Z6857,Z2334,Z2334⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R (R Z4848 u76 76) u100 100),Z899,Z899⟩,⟨(R u65 Z1703 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R (R Z7130 u28 28) u99 99),Z2560,Z2560⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1077,(R Z5008 u117 117),Z1077,Z1077⟩,⟨(R u54 Z1936 54),Z6018,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2869,(R (R Z7524 u28 28) u99 99),Z2869,Z2869⟩⟩,⟨⟨Z452,(R (R Z4244 u56 56) u120 120),Z452,Z452⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5300 u56 56) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2121 121),(R Z6724 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3202 126),Z7809,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z683,Z4666,Z683,Z683⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5491 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2393 126),Z6890,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4873 u56 56) u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R (R Z5787 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2623,Z7158,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),Z3939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),(R Z5047 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7598 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z491,(R Z4322 u100 100),Z491,Z491⟩,⟨Z1355,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1355,Z1355⟩,⟨(R u108 Z2175 108),Z6753,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3256⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4723 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1578,Z5620,Z1578,Z1578⟩,⟨Z2430,Z6920,Z2430,Z2430⟩,Z3446⟩⟩,⟨⟨⟨Z156,Z3739,Z156,Z156⟩,⟨(R u84 Z1001 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1789,Z5838,Z1789,Z1789⟩,⟨(R Z2663 u99 99),Z7243,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4015 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5211,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6430,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7707,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1388,Z5403,Z1388,Z1388⟩,⟨(R u108 Z2271 108),Z6813,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3319⟩,⟨⟨(R u80 Z804 80),(R Z4773 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1604,(R Z5671 u100 100),Z1604,Z1604⟩,⟨Z2452,Z6987,Z2452,Z2452⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z4809 u76 76) u117 117),Z859,Z859⟩,⟨(R u80 Z1652 80),(R Z5707 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2500 80),(R Z7088 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z269,Z3818,Z269,Z269⟩,⟨(R u84 Z1021 84),Z4958,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1899,(R (R Z5872 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7355 u28 28) u99 99),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4095,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),(R Z5273 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R Z6642 u99 99),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7757 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4619,Z652,Z652⟩,⟨(R u93 Z1481 93),(R (R Z5461 u56 56) u120 120),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2344 u125 125),(R Z6864 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z4855 u76 76) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1714,Z5753,Z1714,Z1714⟩,⟨Z2589,(R Z7136 u28 28),Z2589,Z2589⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨(R u54 Z1089 54),Z5016,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7547 u99 99),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨Z462,Z4271,Z462,Z462⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z7824 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4681 u56 56) u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u126 Z1542 126),(R Z5499 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R Z6894 u99 99),Z2404,Z2404⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1760 u100 100),(R (R Z5804 u56 56) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2634,Z7166,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z327 71),(R Z3975 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5053 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6226,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7613 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z497,Z4339,Z497,Z497⟩,⟨(R Z1364 u28 28),(R Z5369 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z742 71),(R Z4736 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1582 93),(R Z5639 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2437,Z6926,Z2437,Z2437⟩,Z3452⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1005 84),Z4921,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1821,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1821,Z1821⟩,⟨Z2668,(R Z7252 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),(R Z4023 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5219 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,(R Z6494 u28 28),Z2035,Z2035⟩,⟨(R u57 Z3032 57),(R Z7733 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4523,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1392,(R (R Z5409 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6832 u99 99),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3323⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5677 u56 56) u100 100) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6999 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4790 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1638 80),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u108 Z2485 108),Z7024,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨(R u84 Z1010 84),(R (R Z4934 u56 56) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,Z5856,Z1830,Z1830⟩,⟨Z2694,Z7267,Z2694,Z2694⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4042 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1203 u20 20),(R (R Z5244 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2053 u56 56),(R Z6534 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3047 121),(R Z7742 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4577 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1425 84),Z5435,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R Z6842 u28 28),Z2310,Z2310⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z5729 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z7107,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z287,Z3833,Z287,Z287⟩,⟨Z1046,(R Z4987 u117 117),Z1046,Z1046⟩,⟨(R Z1921 u117 117),Z5978,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,(R Z7491 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),Z4191,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5284,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z6713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3105 108),(R Z7768 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4647,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5476,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2380 126),Z6876,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R (R Z4864 u76 76) u117 117),Z909,Z909⟩,⟨Z1734,(R (R Z5776 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2608 u118 118),(R Z7145 u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5024,Z1108,Z1108⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R Z7589 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4294,Z484,Z484⟩,⟨Z1328,Z5321,Z1328,Z1328⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6742,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7846,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1558,(R (R Z5507 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2418,Z6900,Z2418,Z2418⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R Z4888 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1767,(R (R Z5820 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2644,(R Z7208 u99 99),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z332 71),(R Z3998 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5198,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z6374 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7645 u28 28) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z515,(R (R Z4360 u56 56) u120 120),Z515,Z515⟩,⟨Z1375,(R (R Z5379 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u108 Z2216 108),Z6774,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z751 71),(R Z4746 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1590 93),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2443,(R Z6961 u28 28),Z2443,Z2443⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1642 80),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2490 80),Z7045,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1014 84),Z4946,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1839 u44 44),Z5862,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7275 u99 99),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2071,(R Z6562 u28 28),Z2071,Z2071⟩,⟨(R u121 Z3057 121),(R Z7747 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4590,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1433,(R (R Z5450 u100 100) u117 117),Z1433,Z1433⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6847 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R (R Z4844 u76 76) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7123,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,Z3858,Z291,Z291⟩,⟨(R u93 Z1060 93),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1925,(R Z6002 u99 99),Z1925,Z1925⟩,⟨(R Z2849 u56 56),(R Z7512 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z443,Z4228,Z443,Z443⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5295 u56 56) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2115 121),Z6720,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3117 108),(R Z7798 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4658 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5482,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z4868 u76 76),Z932,Z932⟩,⟨Z1744,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1744,Z1744⟩,⟨Z2613,(R Z7153 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),(R Z3895 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u118 118),(R (R Z5033 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6130 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4306,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1339,(R (R Z5349 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u108 Z2164 108),Z6747,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3245⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,Z5611,Z1563,Z1563⟩,⟨Z2427,Z6906,Z2427,Z2427⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4894 u76 76) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1779,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1779,Z1779⟩,⟨(R Z2660 u99 99),Z7222,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4010 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5206,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z6410 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R (R Z7690 u28 28) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4483 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1384,(R (R Z5394 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2228,(R Z6808 u28 28),Z2228,Z2228⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z798 80),(R Z4750 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u93 Z1595 93),(R (R Z5659 u100 100) u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2449,Z6976,Z2449,Z2449⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4805 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1649 80),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 Z2497 108),Z7083,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1018 84),Z4950,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1894,(R (R Z5867 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2745 u61 61),Z7292,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4083,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1220 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2080 u120 120),Z6622,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3069,(R (R Z7752 u28 28) u99 99),Z3069,Z3069⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4610 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1474 93),Z5458,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2336,Z6858,Z2336,Z2336⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z4849 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z7132 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z295,Z3862,Z295,Z295⟩,⟨Z1079,(R (R Z5009 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7526 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z453,Z4246,Z453,Z453⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5301,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2123 121),Z6726,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),Z7810,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5495 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2394 126),(R Z6891 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4875 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1757,Z5788,Z1757,Z1757⟩,⟨Z2629,Z7161,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),Z3947,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u118 118),(R (R Z5048 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),Z6190,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7605 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4323 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1358,(R Z5361 u100 100),Z1358,Z1358⟩,⟨(R u108 Z2177 108),(R Z6754 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3257⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4724 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1579 u29 29),(R Z5621 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2432,(R Z6922 u28 28),Z2432,Z2432⟩,Z3447⟩⟩,⟨⟨⟨Z159,Z3741,Z159,Z159⟩,⟨(R u84 Z1002 84),(R (R Z4900 u76 76) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1790,(R Z5839 u117 117),Z1790,Z1790⟩,⟨(R Z2664 u99 99),(R Z7248 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4018 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5214,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u99 99),Z6442,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3029 57),(R Z7713 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z545,(R (R (R Z4504 u56 56) u100 100) u120 120),Z545,Z545⟩,⟨Z1389,(R Z5404 u117 117),Z1389,Z1389⟩,⟨(R u108 Z2274 108),Z6818,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3320⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4774 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1606,(R Z5672 u100 100),Z1606,Z1606⟩,⟨Z2453,(R Z6993 u28 28),Z2453,Z2453⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z4810 u56 56) u76 76) u120 120),Z864,Z864⟩,⟨Z1654,Z5711,Z1654,Z1654⟩,⟨Z2507,Z7090,Z2507,Z2507⟩⟩,⟨⟨Z270,Z3821,Z270,Z270⟩,⟨(R u84 Z1022 84),Z4960,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1902,Z5954,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7357 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4102,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5274 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z6646 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7760 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4623,Z657,Z657⟩,⟨(R u93 Z1484 93),Z5465,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2345 u125 125),(R Z6866 u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1723,(R (R Z5758 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2590,(R Z7138 u99 99),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1092 54),(R Z5017 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R Z2876 u120 120),(R Z7568 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z472,Z4272,Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5310 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2131,(R Z6738 u28 28),Z2131,Z2131⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7825 u99 99),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4682 u56 56) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 Z1544 126),(R (R Z5500 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,Z6895,Z2407,Z2407⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R Z4882 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1761 u100 100),(R (R Z5808 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2635,Z7172,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),(R Z3982 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6354,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7615 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z499,Z4342,Z499,Z499⟩,⟨(R Z1365 u28 28),(R (R Z5370 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),Z6762,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z745 71),(R Z4738 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1583 93),(R (R Z5640 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2438,Z6929,Z2438,Z2438⟩,Z3454⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3757,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1006 84),(R Z4925 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1822,(R Z5848 u117 117),Z1822,Z1822⟩,⟨Z2669,(R Z7254 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z364 71),(R Z4026 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5221,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6502,Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R (R Z7734 u28 28) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4543 u56 56) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1393,Z5411,Z1393,Z1393⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6834,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3324⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4782 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1633,(R Z5679 u100 100),Z1633,Z1633⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7000 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34161 ok34161)
