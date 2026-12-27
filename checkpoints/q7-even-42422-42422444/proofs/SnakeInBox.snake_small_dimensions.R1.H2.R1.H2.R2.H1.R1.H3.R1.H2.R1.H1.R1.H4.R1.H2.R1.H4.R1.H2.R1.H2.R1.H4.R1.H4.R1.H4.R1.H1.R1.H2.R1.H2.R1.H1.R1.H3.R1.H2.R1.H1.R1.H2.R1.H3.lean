import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25590 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 125356540756068) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 118757188919316) (lf 97318390292645) (lf 97318390292645)) (node (lf 12765696389844702937114) (lf 972881984525680682) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260711)) (node (node (lf 2214731785) (lf 1008908583192756282) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 6051198665889813790732) (lf 34638576050203) (lf 34638576050203)) (lf 15772475619) (lf 3506535)) (node (node (lf 50031738724379) (lf 1080976072969683020) (lf 50031738724379) (lf 50031738724379)) (node (lf 14362984647) (lf 972870987932844052) (lf 14362984647) (lf 14362984647)) (lf 110621361578709332567638062) (lf 94569275523116)) (node (node (lf 1008894837821472912) (lf 8634031101774372962380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 101553901350691461298487312) (lf 1044946174559731738) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3113082) (lf 1144040759390879846))) (node (node (node (lf 73735) (lf 1144030864859971668) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 7453115184498247565320) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701911) (lf 972885283463266352) (lf 69825498701911) (lf 69825498701911)) (lf 3506491)) (node (node (lf 1543675923) (lf 981901279079645268) (lf 1543675923) (lf 1543675923)) (node (lf 1482925) (lf 7010456379322219577356) (lf 1482925) (lf 1482925)) (lf 61029808136231) (lf 3252619)) (node (node (lf 18143888236557) (lf 1008926175513018458) (lf 18143888236557) (lf 18143888236557)) (node (lf 129206509478091) (lf 7010456384819777716246) (lf 129206509478091) (lf 129206509478091)) (lf 140203773485231) (lf 12215287960)) (node (node (lf 15369412773) (lf 8412679184486756958292) (lf 15369412773) (lf 15369412773)) (node (lf 6107619411) (lf 7305793446681575456800) (lf 6107619411) (lf 6107619411)) (lf 3260675) (lf 1035926880811532316))) (node (node (node (lf 42334217707533) (lf 1035926881885274156) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124826914795126800) (lf 7453223270889304653832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202699612375) (lf 1044942878440718398) (lf 140202699612375) (lf 140202699612375)) (lf 3490125)) (node (node (lf 1237015) (lf 1035947773143072858) (lf 1237015) (lf 1237015)) (node (lf 1144019321196298414) (lf 972870987395973132) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1071984270166999206) (lf 3539325)) (node (node (lf 6375612447) (lf 1144042960427401322) (lf 6375612447) (lf 6375612447)) (node (lf 114362968260748) (lf 972885281718435862) (lf 114362968260748) (lf 114362968260748)) (lf 132507191877809) (lf 119858982486106)) (node (node (lf 128104984289447) (lf 8855419057754612645974) (lf 128104984289447) (lf 128104984289447)) (node (lf 12618104422856248672326) (lf 972870989006585892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244303) (lf 7896161312436369653788))) (node (node (node (lf 385055) (lf 8855473077860397006892) (lf 385055) (lf 385055)) (node (lf 12282405043) (lf 1044942874816839688) (lf 12282405043) (lf 12282405043)) (node (lf 193520556703776) (lf 127557845942340) (lf 193520556703776) (lf 193520556703776)) (lf 3211615)) (node (node (lf 88520954929289) (lf 1080992565509881962) (lf 88520954929289) (lf 88520954929289)) (node (lf 6778560579) (lf 1071975467966119948) (lf 6778560579) (lf 6778560579)) (lf 13355992209000575549482) (lf 1035944469373550603)) (node (node (lf 14966841503) (lf 8043744288718243676218) (lf 14966841503) (lf 14966841503)) (node (lf 14966989007) (lf 1044923084815204378) (lf 14966989007) (lf 14966989007)) (lf 13651140118577370775602) (lf 1035944472729141332)) (node (node (lf 90068884532267570048622602) (lf 9371981937213971415130) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 999917328870719638) (lf 7453340380972290916390) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277083) (lf 102266662355002)))) (node (node (node (node (lf 9518817198302440800262) (lf 139650191917182) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 11879686309) (lf 909820591472197674) (lf 11879686309) (lf 11879686309)) (node (lf 122610245066907) (lf 972888581595545642) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 5436088337) (lf 1080966177230815290) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957843482) (lf 7010429357724455305228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 195719848542276) (lf 3457387)) (node (node (lf 85232590957989897477251082) (lf 1026937275487649876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 126458200178887) (lf 7453340371076686266388) (lf 126458200178887) (lf 126458200178887)) (lf 140203907735787) (lf 119858042962010)) (node (node (lf 2886000675) (lf 8486466156383682871372) (lf 2886000675) (lf 2886000675)) (node (lf 132506252353741) (lf 1071975468905644058) (lf 132506252353741) (lf 132506252353741)) (lf 14093884496544902529118) (lf 981877088213221404))) (node (node (node (lf 1122313) (lf 1144031964371599446) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 7453151213295266594824) (lf 11879702695) (lf 11879702695)) (node (lf 105784551419033653416149022) (lf 972886382974910512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408193)) (node (node (lf 1220629) (lf 1053958873117704276) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 972862191302819852) (lf 1564735) (lf 1564735)) (lf 13208400242012120989734) (lf 3449251)) (node (node (lf 1279039888305635340) (lf 1144034164334379098) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 128656686547147) (lf 7453205264187376533526) (lf 128656686547147) (lf 128656686547147)) (lf 9372026984762366017710) (lf 117659825012822)) (node (node (lf 1324114368157466630) (lf 8486511196778003169364) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119861130461395) (lf 7453376406470775062560) (lf 119861130461395) (lf 119861130461395)) (lf 3514795) (lf 918834390011314204))) (node (node (node (lf 9887797121270329483274) (lf 1035927981396901932) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318390276241) (lf 7231916385199915925512) (lf 97318390276241) (lf 97318390276241)) (node (lf 140202699579551) (lf 1044943977952362558) (lf 140202699579551) (lf 140202699579551)) (lf 3424597)) (node (node (lf 1252047977422446598) (lf 1026943872423198816) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 516145) (lf 1044931879968833548) (lf 516145) (lf 516145)) (lf 132506789404901) (lf 3506559)) (node (node (lf 4228112407) (lf 8412634134196832010298) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 8191264178321450680342) (lf 5436465227) (lf 5436465227)) (lf 1085498367650955440) (lf 128655075508330)) (node (node (lf 128104447385737) (lf 8486529212276024311894) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311441748167) (lf 1044931881579446308) (lf 119311441748167) (lf 119311441748167)) (lf 3178773) (lf 9371900838335818137628))) (node (node (node (lf 1302673) (lf 116560447832148) (lf 1302673) (lf 1302673)) (node (lf 12148170901) (lf 7674755336560062316552) (lf 12148170901) (lf 12148170901)) (node (lf 123709622460577) (lf 999917877820375110) (lf 123709622460577) (lf 123709622460577)) (lf 3342687)) (node (node (lf 119307817394325) (lf 954865387798429754) (lf 119307817394325) (lf 119307817394325)) (node (lf 6778691653) (lf 7231817312605183361044) (lf 6778691653) (lf 6778691653)) (lf 131407411765419) (lf 1053968763756265483)) (node (node (lf 6509830173) (lf 8486484160886587736122) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 972868789312208922) (lf 16040714443) (lf 16040714443)) (lf 15168323762) (lf 1080981568514555990)) (node (node (lf 102266259734699) (lf 9371981940512506298464) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709622493337) (lf 972886382303821862) (lf 123709622493337) (lf 123709622493337)) (lf 3490077) (lf 119858848399450)))) (node (node (node (node (lf 1613961) (lf 954875282463555660) (lf 1613961) (lf 1613961)) (node (lf 1433647) (lf 127556503167044) (lf 1433647) (lf 1433647)) (node (lf 122060489244826) (lf 999917875941326890) (lf 122060489244826) (lf 122060489244826)) (lf 3326251)) (node (node (lf 14026940557) (lf 981896881033134156) (lf 14026940557) (lf 14026940557)) (node (lf 12550824107) (lf 7674512144379207122956) (lf 12550824107) (lf 12550824107)) (lf 128108474425541) (lf 3309935)) (node (node (lf 120409073901723) (lf 1144030865799495764) (lf 120409073901723) (lf 120409073901723)) (node (lf 5436383241) (lf 972886381095862292) (lf 5436383241) (lf 5436383241)) (lf 132507192058063) (lf 98967590469676)) (node (node (lf 160535408844834) (lf 8486511192379956658252) (lf 160535408844834) (lf 160535408844834)) (node (lf 1080987069898670284) (lf 972868789714862112) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114710238) (lf 100067639001116))) (node (node (node (lf 11342651529) (lf 1080987067146436704) (lf 11342651529) (lf 11342651529)) (node (lf 12819226795) (lf 7010456377123196321800) (lf 12819226795) (lf 12819226795)) (node (lf 140202833862875) (lf 8191264192615101841456) (lf 140202833862875) (lf 140202833862875)) (lf 3260743)) (node (node (lf 10537345173) (lf 1008923976355545174) (lf 10537345173) (lf 10537345173)) (node (lf 105015911309487) (lf 7305631306099873546252) (lf 105015911309487) (lf 105015911309487)) (lf 131407277777095) (lf 3187075)) (node (node (lf 10537361557) (lf 1144037462869262432) (lf 10537361557) (lf 10537361557)) (node (lf 44535388921869) (lf 7453232285785140805654) (lf 44535388921869) (lf 44535388921869)) (lf 9372022478413690945710) (lf 126455918035046)) (node (node (lf 127005338443943) (lf 8855473099850629562452) (lf 127005338443943) (lf 127005338443943)) (node (lf 186922681532436) (lf 972888580924456992) (lf 186922681532436) (lf 186922681532436)) (lf 3260681) (lf 1035927980323160092))) (node (node (node (lf 13758603405) (lf 8412553061706957799468) (lf 13758603405) (lf 13758603405)) (node (lf 797232803100295312) (lf 972874285662470152) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9371954918371161129118) (lf 1044949475510583358) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359063)) (node (node (lf 118209782210711) (lf 1144037462735044704) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926021586976) (lf 972886380558991372) (lf 175926021586976) (lf 175926021586976)) (lf 131957033582820) (lf 123157382692871)) (node (node (lf 10805829783) (lf 9371864826031473524794) (lf 10805829783) (lf 10805829783)) (node (lf 5302214727) (lf 6051252716781923729434) (lf 5302214727) (lf 5302214727)) (lf 974947) (lf 1008908581313708090)) (node (node (lf 1044928033423917192) (lf 9371981935014948159574) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311441649815) (lf 7674755351953225105444) (lf 119311441649815) (lf 119311441649815)) (lf 3211543) (lf 9371981903129110954012))) (node (node (node (lf 1695903) (lf 125356540854372) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 972891877848776712) (lf 100617327796375) (lf 100617327796375)) (node (lf 1013431976446263456) (lf 127557845991498) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490145)) (node (node (lf 7969714099905612644488) (lf 1035930181091246138) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15369609413) (lf 7010483405318030360596) (lf 15369609413) (lf 15369609413)) (lf 129207784521898) (lf 98966516727836)) (node (node (lf 123705863954585) (lf 8486529196882861523002) (lf 123705863954585) (lf 123705863954585)) (node (lf 1712209) (lf 7453277323980437848090) (lf 1712209) (lf 1712209)) (lf 8523800679) (lf 1053962169773539418)) (node (node (lf 128655344124075) (lf 9372026979807314968678) (lf 128655344124075) (lf 128655344124075)) (node (lf 119311374647448) (lf 1044946175365038118) (lf 119311374647448) (lf 119311374647448)) (lf 3244321) (lf 128654941421674)))) (node (node (node (node (lf 1351829) (lf 1080976072030158924) (lf 1351829) (lf 1351829)) (node (lf 7449485359) (lf 15571026043) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034775) (lf 7453340386469849055280) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 11879587985) (lf 1053954475071193164) (lf 11879587985) (lf 11879587985)) (node (lf 855786745484361882) (lf 8781316788803793485836) (lf 855786745484361882) (lf 855786745484361882)) (lf 127558718603428) (lf 3482023)) (node (node (lf 119859250954395) (lf 1035945574254035030) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829979623499) (lf 999917874464931860) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485287) (lf 963864888458526764)) (node (node (lf 12148088997) (lf 9371981929517390020684) (lf 12148088997) (lf 12148088997)) (node (lf 1080987069898653840) (lf 972874287273082912) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 140203706269886) (lf 963869286773473308))) (node (node (node (lf 221195) (lf 954862088592457772) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 7305631303900850290696) (lf 16040583343) (lf 16040583343)) (node (lf 123710025162911) (lf 127557845778480) (lf 123710025162911) (lf 123710025162911)) (lf 3457353)) (node (node (lf 117110136316053) (lf 1080981570393604182) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200551866527) (lf 972867688861040652) (lf 140200551866527) (lf 140200551866527)) (lf 131407143526567) (lf 3416479)) (node (node (lf 1302559) (lf 1053968768856572006) (lf 1302559) (lf 1302559)) (node (lf 1495239061920055308) (lf 972874286601994262) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 202317723713584) (lf 102266796441658)) (node (node (lf 126455515512999) (lf 9372026969911710318676) (lf 126455515512999) (lf 126455515512999)) (node (lf 117112082825364) (lf 127557845647392) (lf 117112082825364) (lf 117112082825364)) (lf 3244301) (lf 8412553052910864777244))) (node (node (node (lf 139275) (lf 8855401020266358947884) (lf 139275) (lf 139275)) (node (lf 1080961229026295952) (lf 7674701293364533772296) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332689952801) (lf 1044943978355015748) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 117659959279767) (lf 1144039661758300260) (lf 117659959279767) (lf 117659959279767)) (node (lf 5570617411) (lf 8781559983183671934988) (lf 5570617411) (lf 5570617411)) (lf 131957033566376) (lf 139650057355271)) (node (node (lf 12819095707) (lf 8486457139288823463994) (lf 12819095707) (lf 12819095707)) (node (lf 7449731143) (lf 7231844337501482516506) (lf 7449731143) (lf 7449731143)) (lf 1007699) (lf 963882480644571212)) (node (node (lf 32438747504683) (lf 9371954915616207143002) (lf 32438747504683) (lf 32438747504683)) (node (lf 999917878962176198) (lf 999917875538673700) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326231) (lf 963864889532268588))) (node (node (node (lf 1140957193) (lf 139650192015486) (lf 1140957193) (lf 1140957193)) (node (lf 100617260679318) (lf 1071975467697684488) (lf 100617260679318) (lf 100617260679318)) (node (lf 7181475939) (lf 127558248759390) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 972865490711117960) (lf 1008918478931624012) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 6912794691) (lf 972865490374623252) (lf 6912794691) (lf 6912794691)) (lf 69826572574827) (lf 1008892088639291420)) (node (node (lf 123705863905425) (lf 8634112156672061128762) (lf 123705863905425) (lf 123705863905425)) (node (lf 7583965261) (lf 8191210137324945391642) (lf 7583965261) (lf 7583965261)) (lf 1040507) (lf 1053965468308422752)) (node (node (lf 24741897609229) (lf 118756383612936) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909905947) (lf 972874287944171562) (lf 52232909905947) (lf 52232909905947)) (lf 3227941) (lf 112162401222732))))) (node (node (node (node (node (lf 286731) (lf 126456052383846) (lf 286731) (lf 286731)) (node (lf 11879686315) (lf 765696607303057434) (lf 11879686315) (lf 11879686315)) (node (lf 12765696388194831515674) (lf 7453367404769078444074) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309863)) (node (node (lf 3288473609) (lf 1026922981702271034) (lf 3288473609) (lf 3288473609)) (node (lf 32439015923739) (lf 6124985642184786214924) (lf 32439015923739) (lf 32439015923739)) (lf 128658297356515) (lf 3359083)) (node (node (lf 50031738740763) (lf 963886880704348244) (lf 50031738740763) (lf 50031738740763)) (node (lf 15436726471) (lf 7453277320681902964756) (lf 15436726471) (lf 15436726471)) (lf 110621361578709332299202606) (lf 12080971928)) (node (node (lf 1008894837687255184) (lf 9371900864724097204300) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 123709085573325) (lf 972891879056736282) (lf 123709085573325) (lf 123709085573325)) (lf 2089087) (lf 774711505353801756))) (node (node (node (lf 188423) (lf 981902377785966678) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 972854494452875272) (lf 7449468967) (lf 7449468967)) (node (lf 52232909938767) (lf 1044942877501194288) (lf 52232909938767) (lf 52232909938767)) (lf 3522875)) (node (node (lf 1812111379) (lf 1008922876843917396) (lf 1812111379) (lf 1812111379)) (node (lf 1482909) (lf 7231817308207136849932) (lf 1482909) (lf 1482909)) (lf 13208400242012121219142) (lf 3375481)) (node (node (lf 15944730714125) (lf 1035947773277290586) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314784459) (lf 7453178242589612261398) (lf 129207314784459) (lf 129207314784459)) (lf 140203773452495) (lf 102266662223930)) (node (node (lf 1368103) (lf 8486466160781729382484) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 7453367399271520305184) (lf 14430150867) (lf 14430150867)) (lf 3293443) (lf 1053941279321047068))) (node (node (node (lf 42334217805837) (lf 1053941280394788908) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524526761) (lf 7453232278088559411208) (lf 97318524526761) (lf 97318524526761)) (node (lf 140202699612367) (lf 7674737351848366751806) (lf 140202699612367) (lf 140202699612367)) (lf 3342673)) (node (node (lf 1252017190627065862) (lf 1053962171652587610) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1144019321196298398) (lf 1044928581433901068) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1044962122311188646) (lf 3359103)) (node (node (lf 2080595991) (lf 1144046258962284656) (lf 2080595991) (lf 2080595991)) (node (lf 112713499443340) (lf 7453376400973216923670) (lf 112713499443340) (lf 112713499443340)) (lf 132506789224625) (lf 123157517369440)) (node (node (lf 128104447402121) (lf 9371927891819419615318) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672278) (lf 1044928583044513828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260687) (lf 8043735265026314502172))) (node (node (node (lf 647199) (lf 9371981911925203976236) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 7453376393276635529224) (lf 12550840499) (lf 12550840499)) (node (lf 123710025179345) (lf 1071975471724216388) (lf 123710025179345) (lf 123710025179345)) (lf 3244383)) (node (node (lf 119307817394327) (lf 1144042960293183594) (lf 119307817394327) (lf 119307817394327)) (node (lf 55531042021443) (lf 7453160227091591118868) (lf 55531042021443) (lf 55531042021443)) (lf 13355992209000575352874) (lf 1035945568885194763)) (node (node (lf 8191210140627843104918) (lf 8265105217603160948794) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16040730831) (lf 7453223280784909303834) (lf 16040730831) (lf 16040730831)) (lf 1859795) (lf 981902376712224854)) (node (node (lf 90068884532267569981440010) (lf 8855491117547673960538) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709622509781) (lf 7453367402570055188518) (lf 123709622509781) (lf 123709622509781)) (lf 3375389) (lf 112162267005004)))) (node (node (node (node (lf 1155209) (lf 963872586113663034) (lf 1155209) (lf 1155209)) (node (lf 11879686285) (lf 909823890007081008) (lf 11879686285) (lf 11879686285)) (node (lf 122610245001371) (lf 8191264189316566958122) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 5436219409) (lf 1144016572014116922) (lf 5436219409) (lf 5436219409)) (node (lf 11585104749883086422042) (lf 7231790286609372577804) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 195719848542244) (lf 3506539)) (node (node (lf 85232590957989897410068490) (lf 1035944474742407252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5436399685) (lf 972881983049285652) (lf 5436399685) (lf 5436399685)) (lf 132507192090831) (lf 123156577845344)) (node (node (lf 1351717) (lf 8855401037858544992332) (lf 1351717) (lf 1351717)) (node (lf 123709085556881) (lf 7453223284083444187168) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544902529086) (lf 1008898685977493532))) (node (node (node (lf 145136608681990) (lf 1008926174573494362) (lf 145136608681990) (lf 145136608681990)) (node (lf 12819243183) (lf 7453160220494521352200) (lf 12819243183) (lf 12819243183)) (node (lf 105785658228184424395685918) (lf 8191246178216592326704) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522881)) (node (node (lf 46731190509587) (lf 1080980470881976404) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228341807) (lf 8191048000041778364428) (lf 4228341807) (lf 4228341807)) (lf 131407277777123) (lf 3473785)) (node (node (lf 1279038238836817932) (lf 1026943872557416544) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128657491869899) (lf 972865490508840982) (lf 128657491869899) (lf 128657491869899)) (lf 8855513644349823500462) (lf 119858848268378)) (node (node (lf 1324114368627269638) (lf 8855464092651374805076) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1744981) (lf 7674737335355692335136) (lf 1744981) (lf 1744981)) (lf 3178761) (lf 954863187030343708))) (node (node (node (lf 13758505101) (lf 1053942379906416684) (lf 13758505101) (lf 13758505101)) (node (lf 132503030833321) (lf 7305703361494888349704) (lf 132503030833321) (lf 132503030833321)) (node (lf 9371954918371161194702) (lf 7674755366246876266558) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3473749)) (node (node (lf 10256777031044682629126) (lf 1035951071677956192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516129) (lf 7231979437793722482700) (lf 516129) (lf 516129)) (lf 128108608659625) (lf 126454038577163)) (node (node (lf 6375596055) (lf 8486421110491804434490) (lf 6375596055) (lf 6375596055)) (node (lf 5436465223) (lf 8781559988681230073878) (lf 5436465223) (lf 5436465223)) (lf 132507124760752) (lf 131953610391664)) (node (node (lf 128104984289417) (lf 8634103164865969160278) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311441748119) (lf 7231979450987862016036) (lf 119311441748119) (lf 119311441748119)) (lf 3195157) (lf 8043744272225569259548))) (node (node (node (lf 1433745) (lf 117659959459926) (lf 1433745) (lf 1433745)) (node (lf 12148056213) (lf 972888579313844232) (lf 12148056213) (lf 12148056213)) (node (lf 123709958062288) (lf 127557845958726) (lf 123709958062288) (lf 123709958062288)) (lf 3375457)) (node (node (lf 119307280490633) (lf 981886985562701882) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042086981) (lf 7305604288900155785236) (lf 55531042086981) (lf 55531042086981)) (lf 130857656139978) (lf 1080990361923141643)) (node (node (lf 10625756950164884652048) (lf 8634058113476532584506) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14966972615) (lf 7453250302382673575962) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 1144031963297857622)) (node (node (lf 128654538801323) (lf 8634112179761805312100) (lf 128654538801323) (lf 128654538801323)) (node (lf 123159866687700) (lf 7674755353052736733222) (lf 123159866687700) (lf 123159866687700)) (lf 3522845) (lf 123157383282784)))) (node (node (node (node (lf 1220749) (lf 963882481718313036) (lf 1220749) (lf 1220749)) (node (lf 3288719403) (lf 118760544362566) (lf 3288719403) (lf 3288719403)) (node (lf 122060489179290) (lf 127557845729322) (lf 122060489179290) (lf 122060489179290)) (lf 3457325)) (node (node (lf 10805715081) (lf 1008918478797406284) (lf 10805715081) (lf 10805715081)) (node (lf 12550758555) (lf 972858892767887372) (lf 12550758555) (lf 12550758555)) (lf 128108474425509) (lf 3342703)) (node (node (lf 102265185861787) (lf 981902378725490774) (lf 102265185861787) (lf 102265185861787)) (node (lf 180325276237892) (lf 7674755343157132083220) (lf 180325276237892) (lf 180325276237892)) (lf 132507192058031) (lf 100067102097452)) (node (node (lf 160535408902181) (lf 8855464088253328293964) (lf 160535408902181) (lf 160535408902181)) (node (lf 1008921229322190992) (lf 7453250305681208459296) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114710206) (lf 837768497206870044))) (node (node (node (lf 92919001391241) (lf 1144039660952993892) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040452267) (lf 7453178234893030866952) (lf 16040452267) (lf 16040452267)) (node (lf 123710025195679) (lf 8781560002974881234992) (lf 123710025195679) (lf 123710025195679)) (lf 3293511)) (node (node (lf 117108525703317) (lf 1026938374865059926) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911309471) (lf 7453205258689818394636) (lf 105015911309471) (lf 105015911309471)) (lf 131407277777063) (lf 3219847)) (node (node (lf 88521223348365) (lf 1035953270835429476) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104516) (lf 7453250300183650320406) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1974385) (lf 128654941290602)) (node (node (lf 127005875314855) (lf 9371981933915436531796) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311307530437) (lf 8191264183819008819232) (lf 119311307530437) (lf 119311307530437)) (lf 3293449) (lf 1053942378832674844))) (node (node (node (lf 13758734477) (lf 8633913990591875072044) (lf 13758734477) (lf 13758734477)) (node (lf 1080961229026328744) (lf 7231979435594699227144) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9371954918370892693662) (lf 999917877283504190) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424599)) (node (node (lf 100066162573463) (lf 1035953270701211748) (lf 100066162573463) (lf 100066162573463)) (node (lf 4765294659) (lf 7674755338759085572108) (lf 4765294659) (lf 4765294659)) (lf 1080992019110461608) (lf 123157382692875)) (node (node (lf 12819112095) (lf 8043735281518988918842) (lf 12819112095) (lf 12819112095)) (node (lf 6375989323) (lf 6125039693076896153626) (lf 6375989323) (lf 6375989323)) (lf 974931) (lf 1053944577587494970)) (node (node (lf 1044931881915957384) (lf 8855491115348650704982) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122609976631495) (lf 972888581192892452) (lf 122609976631495) (lf 122609976631495)) (lf 3227927) (lf 8855491083462813499420))) (node (node (node (lf 1695919) (lf 126456052482150) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 1044949471886704648) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709555343520) (lf 1071975472126869578) (lf 123709555343520) (lf 123709555343520)) (lf 3514795)) (node (node (lf 972865490711134356) (lf 1053944579600760890) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15369674949) (lf 7231844334202947633172) (lf 15369674949) (lf 15369674949)) (lf 1071985919098699946) (lf 100066028355612)) (node (node (lf 88521223381137) (lf 8634103149472806371386) (lf 88521223381137) (lf 88521223381137)) (node (lf 53331750412365) (lf 972874286870429722) (lf 53331750412365) (lf 53331750412365)) (lf 8523800663) (lf 1080983767537811546)) (node (node (lf 1417261) (lf 9372026982006338224234) (lf 1417261) (lf 1417261)) (node (lf 123159866687640) (lf 8781559997477323096102) (lf 123159866687640) (lf 123159866687640)) (lf 3277089) (lf 131953476305008)))) (node (node (node (node (lf 1613973) (lf 1144026466813460556) (lf 1613973) (lf 1613973)) (node (lf 3154468903) (lf 5460866824533992112136) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034767) (lf 972881984928333872) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 14027071633) (lf 1080976072835465292) (lf 14027071633) (lf 14027071633)) (node (lf 1532085) (lf 5682272791614206427148) (lf 1532085) (lf 1532085)) (lf 125909249589412) (lf 3539313)) (node (node (lf 119859250970779) (lf 1053959972763549782) (lf 119859250970779) (lf 119859250970779)) (node (lf 99739700883462732043010058) (lf 127557845549076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411994831) (lf 981879286968041516)) (node (node (lf 125906229469349) (lf 8855491109851092566092) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728595) (lf 7231979448788838760480) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 981883685282988060))) (node (node (node (lf 352267) (lf 963869287847215148) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 7453205256490795139080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140202833862863) (lf 7305793463174249873470) (lf 140202833862863) (lf 140202833862863)) (lf 3195211)) (node (node (lf 14295474325) (lf 1144031965176905814) (lf 14295474325) (lf 14295474325)) (node (lf 140200551833775) (lf 1044925282898968588) (lf 140200551833775) (lf 140200551833775)) (lf 127008828350631) (lf 3441021)) (node (node (lf 2214846491) (lf 1080990366620844134) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082885) (lf 7453340372176197894166) (lf 114912724082885) (lf 114912724082885)) (lf 202317723467824) (lf 112162401091660)) (node (node (lf 126456052433063) (lf 8265123247394833252438) (lf 126456052433063) (lf 126456052433063)) (node (lf 118761551593620) (lf 1071975469308297248) (lf 118761551593620) (lf 118761551593620)) (lf 3293453) (lf 8633913981795782049820))) (node (node (node (lf 253969) (lf 8265123224305089069100) (lf 253969) (lf 253969)) (node (lf 1080961228892078224) (lf 972881982243979272) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 193520556818512) (lf 7674755369545411149892) (lf 193520556818512) (lf 193520556818512)) (lf 3391835)) (node (node (lf 88520954929301) (lf 1053968768722354278) (lf 88520954929301) (lf 88520954929301)) (node (lf 6644359235) (lf 972891878117212172) (lf 6644359235) (lf 6644359235)) (lf 1925227) (lf 126456051843079)) (node (node (lf 14966579355) (lf 8634031091878768312378) (lf 14966579355) (lf 14966579355)) (node (lf 7449862223) (lf 7305631313796454940698) (lf 7449862223) (lf 7449862223)) (lf 811091) (lf 1008918476918358092)) (node (node (lf 58827831877675) (lf 8486529214475047567450) (lf 58827831877675) (lf 58827831877675)) (node (lf 999917878962176150) (lf 7453250308979743342630) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162395) (lf 1035922483570327596))) (node (node (node (lf 2214731789) (lf 918836590645182522) (lf 2214731789) (lf 2214731789)) (node (lf 104465886920854) (lf 5534689831825006821388) (lf 104465886920854) (lf 104465886920854)) (node (lf 7181492323) (lf 1071978771601277022) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 1269787) (lf 1026932877441138764) (lf 1269787) (lf 1269787)) (node (lf 6912925767) (lf 972867689397911572) (lf 6912925767) (lf 6912925767)) (lf 69826572574823) (lf 1026906487148806172)) (node (node (lf 725166411895472272) (lf 8855473085556978401338) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 62128917192781) (lf 1044939577489866778) (lf 62128917192781) (lf 62128917192781)) (lf 1007723) (lf 1080987066072694880)) (node (node (lf 26941055082509) (lf 855760903269236748) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 1044931881982099498) (lf 52232909840411) (lf 52232909840411)) (lf 3162407) (lf 116560447733844))))) (node (node (node (node (node (lf 548875) (lf 128655075639402) (lf 548875) (lf 548875)) (node (lf 11611234469) (lf 118757994225696) (lf 11611234469) (lf 11611234469)) (node (lf 104576584825607806998102042) (lf 7453376411968333201450) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326247)) (node (node (lf 5435957257) (lf 1035930180957028410) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909034) (lf 6272559594774731063308) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1876069) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 981901279213862996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15436792007) (lf 972874286467776532) (lf 15436792007) (lf 15436792007)) (lf 110621361574202983892762670) (lf 12215189656)) (node (node (lf 2617548835) (lf 8265105227498765598796) (lf 2617548835) (lf 2617548835)) (node (lf 132505178595533) (lf 999917874867585050) (lf 132505178595533) (lf 132505178595533)) (lf 69826975227999) (lf 98967322066972))) (node (node (node (lf 319495) (lf 1026938374059753558) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 5682263782215928414216) (lf 7449600047) (lf 7449600047)) (node (lf 69825364451415) (lf 7453376415266868084784) (lf 69825364451415) (lf 69825364451415)) (lf 3277119)) (node (node (lf 1812127763) (lf 1026937275353432148) (lf 1812127763) (lf 1812127763)) (node (lf 1417373) (lf 7305604284502109274124) (lf 1417373) (lf 1417373)) (lf 13208400242012121219110) (lf 3408249)) (node (node (lf 18143888187405) (lf 1053962171786805338) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314800843) (lf 972862191973908502) (lf 129207314800843) (lf 129207314800843)) (lf 140203773452463) (lf 112162266873932)) (node (node (lf 1324083581831888902) (lf 8486484175180238897236) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14698586323) (lf 7674728328156437577760) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 1080962877085319196))) (node (node (node (lf 9887652997286160605194) (lf 963870387358842924) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 132503030849709) (lf 972868788104249352) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202699612319) (lf 972886383914434622) (lf 140202699612319) (lf 140202699612319)) (lf 3375445)) (node (node (lf 10256777031044682629126) (lf 1080983769416859738) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1144019321196232862) (lf 7453277316283856453644) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1071984270166769830) (lf 3383707)) (node (node (lf 4228112411) (lf 7822338323837052616762) (lf 4228112411) (lf 4228112411)) (node (lf 114362968211596) (lf 7674755344256643710998) (lf 114362968211596) (lf 114362968211596)) (lf 132507124957392) (lf 125356540624996)) (node (node (lf 97318121808009) (lf 8412724221582542372950) (lf 97318121808009) (lf 97318121808009)) (node (lf 12618104419007622332438) (lf 7453277329477995986980) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293455) (lf 8486457122796149047324))) (node (node (node (lf 647215) (lf 102266796671034) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 972886380290555912) (lf 12550856883) (lf 12550856883)) (node (lf 123710025179297) (lf 972891882009526342) (lf 123710025179297) (lf 123710025179297)) (lf 3277151)) (node (node (lf 119307280507017) (lf 1144046258828066928) (lf 119307280507017) (lf 119307280507017)) (node (lf 5704884293) (lf 972859992816402452) (lf 5704884293) (lf 5704884293)) (lf 13355992207350703931434) (lf 1035947767908483083)) (node (node (lf 1318945) (lf 8855401027962940342330) (lf 1318945) (lf 1318945)) (node (lf 13893198023) (lf 972867689800564762) (lf 13893198023) (lf 13893198023)) (lf 1859763) (lf 1008923974476496982)) (node (node (lf 129204361732267) (lf 9371999951612480929882) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441764505) (lf 972885282792177702) (lf 119311441764505) (lf 119311441764505)) (lf 3391773) (lf 116560313516116)))) (node (node (node (node (lf 1220745) (lf 1053944578661236794) (lf 1220745) (lf 1220745)) (node (lf 11611185293) (lf 118760007491646) (lf 11611185293) (lf 11611185293)) (node (lf 120410684874907) (lf 1044946175633473578) (lf 120410684874907) (lf 120410684874907)) (lf 3260715)) (node (node (lf 10805715085) (lf 954875283268862028) (lf 10805715085) (lf 10805715085)) (node (lf 12819325099) (lf 7305577262904345001996) (lf 12819325099) (lf 12819325099)) (lf 1603336999258325028) (lf 3244399)) (node (node (lf 120407194837147) (lf 1053958873251922004) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294601) (lf 7453367392674450538516) (lf 4765294601) (lf 4765294601)) (lf 132507192090799) (lf 125355601100900)) (node (node (lf 55528357404707) (lf 8486484170782192386124) (lf 55528357404707) (lf 55528357404707)) (node (lf 132505178579089) (lf 972867690203217952) (lf 132505178579089) (lf 132505178579089)) (lf 14093884496544902398014) (lf 1026913084487008284))) (node (node (node (lf 10268844169) (lf 1035947772337766490) (lf 10268844169) (lf 10268844169)) (node (lf 16040468655) (lf 972859992011096072) (lf 16040468655) (lf 16040468655)) (node (lf 123710025195735) (lf 7674755358550294872112) (lf 123710025195735) (lf 123710025195735)) (lf 3547567)) (node (node (lf 151734483853330) (lf 1144030865665278036) (lf 151734483853330) (lf 151734483853330)) (node (lf 8523341883) (lf 7010483400919983849484) (lf 8523341883) (lf 8523341883)) (lf 128108608643271) (lf 3506553)) (node (node (lf 1279039888305586188) (lf 1035951071812173920) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1679437) (lf 7453223278585886048278) (lf 1679437) (lf 1679437)) (lf 9372026984762365821102) (lf 123157383151712)) (node (node (lf 10847144907794593103878) (lf 9371972926716181774420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647172) (lf 972886381901168672) (lf 186922681647172) (lf 186922681647172)) (lf 3211529) (lf 963870386285101084))) (node (node (node (lf 112710479126669) (lf 1080963977670688812) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 7453277314084833198088) (lf 132503030833297) (lf 132503030833297)) (node (lf 8265145767599913156766) (lf 972888582937722942) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490133)) (node (node (lf 100615985504407) (lf 1053965470187470944) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228259873) (lf 7453340366678639755276) (lf 4228259873) (lf 4228259873)) (lf 132506789404841) (lf 1035913683047514123)) (node (node (lf 6375858207) (lf 8633995063081749282874) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 999917874599149590) (lf 6376005711) (lf 6376005711)) (lf 132506722107568) (lf 139650191786110)) (node (node (lf 792726454291169416) (lf 8634112172065223917654) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 122610110881991) (lf 7453340379872779288612) (lf 122610110881991) (lf 122610110881991)) (lf 3227925) (lf 8855401011470265925660))) (node (node (node (lf 1695889) (lf 119858982715482) (lf 1695889) (lf 1695889)) (node (lf 99517749035156) (lf 8191264170624869285896) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709958062240) (lf 8781650087062056714310) (lf 123709958062240) (lf 123709958062240)) (lf 3408225)) (node (node (lf 119307817394313) (lf 1008908583326974010) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 7453178241490100633620) (lf 125908377247941) (lf 125908377247941)) (lf 130857656139946) (lf 1144040757645852683)) (node (node (lf 88521357631641) (lf 9371927876426256826426) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040714439) (lf 972870988335497242) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 1008926173499752538)) (node (node (lf 1053944579064430763) (lf 8855473108646722584676) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1008925627905638552) (lf 972888581327110182) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178785) (lf 125356406538340)))) (node (node (node (node (lf 1351821) (lf 1008918477992099916) (lf 1351821) (lf 1351821)) (node (lf 3288719399) (lf 127556637384774) (lf 3288719399) (lf 3288719399)) (node (lf 120410617757850) (lf 1071975469979385898) (lf 120410617757850) (lf 120410617757850)) (lf 3522861)) (node (node (lf 11879456905) (lf 1026932877306921036) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276699) (lf 8191020978444014092300) (lf 105015911276699) (lf 105015911276699)) (lf 125909316706469) (lf 3408241)) (node (node (lf 119857371906203) (lf 1008923976489762902) (lf 119857371906203) (lf 119857371906203)) (node (lf 180325276237832) (lf 972888580119150612) (lf 180325276237832) (lf 180325276237832)) (lf 140203907735759) (lf 918828892184739884)) (node (node (lf 11611218085) (lf 9371972922318135263308) (lf 11611218085) (lf 11611218085)) (node (lf 1080978823360118928) (lf 972870988738150432) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114579134) (lf 918833290499686428))) (node (node (node (lf 92369178460297) (lf 1144040760464621670) (lf 92369178460297) (lf 92369178460297)) (node (lf 12819226791) (lf 972862191034384392) (lf 12819226791) (lf 12819226791)) (node (lf 123710025162959) (lf 972891880533131312) (lf 123710025162959) (lf 123710025162959)) (lf 3342663)) (node (node (lf 12147957909) (lf 1035945574119817302) (lf 12147957909) (lf 12147957909)) (node (lf 140200551866551) (lf 972865489837752332) (lf 140200551866551) (lf 140200551866551)) (lf 128108608413863) (lf 3375485)) (node (node (lf 10805813389) (lf 1080989267109216356) (lf 10805813389) (lf 10805813389)) (node (lf 1495239061920104460) (lf 972870988067061782) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856716849) (lf 131953476173936)) (node (node (lf 127005875364007) (lf 8855491114249139077204) (lf 127005875364007) (lf 127005875364007)) (node (lf 118761551708356) (lf 1044946174962384928) (lf 118761551708356) (lf 118761551708356)) (lf 3178765) (lf 1080963976596946972))) (node (node (node (lf 112711552966797) (lf 9371783753541599313964) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855234388183685070992) (lf 7305766411889671651336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9371950412022486253726) (lf 127557845893182) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473751)) (node (node (lf 117658348617879) (lf 1053967669210726500) (lf 117658348617879) (lf 117658348617879)) (node (lf 5033730115) (lf 972888579582279692) (lf 5033730115) (lf 5033730115)) (lf 128108541542568) (lf 126455917625355)) (node (node (lf 14966595743) (lf 8265096210403906191418) (lf 14966595743) (lf 14966595743)) (node (lf 7449731147) (lf 6493974574551758274586) (lf 7449731147) (lf 7449731147)) (lf 974899) (lf 1080966175351767098)) (node (node (lf 1044931881915941000) (lf 8486511200076538052698) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 118211661586583) (lf 8191264186018032074788) (lf 118211661586583) (lf 118211661586583)) (lf 3277079) (lf 98967590600748))) (node (node (node (lf 113261375897744) (lf 128655075737706) (lf 113261375897744) (lf 113261375897744)) (node (lf 104465887019174) (lf 999917873659625480) (lf 104465887019174) (lf 104465887019174)) (node (lf 1859683) (lf 127557846040656) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 972861642219094152) (lf 1080966177365033018) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125358554316997) (lf 7305631310497920057364) (lf 125358554316997) (lf 125358554316997)) (lf 1957999) (lf 954848893110747164)) (node (node (lf 123705863938201) (lf 8855464078357723643962) (lf 123705863938201) (lf 123705863938201)) (node (lf 62128917192783) (lf 7231979445490303877146) (lf 62128917192783) (lf 62128917192783)) (lf 7986798679) (lf 1144034162321113178)) (node (node (lf 26941055131685) (lf 891787501265010696) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159866671256) (lf 999917875672891430) (lf 123159866671256) (lf 123159866671256)) (lf 3178789) (lf 139650057699454)))) (node (node (node (node (lf 1613989) (lf 963886879764824148) (lf 1613989) (lf 1613989)) (node (lf 4228243499) (lf 5682227753418909384712) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701915) (lf 7305793455477668479024) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 14027202705) (lf 1144026467618766924) (lf 14027202705) (lf 14027202705)) (node (lf 1532077) (lf 7453160222693544607756) (lf 1532077) (lf 1532077)) (lf 127558718357668) (lf 3359091)) (node (node (lf 1286173) (lf 1080981570527821910) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918090) (lf 1071975468502990868) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407411994799) (lf 1008900884732313644)) (node (node (lf 15369314469) (lf 9371999943915899535436) (lf 15369314469) (lf 15369314469)) (node (lf 5839167571) (lf 7453340377673756033056) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 1008905283047260188))) (node (node (node (lf 614411) (lf 1008905284121002028) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 7674566185375712411656) (lf 1450033) (lf 1450033)) (node (lf 140202833862815) (lf 7674728344649111994430) (lf 140202833862815) (lf 140202833862815)) (lf 3391821)) (node (node (lf 14295670933) (lf 1008926175378800730) (lf 14295670933) (lf 14295670933)) (node (lf 140200551833759) (lf 7453232280287582666764) (lf 140200551833759) (lf 140200551833759)) (lf 131407143297191) (lf 3473789)) (node (node (lf 2214846487) (lf 1144040761404145766) (lf 2214846487) (lf 2214846487)) (node (lf 114912724082829) (lf 972881983183503382) (lf 114912724082829) (lf 114912724082829)) (lf 132507192074449) (lf 116560447602772)) (node (node (lf 97318121824421) (lf 8412697199984778100822) (lf 97318121824421) (lf 97318121824421)) (node (lf 1761367) (lf 7453232293481722200100) (lf 1761367) (lf 1761367)) (lf 3162383) (lf 9371783744745506291740))) (node (node (node (lf 385041) (lf 8486484153190006341676) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 1044939576281907208) (lf 1466419) (lf 1466419)) (node (lf 193520556818464) (lf 972891881875308612) (lf 193520556818464) (lf 193520556818464)) (lf 3473755)) (node (node (lf 84122774184073) (lf 1080990366486626406) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 999917873928060940) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 1035930175722176523)) (node (node (lf 12819095703) (lf 8855392020763685584954) (lf 12819095703) (lf 12819095703)) (node (lf 14027448523) (lf 7453205266386399789082) (lf 14027448523) (lf 14027448523)) (lf 811059) (lf 1080976070956417100)) (node (node (lf 90067113590792198824411146) (lf 8634112174264247173210) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972895731106496662) (lf 7453277330577507614758) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195163) (lf 1053936882079842348))) (node (node (node (lf 3288473613) (lf 954865387664212026) (lf 3288473613) (lf 3288473613)) (node (lf 855784546461073558) (lf 5682263784414951669772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504023779) (lf 130857454731374) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 32437673631771) (lf 1035940076695896140) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217821735768159698950) (lf 7453232284685629177876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438324327) (lf 1053928084913078300)) (node (node (lf 1008894837821505688) (lf 8855491099955487916090) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7584096337) (lf 972886381498515482) (lf 7584096337) (lf 7584096337)) (lf 1007707) (lf 1144037460855996512)) (node (node (lf 1351106279510458404) (lf 118756652048396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12765696389844703002698) (lf 7231979454286396899370) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211559) (lf 117659959361622))))) (node (node (node (node (node (lf 286739) (lf 131953610522736) (lf 286739) (lf 286739)) (node (lf 11611234445) (lf 909818392448942118) (lf 11611234445) (lf 11611234445)) (node (lf 122610245066955) (lf 7674755355251759988778) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 3288604689) (lf 1053944579466543162) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 6493920523659648335884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 55531981545509) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 1008922876978135124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126458200178887) (lf 7231979442191768993812) (lf 126458200178887) (lf 126458200178887)) (lf 132507192090855) (lf 116559508078676)) (node (node (lf 2885984291) (lf 8412679180088710447180) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353743) (lf 127557845598234) (lf 132506252353743) (lf 132506252353743)) (lf 69826438225983) (lf 963862689703706652))) (node (node (node (lf 581639) (lf 1053959971824025686) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 5903624711100845686792) (lf 11879702699) (lf 11879702699)) (node (lf 69825364451407) (lf 7674737344151785357360) (lf 69825364451407) (lf 69825364451407)) (lf 3350935)) (node (node (lf 5570256915) (lf 1035944474608189524) (lf 5570256915) (lf 5570256915)) (node (lf 102266662387868) (lf 7453178237092054122508) (lf 102266662387868) (lf 102266662387868)) (lf 13208400238163494748198) (lf 3424633)) (node (node (lf 1279039888305635348) (lf 1080983769551077466) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 119860593524939) (lf 8191048005539336503318) (lf 119860593524939) (lf 119860593524939)) (lf 9372026984762366017742) (lf 116560313385044)) (node (node (lf 10847144907794593103878) (lf 8412724220483030745172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 972885282389524512) (lf 14698602707) (lf 14698602707)) (lf 3482023) (lf 1144013271868620828))) (node (node (node (lf 9887797112474236461066) (lf 981884785868357676) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 132503030849705) (lf 7453250292487068925960) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202699579599) (lf 8191246185913173721150) (lf 140202699579599) (lf 140202699579599)) (lf 3391829)) (node (node (lf 1252047976952643590) (lf 1144034164200161370) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9371806279240076607646) (lf 972874285930905612) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1071983720075411622) (lf 3408255)) (node (node (lf 6375596059) (lf 8265060181606887161914) (lf 6375596059) (lf 6375596059)) (node (lf 1695823) (lf 972888580253368342) (lf 1695823) (lf 1695823)) (lf 132507124957360) (lf 126456052252774)) (node (node (lf 128104984289445) (lf 8486511197877514797142) (lf 128104984289445) (lf 128104984289445)) (node (lf 122610110882003) (lf 972874287541518372) (lf 122610110882003) (lf 122610110882003)) (lf 3326223) (lf 8855392004271011168284))) (node (node (node (lf 81605370723245044590002182) (lf 112162401321036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170917) (lf 1044943974328483848) (lf 12148170917) (lf 12148170917)) (node (lf 123710025113761) (lf 1044949476047454278) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 88520954912905) (lf 918836590779400250) (lf 88520954912905) (lf 88520954912905)) (node (lf 6778626117) (lf 7010456383720266088468) (lf 6778626117) (lf 6778626117)) (lf 131407411962059) (lf 1035951066443415563)) (node (node (lf 2214846493) (lf 8412697184591615311930) (lf 2214846493) (lf 2214846493)) (node (lf 14966972619) (lf 7453232287984164061210) (lf 14966972619) (lf 14966972619)) (lf 1728691) (lf 1035945572240769110)) (node (node (lf 129205167055019) (lf 9372026973210245202010) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709622509721) (lf 7453376409769309945894) (lf 123709622509721) (lf 123709622509721)) (lf 3440925) (lf 117659825143894)))) (node (node (node (node (lf 1351817) (lf 1144016571208810554) (lf 1351817) (lf 1351817)) (node (lf 792728653582860428) (lf 936856482887630916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122060489244874) (lf 8781559999676346351658) (lf 122060489244874) (lf 122060489244874)) (lf 3309867)) (node (node (lf 11879456909) (lf 963882482523619404) (lf 11879456909) (lf 11879456909)) (node (lf 12819325083) (lf 7453151215494289850380) (lf 12819325083) (lf 12819325083)) (lf 195719848296484) (lf 3285391)) (node (node (lf 120409073885339) (lf 1080980471016194132) (lf 120409073885339) (lf 120409073885339)) (node (lf 5436399625) (lf 7453376399873705295892) (lf 5436399625) (lf 5436399625)) (lf 140203907735783) (lf 139649252262014)) (node (node (lf 160531650748450) (lf 8412724216084984234060) (lf 160531650748450) (lf 160531650748450)) (node (lf 132506252353681) (lf 7453232291282698944544) (lf 132506252353681) (lf 132506252353681)) (lf 140203773386943) (lf 1080956280015552540))) (node (node (node (lf 11342585993) (lf 1144034163394855002) (lf 11342585993) (lf 11342585993)) (node (lf 11745452199) (lf 5903651732698609958920) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195727) (lf 972888581998198832) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 151738241949714) (lf 981902378591273046) (lf 151738241949714) (lf 151738241949714)) (node (lf 11732696719070832476190) (lf 7231844329804901122060) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 128108608643239) (lf 3539321)) (node (node (lf 88521223397525) (lf 1053965470321688672) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535388921925) (lf 972867689532129302) (lf 44535388921925) (lf 44535388921925)) (lf 9372026984762097385646) (lf 125356406407268)) (node (node (lf 100617059377319) (lf 8634112170965712289876) (lf 100617059377319) (lf 100617059377319)) (node (lf 186922681647124) (lf 7674755349754201849888) (lf 186922681647124) (lf 186922681647124)) (lf 3227913) (lf 1026920781068402716))) (node (node (node (lf 112711552868493) (lf 7527109346167288709164) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030800529) (lf 7674638242969750470664) (lf 132503030800529) (lf 132503030800529)) (node (lf 9371954918371161194654) (lf 972891881472655422) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3539285)) (node (node (lf 118209782161559) (lf 1080987067951743072) (lf 118209782161559) (lf 118209782161559)) (node (lf 401441) (lf 972881982512414732) (lf 401441) (lf 401441)) (lf 132506789388457) (lf 1035922479140667403)) (node (node (lf 10805829787) (lf 8855355991966666555450) (lf 10805829787) (lf 10805829787)) (node (lf 7449747535) (lf 1071975468637208598) (lf 7449747535) (lf 7449747535)) (lf 1007735) (lf 981886983549435962)) (node (node (lf 1044931881915957412) (lf 8855473100950141190230) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122610110881943) (lf 972881984123027492) (lf 122610110881943) (lf 122610110881943)) (lf 3162391) (lf 8855473069064303984668))) (node (node (node (lf 1433759) (lf 123157517598816) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 8781559980984648679432) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709957996704) (lf 999917878088810570) (lf 123709957996704) (lf 123709957996704)) (lf 3440993)) (node (node (lf 720660063086346376) (lf 1026922981836488762) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295867589) (lf 972862191839690772) (lf 14295867589) (lf 14295867589)) (lf 130857655943338) (lf 92369446961180)) (node (node (lf 123705863954589) (lf 8412724206189379584058) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040845519) (lf 7010555466210603302938) (lf 16040845519) (lf 16040845519)) (lf 974935) (lf 1035947771264024666)) (node (node (lf 128655344107691) (lf 8855491124144743727206) (lf 128655344107691) (lf 128655344107691)) (node (lf 1008925627905638552) (lf 8191264187117543702566) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211553) (lf 126455918166118)))) (node (node (node (node (lf 1613965) (lf 1026932876501614668) (lf 1613965) (lf 1613965)) (node (lf 4228259887) (lf 118761215451216) (lf 4228259887) (lf 4228259887)) (node (lf 1826911) (lf 7231979457584931782704) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 14026940553) (lf 1035940076561678412) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 1044916486805815308) (lf 105015911211163) (lf 105015911211163)) (lf 127558718603460) (lf 3457393)) (node (node (lf 981886983952629915) (lf 1026938374999277654) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663051) (lf 972891878654083092) (lf 1663051) (lf 1663051)) (lf 140203907735727) (lf 954857689203769388)) (node (node (lf 125905692598437) (lf 8855473095452583051340) (lf 125905692598437) (lf 125905692598437)) (node (lf 1080987069898670224) (lf 7453277327278972731424) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140203706269886) (lf 954862087518715932))) (node (node (node (lf 106507) (lf 1144042959487877226) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 7231844327605877866504) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862871) (lf 999917876343980080) (lf 140202833862871) (lf 140202833862871)) (lf 3408201)) (node (node (lf 14295441557) (lf 1053959972629332054) (lf 14295441557) (lf 14295441557)) (node (lf 140200551866543) (lf 7453223273088327909388) (lf 140200551866543) (lf 140200551866543)) (lf 131407143526599) (lf 3391869)) (node (node (lf 720662262378037388) (lf 1144039661892517988) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495237412451287052) (lf 7453277321781414592534) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 202317723713616) (lf 139650057568382)) (node (node (lf 100067236446375) (lf 9371999948313946046548) (lf 100067236446375) (lf 100067236446375)) (node (lf 118761551708308) (lf 8781559994178788212768) (lf 118761551708308) (lf 118761551708308)) (lf 3195149) (lf 7822257242551085383708))) (node (node (node (lf 918828892453732493) (lf 9371900847131911159852) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1080961229026328720) (lf 7453340364479616499720) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843297) (lf 972886384317087812) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 117659959230615) (lf 1080989266974998628) (lf 117659959230615) (lf 117659959230615)) (node (lf 5033746499) (lf 8191264172823892541452) (lf 5033746499) (lf 5033746499)) (lf 131957033582760) (lf 128654940913671)) (node (node (lf 10671579287) (lf 8412670162993851039802) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 7010483408616565243930) (lf 6375989319) (lf 6375989319)) (lf 1007715) (lf 954875281389813836)) (node (node (lf 1400875) (lf 8855446081551400173658) (lf 1400875) (lf 1400875)) (node (lf 122609976533143) (lf 8781559996377811468324) (lf 122609976533143) (lf 122609976533143)) (lf 3293463) (lf 100067102228524))) (node (node (node (lf 1187857) (lf 131953610621040) (lf 1187857) (lf 1187857)) (node (lf 104465887019158) (lf 127557845450760) (lf 104465887019158) (lf 104465887019158)) (node (lf 6913040483) (lf 1044957173300052048) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 972865490711134344) (lf 954875283403079756) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630279) (lf 7453205263087864905748) (lf 1630279) (lf 1630279)) (lf 62129856929895) (lf 963856092365504540)) (node (node (lf 123705863938193) (lf 9371972912422530613306) (lf 123705863938193) (lf 123705863938193)) (node (lf 6510223437) (lf 972881983451938842) (lf 6510223437) (lf 6510223437)) (lf 3080310) (lf 1026943870544150624)) (node (node (lf 26941055131661) (lf 909801899774525448) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 7453277332776530870314) (lf 1794139) (lf 1794139)) (lf 3195173) (lf 102266796572730)))) (node (node (node (node (lf 882795696851353736) (lf 1026937274548125780) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 7449468971) (lf 5903588682303826657288) (lf 7449468971) (lf 7449468971)) (node (lf 53332690034719) (lf 7674728336952530599984) (lf 53332690034719) (lf 53332690034719)) (lf 3473723)) (node (node (lf 7674638256168252833928) (lf 963886880570130516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532061) (lf 972859992279531532) (lf 1532061) (lf 1532061)) (lf 1892455) (lf 3473779)) (node (node (lf 18143888236565) (lf 1144031965311123542) (lf 18143888236565) (lf 18143888236565)) (node (lf 120410416455883) (lf 5903651740395191353366) (lf 120410416455883) (lf 120410416455883)) (lf 140203773485263) (lf 1026915283241828396)) (node (node (lf 15369347237) (lf 8043744303011894837332) (lf 15369347237) (lf 15369347237)) (node (lf 6107603027) (lf 972881983854592032) (lf 6107603027) (lf 6107603027)) (lf 3227907) (lf 1026919681556774940))) (node (node (node (lf 1155085) (lf 1026919682630516780) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 972865489569316872) (lf 7583703085) (lf 7583703085)) (node (lf 122610245099727) (lf 972885284402790462) (lf 122610245099727) (lf 122610245099727)) (lf 3457357)) (node (node (lf 954862087519273109) (lf 1026940573888315482) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 860289795624386718) (lf 7453250294686092181516) (lf 860289795624386718) (lf 860289795624386718)) (lf 1071984270166999238) (lf 3506557)) (node (node (lf 4228128799) (lf 1080992565644099690) (lf 4228128799) (lf 4228128799)) (node (lf 114362968260804) (lf 8191210135125922136086) (lf 114362968260804) (lf 114362968260804)) (lf 132507192074417) (lf 117659959230550)) (node (node (lf 128104447402149) (lf 8486484176279750525014) (lf 128104447402149) (lf 128104447402149)) (node (lf 52232641372183) (lf 7453250307880231714852) (lf 52232641372183) (lf 52232641372183)) (lf 3211535) (lf 8486421093999130017820))) (node (node (node (lf 647185) (lf 8486529189186280128556) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 972885280778911752) (lf 3959840803) (lf 3959840803)) (node (lf 1585320401457250336) (lf 1044949475913236548) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490139)) (node (node (lf 119307280507029) (lf 1144040761269928038) (lf 119307280507029) (lf 119307280507029)) (node (lf 5704818755) (lf 127557845483532) (lf 5704818755) (lf 5704818755)) (lf 13355992209000575549514) (lf 1035940071326973963)) (node (node (lf 14966579351) (lf 9371900854828492554298) (lf 14966579351) (lf 14966579351)) (node (lf 14027448519) (lf 972865490777276442) (lf 14027448519) (lf 14027448519)) (lf 679987) (lf 1008922874964869204)) (node (node (lf 90068884478223274941366282) (lf 8855473103149164445786) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917878962077846) (lf 7231979452087373643814) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244315) (lf 12215287976))) (node (node (node (lf 5435957261) (lf 981886985428484154) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 5903624713299868942348) (lf 1531963) (lf 1531963)) (lf 15772459235) (lf 3457383)) (node (node (lf 32437539397651) (lf 1053954475205410892) (lf 32437539397651) (lf 32437539397651)) (node (lf 127008023109831) (lf 7453250299084138692628) (lf 127008023109831) (lf 127008023109831)) (lf 110620845065368920025317422) (lf 1144000077460652060)) (node (node (lf 1008894837821505680) (lf 9371999934020294885434) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62128917192721) (lf 972888580521803802) (lf 62128917192721) (lf 62128917192721)) (lf 1007675) (lf 1035953268822163556)) (node (node (lf 1351106279510458380) (lf 127552745070604) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12765696389844703002650) (lf 7453340383171314171946) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227943) (lf 123157517500512))))))
set_option maxRecDepth 524288 in
private def p25590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7601e831c808f00dc023467786f60cca0f1c03b03c516262bc8588850b15fc14244038afa100a1ffc57d07fd0a2e2bf828a851315fc14442878afe0a1a0f0c03b03c1194e35486528ce71aa433b463d8d721ada316c6b90c79179635c85e48b3f1a842cf45f98d4217e22e6c6a10b9916f635885bc8b371ac42cd462b8c5a18aa311c62d0c45185631686148bd718b42f546718ce619c232fc6730cbd195e33986568c9b19cc32646418ce619022f4c6730bd11a2634c86888cff1a6433f463f8d3218fa31cc6990c7119e634c86788d071b14341467d8d8a19f2313c6270d2519a631386688c87189c32146678cce1a42332c68f0cc917ce34785f28b3b1acc2ce45f78d6617da2c0c6c10b011aee35f85808d6f1adc2c046b58d6a160234fc6bd0b01168635d85808ac31a7c2b040098b4200222cfc59f001116762ce80088b37166c0044d47804a35aa684c0a50046342267bc57d1a8d16362bc858c9957026c6554c97847234ca2fdc025192e16ac35885fb19ed364e5148123144136460a880db01a5363e5fb85ff80720a0411081890bfd184e34c86128bff078c30586a10bfe009467b4d8d8106325a6c5c08d02f536266c48121023e2a3a6c4cab302462bda55bc1f703ea2ada6c1c03b028a0a046c181049abb11645f745dd807617cc2f7868f0d6618342ee8d5c9b0f003457e4d49828a00946a446258076078c0c38423802a2ef2157c425084618941574d8588d20e5a6c1c5e103c5360622884531aff0e9c20a4d3f8a12165a2f0cd3f0bc135f61648bdc9af7050c6804d7985922fda301c603082624a415688eb053215942784603882624922edc6b10bb5168e00485a30c0535de0a880748c1318240f145c3846614c20d6c0250359019e2e180668bbf00942ef4d75813a35ce1af80749ae302746b7c36100e9348e69180489adb11941ee4d0f9a1e019a6b5c21b19ed35a604e8d668c771acc31d4d67844e01d26b2c24d00e90b1e13982c69ac708a403a4d61828a00e46afc0a5019535760f18007020933f667e80669a7b00840c38d3d03c5171e2e3806699f7008406245bd8b7a019a0d3ccfb034d189631280669ab7150c12c402b804200aa6acc081042a34026abc06900de161c281853304b134060108d550cce180c0d280071a01355601085b30055343e68781aa8c4b170c34786249aa7150c12a45df814a050c01d8281020a35242e985de9a0700240338d030b39183e333860e9aa3057413a4d4f82be0f3c06a46358c4e18d2691cd2300cd16fe2df80669a9b01a41284d4b8b5e16e26a4c0a50185077614081dc9a8f0e8420c83fe9a8b05646a1c22b0589350601d81dc8c371ae430d4d3f8d1e18322ddc60f0cce16ea69ec60f0012168e33385a29a77160435286b90d6d16a62d4864c9a730e6422e465b8d72196a353c6a90d4d17162e280668c8f1ae43234d37835e09d269ac1b304e916362b984210b191b0e36286c319b134ce1b180749a63024c0bd460980ce340c30446078d62181a697c0671a1e33da688c6a10bfd17c62f885af8d4216ba64bc0250055032e01180671a22032a30cc6c50c31185e04d8469030116de35985b68483185c120469d8ac2160464b869c9a5b34a42c64d2b99b234a62c08c970d85348601d8025031234840ef85fd1a4f1acc3044d0f9a1e17fa692c0251a41348e2de86b10b6917062e080668c5f1a843174d218312069a68fc13302f5347616b83bf05f9346e03c8cf49a3302946864d178046020c67a4d1586ba01d2689cd1100cd343668680668ba71a842e94d118ba6343e35085c09a1b170c65f80c28b9f1ac42e74cf58056019c67a85aa9a171a3c2f04d098286030a683c6b10bf5341635985dc9a071acc2df4cfd99fa17122eac5d50d1e1802680c0c3005633fe2e786b10b55172e35985ca99fb06942d2c5a50c051a1635c868499f7180c03385a50b8933e611881ec99ef06240d2461780ce185c67ac6b10b7933ce11a81b88d2f14e42d3c5a70d2d33c620b846e8b1715ac2c58c8d991a15da677c371067d0b0e1b5846a85830b0c03782c099db143c2c94ceb86fa33222d4c5a90d5933a6067827899cf15b42bb4ce58202049a66cc56b19b1338e04d817e99bf15d417d83c088bf160422f8cdf0d6d338622d864719bf1ae43364cdd87460f9466dc0b3076d33662bc858c99af0e342a546498d52192266ac6450cb31b1432c4cd381320942668c3c10c8a19463628650999f08c40f44ccd845e07aa665c323067d33262bb845b07331a9c354866e87230e440368398998f0e741d64cc586ca0caa661c36b02be0f5c2264cc18c6232fe34785d4997b0c0c256c4ad0ad132ee2478cb98b0219dc35486ba996f0d941804cb586ce0caa659c09302a203840bd4cb18a8a15341168caf86de01d2656c56307b50e060aa844c83070d241c0417d830601a40be4cab88ce0d841cb4ca980de05fa653c09904ad32961b283269947066c24e444f86be0c0a225c44f00e2112a650c15508ce0d842284c9f86760d741934c9d86be0c0264dc57d06320ff464cc5810cb2325e36286b4992b08cc0f64c938d4a19d635c8674992315f40fec1fd0b02184c34c86bc991f159c0d98278991b1a8c645c6c50d85322611f853a990f08bc0dd4c858afa10641d083fc99070ddc63f4c81847e07f263fc2fb0625) (q (ReplayFast.packedGroup 6 0x1122dcc09905c208ac03c85bb177a00ac2d685b7008a07cc35b42e1823a04840918b8f15fa02640a982e083c315845218133157a01e45ed8b6717c216e45b38bdb0ac2290c0998abd00f20b640f0802a8c0f082412842e19b2e05ea0f0c121171e02645f081450502087403c8021007216ac2ed86070b7a078c0f08007030e07cc0858bbd07ee0b8435bc6b704a117ee233817e85c308b45f9834f06b62fac5f78593194104ce16c808f0ac2290c5b38bdb02662e3c04082e10b722f8411580810276008401c802b0b5616c42d785cf0be605ac2fd8d09166118960b082be8bf7057403a83470b82087c5f98c97195e35745f545b99b66108e140821d0bb6181c312800703c50b8608f842282670b64047856114862f6c5b385fb05c22f841158015177a04cc02e808517d630640f9825104ae150c0e84133805616b42e585b90266366457e46b7838e2fc2312c281028a04122fdc2d9011e15845218bdb16ce047400a8bbd05c22f840a9817f0b7202145f5846917d916e60a9817b030e008401585b91b2e2bf22dcc5ad0bee172c2d580390146166c0c880af05c616e2170ca43002a2ef410e82810846189430585f9030e028c35b819105c216e600b8be28ac32d9c5ed8561171e002c55e85fb00f604842dc46c5845605846b845cd82c232ba2b0c2d917b62d9c2b0800b157a1b1407080e716622bf42e6805d0b6617ea2e6c123014a08ac04a8a0b043e2fcc2e68bbd038a096429f8bf0949b142c03a45cd83f21732505c5bb0bf51b160a98095001e05ec5de811d03f216e402e8c188b7307e40c380451b1e16e22b0cbdb16ce2f840058abd0ac217ee0078bbc8ac3061c6bc8d868847004c57e42d988462dc45fb8bdd04361b145e28a4d05b22e5c04085fa85b32fdc6cf8b37031200e410d8025141636fc03b805f010a01e46168ac5192e30cc6e78c25094234942fe86050026349c3138b0303c613fc28280a3050614cc2ce8cab05b60b64618853b0b0a169c2b04dcf992e30cc0ae8bf70312086c6e7849f1a4a17f43028d270c4e078c282827f0b0604d464e817b019e0b026e7c35f060e0f446174dcd9a0e351a6e4c5a51aa9325e0ae8c968bdf16dc2f74bc588462fdc5ee821b00162b140078bc50b6707e460c44238b66108c1678b929af736ec14244238b66108c03e8083157e348e0058a4688471b1421185b316d608546918a471af62ccc6e481471816372c6e64db786de36da6e6ca47042a35ec5998d4f1811372652382151af62ccc6e48dcb81c630226e4c025042a00e4523802b0b5616f46838d7b1666054c0d580d51b92302c1ab8c0507a230226e4c49f068e0f5c602834b06b2301c6078c0d0a7a36da6e3c26f0ad132be11c8cae9ac30dac6e34c03807200940098015002e00ac57f8bbf180616b405181850b9617dc2ce80af05c60642691c5b316d6002c55f800d001e2bfc5df80a3024607ec2e6c045015a17342dc45b38846062410a8d610b662a9c691801516c5371e1eb83069b8b037c6a745f18be205aa6e1c36b06013706639835b18dd36de2c78db68b7707e42dd442396ce108c5ed4dbf843617ea6dec65f07f936ee30c86b49b730f341804db7847214ba6dac34d14de163c5364db38b5600aa6d8cdb1005536be0c48dae997b020c0154a4187aa32f22f0c1050bc2078a2d9ca410b66108a6d8c5ab1b5f341c0d24dad86da0c0a6d5cd9f165a038c5e94da98582369e15f82390b212d162808a6e956f367c5a24a41884629040c48213156e35845104ab7801e2ada67dcd9f15392ade0c48213156e33ea6d2c1f319f5368e6cf8a2a9b43367c5944a418016348c00a8a4095c72b8c6cfcd470baa34226cac65908360ff2211c4231b2916ee0c380450b76077a6cac2cf171d108e3628423157a07dc6ca8abd15fa367603e8d9b824601142dc85cd1b33028c0564d95957a00345218d951b2f03a45f64d9580fa07dc0a98d9501362fac6c68b3101aa0c3c5f683d117cd36560bd811d1b0701146c185b89b1f17e40c74d8d805633fc68444238016290c2118083042607d40c381df0c16360e2d7802a9afb10dc2c84d23842607d460cc18703be063c2fc860a8d8b1b146918c189a1f0a046874d798246348269ec6bb0ce2116a691cd231a7935ae04d83929aaf048c00c8afe9a471b1410a8d230312355c5538d6183ee33ee67d81de9aaf062410a8cfb1aad35666888d469aaf078c0ef828103ee2b32691c6c51832348c69ecd7917fd34b600a8bbe9a5704cc6c54d238d8a002c6918a570b67351c2d285b31b19348e0c482151a8e17f42d28d270b66078c1408d8d1465348605186b2983330646c78b709a3b0a040c48d0f83c633ee3058d1103491b166be8be08d830d6c6ab42af829a0aba35fc0371a45069e01281a68d7b009468746b98af234b235bc03b1a791ace10e8d8283bb00ec0ee46b184423582354c3531a391a862bc8d2a8d3304f467d4693827a3562348c21b1a411a3e2bc858a89c715ec27144e58af61392270c57b09c1137e2bd84de880b15f420244018afa10021fec57d07f9041601c8104834b00940d24049806e01220efc03b03bd041e01c8106821700e40854045806e011217ec02705f9042601c8108835300940d441ab804a06aa062c0230189031e01180c68193008c06440c38046030a18dc03d0635) (ReplayFast.packedGroup 6 0x16dc02280ad031607f22d7c5150b2102b602382d9020a07142ed80ad15fe2dac3038abf005616ac2e78d09166618242d685b7008a07cc2d885f3005218345c9813b02d616bc04e8c0708b230246e28c0a8b5f08ac2d7460d82ba08ac04c80db04ae09440bd80d5030207441b984370a7e16422d7c13b007200942d585b10b5e173c2f98d0902d62ccc0ae85b5068e17041118c0f192e32bc6038459181518260568aff16d604743038abf024200ac5c985ab0132054c0bd85cf01b61ac2303cc0316d502b65b580a3005616b42e580ad0246300c55f45db838a011c5b5810505b208f45ff8221028a181c5df860d0442181c5df8145047a028c01585ab0b5a176c2db8015157e048c30446b3823a02b2306caff00262afc01585ab0b5a176c68385b7034a001c6ab8609808a32440834607830a36c20e2c04705b207141158a47012a2dac6918abf0c0e0944304860c8d633424599460d854a0a843c246098246003457f4607839630320e2c04717fe0b64523809516d60414304860d177e0714303460d828a088404a860c8c13011c5ff810505b22dac1168c0f0c1205141108039004a06140d286010b4a32fc2e28d49069e0d6c1ac8b33180e302c60283d71939183601c8025030a069416586010b4a2e4c65f85c51a920d1c6bb8b328c13003c5df45ff813a356a2f6cdbb050d17761b583088b7700545e845b582ba01d22b0c0150b69108e233818084ab10dc2ca413382be034a023c1051b7e041416c804704aa28cc04a822b043606240998da504a1095612a806900da02540478099013a288451d8a690242108c515813b043636bc0f085ed069e0d2c1a6816b14de298c536845707ae163c2294423827608ac10d81890076009405285e104fe0b146848cbf00ce0d3c6da425584aa367c515815d0456086c03a834703c2051c5368caf06d629bc53184a10d2234940f9860504ae189c29984fe855f057408e817b01c629aa12ac21b04aa108c2b082af0b76003c2ee8b8a855f00fc15745618846086c2b085bb0bfd180e23f84968bff003c2dacd9f165915860908da0884708ac10d8153084603846598181023a0dcc2dd800f045601d41a3843b03c2051c5ea442382a608ac10d8daf0b6a108c2dd8d9f165a071412881f30089108e08e812302f6039c57142558846158421182548bbb04ec2ee45f98a1213ba12ac15d045601d41a3821b0bba04ec0a38bb3195e0dac5db8ba909421a4469281f30c0a189c27f853304aa072c5da45dd82ba08ac2ee456199f61584115821b007600946cf85dd1a5e05845a4822b06b60d345a58ab70a82177e10582568bbb01d41a381e08ac304ec0a18b28884708ac0a980a701c232cc0c0800b06e601d41a3843b03c2051c56b4373853e0b120f0c21b031200ec0128cfc821307cc60c40a7801633ea023c1050436062401d802505b2029c04a808f013202745198a57147628840f08a69050204842ee81e3084605ac69385b50b7e0dcc02340a7820a029c0848a328837003c5b1413383962e02084c21b0312002c553800f1a8e2d8c2fe81f91a4e077a053c1050436062401d8025026615840f085df083627dc52b8a3b05021acc2ee81e3014e05ac3068d271a1616fc35a8d950211106e10d85bb0836086c2dd800f05962e2a2efc21b0312048451d8b9d0502078c30585f9001e2e2c0fc818e8ac3086c0c481d90ac216e66878a568ac3086c2dd85ff0837003c5e641d9807e086c0c4811d03b2295c6c9828103c6182c2e98d491456054406d817a83b317fc6cf8cb3167504ce082821b031200ec01282d9026607640f0856114ae28ec14085df0bba078c515816b0c1a349c22b8d0b0b7e04241a383f7083629b40af8cc300ea298c116835914dd15860058acd05962aca170cd9f1675076609981050312076452b8a210d66177c0518a2b1452054406d8d1e83b3041410d818903b2343c56641d9826a0762099c13305c2295c1658a3a826704cc08e81050436062401d802503b2295c140814503c6182c69385d30b7e35241a38d7714550766082821b0312002c566828103c6182c2e98d4919662a72099c11d020a04cc17081d914410b8600582af801a36220f0c14502762e720ecc00b1476004c08f8a2882670b64116806f0436062401d802502fe04cc23381d914ae29bc5368281028a0d6c30441d985b208b4037817f08ce165c10d803b004a32cc13d800b159a2b6456b8a9d0502180c1ad82af0d6104ce16c822d007604cc0f0800b14ae076453741e180762b3456c81d9850205141a78608826729a40058ad2820b0b645b38bdb0ac2290c0998abd03c208ac17085b9171e282c10f8bf3020a01b404e8beb061e2fc45f384b10605041610f8bf3027601e4503802b0b5616b42d885db0b6e17cc022816b03e6076412b810502121ad42a080a70cb22fac22c83fc94170b645b38bdb0ac2290c0998abd03c20b8403c85bb177a282c04e8beb062200745f14a0b85b22d9c2b08a4302662af40f082e100f216e45c7813b004200e435b85ab0b5a16c42de85b70be60d1c023816b065a115c1b9839317d51ade03c802a8b730b645b38bdb0ac2290c0998abd03c20b8403c85b9005616b42db804503f200645de45b996ce290c170807915fa028c2dc80610d6e00aa2dccb670b72290a35bc5ab0b5a176c2db810503b2))) (q (ReplayFast.packedGroup 6 0x164428485150a2e165401c803d006e00ec1d383090dc610042098329071211bc0a9841b00ea2aac5528179077e035454d44018b22145428b8595081a0564200807502260e3c14b846f08362afa144c039007a167c37085050dca0a2436683350b661b9c2028411021a172e2c884018a2e145403a816f071e11ba144c3350b661b9c20284010dca10441448387071e16542c881590b73145c03a42898b661b9c202846f02ca165415485b30dce101420086e5082200e401b803b02520a3c2f186dd0c320a222cfc5b30dce10142cf846b07d21b2a2cfc3350b661b9c20285910a2a145c2ca838f00ea056420884010dc905be0bb816f00e901661f480588abb1b3c11f81fe880b00e401e8417086210dc37286e307421012271c2390a550cd637585b30dce00f401b803b08021b94218855d0dbe167c20785630b2a164427a833509c61ba219ac2a90b661b9c278828d0dba15fc19a459f8aba1b7c2d986e70862167c2ca8591055213a419a8039007615fc2e54335807200f401b86bb0b0217a43208623066a16e41b886cd08de059409445cb8bbe280a2cfc6eb007a00dc01d86e90b2213d4271c4e30d1619042ed455d8b661b9c218859f081e104419186e90af636ec2ae459f8b661b9c21885950b2208e42cf8323063e14aa2cfc5b30dce10c42ca8591047213d41cd85cb0dc200f401d84130b3e1ba429584e306c61a1c32483ad0bc30b7419f459f8b2a05642c882390a3e01d4147838b022605dc237455d8b661b9c21883230dd215ec2ae86890d3d157601e803b09c6139427a855d0b2e167c2efc28f0db9176e1bc83348b9716cc3738431074a10442078039007616542c882a904720da429584e70ad20a5436e857f1b760a22200c5b30dce00e401e85050802100c370841707360e8437183e307b2113c23545b38b661b7414d86d48b93133c2dec47f093116ce2bf85810bd616cc36682a30da916ee69d85768b7300e401d829f05121b722dbc6a70d0d16ce01c80370b5b05a4094459f807200ec145459d86c20e3c03a4585807a00ec27a850909c61ba22b0c3690a5514161cf8402887f00f41aa85bc8837023403a43738836050c1b9441b88362c840a58b78883705240a2814d164d0fe604d85fa86e7051c0a28b3e85f3120427542e1845a150416dc3630a550b6621f82af874e103a141c1570225098e204811483fb071c6a9416b84a2095c29f81d0808b01142f7816a838b098c0894191874e10b4207412f81a603641e780f88213053c0978112820b12dc2b4405d890615a202dc43708d5016604c817a808f0b64082804700ee017402c805b148e020404280791726301c55f801316d634b4084822b181a150c2ef4109830a2bfc5ff8109166605440d285fd0b96366408e8dcb02f504266a485d50349029e0c281a480b70034082804700b2002c55f8b6b00ba2bfc091800f177e06146cc81a51a0e172202cc04700b601dc08280a7010201e402c8b5d154e04240098aec821302b4591813502a205ec0718b7e815b02846a385d50185016602380a700f20214040805f00b6017403b810505b201645598ad3015a3474566822b02a633ec06d80d502f606041de8d4706e6115c23386010b062b5c057c665085502b654780a31a3a2b346d785c919f61acc0a9817b01c62b5202cc013008e029c08282d9015a08ac04280810312016402e8077004a02bc57b8baf014636840ae8c971aea2edc5d484a11a4a17f42ce82d3002e2e8a057c22b010a062402e807702a636bc2e485f5038a02bc084819106e6158464b86c50b21064600a8dab02f5042602e8daf0146172401486b302a608ac02e807702f605fc23480f50b6a0e0c0848056815f028c2dd80af03220ba400b8c5a838b054c1158b131aea2c3c1868017161902b602380a7010a0204082818900b2017401280ad173a2bdc5d782810146078c3058d110b3e349417c849f089e2ea2056c047014e021402c805d00ee041405681c51a3a04d40a8817b01c631320e2cae301460b840c480250502078c30585d31a22167c6a48d2505f2127c2278b42815b06246878c4a814f011c02e80a71466002c55385b30835029e023810505b2029c05681c5001a01dc510807b1476054c03f8a69045606246cf8a2b01b605ec6a383731a22160c0fe41d987460ed20e2c013015b08ac0c4805b00ba07140568a291b262884051807f00f617845348a3b04fe054c16285831ab207f2056c1d91b1202b46cc8dcd0b910766115818900be017403b815303b232cc00783730b060a9465385331a8e17f43028d270c4e077c280828315b207e45eb42838a2a16d20ecc05d19f6367c2d9800f16590716115818900be016c02e8077001627dc51480a303b2071451d85e101120a0c5348d9f1456057464b86c51aea29bc5368a63094234942fe86051a0a18d431381070a0a10941fc858505fa0b6c34e41fd80be017403b860b0d1a077c0f982570a6615045a241d99b5e367c2e48a2b055e3662053c0a7020a011c02e800d03f902b657b807b151d029e0828189008e01dc02e80a7015a002c0078d1d159a16cc5e640ad94ae348451440a7814e062468780ac814f07f408e81d91966029a0fec1890b71029e0538da2838b28a408f8a3a815b2c2408f8b9c808f041416c823d008e28240e285db0c12181c55f802b0b5a) (q (ReplayFast.packedGroup 6 0x274e23e8498939f158c1ee49c189b2135c23e849a936b11dc24449b1844234024cdc99b16b6048c558499b824a047c55249978ad616224c5c32309d525ee1568cd89203050c6af486190c2289c50d8121144921864308a1f024628ba430c125023e287242cc39d19bd1f4e0d685d501891f3e67f80c8834f08540d347cd83e20a740f54773830a088c0d6475d896a2b4a3aac51b090212fa163c235058d041e0518123020d1026204811a8c470fec08546218286029406245ed81b60352270c21b03590c6618f82d883230bcc00c849a826304c408940558ada138412a8d7d086e08e402a8105032225ec47a895d0a460af403a8319129e0e2c23781790ea90c662a9854f16c50646270856d04aa35f421b82b504720ae449d852300ea0644480838b08de05e43a541919afa188427a854f0aa20c6435a86830321015627082551afa08e421b856d0aa6153c02a8621057a188c4f7851f00ea17b43e7816f020a11bc4d8838b16c6265a2f6c4e104aa15b431185ed13be0aa42aa854f1661188e27082550ada35f402a8621057a17b415485550a9e14644f1862316621f4a311c2551afa08e4291851900ea10dc2a9854f02de041423789b507162d8c4cd405584fe138412a8d7d047210dc02a82bf02a611b41f3874a80ab138412a82bd0aaa153c1548ae30bda35f427a84370ada188c03683630a460da4237846b10c2277c1f3831902f6265c02a83408c47138412a84371afa08e42f684db057a0cac31187730eba11aa3b9c4e104aa35f411c8075086e026c236875d89c235f427a83e70ee60c643ae46238c460e2c03a462388de106c1a045ed89c2095415484370aaa153c37580fb0bd9188649d8519127d09be1b484e70651041621b8d7d04aa0f8c3468b2316ae11ac6c8826f07460f64082844e89c315b42b7891d139e13844e084310b2a164415482b509ea14644b289d30aaa153c2a885810d6a188c341828709be03ec18b841289c315b42b789cf123a15542a9854f0aa2216415d82bd056a13844b243198a9e154418c44e18c42164427a85230a3201d44e984e113160c6618c865f8d3e1a2426f46218552105c21d858f00ea197c24082f909da0c5c0eb82851b7a188232fc9d31936262c3e682870c42197c1ff48598ade15442a985550ada273c2ca8593082e10f421d84f50a4a146403a885912ca0a6c45c485993a6326c4c584e18716274c1fb87cd09c221640278b8b86560d023e6c3f702021f341958b8a832335f427a893b124e14640c8893f062e137a5eac6a50cea12225e8c50f0b212f361d18568978b0ba45dfc47909112ef60678bb7874e103c50383e0976b0b9c2444bb3874a119c234841102121b7a5d7c15314652ea6174855a97470c8c1a14b9d88fe07942764b9780862e4e34f863f06711a1e23c868709bd2e3e27b847b09bd2e2e1c5804d06812e060c5848a96f319441e14b7186f214da5b5c2d71a052d9e1bd8d3c96c70b945934b5d947611725abc3a3086e0f6a5a5c64d07591a361f1868c96930d5428186670b892d1623c848a96870e7c1d74b3f87460f941db44ab895615a259dc3710c3f1a7c2d3853689c3076c14584e10d12187a34bc6970d3d2cde34f867909112cce23e8568961b0f9c5914aad8afe2b8a550caad15412bc65858123159d2ab65868af102462ab2550caa116ad2cc608085ec965b2ddc5cf8121159d2ca62d483ae964f17cc1d64b23886e11b2589c5090a952c3e2bb86a515cf19d431e855709152a86573812515412c3608f812115112c260918ab4960708bc0dc4aff99fe030a57ec229037a06e2408c81f05ce204257bc0cf07460f6c1ee8aed86d60c0a571c1db1af52b66642841915af196c336845c95ab00ec10985c495a706fc0dc4acd88ca114a562c35505ae128417e4abf973604845ba4abd82b20a5c0894ab781322ace0a9807495570bbc3758326954f026454ec15500e92a6e1b6830694df089c10081e88d871b0c351459f874e167a536c479091929ae198832f151529a62d386aa94c70db42c84a578136023454844b7879a164425b83028c23189c3084a4786322a9a521c4bd037528ee33886ba946708c403a4a2b8142029453e4a29830e07e46a04a21886e0b020efc213030e07d40ef4a0b80e606e2504c3cd0bb9281e1b28302940704f468980c884b7056414b8231057d094e12d806b04a527de23b848a8ddb0e741d746eb874e1042374c5e50cd91b9e1d283b48d0f122433986868dcb1a7c2d3853a8dc7159424d46e1883a117236fc3a5076d156e32386750912156c1d646cd874a0ee2144c6cd0d4a0a2437685790c791b760cd826c8dab033c1f046cf84c21822366c2890dda1b2e2b5857689cb1a7c34484e48d67158c358c4990d3b007424b468d87460eda345c26104d9197619184148c1b0bb424d460b871211ca304c0cf04ed181e20b84108bf70ebc2f9c64d0d7517be324861c8bc711fc27545df8646103a2edc5e90d7516ce06783e507b5167e08784108b0b08c4162455d8aa21222202c2dd091102ee05d83b8866b0e9420742898512197430983350aba1baa19ac5b30dce101437284310669157601b803b0aba0a8436a440d848a3592202c2890afa326219ac2890cba1a242c28590851300e401e828907360cd420186e4880305bc2374335866a16cc37384050512) (ReplayFast.packedGroup 6 0x16602c8e071bb9371612381cc95b302cc1f94ab18af616ea02cc57b00b22f446e98dde80b30a7414f80588d130144177834480b3016408acc9910f1016618b868900b22ac42bd8cc51bb2371427281d70cbe13d42d086a71c2e38641d1811506560ac403685451a5a09442668df10d962b6270cc3171932234456c873707ca0f6270bc35d0655371645f88d90f3e37144644e1582d22d72709c37708b537be649857695630a7c5584deb84ca2f3208ac567022a0a62558c32b00e22ac2095c3a502553096267849c907f13d42c8405980b215ec41f868905da29b41d283b90152309420880fb1bd6168435d86a70bd237bc6428ce70f4137be67388ca9bd70e24009834494db11f42648496945315ac2b68998907f37bc02c46838bd216b2095c3b500361b7a02cc689184a15ec18b80590b421a9c09587a117a21b2c3d3412b8af61ad43418deb0f4e374c3c84059853a1a2461283a50822044413f812b074a10440888c250af60c5c2d086a7107e28a432f84f50b2229b41c4854b08de01642354a6d8d962342514c8c9071211ac1f4872e907f15ec35d85e9074a104407d8c850152184617783b8825703ec2bd8533062e384c2d086bb0d4e19cc2f48641025616b4642883f0152197c27283b90652087c16e834719ce326453685030c2228a2709c329156301b41ae833788de2ac4235412b907a224c021833702560b7405483b8907f2254021883e9c230e9400e80190771383e132829896970ba45e2867b969619ea6f7c29d1bdd38361758b269c170ba41d64e09873e2c9a6f6c1b31831379e2bd8de69bb337b41954bd79bb219ea2c4c4210b110ae615c85948d132f5c3448e079ba621d2344cbd10b2213d46e983170af61a7c34484df08f621ca702c6ab0cfe128a6efc63d0d4a377a701c47b09fa34825ebcbd7193222b26f4c4cf0a99354e33886570c9a15cc1ce84211aa52f5e6f48c9900f61aec2d088790c9a1a9c1328ce711be11f426484970ad20b745eb4e0180de05ea5adc0a116b537fe06783da9bfb0e242374de99bd237726fdc38908d537e62b382989bef0e242a24df5849e091c03a4de980f637a26f9c1690e5937c646884fd119537be1948ded80e601b41ae83691a5a151426782509bd711ec27e84de966f11e42bd8b369bd337946f3c5a10ce62f126f2cc9911b1378e1b480749bc30a7c3d14ddf99ce21ca6eecc9911c5376e2448c930d95376632683b0991b156c6464dd788fa132424c4d2d86ba34b26eac35d0651374e15a85949ba317cc1d84dcf88422d726e6c3650651372e6278c45061630fa6e2c169083a2d726dfc57b08f232e665c848a9b7b08e42a5465f8af611e432f4dbb8a7a16426dcc1690eed36d62a5824b09a92e3e1ae846a8b6f16dc5c746c38d9610743614db186560d741a24daf88ba0e661cc8576822b0454038832a9b570bbc05d4109821211b26d2c4771a41368e195807101a5368602783449b3f05641624d99892e126c0cb84d682db05b403a4d978aa215da6cac2b50b31364e206854a9b1f193433d4d89846607c26c3c5550aed360e2b183d89af713ec3474d7982ae04526afc09b072d35761be8a3a9ab71a5429b4c6d884a31b26acc09d04b1355e159827698db0bec6364d53875a0f04185845a95b3231c3d38ad911753506174855b0d4934be1748b308cd719643354ad982d22b62696c3690a95349606c80f69a47080c2a54d2185f6128a68fc6cb0aee15bc45d4d1d85d2331a689c64d0d5a1b2a687c301098d342e06083c299ff1ab42bb4cfd8c9a1ab46734cfb85e2330e0cf849a9983053c0bd4caf85e20d12501c0231405326e0b48a3a993315e4648c63d191b1a9436545b78b6e339a642c169024d316e1be86e498b308cc2a346e982d211843748126989708bc0f844e58af611e42724b098afe15ec4434a278d4a15da03dc5790af6238a022c07b008904be0af812e8ae315c45134af787ca2bda056c14901592b362b78b08954b0dc45524a1d943a31aa311c1470c452ade1158ab6843b055456641fd813a07f20eec21d03b91aa601386a886370d2418d4be181da2f82228c15b08a12e860ad8ba08bdb05442f642c782ba0b1a521c23714850fe60aa83f8809301e4024440982b610225edc4af17b5098e0ad8262986708bc0f4410f821e104a618c36f046601d2616c36b1b7130960878bf29833099413a4c0f8ade15da606c56704f1302e0488056980f0e9c22083d8980b11043754b09873a0f12578caf116ed2b4e5698b0916bd2a961878aa493df29dc4f78c6a98070f5c13c4bff8baa03225fbc185044206925f9c3a508212fc60ad811297df01fc1a786be97d715ac646858886370b54197831a97cf12c46d64be380f2360a5f0c09300692f76040802a8a531644162445186ce102c22845278a4e01cc2944bdb838208a40dc4bd787360eb25d2c39f075928ee51d84609743102c08a4b5b827a021c065460f9a82183c56a4b5799820bf2598c64707592b8e1d4856895a7049408f8aa895630fa40bd4aa598b20c446334a3d8ac60ee251cc3a3077128de51b8a3d061628e2517c4290cd21762513c4fb094516a62d48576944b0a7c08a4a1f82d2118250ec30d18c127be1878c7493c7086c692463197420c3c5d245f18be200aa317c6a50c8e0ec2062c6310c5e32fc2e080010189)))) (q (q (ReplayFast.packedGroup 6 0xd141cb8321068516de67785b69e0f11fc782c4cb09313c0e11b81ce855f11041574f01829e044a77fc2d500113bf604b81611add3bee11780749df30d7419e83269def11fc2764ef58a12151a779c50909d9356e1be8d5a9de3191c31b4eef80f23632776c31709d53bae2508bea98bf0c3462f4ee99a72339a734c0b907d52ca659485769c9f191c6634e47947a126a711c4bd1d35168e0c285a317ed13a62748d8892db15e44b6497f8af225fa360c2250d812d2601e8b489a1b008c686416b845a05aa2f8c0810be1031601180c4920300e44804c7f886e11ba492c04d1d09243629285928d8b2f442878ced09921b142a348ff9cd233b2425c749124a0dc471188751c8e0fa41f3890d123615bc4258577127e1aac28783890c7224e447f82e518fd391e4928e4716460dc448d884b127e143c29e89391536393a425c56f0aee1aac2d38c891095388e2c88d7d123610c47118e7c924b1d247238ee91afa246c237847308620fa4492890d07423baa774ce471dd211ca775c56f1dd53ba67748255123615bc1f4890d073a3bae5138e470c8e196c2378417086224945d283fd05ba0b9418b833f11fd3ba6723858f08dd3b9e04d8d329c8f391c2ca81530b2208e415f829b10e9391e21b891b086224941d0874910ea05d43d98e4702023b9614d88f29c8f249471184171c8d3b8e26784989dc30fa41db4edf8afe18f2425c2a1109516e611f82d08a2b14542dc4edd886211ba296c06b00da14b275ec4ed1866131a0b9c2a31d7a32bc0b94a1d943a29da76dca07089e0cfa76cc24f039d3b360678dff1d8f159c13b4caf85e232ba0b9cebd1dae05ca762c1b31c313a764f285ba82e73af476581729cbf397c60d82cf173d33862bc85ba8d63133c35841739d7a133c0ce8caf002e00440e881d5045206ec1278173053e3b34163cc990e6d05ce75e84cf033a32bc00881d503a208a40dd824f093211fc2b2801b002e1acc14f8ed902e63b1c07a82c71db6150474e8ec519c13b6e2b2829f1db23b6a670cc7919c13b6e2a28dad13dd3b661fa8ec707d53b5e1798cae9dab09ec0de84991da7159413b4ed180220742766c1750022006c0778137019a3b3408d4ecf855a1ce2766c10d00ea0e1c217846e8d6311fc3584ecb833a375a764c16105893b1e06782771d873a2c07741739d8e14c41378ec3081e05ca763cec71d8a05ca763c3930a893b167618545081e0d741c94e89874a046a0b9c07102e63a22761ce9d0a8a0dbc2984ec184ca33a24e8c56f13a13afe4518ba511791026059817507d211b409b8409076d3af61518eba99e30dc46784ebb99321fd275cc50d044e152a75bc50d09d92fe621686ea978f14f4276497f8afe15ec4bf496d8afa15fc4b64bc18a0e13b2560cc3309812ae655c8bf9158e07e45e34ab9957207d40fd8ac095732ae40fb8bc09d6b0ab41434eb3874e15a2755c0731d55089e113822d09d93ac611381e89ca301a47284eaf82ae03526a6c06f1a993ab611582509d5701b4128469d8aca1a72754c15701a53a9e13c827502ba035273cc0691cf13a960678ce919e609da718ce3108293a8e11c8530984f194442c4c1f84c215a2527ca4f183e0c346134ea19c8210525adc03d06aa2d6a097c12f01dd3a7e03580690589399e035806d0a6131f67338cde98f331f462a858718f13a761b083929d3708dc0dc4e99846e06ea74bc37708c13a561d0842519bd3a4e067830307bd3a46067827a9d1f159c13a4e8d9c5e15da72fc2c905962e623b2ce5f0eda10943b2476b8eea10643b54181855a1c8a0b9c06d00e206020b6c17302d93a2e0a982c499c333844634e89823604da743c3771d0d3386468889d115a38a467049d18ada2742743c2e518b93a1665a83409d070e7c7234e8187ba04cc1ec447988f22ed24a1c56b1285137e23c84de9cff074c00781ce9cfb15bc2dd49b78af215ec4db4e7b886e2f42690c4f71a41391e72386b49cf301b422a4e77856e39d628b859287070e2c1c180749ce7169c7124e71874639be00e83b88abf157c1ff4e6d818209ea5bccb790d4539ae20b883e9cd3143c5e885470d8a1512649c4470b21183e109860e968b15dc6498b449ccf19443514e6585ee12fa731c0670cca10a2730c37b1475397e20e84210ec539761748ba49cb70ba47044d5b9752356a72cc443063e104a72bc3690655363e1758ba51b1e123a72ac3790665394e2bd86ba9ca301c41c94e4f85f631aa726c36f089933be18b8cee8bc30c5c2f04e4b8ad62d7416586b89c9308fc34b4e478cb20ffa670c2e506ee33845d24e458c922e92721c23f0a7139061b383288b5315bc2d48cc69c7f0b946634e3d874e386271dc41717a138e61cf83fe9c6f033c13e4e358aa62c9a4f2c57b13c932be267819d0939167e220859e921715b4485405180a232ba719c05105e236c2718c36708a538be2b5856d127938b62be857b118538ae2b7886a95b30ed456c83b89c5338a44638419117538a6210841d115d389e036844c9c4b0df46444e238afa15ec4924db19b620d0a710c22703d524562b789149c3f159c15a82769a33008c68c4e1d836611f426584c0932f10944cb4e1b89f614da70cc4c309820db41804e1788422faa4f2c5790afa2792704c57d1c11381e2b589409be315b42dd4ddf8afa16ea6ecc16908b9) (q (ReplayFast.packedGroup 6 0x286c36080810272077c501c02b00022bfa0efc021027202046c68cf514fa08940ac8a8881170d640088a8b06162a440ef808b15111f4e0378fbd03711b061ac835b06aa2a3454a875b151d0bf63608a86800b0314501803b000a2a1417e849f1605190e6848a7c8c670b345444601814a00e409c8d0c8a070c3c54643ed84e63e3218dca9703822a1a169c1cb0bfd077e11a803514fe04f40088efd15162a5416981b9077e127c5ab80c8830b061411081a5030718046888cbf0b820004061408b9f5200d654b808b151a00d40c1408b81162a0c0e18fb68117022c0c1ca891526077c5f04035806a2a6418d8a8303060d8c7cf431b9f3a08d40dc8a97096a12cc54680351531022e045818283bf072c1648a868307024c0a98183151a00d454c823900e9060e0498baf150a003c54083ed03962a1c10d8185034a17f469381df09b618043328be7153213745478cb71f96004465b8cc5074e0fdc1de8a07093e3e0451c8a7b1f9a29f47c98a9507b6052c07683f508ae10a2045c08b1506070c25a8a0a81170d941af836b068e2f9c54c808b0c662a1a045c223001e2a040c28025151e00f454a8a91011614d40088a8b14d606942fe86051a2218ec32185c10636107c0c1422f953214d41a7808b093e084403983bd1f0629ec011814900062a0c1178a8515aa199c28185871f91000e0a48023000617040658d111f71000e00080030fa5069e01d8189034d3f360d685d50c413f2e54c835906b62a347e4ca951f8f0f345494fc594f609cc54444e1830e13827e1c095143602747e0c30f15213efe2e78fbf04e6032453d4fbf990e3ef62598a9697ff0ef41118bff1f77003c0538a809f73001c0d64fb7896a282c1814fb5812a01d27d9c2cb15113ec61878a9108c62a4a7d7c29d1b113e9e1a380cf1f4e2a441a58fad86022a327d5c31115153e9e1a380cf06022a341ab8a951f562a247d48fa7152535a610a821b150e35a45424fab819e03341a3835706b22a5454c858f0b9a114c23180cf1f5a03e404b8fab15213eb652b8fab86960d241a78a8d151e2a647c78f1e9f530b2c53f4fa781c6353a7d2c15f01a93c9e108821504322a0c54c81c31e4d3e8e2c1842a9f433e1c53f4f9d83862a5a01ac03501da2a4a319c1cb07db2f8454940358126004454583ed001e2a043198a83038600d2319cf7f094218cc2d2877287db0ef41f68f9d14f50fb61df83ed152a0d847cfcf9b15213e760a880e101a90fb61de83bf15262a54076801108ca0e0436683ec9f373e241878a1a9f330d9c38e4f97819a09da6e4c03b007a2a14547835d146506ae6e481aa9bab0cec6ea4f9583ea1a427c9c40b19893e4615281e89f1f12c454b4f8d85922a227c4c30b1f113e2e0728a929f1300445454f87859e2a1a7c2c2cf14fd3e0e1808f8187a22a4a7bfc4a105a60d6417e4f7d851a0a946674f7b8b9a11aa6b6cd6d07c13de600889c09eef336c0894f7580ea14542d783610a953dce127854d012e075262ecf7314be0c3c62e4f7386160c34538496b8af625aa7b8c2ad11dd23c615688f09edf0f242b44ecf9d9e1d324b5c57d0afe25aa7b6c43b0b5d3dae2e88d2703b93da606783ea9e17141c7854f6782e211b2385c70b02d21bba530c30f061629827b2c16919c93d8e0b48e969e57066c7824b6b86f61182569cad31e552bae0d981d281ff0d445b540fd81fa03fc681499b93362baa25fc481097d28f61768a3d0c193d866f78bbe99870bcc6614f5f888216426a5c4c7196e13aa024cd4b00913d761be88b89d473a8c2a54f5b8142031a0d4c18503510cf619e809106ba0e527acc1bb03993d5e15686a09eab05c421c846c9ea701642074f498a2a35f2794c4470b5d1dae1c7876a93a7145c2a3477d8a26151a3b5c17908e51d963b2876b0ef91dee26c84c08ef31204276477789021db628c84ec8ebf0584226475b879a32da3a8c2bd01a91c76203832a865f0cbc3bc872d0e860a6c3a8857f090209842b4851905f2164c2c882bd082e3d04203876d089a0a8c5e686f91e521d7a197c72d065e0a8438e432f93a61ddc2bd8f490ef63d4c16e863d0e5a1a5414d875103b6139418b8c8906e20cbc19f875a9a6b098469a4f5393a62cdc3bb4ded856a37b27a8c3a51e9f10547a6cbf1081d289e2ad8a269e9713d430f44bf8a3212fa7a4c8ff099a1c2a4e9cf4913a61c2c0cd872c9e93132c3854f4785da0ed2362c50f09921b142a24f458646043a7a1c4490b2932361728c8c9e830dbc1b382f89e7f14642604f3d874e0c9a033c0210106084c0334f3b819e0f72664c56f0832332279cc28109ba1d4a2d9c3a30b653cde6f78bc49e6b1a341f1801b07693346663839d19a13cce06780f4978312045e04f3187120cfa797c5270a560dbc2ca4f2d86be0c1a5acc1b3039d2abe235809b08d92a8e5518123023e2aba551caa3024a2d62575caeb15193cae5498aef02422be2575caf502422baa794c1011d053c9e25981b89e4b01a40388394836f08bc0db4f2384520962790c1250de13c7e1b2830897b705a437b4afd97b62bf424d4f0588fa3c1278ec43108212e3e2178b8f081d3c6e06780f69e330e7468983ae9e2f2c3c2a8854f19713c5600d826c9e27158c75084109e2316442208f0f86ce0c9a786c56707b5123e1748def091d3c2e24084c09e13) (ReplayFast.packedGroup 6 0x2a341af808b00062a3c54c8183151a0d7c00081a7027e28cc54284dd01022a0c0c481c7004a08544f185fd0c0a349c31d862703c613fc13f8533072a0cb418e83f7020601920d3c02501022a0c10a831b00062a3c01e8005143600840e38cf4827f2a241af80010292053409f8a7b152a29fc6b083d71956119c67684528007060c5468a07093e069c5448183151a32dc0e38025063602045418215077a000c7c08a7a834f060c546835f038e00940408a83063600045198a85193a281c24f81a715260f443ad8a7b02962a520e3ca93038e29ec1a38183151a00940028a1b00021b0454c81df152a0d341a98a91151e34545038a6b0a26361453f41df8d822a640c18a8d079a3e3c54d41c783062a3400081df038e03520efc183151a00047d380d9038f0f5c54a834d06b6031454841ad81c603520c1c08115063e6c5488183004a06ae10a800514360c6c0d54183894203163198a988103020411a8a8901070b240124081800202045488d15151e02045488001010635bc54a408381022a4401280010c662a4c54c808315fe05040a58a7f14f6038c069408384320c6c0028a1b004210fc6d94081952e173c012831b000a286c01084b514122a541a68081153208640dd8aff140e2a3c01e8cf4810300041b68074804b2a1c0408083004a2a0a041c0831502060c5488005143600747d5408383062a445438081018a000404185ab1a0e13843b98a8515320db46b34083800a286c041802a83072a1c04080c5152e001450d80010c66150c1af8a991ace0e5c542821f03062a0c0c481ad1a0e16ac5ee81df14fd060e0e0822905f9020654b85d50a86020454181c11e45020654b85d50a86060c54680051436020454781c7061a2a2a0e3c33b072902062ea8a970a86060c0028a1b038e020453f839703bf11a454941c7807a17543198a9904462a341ac8a970a86060c062800514360e5c5498fb108d22a5453f81410d79060e54680c5030601cc54b8005143617fc7e0418380e62a5c0028a1b0002071c0e08a811506060c54c87730c0a341c31a85ab17ba29fc1878a911ae20d7454a8a8f0d522b142288a7a830700140c18a1a818b001450d803515060314546818589422a640c1c6331f81031624f80c5089e2a42062c005143600d4541849f0106022c1b5836d152a2a64111830515260f4451c8a7a8117127c1814035952e070411480350bfe2a4201ac5cf004b08a456a4005952e00d453f800503963e1a002c601006a29fc0028a9101062d5c53d813d0046009454c834f001e2a040458a8d1f6e2a0c1118183014d022e0028f89152100960028a9103fa2fda002c1df0c662a645ab8a7b006a29fc04b808b152a0d6c0078a81027a008c000831b1e4e001401281c31506029c0c28d11151237242e040258c662a645ab8c9d1f6e0092002cf27063618cc54c8b5714f600d453f808b152a0d6c09e8a8d077e00440628a8b1efe2a0c0e1800496af00d453f8b5717c23e045fbc01115160c2c5464be180023e2c06a4b5795220b3c0efc1df150d2bfe0a5814d1f892b5654b81c105f928265048a92804b0094541469988fe126a319c633152e0dc434c8a2b94ae3e8234cca930a7a0d8c1cb8a8708d23e12319c00100c5114600083bd040303540718a9282af08ac669411b9efa2af2032c11b14f9018e04e815680bf000402f822d1ae1017e53f8a870c6629fc50d806315060d1c0008a6b0b1e0194229805f08a22a3c1a88fc71519017e00083470b1e114c1de805f1456080434c40658002118c2ce8db709662c6a031c05f00c601946804a6b846e1a4c5414a3982963402505c36b06ca2a541fd8a8e9363295c04e8fa0897712ec2b447d3897a0c0a2eaca910b9f3e6c54645c5897215a2258c29d199a0a621b0c223153200041b18d6885a70b2c04c8a7e83fb0db4000822d1f69077e0e5800f0a863de20abc22d1a65030e071861681170d8404b8a9308c60e5c54b85430c01009601a8a7f14f604f45ff400180022a440418025151a022c541807115262a5c1818301185a127c25883bd07a22a5454c8a7b0b8a088c00189011512056453e408597ce2a5a041c0850112077a012cf9f00032a5c0418a1b006a29fc0458a83004a2a1c10a80870001009603782d28003173c54a85c5004a00e40008a7d02ae29ec0fe80c28b9f173c0af8a7a8b9f056c53e81611512022c5418d4903fb17540fe45c586ae173c54641fd81162a0c0418fbb143500960418a1b001e2a040458a83004a04e42e285a50116029c54140c38272030a041c083151205740ac8a7b14fa07f465f8d0883fb020c544815314fe02040fe45cf86b62f9c54c4201997e07f62d8802a8107020c53d81511f51020e0458a83044204e404185cf14fe020468040838bae16940458a83152e04e403789b117ee351c0418a81150a2a1c10081fc8ccf15041cb464380e201a41cb431b810e020c0efca7f006a286a045c08b03be0c6a2e7c151029e190a0efc1df1436020c01585ab0b9e3e340ae81590c87190c53d4601806a3e820efcf9d0117022c0a88a7f02ba3eca045c1df152e1f4c54c8a7b0c02022c546460180de0bf625a81b883bf29ec50d82fd14f6077c54942fd94fe054c5448155152a053c53e806f03721f4c24f8a991a120d6c11285d70c02199c04182fc83bf077c3e98a9883bf))) (q (q (ReplayFast.packedGroup 6 0x3cc41a288a906ce1c7400983b88a2f13d420b8beb11c610c421b850f118622dc46d83a1082e31f4280451388ee128a281c04f1d09140636588e3086e303c45b410b8216319227fcaaf072a11aa01bc0370042346a274c3630ccd1386222841302b2166212dc0750886147c209840f0226158c6ca859904b613ca250c51905f1114e13a875104f111467d7820e887f006c0098ba287ef13c427582330a5d0fb613b8cf304f10f3611a81ba877f033c0c441a9855206a21cbc44117790db622083a70bbd0dae03285630cb904de09b829f1d110d861d283231e9d0d6e2bd8c5a86af10ec1a7c5230b210d3666c86c70c36196c2af8286863b044c08c815b081d0c6e18d831d102d0d1e11a8624867701ac700431d85ca204218dc2e910210bf66d3859481ff057411a82be807b00f407f42d38b42155c244428585f63814673427f81720edc126c56704830664136422f9e9a35fa111c5db19c908860d98ce91d22033c760856707b60f7474f836b02c201d411580310312073210fc41d15ae0ffa10dcf5d1161086619185f88403112c0b08cec83fb0dec29b41ed8a12164a0f1c3a31d89078612389d283bf03341328d5683a7143452641c784c206ae05a826c834b024c0d289210ada27542b789bb105606cc45e8141065d06a60eb8284812706940498d7d0ade244c2c98591087a10ec15d80750ada26fc2a78551104638744de88af0ec605e401981a9133e069c2d080a90ce62e0434541a987d202e407c41a78aa6153c2fd41a58ad62764463856b0ada2784494856f13861dd40a081b504c218241f3829b1eaa0b120c4c019001e03d20a0c26119d1024e2b5809313b215ac0a088c6830706846eb41418ad615b44f0814113ce14442898929105e09840d984cd04ea09e42da81991db105062b5892904c215b44f081410a3a146c41781b304ea09e414d8e9f0b6905062b5856f138624a42b689e10a6614b43ba8261019e0f9c6748609097a17341ef409389ea060c28781410126062411f885b054222f20c4c54f0d2d0616107829d09d20d02049c5250126062412a8184831315bc0c48913056a25820c4c58f031211ac1f3872b05361d3a0c4c2a909ea0dc429b869b0c5606242dc8165161a1d0415a874e8313062415a829d108d062647582bd1dce0622049c4f50a9e2cec0494189961a1cac150871a8127024c21b858f030b15bc48988af1a6a208a049c27f0a4614942b7859508d611bc0a982bf00ea02640bc80930e561d8c38482610366074c13c83cb0955060e0c1856f0ada27544df89dd04aa08e40c2852b00da0d8c7bd83e70edd06162b689230ade26fc21b8dd312d2095415e82a9020a26942aa85531e920e3c556885d049a15345a589db099e20b20c1c4f50ada153c28c850913be18f434a85390ada08fc42e82a11181050602a89d6827f12d4503413d846e378a08ec3671539001e0038ac9157607d4561411b87720fc2086c2fb0951042e62e831114c9040e0b48a05193503167b6876b00e9022e0b98c050882167c7af8595021a2ef428b82be810b0e8c7a3408389ee14da040c16108a5019619184f080c315f4741405f8aca09d201ac1971e09009611c8ab2800f001c5fd81f91791001e0fd81f717850016116854104ad000e293852f06d213c2000c00500be00940018001150e027c10c80c48003000401a8a828003001450d805f14fe0094030800300ee01ac000821506c2088c110821b150e2a4454c8a89150a35542d2800714fa0a5c55e8a6f023a2a042f882a5035211640f6849f152a0b142848db6800f001c53d8003000a286c03b8d8c80bf000c52b8005143602645438503004a085c5448213150a086454c821515060184001807700da001450d84bd06120ef40158fbf0b550096012805f151a01945418081069e021454c4081800e29ec001800514362a4452b809d14fe1a4c5434065800601944d88a9080cb017c546834d069e2a5454c84bd1411017e0038a7b000600141a5835906ae2a4452b8a9900be2a52012c081004a019401d8039150a046c53e40818006001c53d813d14fe295c0a58a951f362a346168a9280cb000c03b80051436008467a4025800e29ec5448149000601dc0028a1b1406001c53d8149000a286c0328d17150d001e0018007013a2a44012800514362a4c1e88502800f009400380051436000c1878a2a804b000406c8081150e00941f68a82804b009454680051436061404081ab150d02060128a8d1f86000a032c2d300050096001806d0601000e0008183151a000c032836b152a05040a58a7f14f600941004065804a060c7d640258006060c546802514f6052c7e440258306001e7c08a8c8007019454280031522071c0c18a8d004a02045418215000a286c18d80210002001c2e0803d151e0d945198075151208cc041822f196d020e0c18a8d007a281c547400780ca2a140018a9103062a340128001000e0c0c519807506022a24119822e800f34440028a1b0042009418d81c701022a0c10a8183151a0d94547803d0b7e34140328a850002020c544808b0b06161413f8297034a29f40038a0b0215022e01280811506085418d8005143600840e38183151a0d94547803d0b8e189c0018a9106da2a6429a824103e601cc0328a850a02136c0f54065838e00940408a8306360782001c6330306) (ReplayFast.packedGroup 6 0x1a6c67d806f00d20564029827b097a06cc3f887eb0bfe09641b8865f147605a43c645ff854a0a74141811302b209ec0d9871d054217fa12cc545068a0964416c01d041d17fe27a897f01f61c0c3fa87f10fd613e431e86b50cda18643f985470a8a17fc1b8860908b609742c382870fc104fe141813f0e371c6c13d41d7874e103c152829d050603ec38e82a11b9a12047b7825d0226056413d84bd03661de43fa81d70af21ad430c828b0fc120ae14e82a50e3a0a8408a48118c7a19b417283771ba211840928b928f47126c34c8f128eeb23240b4879e8ee70e242a646eb885a1baa3b7c42d1bf51d461d384410ea230123b5c4bb04f11d8e0e08c4b041d1d6e05b8b3e8dd70e9c375875185060f6a3a7cc87037608dc77b4741832e309238ec441180a165438dc15902251c261e78bb68daf22044bd88d08d832fe42168f0108dd0f3e1e782830dd51af67b889368c0f03ec30346af8a123d7a354c44714c51a6e2b28c4b1b1213022c4c56f074210642c446678ad6247a2c4c3c10cae33fa280c09b0a01019e2b98588807700ec033442382aa108a31fc5631c7913a604e84e88127115c04940ff84e603fa002c09d0009030e0a880c2835b05440d6463b89023cfa31cc22b1d1518ae1d18f348c0b15ac4e842b9888a0ae2300c229154d102e2058cb4821731740858c568bff0a3c6a245fd85d6289a2e0c0b9167d0b462d085bb0ce615445da408b9c2619b433786750d4e365c5da4041808223342e088b70116238c21086008117170445b856f008223340458daf082e1fc42ca85c1116e15bc2bb86af0c5617f447082a90bfe1aac33f808b05a221d411e82bd05763dd41c68de90a96235427a850f1b4a236a2ffc08b008217fc46645c18116010446685c111c6181439988750fe218e42ffc8991d2e19b433783ab0d4e17fc46a46398bfa238415e8f291bea0aec03a838d0a9637a4287858f11aa236c1cb85b319ce230c45486358d4a0e7c6974605808223342e088e30bfa238467688db0b2a105c0458ee88b8317f44708041119a160c2e08601083a230c1d38605055a3d4c4434605808223342c1808b0b82180420e88c310ea1b2c357862b0d5a19c42fe88e10d1e0b4427a87330fe208f423083710a9213345de4601811601044668d390d95156e2ad85258d4a15dc2a785d48117022c46a852511520ba402088cd02d21e8c14f8b090bab38d42dd4525808223340b487a30e6633742924459961218f21d5c675176a155c31e408b808223340b487a30bfa23840b98041119a1ccc1d588a902d21e8c059808b116e17f447086c511b617fc35586a30c72194422c83b905ba0bb4641889888b30104466839b074a337c20c88c2875717f4470808b116e18043238041119a331c16e8a6d11b617fc35186510d5618e41d585d508b21bb4054839d0ade1ccc0b283eb05f60f1418a80c1005203c2045c6010c8e17f44708041119a05a43d1873319ba22a4302808b11862e941728e33113118ce26787f08c4f116c67783fc8c0b010446681690f4617f447086c502e5180635285ff8bfa23843658ce711c61b1446d45fd808223341be85f1008223342fe82cf147517f62f8804118b623322f8c041119a153c58485770d5a19c42f88041119a05a46f045f186fa11822edc4430b5d175645b856f008223346d78041119a05a429287a28b9f16ec2bb855717a9170620b85c08b8f0e6c6858ec68b83238c03d80411c9623322dfc3a119bd01060208ddc8b6b2de42bb45ab87d2336a020c041086e22dc2b784310b3f38b42dd455f9af212c2299c30b0a2514b603d863c808301046ee43c382ea11ba020c52700820f0c45b40418a4e14b41b8846f0e6615bc1de8371008223841f480ed11520de42bb88990d4a191c66382dd06220c2c19f8cb713ea18f2296c5270b2213d41e188b70ade15dc35585a7008214dc47045278b2a2abc236846b0b2214061b18024808314040208ddd17a2236c557846d08d6149c45b8f2d05f636ec635452784aa054c7a445018e6601046ee8bd111b6140444c83e707d222dc4548cfd1c7d145e1828c6a8a03377402087331bfa05c40bc85150b210f0e1f3873286670f9c1ef40418a020dc41c4846308ce226428b88a9008210f40b0852710861fc41258e5e808314041c488990a2e22a4172841700820ccc4618431085a238c45b856b191a334446a82fb11b600d43f843338a020e2444c851711520b945d2864d0d5a0ccc36588e28667145c4548501071222641728ba50c8a19441cf8387008210341c78417086e145445b854719be236c26687f0808314042ce82110712226428b88a905ca118c1c78371082e14cc36b88430a4e160c21884370a2a230c45b83a1174a15bc325864519a218fc32c865105f60ce419983ff0786236c02081430d8a2d2417a8c628a4f0b9403d88e3191a2e5c46a81730f45145e28083891132119c231838706e2145c29387a30a5a16742af88431816010c4fe859f0dce0b745cb459f88aa39dc46187a3110e045c0808aa88abf1e8c14e840d110e157c461811702022d7c1678b728abf1b9c36f83a51baa04c420a452d8866145c45b8e2d1cf9149e28b8525916e15bc14f8523961216ea28bc42d086e38b464888e28a03145c2a285010d4a19d43f884cf099a235446d8477176a226424482dd05d2)) (q (ReplayFast.packedGroup 6 0x3d9c55780a50542082c104806309de011c6c180791aee0e1c6ac80870ec631e443c4087827e0a8426381d109a2126c16e886d1c1221a203cc2a1010d011e15080871ae90086051803b00460f9c0138f67155e115c09f83bd03e60f7c656835f007a011c101820b041203f4108824500f20084008834309fd01e60a88c4c804303ec1b98181042e061c0838621169a2a7c51680790041041e2e885d91a4e19a40ee813b18a503f61f38d7307bd028e01d802307ce009c7b3846d155e115c09f83bd053a028c6d483df195a37fc1af803d175e13c40238639045635f41708541191e3562023cc37185e051459c403b80460f9c0138f6708da2abc07d8457027e0ef414e80fd01460f7c656803b06be00f46378b47175e051c3108c090bae17642d28669020e0b1411a823917da011c6e08c7313c613f421541079afa2f9c63840a3819e325c6be82c0807704fc1de82a11e1a0f7c1af8baf0302081c5a6814707f60d4c09d86610cca341401d8a2d01ce2b94051810719d22a7c11a841a840f0ef41ef835f175e06040a186210bb219a409d820706aa140463d42078c4232fc0a18213120200ec03e8a7500162b720c0cc11166a05160a3818081fb008c1f3802708da115c09f83bd054a03f477c82070592051210bcbd9165e06061fd8353145e18820a8cc0917a62d1c0c38f6b0c4105166298c4d1802051c1fd83530852198c33285d30076188452d8cb3167903f601183e7004e3d9c2368aaf01f6115c09f83bd03e60b24629814701fa2cf41ef8cad0c4200f42ec8c4d0cd204ee1fd8353085103f656780cf1b2203845788be314b5028e5a6804587f621b201bc427006d00f668a8cc503ca13b428e844e804300e41fd83531cc624040108a2c804f008c1f38439086e119c0228027014600f41678ac6807b0a746a1803c8147008c1f38467001603f2013c13f03e62ad477c8207041a005c5d88b95171a2e9c0c382d5002600e40798af907ae028c0c78bad0bea009c2cd40fd802603e2022c467086a10dc21c80a500460f9c22b8045015b03cc00680f6808b0a8409f829d12da07cc06782c110d21f7c436839f008a02b409185fa81970d0c43340ad83e62f8c51f809700ea090c72f4045824204ec02240a5804602dc346408784861f7a03bc2cb16ed00f61658ace804718ac36b85830cbe0f8c09f82a505420a740f980bf02a210e421a811700460f5c01e8aef162200e4013807708e62b4c57c8ef9040e0834105813b162a2c0457d8b0506a20b5c1098187010e03f43074077804e0a74152811715de07cc19d846702f6106c1628b1700ee0264578800106962c140a2821705021afc1668b14807b0a741528117054202fc2c187230e5604045be803d0676106c0c082c515e100f614e82a1054a1c8c3958101022e02fc2398ad31df2081c106820b012201d41088b5f16fe2dcc5b68b65010e061c013872702ce02ac01e4023853a04fc15281510872045c15080bf0dae160c32f83e3077a008c74f82c50b0a08ac0bd8211047211cc5698ef909de029439180ad0202047c3b88b95177613745d840a595f22bbc5728b05163a2c5401c813b014a021c1aa80ca80470a7409f82a502a210e408b8435054202fc36b85830cbe0f8c011847302f602340c08af0859b0cb4193428186620d22011c29d027e0a9408b82a1017e0ef46508ad31df2081c106820b002e024403a8211004608dc277828115de2c2c58e8b151e722c02140c0ad023e2e7c5d88b951e722eea056cb5f164a2dfc5b98b5b1711008e1408023164a2ddc5b680ad16d1008e01c811f01462cac5cf8bb1171a2e9c5c8802305aa168a140caf916160b34582415185420a9405f86d70cbe0f8c09f83bd053a17fc235846d0d3601c40a881530e3600e41408b3d15e2008c05286211df2081c1068017197e31346008bcf187e061c77f4281853a0f8c36b85ff08d60a94236869b00e205440a982a1027e197c38d8cad1e1a0f7c05f85831d9e09f43e9828118f62c640918add1df2081c63784eb182213743994281827e0ef42c38b1d169e048c0508f5b15c2174477c82071a0a31cc60a82810c451c6e78683df0b062e145bb85871d9e2e243e9827c86930d2435f46eb85922dca36bc2a10dae10dc39b46d787c60a94150846d0d36054c7a187368d372abc0bd846c87c71a6c15083e3027e0a7439587270e460ab438185f3174a0b74174872f006a1d043988d7b0e691ae63238b428d370f8c09f82a505421c9c39b84370b22165439582391c121a6c15e87208d370b741728725070611bc6c583448be715f42f9465f854a0a8437845ff854a2abc660846c827f0a9414e813f17f20a0c21682a10bfe0f9c3908703176e06cc38d45ff853a04fc15286ea84b310b41d383da827f0a7415283a7054204fc208841704b21c7446887a7111605a42ff42598af20e9c09f8411082e0a74152871d0542096469486d684b30e9c09f8411082e0a7415282a11eae15e470a8792827f0a74152871d054203ec09f84170cbe15e431e866d0d8e096436b8dd90f25197e152829d0e3a0a84445829d054a1c742bf863d0cda04fc20b82a111a237643d345ff8afe2d7212cc2ad0af21ad435c86190aaa3ad20ebc585041d04fe1d3882b054a0a741418bb7081e0f841ed83170e3a0a840eb85df12fe04fc3b585650226) (ReplayFast.packedGroup 6 0x21fa01fc19700fe1d02011c20d002e126a010c6b90d4900260528021027e0a84004829d00461c8c395872d0afe05a4111402385420a7401187e110ca0a7401082a1110202940b4813f10fe002401f888519ce3ba435284170c8e16cc5a1887c807f0a7401082a1110202940b4813f10fe00d40d988831d220aa401f86c3111500fe2be8b5d082e03242d98591111221f427a8d5a8047029409f82a10012008c43681010eb621a40538b4280471d6c2bf80a5004204fc1508009004622f445081690fd202344608ce70d4a1ab42f286470ce204b41d884611d2e00fc16e8371068a2242011c0210542029409f80090202029c5a188a300461ba4642837106fa179c45586a7010e339c45340a78c8a193c32686190bd61ab409382cb1b0e0a1a052c2a1054a1e1415282a10f2204fc15282a10f3600843ce829d0f2602940578797014e1ab4338845d082e16cc37840a5854a0a8437880a50eb61e5a052c2a505420084378813f0f360a743c980091686191432686190d5a339c3d0803503661dd467482e9166e0974365804101ce1e9a004c021027e0a9415080a9014a03f406580090f2e1e74378879b019e1e140578165006203ba063c2e90ab502be05780a7854a0a8436580a70f4d02be1cf82a505421a9435686470ce22e94705846105ba1e7c1be87410f49029e15082a519ce1e8405387a5008b133447f400981fa008409f82a1054a02941de8045023e05a40b382cb11461fac36988bd0da202ac64c80090d4a339c2bb88cb0aaa00d414387750c3a0ba47224009873e186c323865b050e2e9428283ff04be0b7c1a980af0011029e2bf8d5c810f143c5e88ced1e52152c22482bb1ac9011606580fd004204fc15080a50afe021c0228101117a22843f4808d118215b46738ee90d4a1aac35684170c8e19fc338846106e20df4462824b1bd2152c45f84f51c16144c1cd82f70da9021e07e8021027e0a84052857f010e22f445087e9011a230467386a50d5a179433881291d2e118401f889106e20df41a288c50496152c00e8184811b0a8401a8107117d021e06580fd0542008409f82a5053a021c0be872d0e4e0e7c10f8737011a105c2ca82bd022e0fd45af408d9c7219ac6ec4087819603f4010813f05420a9405283bd053a07cc0678119010e029c046817f027205540a980a11d9a3b1c13d80ed0daa068c0d982f7004602ac06382ab055a1b6446888df0ada339c35286ab0d5a179433f8671025212a474b8bef08c1031e5188b2116f6031c0e08cbf16de16c465e408d81960a841528021014a03f4053857f049200cc04d808d0276228c0a2888d068a0bc400e81d5039a06140d9854b09a105161bb8c9a82770e7c150829d0be62e9470582dd05ca0d1444a819703aa073434c8762814f1fac3f2839f043e1fd4050817f0136023470482dd05ca0d143f140a182a63d0a043c0a9077a2d8458f80ef0142031c2e885d70bee169404387e5073e029c0078b50814f063c0c9825f030e382c2f7828a810f072c0e181c916aa2d4c5a88215014d008e45682ad010e008a065c2a1027e21b401082a50f2221bc052810101fa21a409d8871054a0a843c881690fbe00d44398ce70d4a1ab42f286470cb619c42d68ba50a0a3a5c01f82dd062e032a09dc57f020f0ba42ea40fd815203f41d1861081fb02a415080a501fa2cfc2bf872f05a21c9207ec3a305e60ee2073c5190b2606a43bc40a58152029459f829d05421c8a064c417083a2f4444540a5853a0a8409f887f10fa029416e8e08814b0a8414e80a51112032444187410fc1032614e82a1054a0294444887d027e21fc1cf879300422204705864d0c8e1ab43368ce70d9637644428e3b1115029609f82a1053a21fc2be82a50f26008444080a386fa326a043c8a3083a228203fc01708a101e621b8595164601de0a982fc80c30b141158dbc80b70d7c161404582021caa01ec2a51a6100de57689ce8057147417c402382020d32010c023004e0f9c010846b08e6016c21a8179005600dc06780f5007a01141ee80479d8e08d46064045819e0a740c4800b15da06d413d863903ad00f60bc8074806f0a7401b86390b0a004c00c820e806f3a4477d801300321804107402b827e0a94150829d10da00ac43281010f2100ae01183e7053a04fc1528027022e00ec5bb802b1552082c375402b80460f9c14e8027007604fc152811716ee0a840108b8310da11ac20b8473077a01fc03088690d1a039c06d8a35164a00ac0a487ce80430a7409f82a50046009c08b82a1004200dc1f3804507f200f46d4825516ee21e41568864808b0f9c5868b5f1a8601da01ec0cf07f20f7c766835f156d00de010829d027e0a940118027022e0f9c22b83bd16e600dc0678b2505920b3c5bb8b5f02f20fe45c283df1e1a32b40a58ce9007a032411a8b7f0bb20b141a986691f4500de01183e7004e008414e813f054a045c01b8b72807728846d4403785920b3c5bb8b5f07f236a2013c3e71ea9008601183e7027e0a840138aaf08da3d9c01d80a304aa008406780e1008a011c61b8c1b185e29440a68ef91a2a21b443c8ac7042200da023c02307ce009c01080cf1ece2abc10180791a2a011a022c02307ce009c01080cf007604fc1508317008a080c0234045808a30da023c02307ce009c236802101c2033c14e80a304aa))))) (q (q (q (ReplayFast.packedGroup 6 0x32642dd85531c0e24445a58936898700ec1e54409998a32d41f043cb99321d3201dc03b0ab600ec1e582610366114a1e5c03b04c206cc13a82bd057609e467486d906ae35f421b84c3079612ac0cc84088db300ec0d9826104ea0ad405082a3080b1c7413081b304ea33a41fa82bd05760d3c130827903321a2c204801b002600346d883911482042a050c26103321e6a01dc29b00761cfc05086d90b7616842b786731096245c5e2827f1205028639f803b014108fe2b387a68143028435285770ade2454422823f1235028633a80a10c7a02e42ab858712d61014366473f80761d4c39f403b853600ec3cb859b87ce166a3cbc03b0b8202863cb82a3014108fe11f835a8f2f15fc2a7857b0b0e15dc6a0895a814316ec2a987970f3a2d2c48380a30f5500ee14d87a90f66095401d80a102b22fe44b58d7d09ea187c1b88c7e8f670a8c3a985a10ce61d1439e8bc50f391ea614d82a30ea604141d1879705a21e9c3d480a311f11d4e2bf857b0ea51e9e05e86108f3b24bc05187b28f3702f413647979256028c3d747938c7a1a94365874c80ef10c476e80770b291e462bf857b11e51cfe31e86a50e7e15da084c97f021225aa3c6c57f0af61a744ff87bb0086253239fc56f0e7d1e0e27a8e648db315ec42586d88cc715e4331477182d22daa271c25509c635f23aac56f12391d4622485908e3715b4499470982221052375c8f112791ba60218101148d1b962bf857b10191b7e2a9856d121623f470689328dab15b436a46d98af215ec4a046d78afe15ec4bc46d58ade246209cc43102721652369c57f0af625f2368c57b10211b1e2ac83ac8d870b944c946bf836239fa17fc51105fe131235cc66909be0fa4062469d8afe15ec429469b849200cc0ea467b857a3e5a335c441176d0cce06783328cd30aec73a45ab8b562b62333c5790af627ca332c0e908d5193e2b283ed01aa01bc0ae864e8cc715ec41b427184e203d219bc07106de0cda330c17101dd197e56e8a75169a3bbc5c2465d96063a6c276464f8372017a31cc0cd056609ea311ce4100b118867288ce28c3b15941f6461b802203d224cc69d0931060612781808c1f18041a2408587ca0212300c38d070a01d22ffc06d00e205fa26fc2bd09bd023e14f808e88bb37d403a838d0a990b2e165845c8bef2fcc1418f0101ed161e2bf85868beb0e8c1f045f383d213ba0b1c0d102c517be28385448bcf0e942b445e1801a0ee22efce4f0d8d176607182788baf033413d45d3857601d2158c2b1056601d22e8c56704e20f822e5c0b705de0eea14cc26518320a64258416d802e0d02058c16d016203ba2d8c4bd07bd130e151869a87ab158c1ea84c28b5b370c26245a58af2373a2d1c1790049166e21b85268b2f0f542b445878af625ca2adc199038d09fe1f4827e898306dc26045418a36147403a43658a361d541b282f88a5309940af815b096209f211dc1af0475080621e8f6681972f4410080ca87bb10ec1ee44a1803a09b21a8c1ed0b22333c1a843738a3212041b984a08a273cbc2c9450583321a2a084c3a50dbe3c7421881088a0702e43454429888210a2280c243049201d225fc301097d13fe0358ca882a7165c0a9852889e714642cc417b80da01c40bd4447888e01d226fc43d0b290d3e223834e89bb0aec48641e38ac6078a204c1cf1f6a0742047c40901660fa400b83ba80af023c02b4467856a095214cceaf04ed096e13282b50c110866218832908250796284832304320a6422884e103ca103466b825a88a308640f4842b846207b214cc07300da01c414c44298e121d42213c595057a172a20ec5090585101e089841287ff28ec16786e487fb15442dd42eb85d617f42a885530cf612221fdc18b07c702a434543dd871210f4206854b0a12140c28a43d78aca07b46678ef283e307c46c482310b250f366fd8cb501f90ef62408ebc86e732dc75e435f8bc2137a1aac1db19010d4e7b6859d1b250d4678785f8869b2e9466a83fc8697120428c84f2852f19742ef8323052e13bc2e6838d0693012c1a0419185e606441dc4331802e005434c4313811e095a170c2e1052e1972170c32300ca13bc2408db685bf177c7a2856305af0c8c0328abd08250b562188563081e139c16141658862059416142cd82f23b72161c4310b210aae0bf8d2485330c9412d42958a42164a143c57714d22dc2140c47b1a41097e2a78559165109161ce85fa846b0c345d542238ace0ee210fc42d176d085e2be85a0842b262c2b185de8427081c5398c5f18cd084627584f1041b08cc0f44207954a2984533420386ee0df44a741f781da00441dd41dd857a3d0a096ce29025a22f20ebcc6118d60c2c63a4039807234620d4c4071e1d064e2b78666831f08fc3c141878b2611520c0c15302fd059e239815508d500ae23f802b07ed05962ca846d0a0211aa0a8c019029b006c24d414b832e3c1423f8d98829300cc0bc809e828f0e3c2a54145990e13b209fca25053104ee6198cf904e904e60ac8295022504b64688425116100de01b8cac825309cc1e64127864a10bc209407d80fa07dc6cd411f871203f61a08017067d039e266854681973d0422640c9998e3bc418940af88ee2ed2053c4310b2902967a385630c1902362848590810f135c2de403f8496065c26785c9007e151a03fc57d0afe) (q (ReplayFast.packedGroup 6 0x2974628830f1891211e5298acb157e2f8a3dec84703a90ec635e82ad05d20ec42aec64b0c9a19e4356855d0aed1d8e2d08dbf197619cc1748762855b244415688e88453075411481d0808715e42bf89fb0f7a2544021885490eb28341c882f5187e313c47e86c306fa21d2480c96d0c7a1a9447e85771932069c4d648fd85a2041c64c898291f325b42dd474d8d421d3247bc06f00d222da47ac30b188123ce55086f291e3313c52d830f1889239e03581ba91c70c0c6d68a0700e617ca470cb2d0de5236e2668bc10902141c56048d585820fcc76788c0919b01bc03482569187296c1868c4482d701bc03481e9178213b40dd816b03992306225876518a522de12b8f58915f01bc03881e904ae13b40ea81cd096614ba454cc33039922662bb85bb0d4a15f42bf8ae712cd222628f8c92910f15f42bf8966800707a400148859c62104216cc32505b11e4e3c9887f993215fc4bb46c38d8626aa43ac9a705ca263a432c1d5096a0732430c0d307c1216e69d8e8c908b211456d484b90b6212c18683111885216e61e8a53061e30ea090cd7d06c6138a000c99b10c20c34551800110b604845744863864e0fda42ec311061e307242dcaf3061a2bd2418c4811799001e003870090330cfc5038212902b20541bb837d1031205641883791029214e5288c35061e30a2427cc6118ea0c4453b44c18a0e13045e047ff98c228743ff8a76909b11a4109484b94aa0c2c52c484789660732422c30f15a1210e65b8a9b0bc520de5e08ef709a9000e00184ec83ff07fc47d482b9e2e1c323fcc7f91489203636a85ba900b318453b8a1d06223cb463a47ff8622327463a47f997ca0c345f447d394920c2c52547a786f20df44c2467d8cfa19123a4c2e5019109661f380cf04b11b8e4f888630986266236ecf31065632d40bd8dfc87bb0e241ee846e8d0b137c33480c48b5b137c2aa84310586101c1b483288aab0ad4053435f8cea1a141af8bbe859b137c1ab84dd07060b3403a448d8ade1e9a23cc1a70b7502160d98bd10a1e13342d6407980f20214402803b127237c42bf8ee4822b062c246408590ea01e604287490aaa0f9c2bd811500f218f435286dc822b155423c81148dbb326436e8e8c8aab15542bd87f88dbb00ec404455590562ac203cc29b00f111e6042859b0e910d6e05b8a3c810b11e404287d30af616ec1ad856d0ffe00ec496435b854215ec2ea85bb19320b742a985550ada17ec054829b0dba1f5c3fb880310122ab436282c906b6201a36ec19b0dc61b723e9c0850af618f42d086a50ce620345e28479810a11e42bd863d0d4a210c2bb4479810a15ec41b8748810b15ec042847910d21f7c2dd85d50ada0b74439847d0996125a23cc08510e2379c434408588f215ec3a487d3010a1fe673e886a8fa721c42bd8749166e16ec16e856f03b221aa23cc4790fa615ec2dd856d108a211c3fc803b11f9211e2bd85bb05ca210a422c5bb0baa210e3fd803b12151f4e2bd886710d20b942ea44798e9211e43e9857b106f16ec2e0882b8ade1ff401d86d48fa715ec43788670b421a9c34f85a71932339c43c88730d8a21dc0fe8e6b16cd11e62bd84790b421a9c3e9880d105600ec36fc6df0b7520ae3fc82eb0ff51f4e2bd874908f2168435387d3101b200401d8ce712651f4e05c8dbf166e062c16e8223844609b23e7c8e911de0bac47344798af61a7c33c886708f221c21bdc37b19111dbe35286a70cea0b4a0ecc3e503b10f361f383890ede0f323ddc6cd0152181e6ec860719091ed64a3894f109e080c64447b39bea152a3d4c1390ad11e9e23d82848867133c08f8df70ee60da46fa832b02e210cc6fe46278832189a3cdc3a51d422fca3a4c7490e091e5e4e0849c8f230fd474047498e921c8401d857b0e8f16ec2b687468673010c19c4763935e02bc4c047579afa138c1b1817b18fd0ce61bc83388e7f0df44c744478892111a114c22903751b660cd8c248da737cc3784533817a28f2294c4f70a66020a25bc6a9096d00de23e803685670acc29443dd88620f7235fc389068917c62bd85f08847026c211422f874e08ba30cce891eed184e1308ea4850315d414044c59b721bea261c37919111016029801b1b610ff66248a5d061a3102145c013001a1d8c0e6403b854200ea12ec243039d04e62b381391e39015617482e70ead00ee7958055007609840d9827504f2057412e829b099a0b146a186be84bb06cc266850f17a2131460185ac80ab0a6c02a803b008a1b6202ac03b00aa01143c885c10e7d07fe17488f683b70ba4173894480ab00ec02283ca807701542ad803b03b61d5414d86d30b75076e202803b05361b4c35a869f0c32184c26183fd04ba1e6c49f884d11ea0a8c55681db05161ed4164812303fd130e36989430b750ff6202803b05361b4c1fe818b098510162e080558f4e09840d9827504f2057406a87a70f2e1e9c13081b304ea00ec15a86d3080a01542dd44058f4e1ea41518261036609d415a84048f5302843d3c03b0e951e761f881648f3716842dd86490aa60ebc48744c385360a8c136871d0152168449386491686243a1fec6d307fa1b4c65c89348077130c01d8797853609840d9827504f205746a181990d161d4e00681cc8e7f064c2dd44c3898600ec14d819312fe16ea261c03b09860a6c2e086d992fe) (ReplayFast.packedGroup 6 0x2062091c20d058214bc62040c385360a840978193041a0a8c013806303620b04091800b0392072c35f852f160e030c5658bcb182e3c040fd8d9d16e9048e10682c102460e247988a071095048e10682c10a5e2c1c02b80c315961bcc0918f0116e9015e02b8c0b0a9636b442540c395962c1c0618b9a841b0ab435e82e9028906c6160817d07ea3b3c61f8b9f098a0ba439e41938052018e00d8062828b1bac35e89b51c5e37ba031c00d00c504ce6f8878080c70a6c1358027184a04cc05e80a9025e0b040a2819307e20c140314193853609ac15080790452238c031884b0a7a150c23181cd190e06ec276806f0ac621820a2c6eb055a1af423b82e917ae1222099c0bd025e0a6c15082c107ea3b3c03c88e3001a018a097c02705360a84075c8db00f1030e09286f28133329c0e6405b80b60c1a031c8c3187d009e0cc802680972e8418e4027809601e4150829b004e11fc3c84027804e134404c8f14809701e4025802705420a6c48684d1013209b4471806281330a8414d8565000601ac11388b7028a073a031c2c101520ec400683fc809702f41114027804e01e2017cdd5005e32dc1f888f0805f37543608da3081100a612683b8804f06641e881330536026424082c105420a8c075826d0ace08440138321064625b408c802900620aac0258c9f005e05c40bc854100ea13a41de402f825e11ba014c32309020b04767802f005230cc2768a430966018c64f801110a9018e2408c3309da12cc1608c4080533b3c24082c10052005c00881cd044e329c47940299d9e0c8c4b6848109b6127c160804b17be00a40058691068a07a41198371032500be767848105820b740258029001600bc1a280630386315423488f280c70b741a283711d9e0c8c4b682c10326030c03141938902131c17b83150c7a18da061c9070a82073c21c8be707c20f6406188f280c70fc457886f2804f0a6c150848101d609b410883d10266026426d849f05820a8c17a85390c86018c0138bdf079606c41068d4a804f0a6c321802680c7120461984ed0a36290c25988f51e4a0e5403180970f79009e17a829b0542120410882c1004e352c0c984f50d1a1b0c143868f1329009e151829b004e0f9c0e28bf912da329434684c71b961b0c27a8b3a8c871af415682ab05d2153c2e7453985ea120426d82c10a5e3b3c32183cb186613b42598c408797127c5ef81b103d201ac03983950d820c9a0d8cbcb17fa1a447ca8057182d03ae14d82a10a72006c240800d01d606c4619862f10c903ae00683cb01d514e605a85388d23243c3488bfc8d1b0b9c0ff453987a204cc17a82a105460a6c05483b104d21204160852f0c8614e42b48c3309e213b428d8f3c8c870fc461f4539890215a40068013074e073408c82271d62329c48788468a5f01543c943d183363c1a099c481017a093409982670ad104ce05e824d07720264346829b04fe120416082a1054609b41088017196e00441de87bd0a3a233465381c51d9e23ca075c62f0ea502660cc807901d609b42b2813305420a6c29c80990a5e000c27682271151026615182a1026603ac1368539047e0a6c2b28211064604644b6879105820aac02583d1002e02643214539801600440178f0887a30c8c4b682ab0582012c00b864310ea03e407783d1077a13d43de823d15421ebc31e86950a72041c3e3487589fe07a465388658f7a13b2321c17d07ea2382025c3230642007c0258ef9115e212c03a84e9844e2192155c6bd020e0ab2075c079026602f4075820385e21a62075c0eb01520a6c16084d1076202d41fa8c5481d704cc14d82a1054603ac101807905820fac78280a9076213a404c800b0066006c784409987d6190c1558d250132026c43a46438c86233443ac86511e113a6160843f1181080e14d82c1054602e41f98ecf11823d44191807881d70a6c782826901520b0415082a304060ec403c84810ad20e9c08c80eb016a13a2317c01304ae02741a244e982fa004c47040eb8902006c1fa8f6f01d60ef442584e90f79080e134883100f104ce03c862f04da15942b3829b05820a8410881330f22080c43a83b9002223f4268822891fb32dc1de851d11f921d61f5887491fb0edc1dc83f300221ef465388cd01b203ba101c19304051e462de84cb0d321d3c00180110797089c0e642038d7a15dc2dd86ab0ede15fc2d382e70f6904ce14d82a10c5e09b42b2856707220b041e588e30006089c101879111fa04cc48848fd8e9e235601881cc87973c1414d82a305420e44317826d0ace04cc10182f5058221d41fa8031003e212c02b886484070edc1f283ca81a70f94069413387221af409982f5055a326447e82e9126215fc1018a0e82670edc1f28ece81a73aa409980d300e22aaa317c0790c5e244c054829b058223541f583b110e9235614d80b907e604ac46a462f87220a6c16082a10c5e240405e88e31222244e00d86989223134417a88f4920309a4054829b1e0a12044188569074e2402317c26901520a6c488862f0b7a02f41d8462f8152134434c82dd0c5e02e476749119e0a20c41d8490f97fa2f2c0fc8aca916f241c74c81ce8a5f14bc48388b7046e073247acc4911ea3142486c19b0d3114be035806d0a5d241e116825683af042c0e481d6920700cc0bc80f685570fac155462f855a38bc317857690ab))) (q (q (ReplayFast.packedGroup 6 0x15414d80d704690c1e2ad8054800b14f400281d485f339e422a85cd0bad06ee332846e8357367c764841081af0664014805505361a2c2ad80bd03da0af428485910cd207a42fc836700ea37d40a3854b07ea18040098ab903761c5c38f871502ba17f202ac199035600a4013807905360f5c13682a3017a01e428480550b261d442c88347057e00346e2405580f207fc06b8509083a1144046817d07de111422185dd1bea152c1c988e700a906ae0cc81aa85ef064c2848389070a07b43af859085c7113469f41ab805201e414d802707ae06aa16bc26104ea1a2c14d8d430ea50b562418eb285a70aec69b42c192fe04ca156c01d0d990aae24185e684ff09fc24542898ade15b44e44029833200a213fc6790d5605742bb40c382ba16ea014c029018602f434540c38546030a126cf17110e16ec0d3c56d0efd05762b6856f0ecd034e2a88cb8818700a413080c301a606cc13c803b04ea0574240829b1d3e16142a084ec81a70a6c06181a701a606c64b68133993204ca069c0c3034e00a40698c990ada1e02061c1a70052098406181b304f200ec28c827502ba1204263859701a9030e14d81a70052030c0c6c1b10d4a339c2bb877f0aa2153c2a98cb903161a2c05485fb0ec1020e2db808281871c740c68029034e1e74061424186de0fda11ac60501a715dc3528c990c7a05142bf897712be034c2fe8950845312046a5420d8d1602a41d7859b134507ee1d787c5134a25647b289a8836319d4323863d0aae15fc443848b07f606c20d3c55b0051063601481450d4a339c2bb86d70aa2154c2b785a10b0219cc3248615031a062c245897113da217c1aa89ea831b1a2c054871d075e268a0a2c6750c7a155c2bf857b0b0e122c4ad818b07c6097a061c0c319ce15dc2a8854f0ade16844e489a30ce6122c1fd81a681871a9435586ad0c7a169c338857f0a9e0514069820d12ea214420b80c31c850516352863d031a153c2bf814512e90636352863d0afe1ab43388261031a097c054826d03162b9c4a4896f0ee21ee20c6c9550f6e1dc44a24101814e137c21882c305761584203402985360a8c0138079005204040c6810503f607fe111880c831b009c03c8029020206340ff871b0b7507fe014802700f204040c685bb020e242a0edc3e71019063603c80270afe088c0b584d105ea28440ed895705ca2522080c519090216442c9821d1afa10f426382bf196e08c41a54029854600a403c829b004e063428c82290d6a196403c84810b76154c0ff82f913160c5c08081070f5e24ac05189348203241447487ab0202100a0ffc1ff11f61ebc4958811121107fe2dd85510b4219cc16881ff091108a60c6802700f21464240829b005215fc111898b0f9d08766198776831b0a6c0148027043a02ae1148079101a0db431e85a10b7618a433686490aa615b44858b2705121ec449688490db624ec499892316860b8c64d8dd902d2392478b80ab06ea0dfc20f85b9044a0634681422980f215fc2a7822311de034e2bb8323161e1dbc0c582dd1746004c0698210843b0a6c01486df0afe1f3a014c2a300f20a6c013821d00520dcc11f883080530a6c014822304521704406422984461d1a10ec29b005208742e082230b7615bc3aa891501461eb2111c57d0afe23aa10ec29b0e961ce476f86950e861c4c1bd873a841b25bc6ec87b880530a8c03c829b004e1c74106802901721b342688011033208a2014c079053600a4106c3a5017a3d3c0cc88fc80530a6c1d286d50de615dc35286ad0d4e19d42f28671041a3b7c16982dd005202a430388ec841b1a9431e857f11dd07ee16a83a50f51071665b83bc837714243578350836315f42ac83af12a5064e284835082d710c416a82d70b2905164a785fd12b9015617a800d0ff228743a2854300aa048c6108a5f0d262d02097ce67028d04961ae84ea824728fc5d6830d174d03ae51b8631062208d2061c4f50429018e5038dad09d5015e42782131ede0fc2025c8451445010e54d8f2d0a8900be0bc843503a61eca013c07905360a840138063008600bc46d819904da15941088321006205ac6fa81cd190e3adc0dd404380ae012c14d82a1004e04bc15182c100c6048c321800b0086216a02bc2a305420a6c16080270096018c09182f501d6190c02b8199003d018e05a802e809700bc05c804b05de00a2025c027005e02e459f82a105460a6c025824d04fe0edc03c84a10aca099c10880c30022018c07740c38bfe08747808bf3064d018e0b580d8809702e4014402f8186004401380630246012c092838905360a840978145041a030c16082a303260cec0bd8017068206640dd826d039a159c2b28df502d600ba0c9c20d0582182c6fe83f1087210b408b801711e5049614d812f028a009c0318123041a030c16082a302fa0fd45858b9f0de6049400b8ace828b030c177804a8247066c77180d38aca09b2025c0c3025e012c008801d0451012e06182dd00c604bc013829b05820a8415184cf05ea051412680d309420edc00b8565009611940bd8f0117e601e41938210809715943798aa1038a012c18e806f08de37540f48bc681a7009c03180c3099e0bd412683b707e60a6c150812f05ba051403c874d082e09042b28211140e034c2fa40c3804e1b6414d82a3004e04bc0c981b10186048c1c483450016) (ReplayFast.packedGroup 6 0x74345420182fa1c2c5dc411b8236009c1308569166607fc2498495001e201208dc02704c215a40ff8495023507fe345802681430a8405041fb9e2e1bea050c29b0142333c14a81e883cf135c50e844f109d076e1c88212804f0a6c01341c589a606da0cdcf1f033506de00783eb1009066e54d84ee81b317fc1c040ab83ce01d2016c5210a3e01d2013c2a3005a03640138ced17a21124055402780f20364002802703da142411582311dee04e626a8ef481570afc11880aa81b30364016800500f2120428c819b098e1dec77b85e3027206dc1188751057d06de24084f307a615a40d081fa833714640db87788273146478840d9800a1fdc2bf85a10d4e339c401402d854200b203bc0770f820e843e140ab978201e2016c02d00f1021e73e8824805b00b4043819b1781021e0168519043a021c00284d8810f07142f1402d854200b203bc39f073a1f2a016c0790272021c12283d7047e02ac12281390aca08441918077064213b429082690582076c10080d900ea00b407a413980f204e412283d70daa0b8a09cc245027207fa043c24504ce091403c800507ae021a12fc57f0af6097c4ad4245860e0b6400280a90ffa1fec3fb857f04890c1e16c80b90581076e11181da85fb208c3c3882710261ba440542d984da0b64002818b0daa2c3c40042e3800a15dc35585a7102a1f5c644880685b30684136406b8a1211fc77b85e303d20c9403583931d710b5e26a85091dea15147558d4d013a3ab417142d5800a135a160c0050e090836136820d0ad10aae16182cd0a3216b210ec21d0c7503ae07582cf149e21743e9428387060d020dec1bd037e1dca12bc5090c021eca117c0d504f1083623a818b1971058e03a8447057a058a0fdc56503770bc424d419b814210ac013415382f60cec295815283330de439f4187800601cc431415b835e000a013c509004e07b20acc4df1eda37d403a838f029105161b48590827713c4275852103d104c613b8fa50b29035e42683ba8143325467c859280ef07a4667806f00e614840c3859880ab148428f81e9064e13c2014c11702b2056c2ca400585420012013c6250b2100160028f2b000a066c01382610d160a6c1518029014201dc02a86d91946126c2b181451e9e0b5c18f81af15fa06ac13b82830822071c00983111a9e0d145fc8d5f1cbd01de002819b014214cc014802704c20a8c14d868b05a604ec02a86d91946126c31785130ac61d4c76d81c3025205147a7855b00ee0fc406b8ab9067a042a06bc69d01850286013855b00520a6c1608029000a066c013868b01520984151829b05a6015436c8513057a04c43d1896b014202e42c086bb0b4217ac32686a70b76339c2a9856f041a07ea050c029000a066c013829b00aa1a2c13082d30db2144c15e81310f4625ac24d80a9054602f4061807704e61d4c12b8ca7013a31fc0cc40778ac600dc1fa84b7024235b463f4055804e00140cd803b80361a2a014c005004e066c345801b1219009e0028079121a0bc414d800500f211fc01382a300521c741088889064d00a603c8005033624343a783310b9211fc01382110036004447b81cd0226036417e8227194e35c40778f0f00ee0fcc56986f2800b00a400284cd0076011401381b31e15001614d80a1000a035c02a82610a0a006c16a8145802636c2050c055014205120d3c4df0a2904be127812e828b015406b81a7028a1a920d3c57719ce154c2b789cd13462d2c4e4400581ae00140d381bb0b820b020d3c0050376170406b82a3085225ac0d3818b0629069e02a80050376170406b82a30d1602a4214896b020a16ec0d386bb0b760b442f4856d12961efc4c68f65132106ee06b805504c2001418382ab12d6030a002c05501ae06ec4bf80050316156c18a41bb85460b6406b8055037600a4002818b002a1e341178f29046a050400781bd019e09ac07786210a990c562dd85510ada32e43bf42d9854601540dd8261000a06fc06b818b0e3a25ac674822f8b761d8c0d341bb854606ec00280d7002a1e340c585bb0aa215bc2b68cb9139106ee151805504c2035c00281bf08a600a418281c90376062c11782d9012715bc2b68093134626246c789c885b325ac2dd422f85ea0fac11781d70152188407c41bb860a0bd42d683eb03ae0dc429e8591082e051433686a508b615dc673856f138d0016002805501ae156c160400580aa1a2c15180d7005219a40028f2903ba1c740dd8f7300e908d621b83e71d2506ee4b58f29015208bc6be84370a7a095429f8c7f03760c0c3a982731ada0e6c2dd85fb0ada1d82117c96b03331aec2dd85e90c9a154c2b681fa800b0154130868b00360a8c06b8029000a0c1c00684830ad20ea42d685db07de0c2450e40058276004c17a8305000a0fc4006810b0a86057455c869d0b75001618282f5000a09e43a980df01ba150c0854005860a0bd433481c30332137c06280df04ee08bc00284630b2108be0dd858f061906661f5810b000a18842c9827301ed035e0cc80d68363074c27640d780aa08d4183826105460a6c06b802905ae06c4759822f05b2139c18a42d784c209e46a882d6862b0e9c0d7830d035609dc14183cf01a210446fa84231cbd08d602a868b017a08d2188c56303563b4c1418fa5082108d614d80d7046a25b430285ba861b152c0e08544846b)) (q (ReplayFast.packedGroup 6 0x39f417e40d7804e1a1401382611eda0c240028669037209e41f480e50752135400e805d05ee084a062c0d5004e011c3348261000e19ec002868b01ae09e406f80dd018a01a42d78309007700ec26a8a1c807700ec01340c5804e19a4130867b0189048650e853d0215046e1728cd0823303fc17e87d881ff15bc2da407d8fb61f7424687d8808f001c023807d004e050406780d304c2001406a8093001e02d400e818901de17fc6af84d904260f2425d40d39afa10dc1f385b080fb024c00380050232034c00780b5003a01f407a8a1d01fe388c2c940d3800a024c08d8047023218ec043c18b0dca16ec069808680fb011c0138007012601f470882ab07d5046e0138261008e046403e863f166501f6049826b0236024c03e800f008e009c003826101b2171425e85191cae0ea40078015003a0d0c1dd83e903b5046e049807d001e011c00384b304d603662c9859101fe03d4077846501b101f603e826b012501f60138261008e046c0028093023201f41d4863b12d60834043407d88fa01f424b411b8126011c08c8e190ac639ba08cc0050126068426c40db9976021a023c027000e00143098027008e035e00280d701fe048206bc261000a0fb206ac1a10127009c0e38006808f009c130800704f2011c06d80df000a0a8412982d518720b3c5dc4047804e0984003867b022609d413c80050d160a84023821109a6024c06a801d0389035612982c30202049c0b2816b1536168c0728015003a000418d878f031e308a049c005000e009c150868b0422134c023826104ea0aec0f4818b0cf60ea402e800f003a066c0db84d304260e0c049889880fb12545714047804e1a2c7088027000e0984002868b0cf6044c10884d3001e005400e83bb0bb20fa41828207008d015e07283b30425011e00087870f1633243c4402983421a2a003c29b0542035c01380470236001c6198bc1005239ec13088ff095e12d45e6800d07ea07d2014c027008e035c08d80070a1e3d7c0148e7b02fa06d400281ff001e23fc3ae801d002a079a003c2a100ae0064023871d00ae0464002802704a6035c08d81b5008e0d3c003817d001a004c03e809f02c501f602b801301ae046c6198777003636c41c88007808e035c08d8c3300ae00141298d7d0966004c00340578542011c38e805703fe046c10880151866035408c800504a613641fa807c80af07fc08d8211003a0054007818b01aa009c06b804704c2137c6be8255086e044c25c84b3097a03fc1ef80570c2e07ea08dc11b000a048c0c5882a8247068408dc2a1029a009c06b804704c200140ff811b1cf62f441fa800d0036300c091411b829a0014098811b03fe011c01380d704c2004c1008563000a04c40c681ef04a635f425580068403001402380d703fe009c1308c1f003609e44e083d482370fd408d418d890214643bd414d817a07fa098c0d708fa05340ff41219d36164a06bc13104d6048409880d7031a08040238f29000a003400d83f50606048e0be870b02450806023802703ba044c5fc896b0152001423c8706824302f409840d7826209ac0c68047043a035c00282d50401035e21b812101ad0876098826b031a04c402380bd0eae0fd20c6c131008e244c05e871d031a009a098c04703fe062c108871d049903560238e7103fd011e14d804704d6009c0988669008e0984002821d01aa06e415081e9178223fc25784b50ad200341f883a902ca07d65e884170152006c085837104be34f419740d5854208c410e802704c2035401383ef04c200140fa8d4d045d04c6023826b004e011c10e81310456098412280a9000a097c2dd85530ade17ec40e4245890210fc57142318462009a115c2a104560874023800504a6004c619824507de2ae43804245804e0984098822b18661ddc0238013043a00142d683a90ad212bc129800684570a84115423f88fa0532115c027043a0984002825301aa08ac1f781f481ab07a466780d484630984115c4df045d035613e806f01a9087605e80478536011a0a9c01d002a0d0a08dc4d9040102861c18283083611ca023c0a1023604c43bb8047042208ac5e8826302a608740be81ff0316005456986fb1b7e1bf2115c211008e00140ff801d001e08aa10ec047023605941d44153804e011c345801d077501f661c8b1b18262e1c03e8ade8263009c13080051d4e33cc09840d782a611c2023c3f3008e07fc08d821101ae0fc40028357004e137426f856301420e941d9876d0dba003c18084d90706084a06bc0470236028401380d707521ddc2d640d783fe005401384df000a0844089811b008e0d5c0c583b3001e0c0406b8bd108ca079a06bc4d901ae07ee00081fa842306840ff4047808e0fca0f3c0010ddd011e08d802709be035413080051d4e011c0dc419388c60e0c15d85948237009c10e8211043a064c08d802704c215a400281ff0542120c308800f002a00740f382310389079e35f81e683eb05f43858701171a2e540fa8b988463079416b4193804e064c10e821183fe0074108422b89b21ffa108c261001e114c10880ff02610846130856904f21dac2578a1c80d301a41288f748327046c0c981ff0422009c1308005003a071433481b91d4d064e10e811b004e09842b4816503fe0a84002801d0906003c0c981e6843b08441f8406980d2389a108c0270772) (ReplayFast.packedGroup 6 0x237a03ec08700ae01dc05e807d0c0a037424d8e9d1e260a3c15340dd80ee006c05e8057010e01f430280dd099e00440e8818d0d6604a407a866101de350c2328623081e3a7206ec2dd007501f6067803707ce126c771801b002201f4078833302ae0fe421a8ea2810f015c05e808701aa3264304826512fe18f42dd86950ada1b8a06ac1f50c0a02662bb86a50b7603a417289b6810f021c05e8077184a126c04c860501a333843fa40998aca1822043c057017a0b7404c81f50c1209944bf85bb0c7a168464c85530d2a19241d68086813f1f943fa85790ba9026604c801b017a027c2678ee3031a0044769824f038a03340bf409f85ba01dc01d80110132006c05e81c51d2213fc0dc409980360b7405e809903ea0f9c0b5409980ae02f404c8563006e12443028011013e04bc0ea8ed5019a37d41c38cb101a2038c23740d1971e3a7204fc099017a00dc0ed409980ee0b7402b80bd1dc601f401d83e706663cec131809880fb113c1818dad00f902661f38f3b0ace38dc25882a680af015c03b8099024a035423f8699017a018c1c883f5013e0ad40138c0700220374061409f80ee015c04c812507ea16f426b839108fe018c06a80bf02fa0cc405e809f018628144fe8f211401027e198847f0d3216f4603802704ca15a407c80111d1e070404f827701a200b206ac07701321a6416e8139029a1a9435586470b4e03542ac8132827301dc04c81258b921c0a04cc0bd00ee026409282b5054d049604c80570d320b7423f85bd017a01dc03181250b9207d406781390ace09941f08ccf1b6e3bda09cc0cf19d23acc0e188630bfe063a092c47f0cba00ec0678ce90ace09941f08ccf1d3e173477b40f989d606a42cc409980ae049405e81ed0d3211fc2de806300360e4426b813907d605ec00880f904e213fc04c417b817a135c13a80110382214c16488f082733a4430482650ba21104013412588fe1a642de80bd024a0b7426b81fd04ca18240fa41258d320b7423f80770b92197401d8e910179015e03b8125054e015c09c85c9017a0ad4132869908fe0b742b4839b029a1a9435586470b4e035209cc0770e05015e092869900360b742de80bd056a015c2e481f51d820f9c0e18f3280af02f42de86990036099426b8057024a0ad40f3405788fe033c75983e700ae004406d80f0824b11fc34c807703de1c0c2e4812502720b74001818700de044c5fc81f4824b01dc05e81ef0e06172434c847f04ca049423381fa824b0b740fa82651d6615a4431817b035a0d8c09241ef80ee07bc15341fd82b63a440fa41ef817a099434c82dd03de172430481f503f7029c00341f58c0a15dc35585a70d4a191c06a85590b7507be2de84d703da11fc05e82650cba38dc0f3c69903b70b7403b803b8fca1f9c01d87f48177158c05d41c581f23da407741b789962d620d6c46f078e11ca0cdc64f0935063e00d80ee831b0754008849c82d7033c30d416385a6144a01bc0cf07ce00da0a6c6cb19ce237a09cc0a7004d024e35585a70d4a191c3da809312aa331c4b14131842e231206cc95d198e2592035c5bd0d3205cc06c829f00d5049e451889305ca3afa049c6ab0b4e1a94316809282473b7c43e41198a123bda085c04111561e9444d86d1119d03a631e8c990af6267206fc6470c5a18f464c8559075a215c3e48339130503764fc8a13061e285a024c0490d6d02f603c85bd00ee02f426587de81b705c40bc81d281b3133c2848056817b02f403b80790d320b74439886919ce37c435285591661035e191898b07ee0d8c07e40d5875a326404340c58afa228202ac6c70c79009e23f8055004d024e33b81fd062e024a05ec07901370bcc34c409389ea178a043c9b910ae130c4c14077808e01dc11f868a80fb3aac2a5407780ee1a6403e407780ee01f6000800500fa001400086631be220d203ec663192101de16e804700ee11fc64c826100020014410883519ce1a943238ba5198e20bc759882880ef0bcc05e8e4680af178c02b854b1d560c9a034c001000a1c3a02bc53d193e178a023c001000a3264404403b9a26331a013cef70bc607a40398326800f11fc571400185460a6c0138007008e000401d814117a2033c0e388ff095e06241e38c1e8077001401380070c26000615080470076001c013866904c219ec04980010bb60aac708801d06020fac05a800f00ea03e404d810a80030014023800700762f44013866904c219ec034804700762f440038093004e19a40f48bc1196a098433d8113082e143c1ab86b9075202d40078015003a01d406c86bf11fe05e413c84ad0002030403b8005023100ee150803b01aa00140438057004e001c02380d5000a00ec334813904d6003c66980f880af009c0238057000a00ec1308669037209e403e8e1107d501f6218841d02ca16b40d68dfc8077009c0238669000a06e4013800704c2011c02b868b00fa176c18480d5000a09e406e803a80fb009c003804700ae1a2c130867b022639a42ed8431083a059410c80e91bf9015e06a8047004e001c1308005018a035c02b83a905ae017202bc057000e011c06a80c5004e001433481e901720edc2b18ef307760b744b5818b01b5015e003804701aa031406b802704c2001433481b904f219ec08b80690b2213d42848e57153601741d484d500ae01f4300896b002a)))) (q (q (ReplayFast.packedGroup 6 0x32640c68001008e059c0b7887703521c8403c875b10d638ac73e85770b9e15f435582dd015505be00087df00f2011404a816f10da15f440641679932063400081a90e4201e40b382231cfa1d6c43540ab90da169c05541a999320634000819b818e21a20c7ceb902390636404800510f1059e1b08046805f0e243058dfb02ce00ba0c3c3e908e502ae1918ccb17460dc4048853709ea085427084ef088602aa0c0c3891b6a37da0bdc3890a0e348c5e0416d87120c8c0b68cca82df14240f68f290ea20adc12b40958a1207944c58563012a07b20b5c4f506bd05a64568d1d1175055e03f863c822b0b7408a412783163c5a081c003008e040c0938005102d049e0018047112a040e0ab812700020014081804700061a2c3868825106602a42818f19103d055e0ab81278206011c001816b02d222cc46487750ade39f46d78127193215fc2bd841711ae236444180410a1236520b5c003008e05a408188b30ade056e64c85bb0afa15fc46c88bf0aaa220a081c103000200140238003053620cc43f8c9082af001400180471001040e023800302b6055c3cf88c90eea05a439783e50b66105c1bb810308be188450b41698006011c438415b8c56055e001804702970154452414380120a9a023c047011b048c00080051932206a023c0470246050c0a581570f2a224c44781690ade36bc2bb841708321ab44488671066a11841be889b0b5e023419441578f2a2274449888f02d21692023c12302861c9402381570b66105c0ad84410f2a224c44881690afa2d720adc72507ca1f8c1108af682af048c063888c8287048c392815707d2050c0ad8165111e22442b78dde82b7048c64c889c82af050c0a6c1230297223406c888e828718ac09180470e4a0f9c06782590fc6050c21b833307b61aa464782348287223444e88910c6a1b2a010c0210d9504fe15d81af0b2608b40e6402d89be00b42c885930876174a099c519036608a2097c4df0a1219a41a98590808f04bc02387de825f001409188668253386c1858570824f39845b5854f0731048e173876f0aee153c16841099932347c4458edf0d49036617485a8817b33742d540bb800a184a053c7410295027600c828a80db01b419b402388fe008a04ac29705c20b7a01cc143007100ae039802a801b00340fb40938ade0a1203ec5190b25000e001847d00c6330c03b800300c600d423e849b05ba1f942d480090fcd01ae1328e1f1665018e05e800300ee018c02b870301361fc42bd875b0265018e00180bd00ee015c3f287e300ab0b9402a40579bae132c0db81b31c3a074404a89068007015c152800300ee01ac38187310ada3b5c0318699012615dc355867f0b4e01f2049c057000601dc035806301761a6405e87310ada37ac291407d8e6a01f4140804080d7000c02b807719ba02cc04380630d321b342cf406385e6000e001869900ae01dc14f8b09004f16ec2a9856d112e2d8c453400380ae0a9403b800305ba015c14f8b090b7615b402a88a68007027403b805700d6049c23f85bd05ba02f4049812f0006018c0134093810e15dc35286470b7615fc04980d8813b015c09385bd017a048c26b813f09be009c08482c3014e10c4290851f005a0f0c019809d016204a40e6413f817a015c0918077024e11fc2de82dd000604ba091c12302e504be02a8726824f0a7c02b4125857606bc74841238cd204640f682b51f21042e1d282c3014e10c4085840f05760da40b7410b8586029c76e82bb05b5042623f8027014e1e741d38dc7043d000e26b815b0006089c46a40d596e2395427a8eec80af02f403b805701aa042404d87310ada339c352859f1dbe04940978722821301dc16380d580ae02f403b80d50212048c57b80870a46099415a8c1904ee042c2af412380ee2bdc09c40d580ae01dc31583e9021203540848123017a04fc26f85ad024d04fe03b810900ae18ac09cc08700f701ec2dd41339cfa1f9a091c07700ae02f457b8109013e02f402b8af70246042a084c09b00ad035608480d4824702f402b8af705e6048a097c2b504ca179c7898eaf1da5049e13282b50b26144c119813e82170bcc0854125885211041578deb04de3652091cc250936158c1da83e90335042e37386cd016e0fca03ec7690e32130c3ac405780ee015c03e80ee81bb2ac43f8405580aa149202bc07700fa021c02b829d01ba15dc09186a481bb01dc03e80870d320b742bb86a500ab191c02a407d8012015a031c0cf08820e9c03183e080af01f402b807701a215ec39940d18b7615b43984099834e35f203ec07d00ae01dc05e809901a203741cb80ef810e03a62dd80df8af6010206ece2d0d7619342dd856d02161e84051812681a316b4068809e81ab021c2dd40d189c610dc3548332813301f402b807701a202641f580870b7615ec3198a18813302f403b81dd019e3ca404c87e50fe218742bd849b05ba1752068c05700fa02f403b85ad1eda08d404fc0870b3d02662678df50319021e2b7856d116901f602b807d010e326404c854f0ada28a43e889b3102227a204cc577013216ec35280df0ccd021e03b807d010e035430280d1099e309400881d10252027a06ac0bd019e01f4043809f184a187424d409f80ee0b7400d809f099e00440c6818101dd01f602b8077017a01f406a80cf043e27942dd856b0ada) (q (ReplayFast.packedGroup 6 0xbbc039408b811a0534045808f02060fa400e80b70775022e04580010086140c14d80b9055a23e2045c08b01ca011a07bce4d0b25039604380b3053e03da045c0e50116049c08180b3099a06cc0f18ed10771022e04580e582461f8a045c0310026011c09380b3053e045403982dd0366073411e808b0aa215bc24488b90cea1a543d3853a8117004c023812701660a7c08a808b00e706cc05980bd0776158c2b38c8f1d1e176406680e500e604dc18981cc822b021c07bc5770d4a055c366808b85ba173a021c001000a04e2009c2a1002500ee0d18e6c8027002401d87030026022c0d980430e4e0fc41748c61032a3b42021c01300761c0c04581b303c6010c76885e103a1010e01d80130e06022c02182c709be0d5c280800f15d5022e021803b0e6211dc045803b0e06004c12587730a9a151c392838f034e0b9c6ed8736811700ec398847702ba010c38180130e6a339c13f86a50d56062c33a867f0b4e06bc4da80af05ba04a429487250e6e010426f802d07063682021c03b0e06004c02181b301161cd4152811481171c0c12588ff1e16073c39b8041031615ac5a240438076004c396873107e60c1463582fb054a05f45ed8bb88077002402187e702fe00ec021801301161fd4076c57903e9022e3f3856f011603b41b284be81db07f42cf408b8aee1a941d587e2808700ec0d98013024e070a01dc00901ee1fbc3f3808b01da021c009804305f631ac1f487e51e6e0ba43f8812f007503de152808b002603b41258773008d03b615280870116004c07687e70aee1a9432387ef05f605ec1f4851681db072c043801f01da347c35286ab0cea19fc2d380f70b9e121c17488ad114e04a445540f7810e123c4fb88a681db022c0e5801309be049c0d780f7070610ec293859108de0da40768341041607520c9c4df032505261c5804f049205220e5c1950205022e004808a838700c40e841af835e09720bdcd1d0fc9022e043808b0aee1a9476f829d0fc105b629d82cf08c1022e0458087002615dc352863d07d62862045c2a50115007e0ca801e82ab06a40fa408b824e040c00fc031003d004e150808b00261c0a045c0090542022c00987e70ade070c3f2816d02aa3cdc3f8812f02f61fd464687e28387004c3f3856f011612141f4816d09b2023c0e181030c16003400f41c383162d143f882051781022e150808a827315ac2b788288117004c381801302aa121404581c3027213540e587e50fea0ba42b586cb1ec21a943f886470902141c4c58e5d0fd1072e0ee86691e52143c3008d928387033c1f281d9016e186a045c013011606ae3f3817f81b21f9209cc0130271022e009815502da022c0bf87e70fd61fd42b7857708421a8c35086510552171c0fd417f8cd22f442878ced02c218042a5840d04160d9c1a0408b82fe1f8c3f387eb0fea1084045417f97a21f8c3f58417011505b6242801309a90556009848509b104e63f182eb0fc9004e004801281430f9c0678c8f07b610dc1104013854a001400980a1099a1cd40848115058e37b41ab84df09ba04cc0f8850100ea0e0c027882d06890456002872d058e00146f681331612357473e8bda8213048c39240a1800a004c24284d1010e1cc41258477014204240c084f502721cdc365868f17d61a9435582a9082e19d433f8dfb1bfa12941f881a304f63a3c65985ed077204540e641398cd23db41ee84df025e106c02082830d7e0c5c16e86868213028400280130e6211dc24284d10496021c0be83f30e5a15dc35286ab0d5a191c33f86710212055409c87271a3a1ca20aac1a30386129c17d8bdb147e0c3c230413987e60c1439b87310272055414e836082ab1d942258c691dd62fd2050c00500261cc423b8103031609fa009c005002606cc0508047025a05540b68d1f0a5a1a920b6c2290a3a146c07b41559a3e1a940378639019a09ec60681ab029f06a431e412d836607941ab84dd01ef0e0c03a8501009e0522050c013036602841f58047025a053c0aa82430492072c07b817f038a0a740b641f59a76347a0b6cd4302263a3c442840481ef18e4066827b1d1603da0aac013024e06cc46a414f8142004c09683eb036608a428e851b032a00c40e685010c7203340ff827a825b004c0d981e51bda044c05080470266049c01881cd049214040bf8e59080a0712009c005090a134412580470212004c0c080e1037e0e241258053030903861c4824b025a01c414e806104f606540e680e501c2182a038c06f00e214c2096c16d0a16036c07ac2f91bf9004e00280a1090a134412580470212021c0fa81bf038601ec002824b0212004c0d786010496014c0c2830c80270fac06680f701ea05540a7801b0026197c5d1812c83eb12140fa84d0821319a40f380ee814300140fb84cd008e0284084420187d2172a0ffc2c51d1603340ff407380e608e468741ff806203da084c29d021102860d981e5026607fc1f482ab06ae137419580a083ff37b40028133161216ec2b788b11172028c3cc41fd874a07ee05b861083ef011c24284d103ea06fc0e1801e83eb092c0f7c19511a9007e02980b705de007a0f3c509162607b42c881610c01079615e85d6836f13ec2bc81b683b715fc14f887a836f1a5c164858a835b0ad460c41a98af215f4463416f848213aa0b3c35d1abd051608e81448157) (ReplayFast.packedGroup 6 0x28c009872d1192233c08486c501f2015c12d8b090b7615b446540578146009c46780131192133c08383051162015c1f58c6b05f6232a02bc013004e23240518ed7119d009e0518113004e015c3f986c50fde15b407c80dc80af009c023c0130fd9009e0898085008e19a436280f900ae3ca40ee8df500ea37a41c680971ad6037c0688f1b07ca009a02bc113008e021407c86c501dd011e04281130146011c02b80910e6a096c58480cf0cd6167c31e856d0d2a0232048c0e500c5011e05188b90ade03a40898047056a099413b80c1014637b445c856f0aee1a8c32886ab0b4e1a9c042809111562b3417d808c808f028c45c8047014622e42b785770d4a191c3538735010a044c099847f108602441f588ab0b521bb416e80a90c061a640e4813b03ae059c0e24091819604c2042c1130146004c39788d7010a024412d88d30ada0452042c0130146235c08980850512234c2bb86ab0cfe045415a81ad0b2607b40d184f5021a129423d89ca822b15dc35686710d4a004c05188d70226116433480130a1207b42c885f3057a105c1b382571c262252089cebb021304240898ecb0232237c2b68114823315ac08ac10902261ac403d411381463264472410b943216ea059c605016504260098de480c7067403140b3816615da083ca6d003a375a07cc1ed02320ad466740cb874a11fc0c8407180e204f2051c0a30fd6028c009872d0196232441e8057119606dc468825b024a22040f4857f1c9213d427b8ef70081032e00988c9116220f42b785770b763264355857d0afe17c446885a7117a220423f8e4304ca0ad42b484f5019603e202bc19d00ad0406009872f0eb6229207dc4cb08fa3b12051c0eb0a9e028a07bcf4b1c3903ae1be85770d561ab42d3867102d903960ce8202819b099415a8162814b067405240cb88fe262a063c4211aa6216436486530cde0252062c1b504e63b0a01dc2a9007502f6217831f080d013626f84dd07060d5c02680748173042c080404d809a2e2a051c37d07fd02460d984cd05fe07745e8850f0cd237d42238549012e028a019c091083600cc0a382f5153603aa058c4cd036637dc3b985111bea03340b8827b02c237f2033c5df00cd028e2668aea812b1084165858c80db0e1c036854a8127137c1f4852708761404770856705a607bc0ca80750366134434d4047961239f2009c047002601a664c806880ff0ad414c4073871e2492009c047002601cc315809280e7011c00987290ade16ec64c857d0afe1cdc39585550e45004e023872d00fe004c03986d30e221bc464c8f170e6e062c08180950e5615f46f88b5d01461cc420b8bd10e6902561578c0506da0c5c07d804109ca394c0fc868280ff011c03f872b0afa1aec32680951cba1c9a04ac04700e60e8c0918dab0e4901fe023807f0127031c393407f808e01cc08483a71b5501ce023807302fa1b4c394856f0b760fcc5024073808e1ca42b785770d4a3b7c14f8722808f011c09381c6808f01cc3ad8047018e1f92023c0730eb6011c2cd8094805f0f9c01783cc808f011c00980730eb602542c1807f072e30140d98ded03ca044a023c073008e0f9c0ba80311e35011e03980130eb6011c06780950b060494049807f818e20e445188a10afa1a7c6f885a7114e389403f40959932031c4564093863200c40584047808e01cc3ad8123111a076c083408b8312040a039c0730087001402180010b7632642bf829b101d01fe4568045115501ce03981ab00e601fc04580870aee1a9405e8ba9010e15dc3518651114e227c23b809309ea164416184170b7e2282045c07f00e6022c04a82cd1bda115c0ab86a50aee15bc0d28e5b113d025668f86a5036602e40098d1f0d56169c6a0809481730e2426685ef1bee05ac0204095915622b441c8e4309ea13e4114804080ff01cc045801300fe02e404385770d4a02f4065876f01d218f417480950189032e5d48edf053e21f205ec0870aee1a94323863d0af205a205cc48509a2021c2bb86ab0b4e0fac046811505f6145a03fc3eb00fe13340428a1903e901fe03f8d1f19321dbc17488ac80ff004c6f683731612010403f8107113d01fe2b785771e6e1aac45588a31ce620e2039c08b040202e43f3856f0aee01cc3f5807f0fde0bec2c487e9074a1fac35686710d4a17943b782dd0f761e1203fc0b90fce15bc03f808b03fa15dc352814f0196167a05cc08b040202e404385770d4a004c039876f05ba02f40a782a7056a374c0ef80f6817b02dc36640b980fe022c04281fd02a902ce0a786a480ff01fc3f3856f0116004c10080b880ff022c100807f010e15dc35585a7090a134400981150b760c1404682fb142901fe04581fd002601fc34f85bb0b4e15bc08a407f835237b403f4073811601cc3f3856f0aee1ab433886a50cb6023c3f580b30b9e0b7405e86cd0736189c3f44073811601cc07284cd03c636aa039c01300e6023c3f3856f017315dc35585a70fd61fcc71287d480e7004c0478073010e15dc35286ab0cea169c05c89f7011902e603980870aee1a8c32886ab0b4e19fc04780b905ba121c05e839b0ace04a2039c0130116049c0394129810e004c08a808d05f60f1425380c1034609e208ac8b90436322441d40b98116004c0c58073010e15dc35286ab0cea169c4da808d9196210471288dc80e7))) (q (q (ReplayFast.packedGroup 6 0x14f40568bf102be167422a8b9d0f35003601383e90fde016c006402185e600aa006c3e902e200343fa85cb0fce0bec01687e900420b14030858504720fe441b8c6d09fa1fc2016c3e902e218640bc86e71ea217dc3cd8bb30922063a010c7f50fce1fa4212802100da08240014021881a115461582c9188d00260038009003e008401787e70fd600b43f280330d8a29b4264847d0fea0b74210857300ce1e0c6684033805e007c3f3802d0fde00cc2ba82fb0fca0fac38187eb000e00dc01d87e306ee1d2201dc66903720794029860e806f0e7416e8cc701961914060808280671f943f580c70fe900b6010801f000e00b4381819f06b500be0108033000e00bc01ac47d19f500ce0038009000e007c010802709ae0fac1828035002200ca01ac9ef143a0bc41c84033801e1e5a018c01f0e0500be0108007005b067c001402b833e1272013c19f05e61e5a010c047003f001c0048007004200fc0038021003e092c009872f1166009c01588d909be19a47b686b900f601140198f7480572254397824b0d961a9435186471916194471f88a507d204ac45f89971d2a13d407388d2804f004c01088b3000e007c2b7872f016205240c088d309ea069c17d88d90d961aac33f84a90346038200fc007004200fc00380131192007c44a8027054a1e7a013c013116615bc2bb86ad0ce23d8a00fc013004222cc2b788c90aee1a8c328872f000e092c01388d90cd201140f388d3003e229442c8041082e20fc24640278ade15dc35686710d46322c04a4021800e008401a80ef032e000c23f8cfa804300ac0108013005e22ca010c0130042009c003802d11b202dc049402d8b0603b2013c0270056004c1c883eb005a00be2b785770d4a191c4528e3f112900b617a89c513423a1c4c34027802600ac1c888d7116623240cc802711b200c445984d111a60bec6338f1f0bba0cd463b8419117d00ae0098021000e00ac0a4802f005a04b46f2402d802622cc46b88d30aea00dc01688a50b520b7402b40378026236446b88d31166004c452839d007500be01082010057004c46488b311ae0df401583eb005e009c46c80319bda04cc2c38e7c805f13444698c7505f63cb4635402b800e007c01040278ad610846754021800e00840cb8003000e0a940138021000e1cd401a81970de200ac1f880bf005e137c14e81650a4e045c02d843b0a0200c40f8820f009e002c09f80748063137c19681f3005a008c1c58ad3030a00f40258853009229c429a8a78805f03b439b402b804e1cd400380350e62065c17680a5147a1834053849d0aca00ac1548d7b0e6e137c14e819301720d1419f8d2b06560d9c237402b853209d40e0809c804f001c1528007004200d4378872d010e1cd42bb837d0d5a19c450f402180261cba003c013004e015400383e7019e00843f68025877e00dc065849a8043015400380cf004e09641f380131206009404c802b02ea05cc0798101117e236405480208057033c1f3802f01150096013800700aa02840188055004e001c1f3801311a613442b6810a800f01540138013000e1fb43f3856f005600943f1804d02e6023c36284270fca1fbc20b82fb0235013600380130fda00ac64c87f50d8a0132012c0270056004c00387ed00aa0e24012817502e611bc04684df0cd23db4028807300e900960158013000e1fb40838025009b19a415381b903590096003802b00261fb408387ef0fce009c1c480550fea00943658dfd030e1a8c20b8c270fc900ae00387d50fe61f9c2b785770d56169c01584c30fc500ae00387f30fce15bc2bb86ab0cfe004c3f68055004e00ac0ba8ebb00a202343f8804d05021fba015c013000e1fb402a80270056017c166806a80573aec003c027000e0154015809b012e018a015c00700aa009c009802b112a01fc0098055004e040c00a8de500f719a40ac402b802622cc02a8007004e15bc01584df0cd23db40ac8257083602342cf402b802603b446c400780fa018c013805500fa001c0ba80fb00560234028809e805701f400380fb010e02cc015807a800f01f4003819d0205001e03e8055004e03ec04380a3000e01ec2dd80850351028e1f480a480ff023c0a5403b8ade15dc35186510d5619fc17d8d7b09f60f1401d84a880fb004c459856f02b6009a02ac027058e137c03e810504aa119c39382bb01460154392407d804e004c39782c70e06026c39a807d0e4a0de403f854f01ee021a03fc577050e1a9c27a821705861caa03ec02700261cbc163870301f601fc1f881650e5615f4061405780ae0102035c2a704ca0ad40d6806b00fa157a02fc2a7056a06b42c9823700bd032e00d861a804b05e40b880fd004a3aac7568d631ace032c13d402582f203f40b8854b1a5a009409e80db04f6170c065c0e3054e11ac5d08e0e80bf06e426b805f093209d2051c4370706050c63f840102ee04d40a28340806300dc1f3803102a23cca04dc4df1eda19a403a8df5071e37a204bc4cf0866047c6fb85c901b6142c19181bd01e90146016838b00a1024616e8cd0800f0a9c1328555000e0332032c379019100ae23f832300ca05bc015810f03d101fe03f80a503261a2203fc0a505da064c153834500fe06b4005809b037e2062046c16503263b72042c47f01ad020e32883c480af15dc35585a70105009e01387eb004e) (ReplayFast.packedGroup 5 0x3f2014c0fd070a0e342a1853d0562383c088823b0c01005e14d8059063e005c01482b300f100a6266845d1bea1df200bc483053601647cc85690027099403c400b80160c8c00b80131f320a4400d84cd00b9006e14d8018802f0a7400583230021004e14d8058802307ac7108c5880170a7c1468293082635fc20a83a500160d041a18389070a0e341fc82dd0036004401484f51862057c22283eb15a603c4009400b8526104c6bf84151b860e94146800b01fa005c1c4838500520fac0904029882a158c209898b0b261f340378d80801f01a40074027800e21da012c0071001008e00388688043001c438401f800e21aa00cc0070fbd004e37c86f70dfe019c37a400d801a001c009829f054a236a009c4810982133415187de801f001c390400d800e01e2004c873000f0064003800903060684345801b00250026004800704c2006400686cf028202d414d800104da003c0624019800e007c03b80190051007e004800701760032009c0050f2d00360098007000a1c32004c043000f001c15280310012003401083e7019e007c21b80d31e1a33a200fc021001a004c0048031003e1fb401284c9003e008400380130fda003401a87e30fea008c3f94025819e0f9c23e80cb092d008e1bc80090062007c12c87e90afa004c3f6847d0eb61f9435d861f0c7a0b9432084f90d2a03543f84021803e002401887e7001a001c01087e5073a008c26f84dd05560d5c3f480750afa05e40128383009e11bc1a08345082e0c5c16e834c804b2d8c3f14023803e00343f380210fca0e743fa857916c61f8c00987ed08fa33ec00340218026007c3f6847d1986001a006c013001200c400f87ed001a0f9c0678024801b008400f8009006200343f287ef0fce15d417d80070046137c7b6812f0cd2103403a87f102f2051c23d83dd09ea1f8c251867d1c7d008e0108009003e1f9c00687e50fde15d417d80130fda001c3fa829d004e008c3f182e519a233c4064402385f615d43f28dfd082e216432a867f1c061fc401180910d7d009e018800902f205c400f87f50fde15d417d80270fc60b9471f80c919a2192c1b884170cfe01842358e0301c61fc4769827b160606c2013c031001205e40b8801f0fea1fbc2ba80130fda0e240138dfb082e216432a867f1c061fc423f8eb903a604742f14027801200c40b88007003e0e2403081790fea1fbc2ba80e308ca3b4c13d8b0303621fc470186810cae3a543f48407017a01c46c94021803e00343f287ef0fce0bec00987ed000e1fcc26b802b05ba0bc403287e2801b004c0048031003e1fb400383e90b96009c35c8021053a00340c3846d070e)) (q (ReplayFast.packedGroup 4 0x464c8016800b001400e800903360012004c0050012002c055400580420014012400388fe06740dd80028017023c00740098036000400980070156003c014802319ba007c004802b004d002600380010156003c014802319ba007c2b785770d4a19d403c800d054a002405782fb002216240058014805715bc07540298002001c03c82eb05d20364008801f06da00542ae8ba4803700a400b856b0036008c6a085768053001c00ec2a30155006e00380ab0546001c055800f19ba005c009801f08421b2c35686710036384c6d5801080371b2c35686710d461944352865b1c2e108435082250ad60e6c1d280ff078200541ac8cf719921b8404480388017002c2284017800e063200ac00710d9004e003886e8023001c433400b8536006400580110646054a008c013195e005c00d8011099a3e6402e4011802e006c005829d08160c7c0088015003a0d141c680790562383a00dc1530015005e005829b00b2054a005c00b195e006a005c00b0052005c00d402986460dac27781110a1a074c3008348802f005c014802d03c20ae4015402d802e002c08f802d048e03f43008385022200bc2098d7f010100b600580170052151c2a6802d005e3c0c300402f822237e4384402d871a173411c841302221802014c00b002e00a403c402b8c02) (ReplayFast.packedGroup 0 0x380790002000c00240018032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25590 : (runProg 6 (evenMask 217) (s25590,get4 s25590 0) p25590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h66 h94 h96 h100 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s25590 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5096 u20 20) u27 27),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z6155 u44 44),Z1103,Z1103⟩,⟨(R Z2319 u46 46),(R Z7656 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3503⟩,⟨⟨(R u7 Z339 7),(R Z5333 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z6887,Z1461,Z1461⟩,(R u121 Z2544 121),Z3791⟩,⟨⟨Z609,(R Z5461 u27 27),Z609,Z609⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z7114 u44 44),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z2849,(R (R Z4751 u12 12) u20 20)⟩,⟨⟨(R Z809 u96 96),Z5713,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2054,(R Z7386 u52 52),Z2054,Z2054⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z4897 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5156 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z6725,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2407,(R Z7708 u44 44),Z2407,Z2407⟩,Z3595⟩,⟨⟨(R u1 Z389 1),(R Z5374 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6923,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2632,Z3854⟩,⟨⟨Z654,(R Z5481 u27 27),Z654,Z654⟩,⟨Z1900,Z7179,Z1900,Z1900⟩,Z2866,(R (R (R Z4784 u12 12) u26 26) u27 27)⟩,⟨⟨(R u66 Z910 66),Z5755,(R u66 Z910 66),(R u66 Z910 66)⟩,⟨(R u57 Z2095 57),Z7461,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3323,(R Z4947 u26 26)⟩⟩,⟨⟨⟨Z263,(R Z5203 u26 26),Z263,Z263⟩,⟨(R Z1205 u20 20),Z6800,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2439,(R Z7774 u52 52),Z2439,Z2439⟩,Z3677⟩,⟨⟨Z493,(R Z5392 u26 26),Z493,Z493⟩,⟨(R Z1601 u96 96),(R Z6978 u44 44),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2661 u123 123),Z3879⟩,⟨⟨(R u7 Z714 7),(R Z5505 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7268 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2914,(R (R Z4805 u12 12) u27 27)⟩,⟨⟨Z1003,Z5793,Z1003,Z1003⟩,⟨(R Z2210 u44 44),(R Z7508 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3385,Z5012⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5304,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),(R Z6861 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7813 u44 44) u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3752⟩,⟨⟨Z577,(R Z5412 u26 26),Z577,Z577⟩,⟨(R u36 Z1715 36),(R Z7033 u44 44),(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R Z2741 u54 54),Z4571⟩,⟨⟨(R u71 Z751 71),Z5551,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2012 71),(R Z7305 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u57 Z2948 57) u58 58),(R Z4863 u12 12)⟩,⟨⟨Z1047,Z5831,Z1047,Z1047⟩,⟨(R Z2241 u123 123),Z7599,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3446,(R (R Z5074 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5101 u20 20) u27 27),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u94 Z1113 94),Z6471,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2334,(R Z7674 u44 44),Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u7 Z343 7),(R Z5337 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1471 u30 30),Z6892,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3806⟩,⟨⟨Z623,(R Z5467 u27 27),Z623,Z623⟩,⟨(R (R Z1817 u67 67) u97 97),Z7139,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2853,(R (R Z4760 u12 12) u20 20)⟩,⟨⟨(R u1 Z823 1),Z5720,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2070,(R Z7394 u44 44),Z2070,Z2070⟩,(R Z3232 u64 64),(R Z4913 u20 20)⟩⟩,⟨⟨⟨Z141,(R Z5164 u20 20),Z141,Z141⟩,⟨(R u71 Z1161 71),Z6742,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2423,(R Z7714 u44 44),Z2423,Z2423⟩,Z3615⟩,⟨⟨Z440,(R Z5378 u26 26),Z440,Z440⟩,⟨Z1553,(R Z6928 u44 44),Z1553,Z1553⟩,(R Z2638 u52 52),Z3861⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5487 u27 27),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7196,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2873,(R (R Z4790 u12 12) u26 26)⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5769,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7468,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3337,(R Z4955 u27 27)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5217 u27 27),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1220,Z6831,Z1220,Z1220⟩,⟨Z2446,(R Z7780 u52 52),Z2446,Z2446⟩,Z3710⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5397 u26 26),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6990 u52 52),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2693,Z3885⟩,⟨⟨(R u7 Z722 7),Z5536,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),Z7280,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2927 u118 118),(R (R Z4809 u12 12) u27 27)⟩,⟨⟨Z1012,Z5802,Z1012,Z1012⟩,⟨Z2217,(R Z7520 u52 52),Z2217,Z2217⟩,Z3412,Z5020⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5317 u26 26) u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1320 94),Z6869,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2498,(R Z7827 u44 44),Z2498,Z2498⟩,Z3757⟩,⟨⟨Z585,(R Z5421 u27 27),Z585,Z585⟩,⟨(R u36 Z1726 36),Z7060,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2761,Z4695⟩,⟨⟨(R u32 Z774 32),Z5561,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u71 Z2019 71),(R Z7328 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4873 u12 12)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z5846,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2281,(R Z7614 u44 44),Z2281,Z2281⟩,Z3456,(R (R Z5080 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z5138 u20 20),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1129,(R Z6623 u52 52),Z1129,Z1129⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7682 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3525⟩,⟨⟨(R u71 Z364 71),(R Z5365 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1478 94),Z6896,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2589,Z3824⟩,⟨⟨Z641,(R Z5472 u27 27),Z641,Z641⟩,⟨(R u36 Z1831 36),(R Z7154 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2857,(R (R Z4768 u12 12) u26 26)⟩,⟨⟨(R (R (R Z888 u2 2) u20 20) u26 26),Z5733,(R (R (R Z888 u2 2) u20 20) u26 26),(R (R (R Z888 u2 2) u20 20) u26 26)⟩,⟨(R Z2077 u100 100),(R Z7419 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4937 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z5175 u20 20),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u71 Z1169 71),Z6770,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2430,Z7720,Z2430,Z2430⟩,Z3647⟩,⟨⟨(R u66 Z477 66),(R Z5383 u26 26),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1590,Z6939,Z1590,Z1590⟩,Z2645,Z3866⟩,⟨⟨(R u94 Z684 94),(R Z5493 u27 27),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1928,Z7221,Z1928,Z1928⟩,Z2877,(R (R Z4794 u12 12) u26 26)⟩,⟨⟨Z950,Z5780,Z950,Z950⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7475 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3355,(R Z4961 u27 27)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5229,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R Z1229 u96 96),(R Z6835 u44 44),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2451,(R Z7789 u52 52),Z2451,Z2451⟩,Z3716⟩,⟨⟨Z538,(R Z5402 u26 26),Z538,Z538⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7018 u44 44),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R Z2713 u100 100) u124 124),(R Z4285 u26 26)⟩,⟨⟨(R u71 Z736 71),Z5541,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1990 7),Z7293,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57),(R Z4819 u12 12)⟩,⟨⟨(R Z1020 u92 92),Z5810,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2224,Z7552,Z2224,Z2224⟩,Z3424,Z5050⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5321 u26 26) u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,(R Z6874 u44 44),Z1381,Z1381⟩,⟨(R Z2505 u128 128),(R (R Z7838 u44 44) u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3762⟩,⟨⟨Z594,(R Z5426 u27 27),Z594,Z594⟩,⟨(R u66 Z1757 66),Z7073,(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4735 u12 12) u26 26)⟩,⟨⟨Z791,Z5572,Z791,Z791⟩,⟨Z2030,Z7347,Z2030,Z2030⟩,(R u57 Z3029 57),(R Z4879 u12 12)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z5867,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7621 u52 52),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3471,(R (R Z5084 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z5145 u20 20),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u7 Z1139 7),(R (R Z6695 u44 44) u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2402,Z7699,Z2402,Z2402⟩,Z3589⟩,⟨⟨(R u71 Z368 71),(R Z5369 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1499 u125 125),Z6900,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2608 u118 118) u122 122),Z3830⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5476 u27 27),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1879,(R Z7167 u44 44),Z1879,Z1879⟩,Z2862,(R Z4775 u12 12)⟩,⟨⟨(R u66 Z904 66),Z5746,(R u66 Z904 66),(R u66 Z904 66)⟩,⟨(R Z2082 u100 100),(R Z7440 u44 44),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3263 u123 123) u125 125),(R Z4943 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5198 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z6786,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2434,(R (R Z7728 u44 44) u52 52),Z2434,Z2434⟩,Z3656⟩,⟨⟨Z482,(R Z5387 u26 26),Z482,Z482⟩,⟨Z1595,(R Z6955 u44 44),Z1595,Z1595⟩,Z2652,Z3875⟩,⟨⟨Z705,(R Z5499 u27 27),Z705,Z705⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7244 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4799 u12 12) u27 27)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5787,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7484 u44 44) u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3375,Z4973⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5282,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1233 u96 96),Z6851,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2463,(R Z7801 u52 52),Z2463,Z2463⟩,Z3733⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5407 u26 26),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u1 Z1674 1),Z7026,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2718 u100 100) u124 124),(R Z4309 u26 26)⟩,⟨⟨(R u71 Z745 71),Z5546,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1996 7),Z7299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2943 57),(R Z4850 u12 12)⟩,⟨⟨Z1025,Z5822,Z1025,Z1025⟩,⟨(R Z2236 u123 123),(R Z7561 u44 44),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3430,(R Z5064 u20 20)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5326 u26 26) u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z6880 u44 44),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u57 Z2512 57),(R (R Z7849 u44 44) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R Z598 u92 92),(R Z5457 u27 27),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u36 Z1768 36),(R Z7078 u44 44),(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2827,(R Z4744 u12 12)⟩,⟨⟨Z802,Z5577,Z802,Z802⟩,⟨(R u36 Z2042 36),Z7367,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4885 u12 12)⟩,⟨⟨Z1082,(R Z6015 u44 44),Z1082,Z1082⟩,⟨Z2308,(R Z7639 u44 44),Z2308,Z2308⟩,Z3491,(R (R Z5091 u20 20) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5097 u20 20) u27 27),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u94 Z1104 94),Z6247,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2320 u46 46),Z7661,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3505⟩,⟨⟨(R u7 Z340 7),(R Z5334 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1464,Z6888,Z1464,Z1464⟩,(R (R Z2556 u81 81) u97 97),Z3801⟩,⟨⟨Z615,(R Z5464 u27 27),Z615,Z615⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7122,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,Z2850,(R (R (R Z4752 u12 12) u20 20) u26 26)⟩,⟨⟨(R Z810 u96 96),Z5716,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2058,(R Z7388 u44 44),Z2058,Z2058⟩,Z3211,(R Z4904 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5157 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6727 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2412,(R Z7710 u52 52),Z2412,Z2412⟩,Z3596⟩,⟨⟨(R u1 Z392 1),(R Z5375 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6924,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R Z2634 u52 52),Z3858⟩,⟨⟨Z657,(R Z5483 u27 27),Z657,Z657⟩,⟨Z1905,Z7182,Z1905,Z1905⟩,Z2868,(R (R Z4785 u12 12) u26 26)⟩,⟨⟨Z917,Z5756,Z917,Z917⟩,⟨(R u121 Z2112 121),Z7462,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3325,(R Z4948 u26 26)⟩⟩,⟨⟨⟨Z267,(R Z5204 u26 26),Z267,Z267⟩,⟨Z1209,Z6812,Z1209,Z1209⟩,⟨Z2441,Z7777,Z2441,Z2441⟩,Z3696⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5393 u26 26),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1602 u96 96),(R Z6980 u52 52),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R Z2663 u123 123),Z3880⟩,⟨⟨(R u7 Z716 7),(R Z5507 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7272,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2923,(R (R Z4806 u12 12) u27 27)⟩,⟨⟨Z1006,Z5795,Z1006,Z1006⟩,⟨(R Z2212 u44 44),(R Z7510 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3386,Z5013⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5306,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),Z6863,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2485,(R Z7814 u44 44),Z2485,Z2485⟩,Z3753⟩,⟨⟨Z579,(R Z5414 u26 26),Z579,Z579⟩,⟨Z1720,Z7047,Z1720,Z1720⟩,(R Z2743 u54 54),Z4603⟩,⟨⟨Z754,Z5552,Z754,Z754⟩,⟨(R u71 Z2013 71),Z7314,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121),(R Z4868 u12 12)⟩,⟨⟨Z1049,Z5832,Z1049,Z1049⟩,⟨Z2269,Z7606,Z2269,Z2269⟩,Z3451,(R (R Z5077 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z5106 u20 20),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u94 Z1116 94),Z6511,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2336,Z7675,Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u7 Z344 7),(R Z5339 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1472 u30 30),Z6893,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3808⟩,⟨⟨Z625,(R Z5468 u27 27),Z625,Z625⟩,⟨(R u36 Z1819 36),(R Z7141 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2854,(R (R Z4761 u12 12) u20 20)⟩,⟨⟨Z864,Z5722,Z864,Z864⟩,⟨Z2071,Z7405,Z2071,Z2071⟩,(R Z3233 u64 64),(R Z4914 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u12 12) u20 20),(R Z5165 u20 20),(R (R (R Z162 u2 2) u12 12) u20 20),(R (R (R Z162 u2 2) u12 12) u20 20)⟩,⟨(R u71 Z1163 71),Z6758,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2426,Z7715,Z2426,Z2426⟩,Z3619⟩,⟨⟨Z447,(R Z5379 u26 26),Z447,Z447⟩,⟨(R u32 Z1555 32),Z6929,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2640,Z3862⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5488 u27 27),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7198 u44 44),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2874,(R (R Z4791 u12 12) u26 26)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5776,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2136,Z7469,Z2136,Z2136⟩,Z3351,(R Z4956 u27 27)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z5218 u27 27),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1221,Z6832,Z1221,Z1221⟩,⟨Z2448,Z7782,Z2448,Z2448⟩,Z3712⟩,⟨⟨(R Z519 u27 27),(R Z5398 u26 26),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7001,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2696,(R Z4031 u12 12)⟩,⟨⟨(R u7 Z723 7),Z5537,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1984 7),Z7282,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4810 u12 12) u27 27)⟩,⟨⟨Z1015,Z5803,Z1015,Z1015⟩,⟨Z2219,Z7531,Z2219,Z2219⟩,Z3413,Z5021⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5318 u26 26) u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1331 94),(R Z6870 u44 44),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7828 u44 44) u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3758⟩,⟨⟨Z587,(R Z5423 u27 27),Z587,Z587⟩,⟨Z1729,Z7061,Z1729,Z1729⟩,(R (R Z2766 u118 118) u125 125),Z4699⟩,⟨⟨(R Z780 u12 12),Z5562,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2021 71),Z7337,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u60 (R u57 Z3019 57) 60),(R Z4875 u12 12)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z5853,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7618,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3458,(R (R Z5081 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z5139 u20 20),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u7 Z1132 7),(R Z6639 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7683 u44 44) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u71 Z365 71),(R Z5366 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1481 94),(R Z6897 u44 44),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2590,Z3825⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5473 u27 27),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7158,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2858,(R (R Z4769 u12 12) u27 27)⟩,⟨⟨(R (R (R Z890 u2 2) u20 20) u26 26),Z5740,(R (R (R Z890 u2 2) u20 20) u26 26),(R (R (R Z890 u2 2) u20 20) u26 26)⟩,⟨(R Z2078 u100 100),Z7428,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4938 u26 26)⟩⟩,⟨⟨⟨Z184,(R Z5182 u20 20),Z184,Z184⟩,⟨(R u71 Z1171 71),Z6773,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2431,Z7722,Z2431,Z2431⟩,Z3649⟩,⟨⟨Z479,(R Z5384 u26 26),Z479,Z479⟩,⟨Z1591,Z6940,Z1591,Z1591⟩,Z2646,Z3868⟩,⟨⟨Z689,(R Z5494 u27 27),Z689,Z689⟩,⟨(R (R Z1945 u46 46) u54 54),Z7232,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2878,(R (R Z4795 u12 12) u26 26)⟩,⟨⟨Z952,Z5782,Z952,Z952⟩,⟨Z2164,Z7476,Z2164,Z2164⟩,Z3357,(R Z4962 u27 27)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5231,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R Z1230 u96 96),Z6848,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2452,(R Z7791 u44 44),Z2452,Z2452⟩,Z3719⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z5403 u26 26),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u1 Z1663 1),Z7022,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2714 u124 124),(R Z4287 u26 26)⟩,⟨⟨(R u71 Z739 71),Z5543,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1992 7),Z7294,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57),(R Z4822 u12 12)⟩,⟨⟨(R Z1021 u92 92),Z5811,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2226,(R Z7553 u44 44),Z2226,Z2226⟩,Z3425,Z5051⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5322 u26 26) u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R Z6876 u52 52),Z1384,Z1384⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7839 u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3763⟩,⟨⟨(R Z595 u92 92),(R Z5427 u27 27),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u66 Z1758 66),Z7074,(R u66 Z1758 66),(R u66 Z1758 66)⟩,(R Z2771 u125 125),(R (R Z4736 u12 12) u27 27)⟩,⟨⟨Z795,Z5573,Z795,Z795⟩,⟨Z2032,(R Z7349 u44 44),Z2032,Z2032⟩,(R u57 Z3030 57),(R Z4880 u12 12)⟩,⟨⟨Z1076,Z5870,Z1076,Z1076⟩,⟨(R (R Z2293 u100 100) u124 124),Z7622,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3472,(R (R Z5085 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5147 u20 20),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u7 Z1141 7),Z6713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2403,(R Z7701 u44 44),Z2403,Z2403⟩,Z3591⟩,⟨⟨(R u71 Z369 71),(R Z5370 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6901,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2611 u118 118) u122 122),Z3832⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5477 u27 27),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1893,(R (R Z7168 u44 44) u52 52),Z1893,Z1893⟩,Z2863,(R Z4776 u12 12)⟩,⟨⟨Z905,Z5747,Z905,Z905⟩,⟨Z2083,Z7453,Z2083,Z2083⟩,Z3317,(R Z4944 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5199 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,Z6787,Z1177,Z1177⟩,⟨Z2435,Z7769,Z2435,Z2435⟩,Z3663⟩,⟨⟨(R u66 Z484 66),(R Z5389 u26 26),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1597,(R Z6957 u52 52),Z1597,Z1597⟩,Z2655,Z3876⟩,⟨⟨(R u7 Z707 7),(R Z5500 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1951,Z7259,Z1951,Z1951⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4802 u12 12) u27 27)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5789,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7485 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3378,Z4975⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5285,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1234 u96 96),(R Z6852 u44 44),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7803,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z573,(R Z5408 u26 26),Z573,Z573⟩,⟨(R u1 Z1675 1),(R Z7027 u44 44),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2719,(R Z4349 u27 27)⟩,⟨⟨(R u71 Z746 71),Z5547,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1997 7),Z7300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57),(R Z4852 u12 12)⟩,⟨⟨Z1032,Z5823,Z1032,Z1032⟩,⟨(R Z2238 u123 123),Z7572,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3441,(R Z5068 u20 20)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5329 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6884,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u57 Z2518 57),(R Z7850 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨Z599,(R Z5458 u27 27),Z599,Z599⟩,⟨(R u36 Z1773 36),(R Z7091 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2830,(R Z4745 u12 12)⟩,⟨⟨(R Z805 u96 96),Z5578,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z2044,(R Z7368 u52 52),Z2044,Z2044⟩,(R u62 (R u57 Z3129 57) 62),(R Z4886 u12 12)⟩,⟨⟨Z1088,Z6067,Z1088,Z1088⟩,⟨Z2310,(R Z7641 u52 52),Z2310,Z2310⟩,Z3498,(R (R Z5092 u20 20) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5098 u20 20) u27 27),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u94 Z1107 94),(R Z6335 u44 44),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2321,Z7667,Z2321,Z2321⟩,Z3506⟩,⟨⟨(R u7 Z341 7),(R Z5335 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1469 u30 30),Z6889,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2560,Z3803⟩,⟨⟨Z620,(R Z5465 u27 27),Z620,Z620⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7124 u44 44),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z2851,(R (R (R Z4753 u12 12) u20 20) u27 27)⟩,⟨⟨(R u1 Z814 1),Z5718,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2059,(R Z7392 u44 44),Z2059,Z2059⟩,Z3228,(R (R Z4905 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5159 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6732,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2413,Z7712,Z2413,Z2413⟩,Z3610⟩,⟨⟨(R u1 Z398 1),(R Z5376 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6925,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R Z2635 u52 52),Z3859⟩,⟨⟨Z663,(R Z5484 u27 27),Z663,Z663⟩,⟨Z1911,(R Z7184 u44 44),Z1911,Z1911⟩,Z2869,(R (R Z4788 u12 12) u26 26)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5763,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u121 Z2115 121),Z7463,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,(R Z4949 u26 26)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5213 u27 27),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1212,(R Z6814 u44 44),Z1212,Z1212⟩,⟨Z2443,(R Z7778 u44 44),Z2443,Z2443⟩,Z3707⟩,⟨⟨(R Z515 u12 12),(R Z5394 u26 26),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1603 u96 96),Z6986,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2664 u123 123),Z3881⟩,⟨⟨(R u7 Z719 7),Z5532,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7278,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4807 u12 12) u27 27)⟩,⟨⟨Z1008,Z5796,Z1008,Z1008⟩,⟨(R Z2213 u44 44),Z7516,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3388,Z5016⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5313 u26 26) u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R Z6865 u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2487,(R Z7823 u44 44),Z2487,Z2487⟩,Z3754⟩,⟨⟨Z581,(R Z5416 u26 26),Z581,Z581⟩,⟨(R u36 Z1723 36),(R Z7049 u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2744 u54 54),Z4631⟩,⟨⟨Z758,Z5556,Z758,Z758⟩,⟨(R u71 Z2016 71),(R Z7316 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121),(R Z4869 u12 12)⟩,⟨⟨Z1053,Z5834,Z1053,Z1053⟩,⟨Z2272,(R Z7608 u44 44),Z2272,Z2272⟩,Z3452,(R (R Z5078 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z5111 u20 20),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u94 Z1119 94),(R Z6587 u44 44),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2339,(R Z7676 u52 52),Z2339,Z2339⟩,Z3522⟩,⟨⟨(R u71 Z362 71),(R Z5363 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1475 94),Z6894,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R Z2585 u54 54) u58 58),Z3821⟩,⟨⟨Z629,(R Z5469 u27 27),Z629,Z629⟩,⟨(R u36 Z1822 36),Z7146,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2855,(R (R Z4762 u12 12) u20 20)⟩,⟨⟨Z871,Z5727,Z871,Z871⟩,⟨Z2072,(R Z7407 u44 44),Z2072,Z2072⟩,(R Z3234 u64 64),(R Z4915 u20 20)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z5167 u20 20),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u71 Z1165 71),(R Z6760 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2428,Z7718,Z2428,Z2428⟩,Z3620⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u26 26),(R Z5381 u26 26),(R (R (R Z461 u2 2) u12 12) u26 26),(R (R (R Z461 u2 2) u12 12) u26 26)⟩,⟨(R u32 Z1557 32),Z6937,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2642,Z3863⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5489 u27 27),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1924,Z7209,Z1924,Z1924⟩,Z2875,(R (R Z4792 u12 12) u26 26)⟩,⟨⟨(R Z943 u27 27),Z5778,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7470 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3352,(R Z4957 u27 27)⟩⟩,⟨⟨⟨Z288,(R Z5219 u27 27),Z288,Z288⟩,⟨Z1224,Z6833,Z1224,Z1224⟩,⟨Z2449,(R Z7783 u44 44),Z2449,Z2449⟩,Z3713⟩,⟨⟨Z525,(R Z5399 u26 26),Z525,Z525⟩,⟨(R u32 Z1614 32),Z7003,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2699,Z4103⟩,⟨⟨(R u7 Z725 7),Z5538,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),(R Z7287 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4812 u12 12) u27 27)⟩,⟨⟨(R Z1017 u92 92),Z5807,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2220,Z7533,Z2220,Z2220⟩,Z3415,Z5026⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5319 u26 26) u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6871,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7831,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3759⟩,⟨⟨Z590,(R Z5424 u27 27),Z590,Z590⟩,⟨Z1755,Z7062,Z1755,Z1755⟩,(R (R Z2767 u118 118) u125 125),Z4707⟩,⟨⟨Z785,Z5565,Z785,Z785⟩,⟨(R u71 Z2022 71),(R Z7339 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u60 (R u57 Z3020 57) 60),(R Z4876 u12 12)⟩,⟨⟨(R Z1073 u69 69),Z5854,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2290 u100 100),(R Z7619 u44 44),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3469,(R (R Z5082 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z5141 u20 20),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u7 Z1135 7),(R Z6647 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7684 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R u71 Z366 71),(R Z5367 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1485,Z6898,Z1485,Z1485⟩,Z2596,Z3827⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5474 u27 27),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7159 u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2859,(R Z4773 u12 12)⟩,⟨⟨(R u66 Z902 66),Z5742,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨(R Z2079 u100 100),(R Z7430 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4941 u26 26)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z5186 u20 20),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u71 Z1172 71),(R Z6775 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2432,(R Z7723 u44 44),Z2432,Z2432⟩,Z3651⟩,⟨⟨(R u66 Z480 66),(R Z5385 u26 26),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨Z1592,(R Z6942 u44 44),Z1592,Z1592⟩,Z2649,Z3873⟩,⟨⟨(R u94 Z692 94),(R Z5496 u27 27),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7234 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2888,(R (R Z4796 u12 12) u26 26)⟩,⟨⟨Z961,Z5783,Z961,Z961⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7477 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3372,(R Z4963 u27 27)⟩⟩,⟨⟨⟨Z293,Z5234,Z293,Z293⟩,⟨Z1231,Z6849,Z1231,Z1231⟩,⟨Z2453,(R (R Z7792 u44 44) u52 52),Z2453,Z2453⟩,Z3721⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5404 u26 26),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u1 Z1666 1),(R Z7023 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2716 u100 100) u124 124),(R Z4295 u26 26)⟩,⟨⟨(R u71 Z740 71),Z5544,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1993 7),Z7296,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57),(R Z4823 u12 12)⟩,⟨⟨(R Z1022 u92 92),Z5818,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2230,Z7554,Z2230,Z2230⟩,Z3427,(R (R Z5057 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5323 u26 26) u27 27),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z6878 u44 44),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2507,(R (R Z7844 u44 44) u52 52),Z2507,Z2507⟩,Z3776⟩,⟨⟨(R Z596 u92 92),(R Z5428 u27 27),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1759 u97 97) u100 100),Z7075,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,Z2825,(R Z4741 u12 12)⟩,⟨⟨Z797,Z5574,Z797,Z797⟩,⟨Z2038,Z7362,Z2038,Z2038⟩,(R u57 Z3032 57),(R Z4882 u12 12)⟩,⟨⟨Z1077,Z6003,Z1077,Z1077⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7627 u44 44),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3488,(R (R Z5087 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z5148 u20 20),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u7 Z1143 7),Z6715,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2404,Z7705,Z2404,Z2404⟩,Z3593⟩,⟨⟨(R u71 Z370 71),(R Z5372 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6911,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2612 u118 118) u122 122),Z3833⟩,⟨⟨Z652,(R Z5478 u27 27),Z652,Z652⟩,⟨Z1895,(R Z7169 u44 44),Z1895,Z1895⟩,Z2864,(R Z4777 u12 12)⟩,⟨⟨(R u66 Z906 66),Z5749,(R u66 Z906 66),(R u66 Z906 66)⟩,⟨(R u57 Z2086 57),Z7455,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319,(R Z4945 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5201 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z6788,Z1182,Z1182⟩,⟨Z2437,Z7771,Z2437,Z2437⟩,Z3672⟩,⟨⟨(R u66 Z486 66),(R Z5390 u26 26),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨Z1598,Z6965,Z1598,Z1598⟩,Z2658,Z3877⟩,⟨⟨(R u7 Z710 7),(R Z5502 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1954,(R Z7261 u44 44),Z1954,Z1954⟩,Z2910,(R (R Z4803 u12 12) u27 27)⟩,⟨⟨Z997,Z5790,Z997,Z997⟩,⟨Z2189,Z7495,Z2189,Z2189⟩,Z3382,Z4978⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5287,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R Z6854 u52 52),Z1235,Z1235⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7808 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3738⟩,⟨⟨Z574,(R Z5409 u26 26),Z574,Z574⟩,⟨Z1712,(R Z7031 u44 44),Z1712,Z1712⟩,Z2735,Z4403⟩,⟨⟨(R u71 Z748 71),Z5548,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2007 71),Z7301,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57),(R Z4856 u12 12)⟩,⟨⟨Z1044,Z5828,Z1044,Z1044⟩,⟨(R Z2239 u123 123),Z7582,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3443,(R Z5069 u20 20)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5330 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1393 u123 123),Z6885,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2535 121),(R (R Z7851 u44 44) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨Z602,(R Z5459 u27 27),Z602,Z602⟩,⟨Z1791,Z7101,Z1791,Z1791⟩,Z2836,(R Z4747 u12 12)⟩,⟨⟨(R Z807 u96 96),Z5581,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z2047 36),(R Z7379 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4888 u12 12)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6087 u44 44),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2316 u46 46),Z7652,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3500,(R (R Z5093 u20 20) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5099 u20 20) u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1110 94),Z6427,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2332,Z7673,Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u7 Z342 7),(R Z5336 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),Z6890,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2570,Z3805⟩,⟨⟨Z621,(R Z5466 u27 27),Z621,Z621⟩,⟨(R (R Z1816 u67 67) u100 100),Z7137,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2852,(R (R Z4758 u12 12) u20 20)⟩,⟨⟨(R u1 Z817 1),Z5719,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2064,(R (R Z7393 u44 44) u52 52),Z2064,Z2064⟩,Z3231,(R Z4912 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5161 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z6733,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2415,Z7713,Z2415,Z2415⟩,Z3613⟩,⟨⟨(R u1 Z405 1),(R Z5377 u26 26),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6926,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R Z2637 u52 52),Z3860⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5485 u27 27),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7185,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2872,(R (R Z4789 u12 12) u26 26)⟩,⟨⟨(R Z940 u20 20),Z5768,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2121 121),(R Z7464 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3335,(R Z4951 u26 26)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5214 u27 27),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1215,Z6823,Z1215,Z1215⟩,⟨Z2444,Z7779,Z2444,Z2444⟩,Z3708⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5396 u26 26),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1605,(R Z6988 u44 44),Z1605,Z1605⟩,(R Z2665 u123 123),Z3882⟩,⟨⟨(R u7 Z720 7),Z5535,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1977,(R Z7279 u44 44),Z1977,Z1977⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4808 u12 12) u27 27)⟩,⟨⟨Z1009,Z5797,Z1009,Z1009⟩,⟨Z2216,(R Z7518 u44 44),Z2216,Z2216⟩,Z3390,Z5018⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5316 u26 26) u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1319 94),(R Z6867 u52 52),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2489,(R Z7825 u52 52),Z2489,Z2489⟩,Z3756⟩,⟨⟨Z583,(R Z5420 u27 27),Z583,Z583⟩,⟨(R u36 Z1724 36),Z7059,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2757,Z4655⟩,⟨⟨(R u32 Z761 32),Z5560,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u71 Z2018 71),Z7326,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121),(R Z4871 u12 12)⟩,⟨⟨Z1064,Z5836,Z1064,Z1064⟩,⟨Z2275,Z7612,Z2275,Z2275⟩,Z3454,(R (R Z5079 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z5114 u20 20),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R Z1125 u118 118),Z6611,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7677,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3524⟩,⟨⟨(R u71 Z363 71),(R Z5364 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1476 94),Z6895,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3823⟩,⟨⟨Z635,(R Z5470 u27 27),Z635,Z635⟩,⟨(R u36 Z1825 36),Z7152,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2856,(R (R Z4767 u12 12) u20 20)⟩,⟨⟨(R (R (R Z885 u2 2) u20 20) u26 26),Z5732,(R (R (R Z885 u2 2) u20 20) u26 26),(R (R (R Z885 u2 2) u20 20) u26 26)⟩,⟨Z2076,Z7417,Z2076,Z2076⟩,Z3257,(R Z4918 u20 20)⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z5171 u20 20),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u71 Z1167 71),Z6764,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2429,(R Z7719 u44 44),Z2429,Z2429⟩,Z3645⟩,⟨⟨(R (R (R Z464 u2 2) u12 12) u26 26),(R Z5382 u26 26),(R (R (R Z464 u2 2) u12 12) u26 26),(R (R (R Z464 u2 2) u12 12) u26 26)⟩,⟨(R Z1579 u27 27),Z6938,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2643,Z3864⟩,⟨⟨Z679,(R Z5490 u27 27),Z679,Z679⟩,⟨Z1925,(R Z7211 u44 44),Z1925,Z1925⟩,Z2876,(R (R Z4793 u12 12) u26 26)⟩,⟨⟨Z948,Z5779,Z948,Z948⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7474,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3353,(R Z4960 u27 27)⟩⟩,⟨⟨⟨Z289,Z5224,Z289,Z289⟩,⟨Z1227,Z6834,Z1227,Z1227⟩,⟨Z2450,(R Z7787 u44 44),Z2450,Z2450⟩,Z3715⟩,⟨⟨Z529,(R Z5400 u26 26),Z529,Z529⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7005 u44 44),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2705,Z4235⟩,⟨⟨(R u71 Z733 71),Z5539,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1987 7),(R Z7289 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2938 57),(R Z4818 u12 12)⟩,⟨⟨(R Z1018 u92 92),Z5808,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2222,(R Z7535 u44 44),Z2222,Z2222⟩,Z3422,Z5048⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5320 u26 26) u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z6873,Z1379,Z1379⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7837 u44 44),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3760⟩,⟨⟨(R Z593 u92 92),(R Z5425 u27 27),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u66 Z1756 66),(R Z7064 u44 44),(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4733 u12 12) u20 20)⟩,⟨⟨Z788,Z5566,Z788,Z788⟩,⟨(R u71 Z2023 71),Z7344,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u60 (R u57 Z3021 57) 60),(R Z4878 u12 12)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z5863,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z2291 u124 124),Z7620,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3470,(R (R Z5083 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5142 u20 20),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u7 Z1137 7),(R Z6675 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2401,Z7697,Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u71 Z367 71),(R Z5368 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,(R Z6899 u52 52),Z1487,Z1487⟩,(R (R Z2607 u118 118) u122 122),Z3829⟩,⟨⟨(R Z649 u69 69),(R Z5475 u27 27),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1871,(R Z7163 u44 44),Z1871,Z1871⟩,Z2860,(R Z4774 u12 12)⟩,⟨⟨Z903,Z5744,Z903,Z903⟩,⟨(R Z2081 u100 100),Z7438,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3261 u125 125) u128 128),(R Z4942 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5189 u20 20),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z6785,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2433,(R Z7727 u44 44),Z2433,Z2433⟩,Z3653⟩,⟨⟨(R u66 Z481 66),(R Z5386 u26 26),(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1594,Z6953,Z1594,Z1594⟩,Z2651,Z3874⟩,⟨⟨(R Z700 u110 110),(R Z5498 u27 27),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7242,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4798 u12 12) u26 26)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5785,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7478,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3373,Z4969⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5276,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1232 u96 96),Z6850,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2454,(R Z7799 u44 44),Z2454,Z2454⟩,Z3722⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5405 u26 26),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u1 Z1672 1),Z7024,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2717 u100 100) u124 124),(R Z4297 u26 26)⟩,⟨⟨(R u71 Z742 71),Z5545,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),Z7298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2942 57),(R Z4849 u12 12)⟩,⟨⟨Z1023,Z5820,Z1023,Z1023⟩,⟨Z2233,Z7556,Z2233,Z2233⟩,Z3428,(R (R Z5058 u20 20) u27 27)⟩⟩,⟨⟨⟨Z334,(R (R Z5324 u26 26) u27 27),Z334,Z334⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z6879 u44 44) u52 52),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u57 Z2509 57),(R Z7846 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R Z597 u92 92),(R Z5454 u27 27),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1765,Z7076,Z1765,Z1765⟩,Z2826,(R Z4742 u12 12)⟩,⟨⟨Z799,Z5576,Z799,Z799⟩,⟨(R u36 Z2041 36),(R Z7366 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u60 (R (R (R Z3092 u44 44) u52 52) u58 58) 60) u64 64),(R Z4883 u12 12)⟩,⟨⟨Z1079,Z6007,Z1079,Z1079⟩,⟨Z2295,Z7637,Z2295,Z2295⟩,Z3489,(R (R Z5088 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z5151 u20 20),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u7 Z1145 7),Z6716,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2405,Z7707,Z2405,Z2405⟩,Z3594⟩,⟨⟨Z386,(R Z5373 u26 26),Z386,Z386⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6913 u44 44),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2613,Z3839⟩,⟨⟨Z653,(R Z5480 u27 27),Z653,Z653⟩,⟨Z1899,Z7173,Z1899,Z1899⟩,Z2865,(R Z4778 u12 12)⟩,⟨⟨(R u66 Z909 66),Z5753,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R u57 Z2089 57),(R Z7457 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321,(R Z4946 u26 26)⟩⟩,⟨⟨⟨Z247,(R Z5202 u26 26),Z247,Z247⟩,⟨(R u32 Z1197 32),(R Z6789 u44 44),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2438,(R Z7772 u44 44),Z2438,Z2438⟩,Z3675⟩,⟨⟨(R Z489 u73 73),(R Z5391 u26 26),(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R Z1600 u96 96),Z6976,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2660 u123 123),Z3878⟩,⟨⟨(R u7 Z713 7),(R Z5503 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7262,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2911,(R (R Z4804 u12 12) u27 27)⟩,⟨⟨Z1000,Z5791,Z1000,Z1000⟩,⟨Z2207,Z7506,Z2207,Z2207⟩,Z3384,Z5007⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5298,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),(R Z6859 u44 44),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7810 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z576,(R Z5411 u26 26),Z576,Z576⟩,⟨(R u36 Z1714 36),(R (R Z7032 u44 44) u52 52),(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R Z2740 u54 54),Z4535⟩,⟨⟨(R u71 Z749 71),Z5550,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2010 71),(R Z7303 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57),(R Z4861 u12 12)⟩,⟨⟨Z1046,Z5829,Z1046,Z1046⟩,⟨(R Z2240 u123 123),Z7597,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3445,(R (R (R Z5073 u20 20) u26 26) u27 27)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5332 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,Z6886,Z1447,Z1447⟩,(R u121 Z2538 121),Z3789⟩,⟨⟨Z605,(R Z5460 u27 27),Z605,Z605⟩,⟨Z1808,Z7112,Z1808,Z1808⟩,Z2848,(R Z4750 u12 12)⟩,⟨⟨(R Z808 u96 96),Z5583,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2050,(R Z7384 u44 44),Z2050,Z2050⟩,(R u62 (R u57 Z3131 57) 62),(R Z4889 u12 12)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6095 u52 52),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2318 u46 46),Z7654,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3501,(R (R Z5095 u20 20) u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25590 ok25590)
