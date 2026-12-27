import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s42467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 7305793449980110340134) (lf 57349)) (node (lf 53328528777233) (lf 13690830888) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926223028256) (lf 1008906378532012084) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288929) (lf 7010510420318724866056) (lf 6510288929) (lf 6510288929))) (node (node (lf 9740205152083120300038) (lf 3473785) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727649128485) (lf 116561923440716) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 100064014434358) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 7305604284502109274124) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 1138814) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 85770363273244) (lf 16040452267) (lf 16040452267)) (node (lf 647241) (lf 981890280339488832) (lf 647241) (lf 647241)) (node (lf 1153058410315186360) (lf 7305631310497920057364) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 981884780365135883) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 1008918473160097832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 5903588682303826657288) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7453232287984164061210) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335429) (lf 3244363) (lf 882806693846089776) (lf 1335429)) (node (lf 1008911880453079196) (lf 126455380754476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695665) (lf 981890277923356724) (lf 141300197695665) (lf 141300197695665)) (node (lf 15637979301) (lf 855785093397463048) (lf 15637979301) (lf 15637979301))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 136354475212896) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 1008906380545622070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315726385) (lf 8560027917512914272268) (lf 7315726385) (lf 7315726385))) (node (node (lf 1204243) (lf 85770362912779) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 837764092583575592) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 136347898544200) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544365527102) (lf 6494019607249497178132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888187405) (lf 981890277923356683) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 1035922479140732972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002650) (lf 7010429355525432049672) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178789) (lf 7305649331493499338784) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 7969903263730184568880) (lf 2483101701)) (node (lf 1351717) (lf 12214403126) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 8560172030501967134728) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7526974222789667537028) (lf 327691) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 837755296490618908) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315497029) (lf 7822338323837052616762) (lf 7315497029) (lf 7315497029)) (node (lf 2023635) (lf 7453277316283856453644) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 8456044555) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 126450682724392) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023))) (node (node (lf 6936696433977169445004) (lf 981901276059746388) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559213) (lf 864785691287486508) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 7305586267904576503816) (lf 15101305051) (lf 15101305051)) (node (lf 3375405) (lf 828753601907441700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 1071975470918910040) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 12483280954) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295867589) (lf 8264979114614571089974) (lf 14295867589) (lf 14295867589)) (node (lf 66527500754985) (lf 828743704692031500) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187975) (lf 14228185172) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 7084387479601361141788) (lf 3288719403) (lf 3288719403)) (node (lf 778319) (lf 918839882200711232) (lf 778319) (lf 778319)) (node (lf 16712130743) (lf 8781695091172493295628) (lf 16712130743) (lf 16712130743))) (node (node (lf 1252030384766599174) (lf 100059182432267) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015777091763) (lf 1008908577555300392) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577667271) (lf 666609718919331852) (lf 16577667271) (lf 16577667271)) (node (lf 3162383) (lf 7305793441184017317910) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 100066027552796) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 918828890439909420) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451359) (lf 7231844327605877866504) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424567) (lf 7305676356389798494246) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 8191246172719034187814) (lf 548869)) (node (lf 10625756950164884652048) (lf 15435874344) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421873) (lf 864793387331960884) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490649) (lf 8560036922513145774088) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9195012228) (lf 3219847) (lf 9195012228) (lf 9195012228)) (node (lf 10920940892388331929608) (lf 136353133035596) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 48933166964745) (lf 9150503894947532996662) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735119) (lf 6125039685380314759180) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473609) (lf 837755301658050588) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 918820094346887196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794701) (lf 1116998269160849472) (lf 794701) (lf 794701)) (node (lf 1007707) (lf 6272631656766815633428) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 864793387331960843) (lf 120407194820755) (lf 120407194820755)) (node (lf 12886417590) (lf 1035944469373550632) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 6493884492663606050824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 7969786158045244817434) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3178833) (lf 999900284157935664) (lf 1335431)) (node (lf 1335331) (lf 12482723892) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 105561572507700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1605796) (lf 972878683709308936) (lf 1605796) (lf 1605796))) (node (node (lf 81000834017446539126980612) (lf 94567060045835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 16644030584) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 7527136375461634375738) (lf 13893214411) (lf 13893214411)) (node (lf 974965) (lf 7453232280287582666764) (lf 974965) (lf 974965))) (node (node (lf 5570224147) (lf 102258474024971) (lf 5570224147) (lf 5570224147)) (node (lf 97318457409680) (lf 981879282806915112) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 9150539935839179931724) (lf 1728707) (lf 1728707)) (node (lf 141303889002688) (lf 7969786154746709934100) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1279039888305586188) (lf 112155286896647) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276715) (lf 819749695013699628) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 7969660047360073564168) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211559) (lf 7305676353091263610912) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 909831590682116158) (lf 4630618117)) (node (lf 11611185315) (lf 123157516910646) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1117012562409111604) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 8560181037701221892104) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 425991) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 954848888547082268) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 918836587021303866) (lf 121509793849541) (lf 121509793849541)) (node (lf 991349) (lf 891813890684928012) (lf 991349) (lf 991349))) (node (node (lf 10182981046450943836164) (lf 864785690750451723) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 864791188308672552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510330671253) (lf 9150593986731289870426) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 8560181044298291658772) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 1117009263874179083) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 5903651732698609958920) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 828755800930730020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3342703) (lf 8560181067388035842110) (lf 188423)) (node (lf 819750800901554310) (lf 119859653066816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 864791188845625398) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 7453151215494289850380) (lf 7047028777) (lf 7047028777))) (node (node (lf 1302667) (lf 14630838362) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 8264979100320919928860) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 105561572573248) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 6125012668180596998164) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 4832264203) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 981890277923356712) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005335) (lf 855771897982861344) (lf 14967005335) (lf 14967005335)) (node (lf 3293455) (lf 8560262110191096102934) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 112160655638556) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 954857687458938924) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932668928030) (lf 8191075019440519381000) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440955) (lf 7969786164642314584102) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7305703380186586021930) (lf 548875)) (node (lf 106113677910173) (lf 100067101294636) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744825) (lf 981886979388424244) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441441) (lf 8560054936911655288840) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 126458065109076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4899512329) (lf 8486457137089800208438) (lf 4899512329) (lf 4899512329)) (node (lf 16040911023) (lf 7231844329804901122060) (lf 16040911023) (lf 16040911023))) (node (node (lf 401425) (lf 85770967253020) (lf 401425) (lf 401425)) (node (lf 3288719401) (lf 8265123215508996046876) (lf 3288719401) (lf 3288719401)) (node (lf 12396644405983100600336) (lf 112158642372680) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2105565) (lf 7305649324896429572116) (lf 2105565) (lf 2105565))) (node (node (lf 8043492070650799079562) (lf 954865381221548043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136352328261814) (lf 1117015860944044072) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272277) (lf 8559919828922833928200) (lf 15101272277) (lf 15101272277)) (node (lf 3440925) (lf 972878684917268506) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3342673) (lf 7305766433879904206896) (lf 1597579)) (node (lf 3422871587) (lf 14227767348) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 136347495497780) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 7305766411889671651336) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 123154362793995) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 981870486713860124) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698537163) (lf 8486367067296275890234) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 828755799320117260) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 116553870016523) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 100059182432296) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 981896877409255500) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 882806691967041556) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 136348502523976) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 8264961094718503436332) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 5682272789415183171592) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 891813892027105312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 891820490707484740) (lf 9463472261)) (node (lf 30239321546787) (lf 105565599039546) (lf 30239321546787) (lf 30239321546787)) (node (lf 46734143692867) (lf 123153758814260) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365787996326) (lf 8560289124092278980616) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 647185) (lf 12482723851) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 6863008536317934354460) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960038027460) (lf 954865384040333370) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523817079) (lf 7969849200743446724620) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 954857684640038919) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1117015861346893920) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293449) (lf 7969687076654419230742) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 119855223881739) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 1008900880974020652) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 7453178234893030866952) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 7969786163542802956324) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3482023) (lf 8560199085085080240196) (lf 1237127)) (node (lf 8486322024707295297670) (lf 12885934144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8265006136212335362102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040681643) (lf 8781316788803793485836) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 15033171979) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 918839885556187200) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988130267224) (lf 7305604288900155785236) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1269787) (lf 119856096297012) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 112155286896680) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 101166881873968) (lf 16577716375) (lf 16577716375)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 126454307012636) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327662) (lf 1008900882987483180) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321375) (lf 6493992579054663139336) (lf 15101321375) (lf 15101321375)) (node (lf 3162431) (lf 891813892429758502) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 999900283755282474) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 112161729380396) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 102263037575220) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564941984) (lf 7305703361494888349704) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973286921) (lf 9150566945342316298294) (lf 5973286921) (lf 5973286921)) (node (lf 7449976881) (lf 6125057699778824273932) (lf 7449976881) (lf 7449976881))) (node (node (lf 10805715081) (lf 981870486713761803) (lf 10805715081) (lf 10805715081)) (node (lf 4362477613) (lf 1008892086894460956) (lf 4362477613) (lf 4362477613)) (node (lf 5704933395) (lf 1008926169741606984) (lf 5704933395) (lf 5704933395)) (node (lf 69826438225983) (lf 7231871355800711905300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 105562176553024) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909034) (lf 94562832252972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354476007636) (lf 6051198663690790535176) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211553) (lf 7453376403172240179226) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7453376415266868084784) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 16643981364) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 1008918473160097844) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 7305793433487435923464) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479093893) (lf 10470088732) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 7822194192156302082076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5167996997) (lf 954865381221662778) (lf 5167996997) (lf 5167996997)) (node (lf 811091) (lf 8191120057635816423436) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 126453166161960) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 112155286732840) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1117004866230616140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326211) (lf 999900282278887444) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 981896874993221643) (lf 103914654638229) (lf 103914654638229)) (node (lf 855786745484361882) (lf 7822257251347178405932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 6272568599774962565128) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 999907981276201030) (lf 10000375941)) (node (lf 56628540203047) (lf 119859250413626) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918762827780) (lf 837769591081353270) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8121032807) (lf 6051198665889813790732) (lf 8121032807) (lf 8121032807))) (node (node (lf 647199) (lf 1105992) (lf 647199) (lf 647199)) (node (lf 846773498580123788) (lf 8043600157037493141532) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120960037978252) (lf 9150593969139103825978) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523800631) (lf 8560181039900245147660) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747780) (lf 1008900880973791243) (lf 116558702747780) (lf 116558702747780)) (node (lf 65425170161687) (lf 102259413696552) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564352151) (lf 675614719150833672) (lf 14564352151) (lf 14564352151)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 136347898544139) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 8043699245025388494892) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 6051252706886319079432) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 972878685588357156) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 8560262136579375169606) (lf 40134926016521)) (node (lf 26940786663433) (lf 15033172040) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777987) (lf 918834384642572342) (lf 15503777987) (lf 15503777987)) (node (lf 1654954) (lf 6125012663782550487052) (lf 1654954) (lf 1654954))) (node (node (lf 1695919) (lf 16643981323) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 9150539929242110165056) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 6493974571253223391252) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85231410240267290920763402) (lf 837769590141796363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 136347495497768) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621060246) (lf 118759604838488) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211543) (lf 7305649328194964455450) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 426024) (lf 1318945) (lf 1318945)) (node (lf 860289795624386718) (lf 100060390408244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1044936279760633894) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 7969876236634862157862) (lf 90117)) (node (lf 53330676293661) (lf 14227767336) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 1035927976698888244) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315872) (lf 7231871349203642138632) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112224777) (lf 119860458373196) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973286983) (lf 7822338321638029361206) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 774704900767711243) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 7822338307344378200092) (lf 12819226791) (lf 12819226791)) (node (lf 794703) (lf 9150593972437638709312) (lf 794703) (lf 794703)) (node (lf 1153058410315055288) (lf 7969714097152671875092) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102814874558611) (lf 1008906378532012043) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 1117004865827602472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 7305676349792728727578) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3342667) (lf 891813893100847152) (lf 1597573)) (node (lf 8265006124671624773776) (lf 136350985551916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695649) (lf 1008911876090232884) (lf 141300197695649) (lf 141300197695649)) (node (lf 1900740) (lf 882806691161735176) (lf 1900740) (lf 1900740))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758563) (lf 15033417824) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 1035927978309894198) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 892977) (lf 6272640659568023879692) (lf 892977) (lf 892977))) (node (node (lf 1543675923) (lf 94560953106443) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 94562832187432) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 8043735291414593568844) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 828755799856988180) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635348) (lf 1008911876090232843) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 94566456131628) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696389844702937114) (lf 7231790284410349322248) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195173) (lf 828753601639006240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 8560262124484747264048) (lf 4630585349)) (node (lf 29140078370853) (lf 112162400469046) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 1035944469373550644) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 7453376393276635529224) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046280383705464964) (lf 1138728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 864776894657495068) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167947789) (lf 8043699252721969889338) (lf 5167947789) (lf 5167947789)) (node (lf 2023603) (lf 7969786150348663422988) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 94561490010123) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 136347495333928) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1008922873220038740) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 8117288054694580748428) (lf 981901273039798283) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 7527136367765052981292) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 7453160220494521352200) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 7305793463174249873470) (lf 13221798021)) (node (lf 100617059360931) (lf 12885491776) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758931077) (lf 8486340043499488362550) (lf 13758931077) (lf 13758931077)) (node (lf 57731273269289) (lf 7010429357724455305228) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302673) (lf 14227767307) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 7527109337371195686940) (lf 3288719399) (lf 3288719399)) (node (lf 909391) (lf 954868679756546112) (lf 909391) (lf 909391)) (node (lf 2023655) (lf 828744804740546580) (lf 2023655) (lf 2023655))) (node (node (lf 1252030385236402182) (lf 102258474123275) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 101717107957927) (lf 102263037575208) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564253847) (lf 101164466003980) (lf 14564253847) (lf 14564253847)) (node (lf 3211535) (lf 7453376400973216923670) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 102265050841116) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405487) (lf 8043735273822407524396) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913288357932669026382) (lf 7305631303900850290696) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3522871) (lf 828759099599880230) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 8560181054193896308774) (lf 155655)) (node (lf 87046201075363972919820304) (lf 16643981352) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421857) (lf 102259413696564) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025179297) (lf 6494019600652427411464) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9664798854) (lf 3375485) (lf 9664798854) (lf 9664798854)) (node (lf 10920940892388331913224) (lf 13691240524) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57729259986953) (lf 918834387998048310) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735087) (lf 6272613637970259607564) (lf 8523735087) (lf 8523735087))) (node (node (lf 139273) (lf 837755296490422283) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 794697) (lf 954875276826345544) (lf 794697) (lf 794697)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 102263641669690) (lf 120409073901723) (lf 120409073901723)) (node (lf 136352328261814) (lf 116556688949288) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549291054346960968) (lf 828739306377019400) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326235) (lf 855785094605422618) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1044936280431722544) (lf 1597575)) (node (lf 2617548835) (lf 12885426228) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 112155286896692) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15570862244) (lf 999900281473581064) (lf 15570862244) (lf 15570862244))) (node (node (lf 81000834017453136398098442) (lf 100064618266635) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 837755296490520604) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 7822284280641524072506) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 8560036924712169029644) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 105557411561483) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1008900880973791272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 954875279644983372) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 8560081965106489327636) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 119852807815179) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 7527091331768779194412) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 8191020976244990836744) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227943) (lf 828759099197227040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 972881985465417790) (lf 2483200005)) (node (lf 11611185285) (lf 126456051843126) (lf 11611185285) (lf 11611185285)) (node (lf 945866985711370435) (lf 119855223881780) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407143297191) (lf 7969903241739952013320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139271) (lf 1105972) (lf 139271) (lf 139271)) (node (lf 103915460059277) (lf 981870486713958428) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 8043735281518988918842) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 909828289194442764) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 94567328710700) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703188) (lf 100060390408232) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990910679573217476) (lf 9150621008329054142554) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211529) (lf 7969903248337021779988) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615890572) (lf 116556688949259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 828747002958528520) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 7969759141945038684196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3408241) (lf 7969885260326791331908) (lf 319495)) (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56629748359235) (lf 7527136373262611120182) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500509225) (lf 7969660049559096819724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 14630469643) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 9150422815860589019164) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7822338327135587500096) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 828747003763834900) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159251) (lf 112155286732811) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161600663) (lf 101166076616740) (lf 14161600663) (lf 14161600663)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 8265123224305089069100) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 8560009900915381501960) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 8560081975002093977638) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7969786166841337839658) (lf 286739)) (node (lf 123705863954589) (lf 102266124582956) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 1008908577555300404) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564942040) (lf 828759097586614280) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 10994520702001000833034) (lf 136353669906516) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 7305631306099873546252) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 918820090991050763) (lf 9731940489) (lf 9731940489)) (node (lf 4362477615) (lf 9150566931048665137180) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 981901273039798344) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 6494001592850987663380) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539944263818) (lf 981886979388424203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16644571321) (lf 123153758814248) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 5534689829625983565832) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 7969849208440028119066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3375445) (lf 8560145030894435418160) (lf 1335443)) (node (lf 11208532131) (lf 14630469684) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8456306740) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7969849198544423469064) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 136348502523915) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403915789) (lf 1008892084880736284) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 9150449853951027707962) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 7305676342096147333132) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 119852807553035) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 102258474123304) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8486511192379956658252) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 9060728904) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 819749698637578284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 5903633718300100444168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 909828290536620064) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3244383) (lf 909834889216999492) (lf 10000343173)) (node (lf 30239724216359) (lf 12482838586) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 126452293746740) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108013067185733798) (lf 5534689831825006821388) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 253963) (lf 12885426183) (lf 253963) (lf 253963)) (node (lf 103915460010125) (lf 7084369465202851627036) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713499443340) (lf 8265123232001670463546) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747794) (lf 954857684640038923) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307680295) (lf 1116992771199516712) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 666607519493423112) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3326217) (lf 7305631311597431685142) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 1116987273641525292) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832738461) (lf 7969687068957837836296) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 8560081973902582349860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3359091) (lf 8560262135479863541828) (lf 1368199)) (node (lf 26940786663461) (lf 13690830920) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736546106405347334) (lf 8486367065097252634678) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1949898) (lf 6272568601973985820684) (lf 1949898) (lf 1949898))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 7822284264148849655836) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 8043735284817523802176) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 7969687075554907602964) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738724379) (lf 136347495333899) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 116553870278696) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577519767) (lf 101166881923120) (lf 16577519767) (lf 16577519767)) (node (lf 3277077) (lf 7231844337501482516506) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 136349911810076) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327646) (lf 1035922480751755308) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967070927) (lf 828752500516749320) (lf 14967070927) (lf 14967070927)) (node (lf 3244351) (lf 909828290939273254) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7453376411968333201450) (lf 1106053)) (node (lf 123708011454621) (lf 116559775957036) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 105557948629044) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564909216) (lf 7969786148149640167432) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 136354072559706) (lf 11611234467) (lf 11611234467)) (node (lf 7047028745) (lf 981884782781349942) (lf 7047028745) (lf 7047028745)) (node (lf 909417) (lf 6272631652368769122316) (lf 909417) (lf 909417))) (node (node (lf 11879456905) (lf 1008892087498440732) (lf 11879456905) (lf 11879456905)) (node (lf 4362477609) (lf 1035913684658733084) (lf 4362477609) (lf 4362477609)) (node (lf 6107586627) (lf 119855223881800) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529118) (lf 7305658332095684329492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888236565) (lf 918839882200645643) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909018) (lf 918828887084269612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 7969885237237047148570) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3539285) (lf 7969885249331675054128) (lf 1089541)) (node (lf 12013854883) (lf 1032244) (lf 12013854883) (lf 12013854883)) (node (lf 6644359235) (lf 1117004865827602484) (lf 6644359235) (lf 6644359235)) (node (lf 135805726957799) (lf 7453367386077380771848) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552835717) (lf 10469212171) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 8043555121041219354652) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5167996941) (lf 981886979388538938) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 8560054939110678544396) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 136348502523944) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 116553870114856) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 9150566961834990714964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3350935) (lf 1044936278552674324) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 1117004866834595916) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559227) (lf 8043618180232095678508) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 6493929528659879837704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244331) (lf 7969885240535582031904) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 1044943977549987910) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 123157785346106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289283) (lf 7527109351664846848054) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274569) (lf 6124985642184786214924) (lf 7047274569) (lf 7047274569))) (node (node (lf 647215) (lf 1138760) (lf 647215) (lf 647215)) (node (lf 846771849111306380) (lf 8264961085922410414108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 1008908579568877626) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 8781541968785162420236) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 918836583665713192) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967054535) (lf 101164197568520) (lf 14967054535) (lf 14967054535)) (node (lf 3260685) (lf 7305703369191469744150) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 8265060173910305767468) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701903) (lf 6125039683181291503624) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522869) (lf 7305766427282834440228) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 8560289158177139441734) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 15435874376) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035941177349128326) (lf 954863182198407222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973564586) (lf 828747003226963980) (lf 15973564586) (lf 15973564586))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 864776898818342940) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 954868682575216704) (lf 16040845519) (lf 16040845519)) (node (lf 141303956054201) (lf 828750302298767380) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590831888008332066826) (lf 100064618414134) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 8456306728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 5460866824533992112136) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3227927) (lf 7453223280784909303834) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 12482723880) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 918834384642424884) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 8560027915313891016712) (lf 6510338137) (lf 6510338137)) (node (lf 3375425) (lf 1071957877524906022) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 7453376409769309945894) (lf 155653)) (node (lf 53330676293649) (lf 14630469672) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926222913568) (lf 1116992771199516724) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212121) (lf 7305658325498614562824) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 79174032212100) (lf 3539321) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128457) (lf 123158993305676) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028807) (lf 8043699250522946633782) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 7969687071156861091852) (lf 8523735143) (lf 8523735143))) (node (node (lf 139277) (lf 819740897712504839) (lf 139277) (lf 139277)) (node (lf 16040452263) (lf 8043699236229295472668) (lf 16040452263) (lf 16040452263)) (node (lf 6510190665) (lf 1008911878103760960) (lf 6510190665) (lf 6510190665)) (node (lf 1121531562716496056) (lf 8560009907512451268628) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407060603027) (lf 1116992771199516683) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 112158642372648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 6124949611188743929864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 828759098794573850) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3457357) (lf 909828291610361904) (lf 1138823)) (node (lf 1008911880453079184) (lf 11543756844) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197630113) (lf 1035933474257109044) (lf 141300197630113) (lf 141300197630113)) (node (lf 1900708) (lf 891813890416492552) (lf 1900708) (lf 1900708))) (node (node (lf 80999653353768227677749252) (lf 1105931) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 1116992771602710582) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 860209) (lf 828753600296828940) (lf 860209) (lf 860209))) (node (node (lf 1812111379) (lf 3489988619) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 918828887084204072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 828759098391920660) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305635340) (lf 1116998268757737483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 6863008545114027376684) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 7305577260705321746440) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227941) (lf 7305658338692754096160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8781623053369664536624) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 116560447045686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1117009263874179124) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7969885227341442498568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046286980976582794) (lf 11543830572) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 85766739230748) (lf 97318390292621) (lf 97318390292621)) (node (lf 7315496973) (lf 8265060181606887161914) (lf 7315496973) (lf 7315496973)) (node (lf 1728691) (lf 855785093665898508) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 819749693805658123) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 8456142888) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237829) (lf 1117009264277127252) (lf 121510599237829) (lf 121510599237829)) (node (lf 3547567) (lf 7969876226739257507860) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 981901276328181844) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 7822284272944942678060) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 7969669054559328321544) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 7969741127546529169444) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3457383) (lf 7453376422963449479230) (lf 1105927)) (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295801989) (lf 9150422830154240180278) (lf 14295801989) (lf 14295801989)) (node (lf 8121032777) (lf 7231790286609372577804) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433745) (lf 14228217940) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 7822257242551085383708) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1008911876090298432) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 7969669061156398088212) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 105557411659787) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 105557948629032) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667223) (lf 792714906532446228) (lf 16577667223) (lf 16577667223)) (node (lf 3244303) (lf 7969885235038023893014) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 105563585773596) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 8265096202707324796972) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 7453205256490795139080) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 7010555472807673069606) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8560262118987189125158) (lf 155659)) (node (lf 10625756967207516225552) (lf 1032232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 918836583665713204) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 828755799051681800) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9664798852) (lf 3391869) (lf 9664798852) (lf 9664798852)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 8043735279319965663286) (lf 5973286981) (lf 5973286981)) (node (lf 13503584176538181550126) (lf 828750301761896460) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288604689) (lf 837755301926486044) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365801) (lf 9150539909450900865052) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510157841) (lf 981896874993221704) (lf 6510157841) (lf 6510157841)) (node (lf 1007725) (lf 828752501322055700) (lf 1007725) (lf 1007725))) (node (node (lf 120409073868947) (lf 918836583665713163) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261814) (lf 1117012562409111592) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248956297300) (lf 7305541231908302716936) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3375389) (lf 891813891624452122) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1071957878195994672) (lf 1204363)) (node (lf 2885984291) (lf 589876) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933327044768) (lf 116553870278708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 1044936277747367944) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 105562176487435) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 85766739132444) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 8043645209526441345082) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 8781397853597086302220) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 9328721960) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 1116987273641295912) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 8265123241897275113548) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 8781442893991406600212) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 123151745351687) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 7822239236948668891180) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 8559955857719852957704) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 7305703374689027883040) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 1044939579503476798) (lf 4630683653)) (node (lf 94569074278532) (lf 136351656640566) (lf 94569074278532) (lf 94569074278532)) (node (lf 1613893) (lf 1035951066443415604) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 8560199052099731406856) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 1138740) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 1116978477548339228) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 8265096210403906191418) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 972878683977744396) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 918828891043889196) (lf 117108525670533) (lf 117108525670533)) (node (lf 11363716796102272647188) (lf 954863182198259752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 990910679573217428) (lf 1117012562812010586) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3227913) (lf 8781623037976501747732) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1117012562409111563) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 864785694911365164) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 7231817306008113594376) (lf 15101304989) (lf 15101304989)) (node (lf 3260721) (lf 828759099465662500) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3441009) (lf 8191246189211708604484) (lf 581639)) (node (lf 1035927981061849222) (lf 126456722931776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630151028807) (lf 7822284278442500816950) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016103) (lf 8191020978444014092300) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 14630871130) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 837755301054070812) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8265060184905422045248) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 7010456383720266088468) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282224791) (lf 116553870114827) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716423) (lf 101166210785318) (lf 16577716423) (lf 16577716423)) (node (lf 3178773) (lf 6125039693076896153626) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 9150566939844758159404) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 6125057697579801018376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 855785095410728998) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 909828291207708714) (lf 548883)) (node (lf 123708011454623) (lf 105564659515436) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 1035930175722176564) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976714764448) (lf 7010555456314998652936) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 14228111444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259970569) (lf 954863185017077814) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 7453205258689818394636) (lf 7449976937) (lf 7449976937))) (node (node (lf 10805715085) (lf 954848891969896476) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 8486511165991677591580) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1008922871206674504) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 828753600833699860) (lf 1810621) (lf 1810621))) (node (node (lf 8043618171440365453450) (lf 1116994970222805003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 136347898544168) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 5682263782215928414216) (lf 16711950553) (lf 16711950553)) (node (lf 3522845) (lf 7305793443383040573466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7305793455477668479024) (lf 1597587)) (node (lf 11476967587) (lf 15033172020) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 954875276826345524) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 8560145008904202862600) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552868493) (lf 9060728843) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068262641749675245580) (lf 774704902646890524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 864793391492759610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007699) (lf 7453250294686092181516) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 123154362794024) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 105557411659816) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 9150593979034708475980) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260675) (lf 909828289731313684) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 8456306699) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844155546) (lf 7084387488397454164012) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410684874907) (lf 6051207670890045292552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 972878685319921696) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 972885284000301124) (lf 11074084997)) (node (lf 56628003282983) (lf 112162668904506) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 136347898544180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 5682263784414951669772) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385035) (lf 12885426187) (lf 385035) (lf 385035)) (node (lf 846773498580123812) (lf 7527091322972686172188) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960038027404) (lf 9150566947541339553850) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 981879282806915083) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 100064014286888) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 666607519896076296) (lf 14967054547) (lf 14967054547)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1117015860944044043) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 94566456295468) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265136760400524181660) (lf 8191047997842755108872) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424565) (lf 855785095276511268) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3424627) (lf 8560289157077627813956) (lf 1630343)) (node (lf 22542605918217) (lf 14227767368) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 9150449851752004452406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1949866) (lf 7305586270103599759372) (lf 1949866) (lf 1949866))) (node (node (lf 1433759) (lf 15436177510) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8043645193033766928412) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8265096213702441074752) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 6051252713483388846100) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738740763) (lf 8456142859) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 123151745351720) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621060294) (lf 104465953628222) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326229) (lf 7305631313796454940698) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 10470015004) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299262110) (lf 837769590141796404) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 7010501413119470108680) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 972878685722574886) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 8560262121186212380714) (lf 1138821)) (node (lf 864779649745649808) (lf 119858310889516) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557105825) (lf 918839882200645684) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214430691488) (lf 8560081958509419560968) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 12550774955) (lf 14630764634) (lf 12550774955) (lf 12550774955)) (node (lf 57730333745161) (lf 8486511180285328752694) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944113) (lf 828752500785184780) (lf 7449944113) (lf 7449944113))) (node (node (lf 11879587985) (lf 1008892084880637963) (lf 11879587985) (lf 11879587985)) (node (lf 4362477585) (lf 1116978477951549468) (lf 4362477585) (lf 4362477585)) (node (lf 6107586579) (lf 1117015860944044104) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902529086) (lf 7969741118750436147220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236557) (lf 954868679756480523) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957843482) (lf 954857684640104492) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 6493920521460625080328) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 7969903251635556663322) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3178841) (lf 8191246178216592326704) (lf 872488965)) (node (lf 12013887651) (lf 102266795671606) (lf 12013887651) (lf 12013887651)) (node (lf 6644392003) (lf 112158642372660) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777095) (lf 7969876220142187741192) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552966797) (lf 10470121500) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 774704906270769180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 1008908577555415098) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 828759097855049740) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 136347495235595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 119852807651368) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486509076) (lf 981901275455766612) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3416479) (lf 1071957876316946452) (lf 3416479) (lf 3416479))) (node (node (lf 121506840682637) (lf 1117004865827602443) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 8264979109117012951084) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 828744803935240200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260715) (lf 8560181050895361425440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 999917876880851032) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 7822257256844736544822) (lf 13758931139) (lf 13758931139)) (node (lf 7047274537) (lf 6272559594774731063308) (lf 7047274537) (lf 7047274537))) (node (node (lf 81605370723245044590002182) (lf 13691314252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 9150404801462079504412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 647243) (lf 1035930177333149754) (lf 647243) (lf 647243)) (node (lf 16712130791) (lf 8560199054298754662412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 1116987274916986924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 954865381221548072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716441) (lf 891787500862357512) (lf 16577716441) (lf 16577716441)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 8486421102795223040044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701855) (lf 6493974564656153624584) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359031) (lf 7969885242734605287460) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 8781623067663315697738) (lf 9740205138888510980100)) (node (lf 57727112241161) (lf 16643981384) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528773) (lf 1008906378532159542) (lf 4899528773) (lf 4899528773)) (node (lf 893005) (lf 7010456379322219577356) (lf 893005) (lf 893005))) (node (node (lf 1187857) (lf 1106046) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 918820090991411228) (lf 11745452199) (lf 11745452199)) (node (lf 5302231113) (lf 8265123235300205346880) (lf 5302231113) (lf 5302231113)) (node (lf 136904835801273) (lf 7010483405318030360596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897410068490) (lf 918834384642424843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 954875276826345512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568620961942) (lf 5534653800828964536328) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293663) (lf 12885426216) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 954863182198259764) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 6494001586253917896712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 7305766428382346068006) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7969885243834116915238) (lf 286725)) (node (lf 10625612834976808796176) (lf 15033172008) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421881) (lf 100064014286900) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212065) (lf 7969741112153366380552) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 79174032212100) (lf 3187075) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940892388331929636) (lf 126457528238156) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 4899528713) (lf 8265060179407863906358) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 6051252709085342334988) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731785) (lf 819740897712504843) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 9150503880653881835548) (lf 16040583343) (lf 16040583343)) (node (lf 630857) (lf 1035933475868033088) (lf 630857) (lf 630857)) (node (lf 1040507) (lf 6125057704176870785044) (lf 1040507) (lf 1040507))) (node (node (lf 120409073885339) (lf 100064014286859) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 1008922871206674472) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 7305703371390492999706) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3490125) (lf 972878686393663536) (lf 1204359)) (node (lf 1008911880453062800) (lf 12214255668) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7121298999747529801888) (lf 1116998268757737524) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15570862244) (lf 909828288926007304) (lf 15570862244) (lf 15570862244))) (node (node (lf 81000833945388945089052676) (lf 9060024331) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 15436071014) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 864793387868880954) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657385143260479536) (lf 7305658327697637818380) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1812127763) (lf 100059182333963) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 954857684640038952) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 8486457149184428113996) (lf 1794259) (lf 1794259)) (node (lf 17248821441) (lf 7305703368091958116372) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 105561572507659) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 7084369473998944649260) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 7453151213295266594824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162407) (lf 828755800662294560) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 891817192172601406) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 119858981978166) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161600707) (lf 116556688949300) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 11543085067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 918820090991247388) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 9150503897146556252218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16510501042) (lf 882806691430170636) (lf 16510501042) (lf 16510501042))) (node (node (lf 46732801122309) (lf 837764092583575563) (lf 46732801122309) (lf 46732801122309)) (node (lf 837769598262853778) (lf 837769590141796392) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 8486511200076538052698) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 7969885233938512265236) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939724) (lf 1008922874092453972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864795044787617948) (lf 8043645201829859950636) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853149) (lf 8559964864919107715080) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3285391) (lf 7969885257028256448574) (lf 73735)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 837769594705231926) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032745) (lf 7305577262904345001996) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695889) (lf 14630469639) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8043618171436002656284) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1116998268757803072) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 6051225691885624573972) (lf 2023607) (lf 2023607))) (node (node (lf 100615985488019) (lf 9060286516) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 954868679756480552) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 101165002874900) (lf 14967005383) (lf 14967005383)) (node (lf 3260687) (lf 8560181045397803286550) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 10469572636) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372719) (lf 8486457131592242069548) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424664121374) (lf 7969714090555602108424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 7305703377987562766374) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 828759099868315690) (lf 286731)) (node (lf 10625756967207516209168) (lf 11543150636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691389089) (lf 954865381221548084) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 7305676339897124077576) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028805) (lf 8265096208204882935862) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 7010483400919983849484) (lf 16040911055) (lf 16040911055))) (node (node (lf 270353) (lf 864776894657298443) (lf 270353) (lf 270353)) (node (lf 35737416622125) (lf 954848891365916700) (lf 35737416622125) (lf 35737416622125)) (node (lf 598033) (lf 1117004865827602504) (lf 598033) (lf 598033)) (node (lf 208915397509228) (lf 7010501419716539875348) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6862900449933387776138) (lf 954865384644313146) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16644513974) (lf 119855223881768) (lf 16644513974) (lf 16644513974)) (node (lf 1549304248956297288) (lf 7969624018563054534664) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3391773) (lf 909828290133966874) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3260753) (lf 7231979457584931782704) (lf 1335435)) (node (lf 2886000675) (lf 13690830900) (lf 2886000675) (lf 2886000675)) (node (lf 9445602263833815416992) (lf 123151745351732) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 7231979435594699227144) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 86321394720901) (lf 112159246352395) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 8265006138411358617658) (lf 14698520779) (lf 14698520779)) (node (lf 1007735) (lf 6494019602851450667020) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 112159246352424) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 94566456066088) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 855785094202769428) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 123151745351691) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816351084699) (lf 8043600165833586163756) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 8781316786604770230280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 855785095008075808) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 1071961177267748926) (lf 4630814725)) (node (lf 1368103) (lf 12214845494) (lf 1368103) (lf 1368103)) (node (lf 42336097181763) (lf 1117015860944044084) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365787996358) (lf 8560262102494514708488) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 85770363109404) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 9150539925943575281722) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 7453340366678639755276) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 918828887084204043) (lf 85771907383428) (lf 85771907383428)) (node (lf 1387172460461588500) (lf 981884780365135912) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 972894631594852500) (lf 9150621011627589025888) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260681) (lf 7305604289999667413014) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 918828887084433452) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 7305604282303086018568) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3457393) (lf 8560181070686570725444) (lf 1122439)) (node (lf 1035927981531652230) (lf 136352327729216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12027628456416746422278) (lf 8043645207327418089526) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16644907238) (lf 8559955859918876213260) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 864776895194464284) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 9150503900445091135552) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 7231817312605183361044) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 819742003734659206) (lf 119852807651339) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 105561572507688) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 101166210834470) (lf 14966907031) (lf 14966907031)) (node (lf 3195157) (lf 828750302701420570) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 123155772080156) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 981879285223211052) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 882806693175001126) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 972878685991010346) (lf 548899)) (node (lf 106113677893777) (lf 11543314476) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1116994970222805044) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005191840) (lf 7231916385199915925512) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 123159932829786) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 8265123229802647207990) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 7969714092754625363980) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 954848888546885643) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 9150593952646429409308) (lf 3288703017) (lf 3288703017)) (node (lf 5704933443) (lf 116556688949320) (lf 5704933443) (lf 5704933443)) (node (lf 17181671612) (lf 7010510426915794632724) (lf 17181671612) (lf 17181671612))) (node (node (lf 8043618172539877081226) (lf 102263037575179) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 819749693805723692) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 5903624711100845686792) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 8560172040397571784730) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3424597) (lf 7969876242132420296752) (lf 1597603)) (node (lf 12013838499) (lf 15435874356) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 981896874993221684) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 8781505937789120135176) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 10469212167) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292772) (lf 7527046286976412385308) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 918836583665827898) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 7969759128750899150860) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 123151745089547) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 4832264232) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 1008918475173527628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 972878684514615316) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 954875276826345483) (lf 88521223348365) (lf 88521223348365)) (node (lf 846779546229620890) (lf 7527109346167288709164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 6124994647185017716744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162411) (lf 7305766425083811184672) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 972886383511928902) (lf 13221568645)) (node (lf 56628540153895) (lf 116560715481146) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953832472922519257092) (lf 7084387493895012302902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 5903624713299868942348) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 12886040640) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 7822239228152575868956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 981886981804605498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 7969885229540465754124) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 1008900883591462956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161703) (lf 864793387331960872) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564352199) (lf 675614718748180488) (lf 14564352199) (lf 14564352199)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 123153758814219) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 7822338316140471222316) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 8559982879317617229832) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 891813892295540772) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8191327255104513048646) (lf 1122313)) (node (lf 57727112241189) (lf 14630469704) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165251) (lf 864791192469504054) (lf 13893165251) (lf 13893165251)) (node (lf 15973564586) (lf 6051225687487578062860) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695903) (lf 16644104312) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8486457142587358347328) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185305) (lf 6125039689778361270292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738707987) (lf 837769590141796359) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322663) (lf 126450682888232) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878626533526) (lf 104465953677374) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162391) (lf 7969714100451206758426) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 11543085096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144030826654) (lf 864791188308672564) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 7305649318299359805448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309887) (lf 999900283486847014) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 855785096081817648) (lf 1204357)) (node (lf 1008894837821505680) (lf 123156845821996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115288670369) (lf 954868679756480564) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024067) (lf 8781442887394336833544) (lf 6913024067) (lf 6913024067))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 126458870415456) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (node (lf 909361) (lf 7969732107153134878732) (lf 909361) (lf 909361))) (node (node (lf 792721505079361672) (lf 1116978477548142603) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 91880723694654925561987088) (lf 94561490010152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1745107) (lf 123153758814280) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902398014) (lf 8560036929110215540756) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 981879282806980652) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002698) (lf 828743704423596040) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326241) (lf 8781623041275036631066) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 8560181059691454447664) (lf 1409359877)) (node (lf 801734203301724323) (lf 105565330604086) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 8191237149027105013768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6346382602072256233604) (lf 1105960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 819740897712701468) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551710733) (lf 102263037689914) (lf 59928551710733) (lf 59928551710733)) (node (lf 111830139851395718072385586) (lf 7305703363693911605260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 9060728872) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 123151745187880) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 8486511196778003169364) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 7969849205141493235732) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 112158642372619) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 837764097147093036) (lf 12685107357) (lf 12685107357)) (node (lf 999919527894007962) (lf 7231799291609604079624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1044953873154637912) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 136351925076026) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14295802051) (lf 8043618185729653817398) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 13690830859) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 819740902544556060) (lf 1433647) (lf 1433647)) (node (lf 647239) (lf 1116994970625966138) (lf 647239) (lf 647239)) (node (lf 2040055) (lf 8560262104693537964044) (lf 2040055) (lf 2040055))) (node (node (lf 1252017190627065862) (lf 94566456066059) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11437512784544503578646) (lf 981886979388424232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054487) (lf 666609718516678668) (lf 14967054487) (lf 14967054487)) (node (lf 3326221) (lf 7969849206241004863510) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 10469408796) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608588390430) (lf 9150503889449974857772) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451407) (lf 828750301493461000) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 828755801064947750) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 8781695132953935151192) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1032264) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 1116992771199664182) (lf 48933166964805) (lf 48933166964805)) (node (lf 892973) (lf 7231817308207136849932) (lf 892973) (lf 892973))) (node (node (lf 1140957193) (lf 1032203) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1008892084880998428) (lf 12819226795) (lf 12819226795)) (node (lf 6510207049) (lf 9150566950839874437184) (lf 6510207049) (lf 6510207049)) (node (lf 1153058410315186392) (lf 7231844334202947633172) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 102815008792731) (lf 954863182198259723) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 981896874993221672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 5682227753418909384712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293463) (lf 7305658335394219212826) (lf 3293463) (lf 3293463))) (node (node (lf 35736342732817) (lf 589864) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926223028272) (lf 981884780365135924) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338081) (lf 828753600028393480) (lf 6510338081) (lf 6510338081)) (node (lf 3440961) (lf 8560145025396877279270) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p42467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d343e5520d820e09e417187aea417019c021849500f948260e680e301ea1c641ef915f87f60cb23d7c067231a215c3d7825b0026001c8af518d80ce1d443bf918ca30b461412f520780ce058a3fac8670fe945a606e91690419481607180f50659480e1538324a40346243c35171803203748b8872e8f7f215c3df480d90ee20328ffc23505b1206e3fc881aa3fb103419651fb836e43ca3d3c7a701b947e602d82c923ef08d412647638ec603728fad1d7080947ce08b8324a3e346bc103517d846645f28f7c06701fe029403e91ed8e9a1d62147c397051d450e0399142a3d7025414751e9850e1ed444051c98d9247228f3c3cd07fd479644e87e7911e1f9a8f1c067020e0744103815d23c346243cd47bd90ce1ef28efc11d0659477641887f90ebd476e08b82cf0649476617b832ca337026408b82cf2335475e43e87fea3ab0bdc13451d38dda4746387887b111e22328e7c7d70f6b21c43da47438e8620e28a1c2f72285473632b91cb848218928e4c6d10dd9471e44e8847911e211a8e2c66d0c49470e36a86ed06ba09ec1ff51c186360ffa43ec87f10f91da63b480dc906b223c41a47c98d9a0cd41a547b78f6e1f2418f51258b2215323f2c3ff224a1f928dfc335069146f60f683f8a3770ce41ea839a9133226c44c912c8edf1dbc444874aa3731b2419a839b0fca226c43c86eca36f13ec2fb473b82261cea8d3c6cd234d454e03881f122a5469e19a91a68f730a4406e91710f7146d644387b6a367015404451b190ee1eaa8d7c79b0e9b21dc3a6519f80d609e48cf51ad80d2057a8d5c06902c946a608880dca34f0d2488c839aa34b226c3f251a38d9a0d2489586eca343014c861519f807e01ea3abc8890ead1c7e3a3871ea33b1b243a3912ca337016c05f519991121ee28c2d1850f5546460359190a307073c0ce80dd014e1e9e3b088870ea91cee04c8051017d1cde40d80dd0e761daa396c7a70f5e1cb439b87491032460a8cbc76501b91cce06e87610eca1cb43998749102a460e8c1807ea32b21dc40a51938bee15d28c8c22f04b9463e21b8474a31b01ec002815ca317015485d5187a30e03728c4c8770ef5461e3bd918590ee1d920b2c0dd0eca1ccc3bd81648f9f1cdc3e75183801211c23bbc8870eed459e0349166a30301a4020810722ff01ec8a5c0dd22961d228bec30300e60d9c134517b90ce1e228add15b0f4d45e60eb815ca2ef0c0c1c05175910e1e9a3c2c8890f0920464438810a2e703743b28733102a11ba8b8c8890ec545be20983f4a2db1cb48b5c797041145a68a587968327026c0c95167824e459606e87650e661dec0af51638226020a8b0c12b02dd1df63be88670f59457e0ae807b22bb1ddc8adc8870e9145663cc915791121dba8aac7370f5d454e1b4816ea2a30be408b8328a29f1ebc06e87370ed1065e04d8196a29b08bc12d41978266065a8a5c8870ec14526071914781ca0fe28a2c0730606450e1198268a283151c0aa486f8d4e1d063a0886ea27f1b4438e913da1261baa89dc023006e093289cc71d0e8f22643a3888b91161c3a84ac09b032d0fce368909487e30fcc07a83f0a26f03dc1fa47e38b9e152a3a2c7450fc5446688c87e4a26b164c381513384761b1a3a1c743110544c605984d88cbf1b4c32f86eaa25f05cc0d1512d8da24472886d10d0fc944ae43d87d3911e1f4a39fc87d0e7e1ffc1ff51298dc21c941c38702a24f435401c51258e8e1fea891c6d90e3d4486200835f223f1fec3eec89b0fb94476383871e8fab1f54200873f0ffd446e44c911991361f4287fc34b21af1c3c86b87d48e7b1cf444690fe8ddf1b24377487590ea1afa41bc87f106d2116422889b0f19445e09c86c6a22b212c42f87eca22720cc888c89b1089443e422910d913621e2885c73f0fc20d7a884c791220f21fc3ea510585fe0a9228ec5150a3a115400c8809110e1caa881c5c5095e1342880c6d907a20d7287fc67d0e1d43f600f803508cd43ee11b8235076d43e611a82c7054943de2b78567027902260378088a1eb04bc0a750af888a42ba879c12b029d43c687384851c891f2644387c8a1df0ef41db50ed81c6039c2fb50eb8dbe1c123f8c8870fe143a61e08716a1cf125c2418e48a1cb01d4371847a810b046404250e3902e4386433877ca1bf11ec86ec6410d8d436e0f485f6a1b303b40798038a1af21fc44850d5846e1b1a2bbc6e30aee01d4278847aa1a71b7c37f50d18dfa1662867c11903ca0872866c4fb01f5432e2e584d4a1931b7438250c7823243160f2821ea187046485d484f910e213a860c5cb09b1089e07080ef0445088611380e3044142fe5e583bd196542f6037811b010d42ee0378086a173047419550b7823a42d620f832ca16714444088887105142c617d8692a15f027c27884b48afb15f43608576a15b01d421f847aa1571c3c1ff888d111e1ff2854c3c50e2d429e1e190a58ba61c5a851c70f108a226c44550a184720a9284fc2b7213b1c3c3e388711125426e2e587168b4f1c242ef85a709d21c6a84cc64b2109425e36486d10e0e194c32a86570d064256376871d212721e4848c89b1131423e09d8190a11b1b2433585890de1422e36486d50ddd422629185250071421e385833907960e62842c23905fa09c2841c3190cfe0ada375c6c90dd54206283850b1a69) (q (ReplayFast.packedGroup 6 0x1c5a95ac62d0cdd4ace8d2888aa4f749ec3a452b186a20e2a957c43f08cd4aa640e876b0e92206c95452ad89320202955c4110e2d4aa603f92a7801211ba8f0c5fd041247848d652a5903a45aa951c533029143ee87d824ca54306640ab529f860e1a4a900d1ad240205ea94ed2290ed94a6e014824ca53348b40405297872a05e294ac74d00fd4a4e3088716a52313e4856528f86a20e22946c43308e14a2e0f89160a513075c09391aca50f2014387528589f203ea941c30707e94a064148510a4ff43848d6527d872a0fec1f7527b8eee057a3dbc095055208b43db5279a31246b293bc70f100a100293ac4430d8d498e0ed881ca49f01ec8ae9178a47f1be41c5523d860e0fda919c07b245b1d24914c777235948763ee87d0a42f1d1c38d521580a642ea906c22b055e091a8f7c7ad21c205728ddc6fd0cdd0e0e373837c86f70dec36183828ecb01cc3b251b980ce48f23dbc2e10f6d469e048921ca33b01ac90a518580d6461238fc7070e3d463e36a91b8a30704048c1451d8a36147286fc07521bd1cde27287368e5b01b4396518183a246022bbc5770af10a3e04a828ea27f042c91f5123812e493a878c2ef2465439e273918e91371c1c8ce4897812247ba1f9c70707e5225632b90f091270744931408780ea021a0afc1d102bd223e0e8920c911b137c9144889812248b2443c70b234d21fe38591ba90ef017c12648758e0e44fa438c707224521a624c90e680ff019c03f407b80ce01ea03ec06700f9020603380808b471c242d1459f8e12167a0bcc09302f1096e035825a8153024405440ad812202b2148c095052105ee049817a82fb024c0be447180da11c2052c0910149128e04b84a288df01b4237447580da11d2239c06d08e50986035826084bb01ac12e425f80d6097a0b0c06902c1058e034816282bb01a40ae44a1812e1282053c091014d02ae04880aa869b1b341a6434b8d9a0d2a1a7c6cd069d14e636585388a7b1b2c29e453b8d9614ea29bc6cb0a6d0d263668348852b025414a44a5812e1292376c6c90dd91c6e383871a87331c2c1cc45a58e1216922d0c7090b410e8638583a0873f1c2c1cf439d8e160e721cdc70b07351bc636486f08a6b1b2c29a471d8e0e1c72390c7070e410a4e04a829290cf21fc43a486390fe218a3f0c87f0fc11ece43f87b290bf223c44647c3911e1f0a3c7c88f0f1d1cc643b8730908321dc42047a590ee1e923b8c8770ee1207644392168e57221c3954807910e2072402c80710091fbe40387ee8fb7201c3ed4795900e1e5242ec85f10b9212e42f884a9073217c41c482790be209a3c9c85f0f2521964388864904b21c441246bf91361afa3fcc7f910d121663fc885890631fe4418480f8ff2203a42ac86710a9210e43388428f3b219c3ce472f91121cba405c88910151e8e44487a28e1f225c3874891912a1c3a446c88d0e1d21ce449870e8e73224438746bf90e61afa00cc73900311cd639a80188e631cc400c472f8e5e0062395c72b003147c6083806723e14536035914ca2f3049c0349178a4db073c93651d580e647528dfc6cd237d44d636f9134a20b027488250f580be43d287cc09d21f112d604f84b4818f026406340c38132030a84cc073213109a6039826884e301cc138426d80e609b2135c07304d509be039826e854b027415250a1813a428223dc07508f505be038816e811701bc04540c18132030205fc099017d031604c80c4a11f026c8474191813606420c7c09b031d065604d8194a4e7015c861508580e642123dbc7b7052102160388084a4e3151c2258038a3e347c403d526f83ca45860389160a4db024c092819b02f148f63008499247949ae3eb87c790e21f1a8cfc109233d49a6393909a838701c40f2816e8383070c38a81c0a4cf0b9408683fd063d499639383c1213502160288084a353009c01a847a90af07a4305821e8fef0ef41da47f38bee1ef629385bc8f131ef43c447ab90ae1fda216c7ab10ee1fca213c42d0e26109a411c7f910451e0e4438782a2db024408182af008e02923b0c10d012e46a4300916d0ec1498e091815ca4c30b6c08b832c8ecf079407d40dd81ba1d9c43388550bc9497e02a90bca4bb1d9c06e51a989ba46a28b1c05100de458a041c0290042020a90ec7a701512b8656883d115c1023602b808c8ef70bec196477390ce1dca3b2c06701ba019c3b288770ef648740ae525b87fa081a92cc0952355205606e876510ee2054912525790221d2239bc067012e1cdc913525583320872929c12703ae46aa928d1e10419493e21b84a4a30b461406e514d85d24532926c813103f222440f524b813a0bd407d524980ce03743b088870e9201fc0039214a48f107c10e524581ba1d843b2888710ee1d2440a807d001211ba921c07305ee03ea920c74b1112202c22b523f8922144291ec081247746bc106523383b2024c919523981ce48de07c8328a46b0d543d75233824e48c61aa91aaa45f03743b088871012115a916c03d015148ae073832ca44f13740338437244d48a60339227890e11c2911d22301b94896033848708e5488e3b2874d00fd1dae3b580dca4430a9c194415f80ce057a90fc0e301ea0ca290ec35104d1486e3a6882c8e67019c399521988ba18a290bc76101b948568a7825ca4270f345a3521180ce09d4020807aa41f) (ReplayFast.packedGroup 6 0x1b248e8946aa8db164430e546b8cce1bb2a34c5cd0436071a9bac6c90b0a224439c883926e9519e28a8536a8cb027c04d85c328b1239645e88cd028a2392a31c53728c30d2ca2fc7db10754c1e04c802d003a026c98381c0a8b314842de5443803a00bc126533b865a0b5a885c86f10e53cfe272933a9d1f1c2c42f4e7d9d1e39f277ec6d528b13b4679f819f1da13a3ea218efd033e3a3a7b8d10b113d39f673e8f70a8bb515c1af545b8fb63bb2a2cc35f0dde515e3a28884a8ab027c04e8678a8a70cd487f5451813e026c3de544f807a01f48f68888a43b1b5419c834b243a0d7aa26c6d506720f2c890544b8dbe1c0aa24c74110e54dfe9bf8738a88f4ecc29a54458e12217a776c8850dd939f677681a11cf9510e0cd819d1cc53a5e0cf8e96a8833cdc7c8819f1d9950fe17e823904d550f6905943ba2ba0572a1cc2f7286550de02e80c2a86b08f43635433846609aa221c4430a3e119a395c06b04561caaa18c11d083e0c92a17c63708e550b61428ff8a8570bbc0f09196a85317ec2f45427822e0b14061542583da0eb40c754238dae1c72a10c11d283f079c07d541d823a506e0f480faa833124482a541785ea0ca2a0ac2f50582504e11a82a4a8233ec4811904703ce0be420983eea81f107c20790309133226443c540d8a2a1682a00c0712801502e25d84b91cc9500ea018390a8130c6485554078d4e1d0444054038dbe079ca01532fa65e11baa01c2250b2a1c8ca0154058e461b7c2ca940387121c0aa00c0750af938de26f84871c6e11ca9ffc03d0976029a9fec05f02a94fee8bd875b014d4fe60eb812702f14fde8f680a4a7eb217444853f3821613748b252a3809a4a8a9f8c09d05fe03ea9f7c5330b151dbe24985330ede01f29f6c3ab07e14fae09181271ca91dbe3b78148a7d304e484a53e78ffa10028b2c06922c94f96091819f03ae49e43c38178a7c7018c01c442d8dca1b1a1efc2eb045e0d54130842d07bd02d619183c1016a0b629f0c2e1045a0aa414853bf89e24efa8c3c1d1230e058a9efc1ed075a0bfc1f753dd875a44129edc6b10dd54f661e4828d07614f5e2c88466865f045c0614327865e039419353d5a20e1ffa9e9c3e1067a0ec29e8c3d52116424c88e53cf8ba602f40e553cd90ba22829e5c7250e2d4f262e4854a82b304b40c7415382b2007c0a953c785fe0fda9e2c5210a9543e618090f8a7871b2c43953c18b2e4eba9dfc44508f54ef63ca81a6a7771b3443953b980ba132c9dbc44108cd4ed619987db06914ece41c8890a763176430153af8b8614842a653ad8d921c1c42f51258a3e44929d5c5210aa14ea61e6839ca74f19f439c539b8b8a1b4425785b7273619ca9d2c4610aa14e8e373857ea7431b9c1bf539f8a3e153a9cec7270c254e6e34185d70e354e6619983d106bd4e5e312862300c6110c23353958a3e15329c9c4610c514e46257931ca71f17ac2dc538d8fd2441c3e4538b853a43ba9c4c5d70b714e1e2e284af0b6d4e1634d871aa70717642d153818126025c9a5851510924dfe41b8536a6fb1af41cf537b8da21bba9bcc2ff07e94dde2e28716a6eb21f429b86b10ddd4dc69b8834aa6e712b401c53718d661bba9b7c5210b6d4db60c3936b8a4e16e29b4c3bd0e2d4d9e8eb84008427086410980faa6cb0c6415d5363828a069a9b0c3c908014d7e14e8674a6bb1c3c35786eea6b7222c19a91a5073d4d668e886eaa6af0a741d85355866a0e7a9a9d1d10ddd4d460498091040606929a7c87d0ddd4d36393871687430ce41ea83a0a69714542d251bd85fe0eb48de534980d620648ca9155232e003c12e53478132045407d5345803e09329a1c71509a14d062e285bca67f0174060533d8eae204a99dc43709164ce62388e37a4ae01fa70fce371c2a0bcc70f50e780d2439c871815ca66f1ddc3aa533585ca0ff41ee449580860424142849500fd38de17382e51c6d4cce2e681caa663010c2408471265f495c03e532d8b82172c0c8801f01814cae02880c0a65304cc0e153278be6149c2db532583d604cc0c7461b8b62423a30ac61b0e221852991c11b01194c860f5816ea63f07741aa815ca63b149c2e085eb0b6d4c6e09681e30356063a98cc1050092130c0545317831e064c09d85b6a62b079c11246478c8e1b1a989c5590d8d4a4e0de81bb25254c462e88716a61f1c8c38b4447888e1b1a986c81b08dd4c2e93a8466a613109420ec41d0e2d4c1e0aa85d1038d4c1628f854aa48f0474923515b845648448ad825aa6070e541fc53018e924bfe270881ca5fb01c40f880faa5f721dc97cc033029d4bde20c8716a5eb00f424884c300fa4bce8f680a6a48f079492352f183e605ba977c40d07dd45ae3bb916aa5bb0fd41fb83bf25b94bb617d83288ecf01c43b352eb81ea0872974c41325cf0be48ef52e58c7a19da96fc39705d61e0c8da92df00260a52971c74b25c31e8c12352df872e07640bc52dd867a0eda96dc40d05f20cb296cc3e501f54b5e0fa90cc8e6b08243ce8734a5ab180428852d3886611ba968c06308cd4b3e27d929ea59b0de41b886c6a19b0c1c86652cb8efa097a964d21b0a214b1e8d78208a58b1e0c0bd52c38dbe1b1a960c33507314afe26180a69dbb0d441f74ed59daa18cc76e52bd86921f4c3fe83fea577180410452b9a35a438439a52b785a6))) (q (ReplayFast.packedGroup 6 0x140445648b580de01d4a928e191aba24fc49d869f07e522ce03a806f112a50042418e4f08fa137c71e95a50c4237e4ad3807300de381c11580711b8a03c407780650e4e1c8c30695251bce386c0e8810f05c609cc4568e3307ee0d4412d91b1232e22cc45a869f10e922b617181d100ca0d541fe825b115a453aad5c899239156a6ad295a78c3a1c5c013801b0372053aad2c02b00361524ad1c5cb08cd568603a806f1c4a120c714559f9b9e56761de818e88db0b8c11582af234e02a4236875923620972acbc3c5029d542e139950aab2b147c9e4557f8bd60642ab6c0f100de00a415382a52ada360c1548d86aaf3516ca3e556d85560abc6f7554b854a19e2a8ec0f101c20ca2a3fc187067a0eca95ac35b1e22554a83cd47f0f913f762438fb89e93151ca9e4f118b2254f26d5c3c512ad3696373951c9b2b1acc1a54d5590f61f4ca3e4d5380ea01ccaa5900691fb12647ee46058932126c83c435baaa60d6c03a806f1b4a126c24c849100ea3d1c7a48f330dfa23dc89288e111fa472443d88350a79155603a806f1b4a126c7a4955b00e63c6c310957f1e210d6e243806f06b6557c2ca959486b701bc6d5850b090601bc0398d9b00e2364c6cf802b003636a42aa855d06b617acacb86050c12365c0e8810f2ab6137c9eb95992ade1c5c6ca8093024e43c48d58da106a255b21adc06f1b3e274cab084df090a354c6aa92b511620d6a6aac0ef01c201bc08781111b2e367420f82249aa701c40378d9301de03840ee81d11b4255e46cb435b80de367cacc8d5500e6366c0388d931aa601941ad959b86621b1aaccc06f00e6366c07880e105de0b8c6d091fd1b390d6e8cb919508ea005421d843923560d6c37586bf10f1565e3059595890636a2ac9c817232a43848cb800d235954bea978e08ab2316cc2fb51838126460aac7c2ef246956363e9834eab17173c9ca4f7581de03841124e819d023dd40cf8e929d0306840cd8e80ab131ddc0ae5587a0c643c47ca5585914e2072ac1c51f0b9e4e92ac0c6d10e3555fe13a88beaafb12bc339557b817a1362abcc40f044955de1e6912caaeb0efc1fa5573886e1282ab8c1d722cd55be0778027032253a484a556d81e203bc20383f6aad721ec3e98348a90b521437855699b92365c6bd819d1b293726ab48d81033e3722ab4c1a1033635fa457c06f0122025c4578d8b0996389aab3c8a522c95596aac8e24aac701d40378e25090a38b2ab0c07500de36b42428da4a673005c00393389b8f01d4038806f1b8e12146e04deb80ea01bc6f584851bc554b61df952caabf554c46c555b80ea556caaec48709223d02aadc07500de368e6d2847d1b455566243849120a1555e3a4881108dd4cf699e80a6a93b1b841c3949caaab121c2428e50aaa7142c47752bd86664af2aa8c31b08094cc62199330aa9f01d4039806f1c0a55367e1827f1fcd552e03a807300de552624184991c09551e13982751c35550e07980ef00ea01c4aa1554580ea01c428f857aaa8715ec29385f6aa83500407980ef00ea01c42fb86df0a4e15eaa9fc725289547be8f78260aa7b009c00d8154aa7703bc07082250786087aa9cc6850e3554de1fd9524aa6b0f44438953387fe54c640288a2aa5f09cc70e53cf878a4f3aa96c5c7030e0712a95c7d3069554a60919164aa4f17442e98466aa4b03c4070832caa470eec21555218b8e1c5a795cf2b1b3a09f4789551fa8be1f22a8ec33d0709546e13c82751f9954668ce801708e9545e13c88beaa2b01d40398652aa2701d40378e2504ea3f5aa88d0bb004209a2a87c74f102e121c237950d801201f299ac1d32669542e171919c8e5b1cb412e512183ae076489055098d8a08faa83c139025e0712a82c43308fe11baa81c22b05e20972a80c155029e53fe2e8854aa52b144494a882ca9fb015c04454fb901a208286cd0d908f553e627c847aa9ef1914a1954f581ee039c11254f38d1e193aa78c4cb29df110425a54ed824a067c0bd45b18b624252a75d13304d153a61df90a482fb16740be54e780d2077c3b454e5881e106c1d854e3822a06b405f54e18a521b1aa6fc12f0042053aa6ec0e101be11040308038a9b70ba413054d983ba0572253c5c5094e4c9a900c1d7024e066c90054d788ca535602f8628a9a70f140e39333025a42529e9c3bb27a5534645c88cb91c2051446554cf80e609ac01780faa99b21140d254cb87761c5aa64c51f298f1b9c36354c58e4e43a2a61c0530111530635886b328c552fe2e68618a97b149c2db93bf0afd52ee0f393f0a9731b4437550f98cf243e433954b7895e135a9dbc6250c46018c9db54b5852e19d2a59c6e70ae952c638884a909a952be0a59332a95b00e4844854d02960872a55c5d90b3d52a61e280bd05b1529e1e88400a94b017406354a38d9a51daa50cdff1fde12047f8549f8dba52763928700a9371f4c1a654998e72525e8838348a92b1b242c49352a9270abc758549185d220729fad3f50c05523e2ca944aa91b4734376548b8cae1892a44c5d309a9521e77d8eeb033a3982a42c87b29071f4c3e45481869651fe3ed88850ddd51f6199834aa8d30f0c04c809b28d151c6121833328e20d22892c5c9224951ee77a819d1cb151e636483d507e54ef69de870ea8ef435c8df547590f651ce3e991bea8e31f6c442946aa8df) (q (ReplayFast.packedGroup 6 0x43c037807500e237040e88123235a43840398e0501c2019400d80bf054e13fc70782c50a16140470c88b105c6497227fc10f00de01d40388dc103a2048c8d691890f361de48cc80731c0a03bc013809505d208bc8b291eb09fe0e54104818f0336373a42bc1a110ad2456070801b059202fa42bc101014d089e03a806f015a39140388dc10246215c7ba806f00ea01c46e0840f1c6207740398e05083e38641718355044e044428091ab21e202446e781ad1b19215e03a806f015a39140388dc10c16391c0ef8e490246089c10d8392844f01cc03a806f1c0a01c46e080ef01c2009c42b821d1c8e107c20781df1c3238c4171811106aa138487891ab1b9e22ac6d2818e815b01bc03a80ef01c200ac00d8581122a14c42c185331c72119c4c78227015a172c10f422780de01d4038858101de009cadf88ef1b9e55fc2be40ad815a1c5c211822705a31834a0040ad80de01d40388dc1024601cc70280ef004e106cac391ad0ef246640568dcf031e556c1ca83a71c62383c177822f052902b6037807500e2370409191ad0ef21d5c015801b08ce12dc0398e0501c2024c0568d8d277202fc72182cb05a2137470c92c70222459a056c04527ca067c0568395054e0f1a4c7c9150a6200ac00d807500de14cc71c8467096e161c2c180711b82048c09f80f10332174c4c78d8d008a4a744e08dcf0392075c1e291ad0ef21d5c053810328614a7603780751b1a04fc6f181cb02021e624e0c581035e1c5cad2807500de391c306954113a5263e015801b08ce174c039807500de38140388dc1277202f4721809709ba369c70c82e3022245940e881d71bc6538c6e7491580de01d42c0813f01de009cacf929d1b1a24546e78191036a4e54470491580de01d409f959f253a36342c080e10036569c06080bf2b7e2454ae0807500e215f4ac589c102e6263c1de87170846183411355c180ea01bc267848d1c712456ac58914ab7f01bc03a8de3033622e2ad3c581027e2384ad1c5d127294a76037807500e2370409195a31b9e075c94e9598ab470114037807500e2370409180731c0a03c40778027032242540cc81490eda1dc43bb8759263e46b471880cd03a20eb40528de31c1e0a9c1559431a8623862acfc58100ea01c42be85eb2abd5666022819f0291556e07780272ab5561e037807500e23704077802703ba075c7188dcf2ab706bc1d2818e9e2300ac00d85c92b45392603780750c16391c27086110c1e01cc70280f101de0384032802b003600a437e85971c92119c38b84b7083608740cc81bb077e0f146c682a50122011408280a71c1e52443aa479980de01d40388dc103a2048c0398e0501e203bc0328f1104121e6c3cc91890f0a224c98f83511c62101c1f78395074a49b46e74f1180ea01bc0d08d8d01de038403a806f004e006c0cc819b2b3e02fa28cc5990b9e0d6e28f855081e71464079807500de561c079851906b639226f0cde108fa378a724c07500de150471c848f1c911506242847d1c810d6e1ad85d700e203ccaad95a71e2201d437e8540ab0f3894ab0c47d1c45372ea128dcaaa7b1b8c32952c785c64b1a97bc07100de11f46df4f1181e6569c788955aa58f0ba470551bb86a2058a28cc4910a314146963807a9e831b8c2bf4539855e02a228cc48701e6569c1ad807520a23d0424d853900ea138403885191ec114e603a84e1021614e47ee85ff11dd14e603a8073200201c47b080ef01c2089410f840f0356561a28cc1df0b0217e42ca859111ee2384378887b106a14e428c8515228346b47a4c5e510b21e022aac3bf0e2d15062cc85410afe1b8c8dd40f3ab4e15540798f49090e00ac00d84670a8e55827a4c01b005603ccad3953d0dfa119c29f835b0bae01d4038857f0dce0e3a079d5a7004e006c8a080f29b5f207c2514da7aa4a143e21092f681e70d6c2aa84eb2a7a569c0378487090a36b423080f30bf24342079c06f1b4e18846cc850f01e5369e04880971af6132c6d340f380de01cc6cd822b2b3201c46c981df00ca465c3b591b110b217a4079919d04c209cc1aa8d9d2b763682079c0f301e201bc31686850d2636ba2aacf490aa956f642c85e4ab771034a924f499e92569a3a1c7430de156e634283d1284556de0778027212a56d61df8190ab631f6c1a7553dab4e01d4037953d0a8e367c2438f32aa7b56c403784872a7956ce3c088590bd156c6ad380751e923ccaa9ed53d1b3d56be36295ad8d8615faad4d5a91c4a124c82855a9891211fc71155a786b656962eb9400ab431bb4895834aab2f03c4077872707ed4ad6084827905c64ac640e91650e92001403d51918e4e1c5c20d8616927701d4ad088ad890e24ea1adc8ad090e0d6a8a7c22f233922ce013801b2b2d0d6e1ad9553256a22b4459849900ea1244ad4906aa0ef0ba48c8503b84ea456a7ddcf65021201d40398fc31d4e0104157888923da01ea7b2c30b04f2553a459c7271166121c03a95251abb126481d48b3890e01d449d88b31aa524ee24c905691670b8c13c88b502121c8c3938075127622cc958888e9277127449d893f83ba48d249dc723127e56ac49d48b580ea01c424c8f64916741dc3068fba915b4ad4aa9835b00ea01c40379401112a22cc7228d531b8239242468e390c4237dc11595a90e4e1c8c30695251bc638640878273116a) (ReplayFast.packedGroup 6 0xefc1de8f8d017e4fe40cf8ec8915b01d40398ff100ca09e41719584915748443108fd68f3301c403a8f5d00e63fc4032837b208e0bbc1aa88ab02c90c968eb86f085a702b403a88ad04a3083c056807504a20c946ae832505a6083c07980ad007e01d4070801b021222d4091879911ba354c13c82e3233e1d2c8ab87a30c4223f4115915b06a2224c2678247054e02fc0dd8717084648fa449c0e10056006c06084670332224a46ec0750c091e6603a87990c0923169d784668f3300fc03a8d5304f2467c3a587a30c4223f490684991dad1d7607780e10036087410f80bf0c1e531227ec2af01490c9605680f3041e094403a82d3064a18843cc86fd007e01c4085807b0e921ddc27e95171eb6048c98f940f20623dd43ae860b06a240f4458c1df02b913f603a83250c421bf4128803f00e601c47ac8fe7024601c403a80731eb2042c45280650f3201ec3a4877711623ff417281dd103a13f426e88dd1f76132c80248b180e201d40398f59081e1d747ba83510c1605740ef90088ebb103c1c6432584a20c94452875d081e3dd4305849b00ea01cc032900b207e41ec171810b233e077c980475d864a01d4039849b201640fc83482e3021609e449f432580ea01c424d8f6685a702b403a8325041e02b4079813f01de038403a82d30eba434410f85d106b51d760568075041e0b4c37e88f70d92160432b80ef01c2183c30887170836087411383c5077e430446288cf0de22374385887b0d02217a227c31908090c96248849b20dd0b4e24c849120d5094620f9524844f03bc0708f7525260872107c0ad01e601d4039820f1f623e941288fad044e547416982cf1f4209d4070801b0182369c49785cd0a0a24d2169c0751b4e133c192422780ea01c47a9812300e63e9401f80650056006c749809101fe0b4c3ae8759014a029c15384b7044e3e84908822b0e961cbc8ab844f02923ee429884668ebb01d474980ff00e63e9401f874d00f6484413e8fa11f7a1884192c4911f710b4e03a8e9301fe01c47a9812300e63e9401f80f101de038401381991d02063c1ca875d1f6e07741778355263e48d43bf82750f563e841ee83fb064a0a9c16082d31f511d7601380ef031e0e5407880e100ea1034a128fa924060b4e03980751f4a08bc17480ff012201948f587bb0f7e1d34398875d00f64844444827d1f42113c7de86211f710946056820f00ea01cca8b8fa4841f03cc056803f00ea01cc038810704a20b4c45881d11eb23d6c248849b0a16467c13c8f611ece1d2c3a787a30f3a083c038807500e63d643108f5504560c6412348b1815a03cc083803f00ea01cc248849b0a1608243cd874d00f61e64458919f2002188480548b180ea40d4310903e912714c40a442d384a20b4c056810701e600fc03a813f01e201cc03888b10a16224c7f88f5d2aa6074482885cd2666544c9a691da9127142c056849111620944079810700ca36940e88915081a08243cd9189251e224a48ac0f3015a0944248849b116227046d281232a6e24524e0c07500e600ac00d89c12001369603a80710056006c7b089c1aa4e369a48ac03f00ea07448f191f106aa09d483190690c423f6a458c8b904a303cc0d08199015a041c03a80e100e601c4032801b092227041288f5d1eb239d47b080c1017e133c26582a71b4e3d8c7ad8da5012e13748cf82790e921d4440e87cf03f60c7a128c027033203bc07980ad092227040c78191034201d407080730036048c0e882511aa63fc47539001116203046d384cb1fce401404b84dd1b9e24541d687991f863ff417291809b9f01d40399005012e22c46d38fe71fc20b849f9425181e6048c0778199004e02b424889c1032212640d0807504a23b247698ed71162369c75f927b233d22c6015801b0b8a14fe2a284668a03171426a425181de009c0c882d3015a01d407980e1003603042e282510a0224ecaa995590e2e534430484cb0a7e16da280c5c51b4d09462808da501c2006c06080ef004e06442e281d1031e0e54248810700ea132c2d9903520da1c5c13c888f0bfe138491a835104a2418cacb88b08a033694077802703a2063c1ca810700ea373c28082509b9f025404b901b20720eb413c923520c9369603a802705c60bbc1749031284a4042128c0e1003602fc15381d10246041c01f807500ca20743b181650e92466403d919f0f32094448a91eb202127060cd8199020e01d4070807300e2019400d8e811efe3e347a78f950182074426784cb1f32369c04b84dd1f0e467c171914a85a702b4079807501c201cc038801b0e261c54aa98619138206640cd84911b4a3a047bf8f95018202fc26582cb05a63e647c68da71f063de404b84dd1e9e1e641749180938302b407995530e2a1c4c30c88b90bf2041c01f807500e236944e0807b0e9e1e7410481d1039e3d3a4e0c3c3078a03c407089c09b4b17acadb4d8d8a16246a4e0c325044e1e624c7c0ef01c2009c00d81b32b3a02fa3cccf6500ea553c27fc2751f9d089e00d929a815b01d403780f31c4a02b472282271bc613fc2fc806f00ea01c46e081d1024646b48c4879b0f02216407780e1004e043c1048799033206840cd8d8d1b9e0644996859b0e2e182472384e10bc913fe037807500e237040798e25044e378c0e88123235a46243cd810f0a1608240cc81a11b1a)))) (q (q (ReplayFast.packedGroup 6 0x87ca62821c8037046c045401980360064056848700e201bc2418dc4803701c40378019115602b42a080650036121c6d9891508da371c11390d0803702b424381f900ca150400c80ad01e604fc038806f0056006c1658d7d034213f423684671b1a15140e544fd81e60064038806f059635f40d081f900ca150409f8d8d074f174c0e542cb80de00640388d571ab215042c088ab015a11b429f84851b8e142c37e8da713a636ec378887b0d46217a032c019015a0194226848125ed01962a0953b00e201bc00c80ad090e36cc6df806f003201c40398db7115602b407984df1b8e142c08786211b6a012c11582cb1b760b8c1d38d7d131e01946d883c50336246a1d3c50b01e606841578dab1b190b2e38a8da68377068427e406585960384038806f00ca006c4c780c3017e36c426581bb024a370c6d98437039e45c2165c0f100e201bc01480950122024c6dc8d7d1b620b2c1d382a48a8300643cc807100de371c056846d0a8218846da454180e200640378799115602b42368f111b4e36ec0398db704e622fa236c48725ed00660568487003105960d680c0803300640b288ab015a03cc236872b0a821662395c13f01de038403780270036147c2a885d10b9e170c10f88b9032203046e4454180de1bf42a0446d82ca11b42ca88f688db006433281650b0203cc09180ad027e449447086f110f620d423e84df08d617e403788e90bd638fc0ef914088d7145429a441b8a2614d200cc1650056006c28588ef27ae03cc00c850b021e07440918461235a46243cd88cb04110b46115950a803302b4243816501e622ac09f806f05a2006420d8deb1b021bf429f8da70b323774088958300de01cc6ed82e301c2006c0618621054e3764025822b04e6091c3d087a522ea1f2c12d831f06a20fec1c6441b81de0384015801b043e54ec48a90a508ce089e2a2871680330b440568485090e059445580f300de3c4400c8611044e11ac6c842278c421bf426f80ef01c201cc037871708da106c10e8227078a0efc0d78d851b120e34ab68d7f02220b8c1a888a924a511ae3ae821b044d0066015801b27ae01bc2438d81099601cc00c8dda85a3059407980ad11560b4423088fd02ca03cc05688ab05a2151402284870246164c23587170e5624562118f748e5702840378deb0c42369c6ec82dd1bba0abc4ab8505129911ae048848700e601bca9d8ddb1bd618842368dd91bba08ac1718273055e091c3d091750e5611ac12e48fd81e602b4455816505a2237609f912488db143c1c942d1820a01140508487024601cc03780650056006c23384b711ba132447e89150dfa18844978ddb1bb20b443048da71bd237740ef827308d90b4626486190bd655bc168492f896e03bc070806f0c22182c84d841b043a06640d780a7071a1d641a8918922f205740ef8dd4922b121c01580a111ba006c23384c911fa12dc0828091090a137c07880ef01c201cc0378065005237ac70486110c16426caaa841b03be08740cc83c5077e029c15287552922384247ec5990dfa1bec6f5953b0e2d2376015801b08ce03bc07088dd2196174c2cc821f0dfa37aa46ec02b003613542334019896e137c091806f00ca37946f58097086e18846ec804b0456006441184a2916b16cc0c8489383a2224a457c35127bd22960d0819b1d0905963cc80ad09060592168c13f00de37240e088b882cb02b426f806f01e60b446f380731c0e22ac0b2835106aa38cc03780ad08fa142c71e88ef1e22565c30e4893821a45920b2c8a503a2048c0328893021e0592449c07300de381c17182ef1c3656ec71942d1915602b4079806f08fa137c71e88dd115e22d444981dd05a238ca449c12300de01940ae81650ef2024404b800322ae363c72584cb112522d603780f1022222d2168c06f015a11f471e955f1e22075c6e9955b05a122be0778351115603cc091806f015a137c45780f100e6381c1aa83f71c652376039806f1c0e03c417188b5a16e386a457c07300de381c032841f081e386c71982e302220d540ee88a502c922b636086c507090b461688716915702b4079806f0f3211f4ab18e231156012c3108df2915723f425b88af00de1e6407980711b7a048c05684df08fa388c45681df11ba384c45a87790eae22acab180731bfe03c407080650c4237cc115872f086e389c26484cb2612362c0829203015123f6037879901e601c46de8123127602b426f847d1c4622b40ef88dd1c2622d43bc91571156558c07780e10056006c23385310a8a18849848df3009649540a448af916a1de48ab879900de02b423e8e2301e601c46de81230122000c4578d8b096e224a46ec06f00e236f40398dff05c60444ab348ad91561e6403788ad127522d6455879900de24ec07980711b7a048c10788ad9c56182caaf48ab8f3201bc05684df01e601c46de81231bbe22940e8810f0a1649e403780711b7a07440398dff00ca009c3cd919704120bbc1748199033638846e58e0c8a7f00ac00d84cf0a7d1e6624380ac85a70744128c1232359083e0ef91ac815b01d405682512ab202b403a8251041e126c82d420f80ea094405680731fe2042c10787491155083e12880ad01e601c403a8f5d0246083c169810b2abe182c82c81df09c21e641e486110c1e07e4070801b0eee1e0c0ae8351115a50441ca87172ab6) (q (ReplayFast.packedGroup 6 0x90c9fc52bf8daa4afaa68c70929a155ee42f87fd080955be01c956d86861b1a7c6cf8d0d5e1adca40556b8406180aab3c581275d558e36687910f2a441c38786b70695556e1248038aaab164c2a55553993233fc1e88d4caa9b1b04aa64f8d8d923e32aa7c6c926a555361328654a6b31b249ac554187920ed2982c581260954ee19e94c8aa7304fc0d35537827e51f27c6d2bf0e721acc7c64b1ba57e1b4c58d5527867a0fac1d8551d8406529aa8bc6cd2769544e1e890aaaa1f0c54855550b867a1b8436354e38e7e1bb2a6dc3d12579503e185940ea263174c8985375828a4dd2a69c7db2921534628a9428a96f441ca48c6b30691523e10187d4a8c3518429e4f5b848211347ad536183f24d82a29c6d31805511e38386d1257d50c619e942f8dca0e02a15c527296516d62da86c6a8531b2ca23529ba536422aa11c0a103515086121834ea8231654309540f83f21012a01c203146950062c292bea7f30ccc1a44da58b8e0efc6d253f7ab621c3a9f9c3bb2795131e05184c6a76b4ed438753e587760cf41f083b2a7a316149d9c14521994db602d80c0a6b7080c93b534f86160b5299cc585219b53048664e4b8b0252ca6aed4b31c9615d41fb8d5c8fab0f443ea532d8d7a14ea895d12b0dd54cae1e483fea64305c49b5531b8a5e06342dc53018fb21f6c41c870f0d6a14ea97bced10a754afe36693529c974afc72552f5991a0f4469e52c7867a0fb41d852bf83da07c4ad683b69c970ec41da86c31c954a7687783b103da064294dc3332ad54a5637186c696ef2ddc2be5031a0621bba949c09f2112152c2a68441029600e2947c0f707ed4a1e358911ca21f443c2d2527b8fd21b449a7527987824f2a92ad31b0c2d494e00c89b2936300644d852458032266291fc17326a948360f683f4a3eb00d40118154a3e346fca2f8534a3c707e420051e18a5200e28edd1f50ddd474636c83d10e3946e63718574a33f1b8c32a518f8b0e346a88cd1192581461e38591718d9a514a8b3c3cd23924434960515b8f9244ac8e45141846a18927cccf99113d44f688d871ca227199437550e7889a188a868c1eb02660642866c6ef1da721ec3e988351da542862c09462a0f70904837c44d0c5141b6ab586f08fab1f54a3e4f778e0e3dda6cac85f0e7221ec8838d950dd9193e336864ea0d305141a750658cda188a82cd3b30a75414636b95388c9f1b74327503fa20e0d3a81ecfab0bfe40a281cc14513e940c6ac6887aa0371454a554fcf8a2a52ac3688fce9fcf05147f3501180720d14434c52b0d8d18163028868a0131454804934aa01716042be5009a22614d2802c14513c93ff60b5852b02793f9e101947d27aa10127f0d4191c513f6e88388489f9f443c3764fc383c610aa7dec5850a793eee19182dc9f734a1c2014fb7a6aa44648df489991321bba7d8d0911f0535566aa908a9f5b20ec3ed947c9f534d9c8454fa588c63e8612586289e733cbc79e87191e713e6643e91c89f2b1fa47c6d10706953e1e36486cb18893e0e34294229eff078c07d4f7988c613627bbc85f10f647227bac069230d3d9e0a289ee910f0f344434f658e0e217c43d94b892cf00644b34f6385ea0cb27aec6e30cdd244600c89109eb714f4a2f834e9eb3080c0d14f55828a080c7814f53825a055a7a7c6d704ae11b2788c1e304453b5e8f2871c9da714dc768c6bd06953b26385935a9d7f1b2c0a293bc9d2f1c1c36893529d2747443784e758daa301a725c1eb0afd39262c28a389c8f041c8284e4382164a5271bc5cd29a5384636c93d09c1307548f04deb821646e26f4c70b231d06ee08681ba9bcf042ca874de580d650aa6f1c10704110f7e0ee83de9bbf1384a144ddd821638da6edc1df21cd1cde085873691c302644704dd9824a566229cc0470a7105f60ed817c9bab1714a5b4dcf89da50ba6e5c105257d372617c94209b8f041497a428f85d60a3a44bc03d112d0fce36483f29b4f171c6d34d598b8635624abc23b12ad128626e84a08f3307bc3cc4dc583de22d2165c1170595215e02288569b87174cabd4dbb87a221c26dcc1f5247936de2e3936c9b6b04cc99040878236021a444c0ff111116c60f785b09b671c8ca47461b83de186a6d8c2fd214136ae31b872c9b4f061c2dd4da5830e363e2dc86c5076d3636049809526a9362e27d830101f5360638388729aff1c1c38489d09afb1b3438588729abb1b0c1d84d59830e22e26abc23304d1354e19e837c96ef52cc93749c185ee09ba4c7d24500060044997495786c609b24a6c23304d924fe084872c92771b141c04935a2ba01f2497c40f2805246e15492668e5b4ce4396491589f623f60fa85f691ef08bca6d48ef9da23e4a452c8a51d2e3dda474c11d0c29225632c866716ed1816302889490d318144348e4e8c0b121c30247a5807a1e922d8c13b0b61238603781132199232e3be8162917f044c99548b98a4216e20acc1ef02b122ae08284e3234d22a6368913d0e35128621a84b90941218e1fc83f707760eda3e5c63d29f11e9607f93f700f513feaa6827909fd1e8608c808a8f3313ccac8475d8266454a395c4ad0ce51aee01184412a011506371864e8a7f07c41fb44fd853a0b52236c6850e3a227c3f0886306ba1aec31c42cb858a089e02e80be81e710cc26f93190eb202b68ca846e80cb) (ReplayFast.packedGroup 6 0xac43689bb013e127c34183c50b9a4c3cb3683310b1a0b3c17d832d04264ccc0e3813f02e2463c6a587090a9623a42eb8b950b462124425910711420d3438d86d9180916364dd8e7510da0a7433c867509ea12d422086290892188c92983c50b9a4c3c38b966d0d860cc41208431005600dc857809f093e0a9c16c80b10b1a184430485911a961c241c586570d062e545e48fab2042408c807902903aa01b404a847d09be043c2379195232e0b7c17482691fc52f262e6868316a62d0c36c93db01f605fc1da81c5079204fc5e4871c972b351469c8d09172a1b2c33e8f4f8636442a6a5d55319fe31245c68c9906364af22c6c38b0b9a17e432b86830a9659941da817102fe03ec16f86911a963d3c85183b503620e5480b9021201e3c9414985330f7621042c650a396a61b642ba85d70e36471c2d14b43984e0c6c5a14f4f8e12351469c86cb269619f48514d4baaa6352c5c68c991e9e353273ac9bb053a19e404f8675078a02f42e98fa5295212b416d82fb04920cb4070811d0072060c0e3486d93760a7433a867909ea027c24f8683078a12d401580350882112431486230482195c929886d0b9a59b4198959d059e0bec19682132666071c09f81711cea463e2c893fc9ceb0c2c2a588e90bae3e648c785a31092441c43e834d1cea1bb28c7d18f2a853e667cc9580a31f463c69e559d853a19d433c84f5096a1124220862324a60f1443685cd0e2e00d401590af013e0b64058959d0c2216441e2966aacdb0f1487783b102fe48f2b35c5cd2c3e1ba40bf80fb27b71a443375017872a409c80b93db052659a68da8796accb0c1c96b82130c295676ace869101f6084cb28c5f10c29567694f83b10d86597a9edc199076a412c0d68fb507fa04340e9820aa4a70a741e2833d085a4a7c1d8486d853a19e433a84f5096a110431489bb0c460904224802b215e127c92983c501620b6418580e301ca195c34196590bee0ec41da833102e235742c0954310da1a9c9ed867d1a22142c69b53dba97222a42ec8879212219f4ace486d90d621b4423887d27b61692aa1d5430cfa41b461b55438d9259449ae8c4aa4a71ba44dd829d0cea19e427a809f0e524da44e990ef0d861ba41e2872926d2274c1da830725ae14fc2bf49d3878a05fc0da80fb05f60b624ddc29d0cea19e427a809f078a598cb3286c32cce59a4b3581870b8e363caa183b524f24b5c4dd858124a526ee4dd850913a559aeb34829d0cf219d427a9663078a4f4c04f84b500564b641da817f01f60c8416c81b5035a49e41c78426acd30a7433c867509ea598cb3286c3013e0f1405e85d31f4a52a425682db2b8a42c4a8a862109b1494eb318683078a061c2e38d8f076a175c96b92cf2a2a195c4549252a5b30f8c96c5543acc60f140c385c71b1e0ed4aa192d6accf1734a625665813e0f1487783b102fe061c1f180fb005612d4a7484152951598e1e280b106460b62b30ca1b0b0e285a7b0c6e30ca136fe6df84871ec1597e2bd92f10ae959760c385bcacb70abc3d2565981ca038c1fb56578bae36eab2ac6e50ca1594e1e883feaca3501ca5c564f87121c026dbc5eb1b6d5936a98871c8e8f0f443a38f82ac9717442a656498666591495f56478142072ab22c5812c661532b21c45b0aa1590635e85a091331b4444c563f86661b64433563d8f861ff2b1dc529252958e68ee8510ac6f4444a0654b7a96e1ce2b03d6070fa158d605c83a6ac6704fc87f56318b264e52b17c6b10b4158b642f87fd089d58ae6dd9629a2364fe2b13c6cd0e3e1acc87f5625ac2e0ffab11d3d5069518e612b8638a50b01d494254598ba2061ca2c55cf830e573ab10c5790af613dc2fb561f838a071c02c8154ac3b0c14a75561b8c46018c12656198dde424c38e56178e822002b0ac31b1781584e3338b689d2f1b2474b561186320c5c5b4560f862e1a9ab06c5132529582e8ab8812ac130c648855607a2221682b02c31b165157d6afa960380ba0722b00c44d08d557fe1b383b0a78f0edc9e383b2a9370c643534bc9a9362272595d5ff17920c6c59555ff86320c5c5b555fd90be227439055fb8a4e1b1aafcc243171957de19990feabeb07140e48115018556b61f095acabe7008401b8466abe315a436355ef8d6250a29aed35d0fb60d2435b86b326a557b618c94e2abd716142c38a78abd319fc9ac4f798ba602e47bc55e78db21c72af2c317056d11b636c846c993f327c2c18c7eabc70ccc36a835cabbf577c67a55e18da6314a622c31507fd30b66168c31189e160c6224c2dabc239242c48c2cabc330bc2c38c40abbf162467155dd991e161c63e55db954229f42c18a9291b3006446c402581360094ae455d997d20c5c5c555d7ab8a0ec2aeac6d10daa1b4c65155d38a12142c61555d19eba1b1aae7c3bf2b820eccae6c1e70389572e3328667166d3a4e3648e92ab930ecc1da809d2b89571e04d809d07694c1e06f80e9044a4c1aae2c343068a00e2ae1c225038d43fe36690feab8307140e4811504494d76442935c96a72d4c18d8c74ab7f05248ac8208ab771b44a4055b78cca1bc2ad8c66d0e0956b63738d52ab4f0cc41a455a5aa661c72acfc2430691567667691d1190d5666a0391c8ab2f1744aaac51f2aa956468e883d12a6555061469540ab0f05147ac5585a1061f1c40083feaaff))) (q (ReplayFast.packedGroup 6 0x3ffaaf0c3650d8d550e07b847a8acb15949894e4baa86392a015c02b0ce93ffe1a080389c6b40cc71a82791ffd2d5e1e883d516ad577e182826aab8329d42c28a78ab3b1b44b0c52b580d64ad2659ccb307aa31d2ac6cff51fb209d47145553879a44748f2839caa8709fc1398dfeaa2b38b481582791ff15266373852b06821b1aa44c5d1211200e40a5854ca053175c7cc4fcfa0523f3c54a547799a246fc623538f817a522295bd4b324a71b9c362837c9daf0f3476b839ca32719f4764c6cd1d91327e64f8c92a07b161462e502fa05e339c67c85831a0540beaef85870b0a3392814cd211a8a160c6a84fcf8b0e161468f4d39a3a234e438e4fb1879a0e627d5c3cb14c1392e7f1951b1c25363e1a39274931f01b44c74d5d80c205526a7ccab07aa31b26a5c3d11a730f346324d35992a33448438cfa9a5305b49d14d2799fe17646814d0d8fc2227a670c5cd261d331e33e8cc0982b04bc09886c69793079c1fa4b95982a3f8c13e8e129723174c26b4b538b8e16da59fc5290895274e19a833318c126ee11281c092f751d48e4486d8b0241b2379d62923a100ae01586250492188c0318679088225ec27a809f078a1bcc2e38bc90e2e1ca4436869301e203d401c81850dbe1b1c09795c090db171c36e86912a2a1b1c01c812f2a0e04e40e485b903d24d1a379c44109ea027c1e284b529e2174ca5482fb065a038408e8039279e04b40e3402b9376195c4bd867909ea027c24f86830b1a0f1412082490c421bcc83286910c7618f439487170b8e17442e984b5006a11243638331068e21b4366802b0bee07cc2bd858120da2e544e98348805716341e287290e2e174c33c85c7096a00d412484490d8e0d1c0158371274500ae2c683c50e521c5c2e986790b8e12d401a824908921b1c1a3802b013e17442e38b53078a0b6405881b5037a03ec4ccc16d03ed21b63418c2d1332175c4364999878a2d4c16c8b3f016226625a9c2cf065a038c08e909527fa0702379c67909ea1bcc3494999a5fa4e8a436c86d13323e646188505187526666198505187921b662788a918a11bce125824912f619e427a809f0d060f1407880f505f60c14183886d0b8e12cc38b80390e521bdc29786f30f96262e36381350af521b61e282d9295219e424f858d096a17dc01a844910da19e4a5490af078a0b6431082410cae127c2c6898b0dc21b1c1988b53133217445c88cc70a1233841a487d121224444686901b0b4534366608c891a4d33862858ce0998f1c1c1988cc719da331469991bf079a3ec43e84cc78d9a19f4a4c4b91972214242858d1099130f347c14b919a6e141c68f4b539332174459fcb3b1686574c6098b3f188230e461783cd0636114c8174b439846306c2828c1c9677574c62849998e2e1bdca59498b84821ca495b85d113161b344cc8b9513a646fc66c8509198d274e38387d10fb64444387867d1a6a34bc80d8d289333266419894c69333392c836498b931630ec2848c4e9317363c4c5902910f60c6c4238b3f167a2d1480d8b3a90db42541248657068e1b1c36786df29520904394838b256e17440de886d0d9a26646a58b951a72274c81e8fe319122e4412b8d4e93a70c6c5a98b910bb258aa4ccc6ed10f61f4c8df93f918c2317c6338fcf18b921b61c5886d1686262c18d8b3f167a2d147e78b3a9317308c6148c211f9e307a4bdc67909ea027c2c689bb0492092c686897b1316188c22084b513321b94348951523252666311844109ea12d45e485cd13a5262e33c84f513761634686897b0496092434186571f561a4c31e83c50b9a4c3c04f898b136226642599192933326c4372809f24a612d24c5c09f271e12cc8c98019136626646ae898aa32717341e282130072464c0c293db8162071a9c7c6e5013e12d401592538892405c71bc21301f602c471b51938b9a03ec0c085ed0072463e29785b8a147161c6235029910222143a088050d4e19f41ff8c3d079a303280bc5f102da15fa7d5c3c50b9a4c3c9ed4e75ab1a21aa5cacd4d0e122e526c7c6ed239257826aec3cd07e5343605e94a9095e0bec19680e3043238da4ddc3c505b60b54058877a92f716341e285cd261e19e427a809f0492092c4bd8623088212d45e489ba991332946448d0d18c934e63668cef1a1232cc33e870728ed343638583cd0cfa42aa5e4c4f5013e1b04297803901e2545434949bb97921a4437189ba982b09ec1428dfe937717343639515068e084ca83497b89ea027c4dd84b3182a1b04297803900e601d407880190d2626c44d9897b13160f5484b4c158966173427a809f17921a4431d86c7068e541c01382129793173427a89d3813e1a4c0788039030a4e3a4ddc4f5096a00d422483470d8e18ec337486da01e3f8c80f8f85072e3054599825717e9182633e946e8b1b0f1414e8675137616340c385c71b1e0ed418381f525b9168e28585091a1916362c6829d0cea19e427a8e75096a1124220802b215e26ec04f85a30ba221b483285990c1121b61e28693253e03944e983b48c130f1430482d905f60cb407185f71ab918261e280b1036a43bc1da86c325ae15d22d1c58d13760a7433a867909ea39d425a84490882188c92990af078a1c5cb3687290d86419437b869301ea464a2c6c29d0cea19e427a8e75096a1124220862324a6195c3148241006a) (q (ReplayFast.packedGroup 6 0xb8492e4029806e00bc0148021077e575a907d77504fe483abd4c5212ea15e9e2e18716af4b1764ac055bf82460744adf57a38b8217340c857418ba25d02a7dc435094653ec22b56dd80a25b72bd0c51f272a152c03090f2af3f44942e485912f3b01842a5579b87aa0ce41cc45b58b6a0edabc5c6d528d53a3636586cd1461341e683978b1d194b86157801700124b843d45799825a04c42dc4e798ba21542683c1a11d1932c60d0819b1cf1097e177825e98e7341c65883d518e536ae2768daaaf2f107c3bd579581fe01fabc9c1d3021e1daa3f2d08707961f92b17c5d921224444b17871aaa63173c2a94f73aa62529a748c6cb10bd39fe73f819f03363a4273fce7f03423dca778cef11ccd3ba67748e5aaf23194c349578f804642eabc6ce6b1de606747814ef79dde067477f4ef19e0206747784ee99dd2067477b4e8d9d1a066c73d578b833e3dbabbac0412ee95e261428080af0f010403e47cd8f3a1f32bc2c03d01495e0e093817aaf030f0c0e3577fa86a0a92bbec4f30b6653babbdc4f329dd5de611c863f04d5483e907831ea2d30b948b45777982a053abbac27f00f55dce3ce820caee31d3c421858aaedf00f403e576d8b02553abb5c33907355da60f7818eac4f1c1cb1347b79cbe39643db8e5c9b1f00dc01a8d8ea4a30744928815caecf203c3af5765878a3382bb1c7230c394aee08792baaec308e417e8268aebf046c8ec575d80a60552badc11904495d669a484712eaf004400b919caa673e0c18d9532aeab29c4551820313e95d4e17d922b21614b5624192d4aea312bc9a0574f860a09baba6c3bb0b7216f4279844125b25722b61c7232d855d2e23c86528cef0a3433b574989e612d2ba3c6c50d8615e2ba2ca1f0b0a286aba1c6850cb251e2ba0d0890a9521d63418874ae7f12cc2db573d8a5615ea7bbc6c91eed5cee0319694a70b22749c25739a22a168249fc2e3127d3dc636c8f7110e15cde0f1818ea2df079c8b7573583620642911c06724455cce899826cae63191485656d9807e04940cd810702f65b6403e572f83be0942b96c4eb2a095cae26f9504ae53139421b846e8edf04cc6e24417807e1dba205c41708161c5ab93c43308fe14cc22a5717ae2e1ff245cc5c311715c96084807eae47203422b43dd85de0f72addc3352b755c8688d87c8ae3f0f2cb8955cf8b8e573ab8ec1872e370efc1d95719893e19cab8bc7e72e255c560a2947c825304a40918536ae270cd41cd571186720d728d7c107040e46bc03e570f82e221fab86c33907960d729abc3bd26ad5c2e33383170cfe5662b84c3850d8a15eab7fc64b2bbd06ee02281ba9bcf137c6f356c38dbe5bfa5c8c0bd172159762e3965c91c307d447044fd877a13f229cc1030a715ae62e096c2a31f171c8c753c58e0e5ae235dc5c32789112622486baa4130bcc90451c38d92470a890c1cf2241564e0349592ae0f1244021807c8f5b1eb43a7807b000e0972997cde7090e43840af8015000a4cbab82c0932ae15c0e191832101f55c0603090fd02a15bfe2ca86feadfb0c6c85556fb828a1f22b7cc06108cd5bde8979109a2121f229b3d3670dd95bd617d941cac47588cb4456f38bb221c27ddc0b11f755bc633a8db10ca95bbeb4f8328ab87026c04c95c2addb026404f84d6add7026c04f85bcadd34efc26856e782d65b962bd968f0af158ae7ff962a9377026c04c80df01d226eab71c6c527415b863619620adbf02cc26a4025877e026c04e80e901d64b7401256dd8226030ab6dc45f0c452d4e2e38b52adb31e143a556d78bae185ab6ac3cd14795b4e0fa83f496a72d4c2de932703de03ea64fc6e50ca531ee63d8c9eada3092431256cf83c64252b66c1cb038e04b49fe568bad163422b65cfed04ea3882b64c03903065722b63c6e729c15b162f596c3035e185ab61c5eb26d55b0619a96a6ad0f090cb4356bf85520ffab5ec5eb0c2d5aee3858c18ad731c243858cd6ad6f117c2918550ad6b1acc88e56b38dc621a2b58c1e72cda0892b57c09b013a0edab56c3cd2d0d5aaeafc8c48a9271c4c0e54fc9a01e524c7e455c381be03a4ae15695813e5a52809c5f70f323f2e0fa83b29d3f3a7c8098ec3055a3f4274fce9f05520abc75b4e9f9d3e0aac7e556a987a20f345d256a7879a0e6ab52c39306f95a8e7ff96a0a31f06148c756a18a4e531ab4fc2f505f619d2b4ec2f505495a6e07282a4ac531894b14969980c6188a6e5c0491b95586e11b961aad2f07b484a534580664d12b4ac441007132e665c8cbd0b0e333265cc58519713d963648f64ad27003440e55dd889212d263dd5dd0b1231ea7c3c6cd1f0d5a46181826aad1f13dc23d568d8db24e62b45ccdf07963292b44c3cd08015a1e62293d5237d5a162598672ad070e5c4fd505da096417438c9060ad03049c4494c7f830216e263dcc7b18fa161463f567f8d022e12a59c59929655176368945d26f559f63728d4b9ffe1b1a659cd4b196531661e68c58acf700fc03e50d9887e4362b3ccb5516c60f2c5b7551b84863eda909cb5724262d22725ce4b1be6546c7e05677862a0ad2b3ac243050d32e62c48cb8ace7090c8df5671870204dc363566f83ea15f2b36c0e501c60fd2b35c3650af55996242849b1c4958ae3738868ac5319e48fb8624ac3311ac5f553538d9257549a94fff867e) (ReplayFast.packedGroup 6 0x47472b80fd01ca623472d9891311e09aac49d15d240d624607e811b1af6047472b988d1cb60394c498e67312209aac49c11d1cae046c6bd80fd265d624601b80e708f5623e26f84e11cce60c4736588d812a0744174827520764604ac7835109c2138c7308e631cda39c4c45c40d1b7149f617082a9241e49f48f5532983be076c0ea8e531caa4ca472b52ef9022615484c90851cce18b431f8473091639ba3b0c3ad0b6201d40fa84f727e203f417f87611cbe046ca0a8d7b1cb2622c72d903b06a24bbc730588baec250fcc43c6e506de1b1a8bece6122fa39623b0c3ad0b6207d43b08e690b6615b488b90948ec3621c1d685b109ee07d49f887613113156c735476181fa01a426e809724ba1e7404e86010ec208340cc83fb284a4f7c00f80352cf9621e03493bf2d1e156c73480351cd650940cc8760b10b015472c827330c9620e037811b01f562060e982e5103961fe72a8395031d61f604a82eb232d61ee13a98799cc20dac72d53e3a4ea4f8ac3bc6a51cdd61cec38810f03f210dc03684dd012e006c72f97792fea20848cb81cd03a607540e881cf1cc639b472998731ca961d62af8e6ab0e7137434f8e71094a166c8688197122a0efc999515fa2be0832bbcc2df05c20b8c1738e5d1cb65de4738587188fa61bea7e8e64b0db1a7c72f586b823235ecc2e827f0082617abafc23904665d7cc34c3c105b5619e2068e60aebf08e4119975f05ad619600d8e5eb0c7107c73058618d4a397ac2fc10b00fd6176243847d1af649cc732585b86d63982c2cc4ed08e5615ebb0985586ce39828a7c095229d614e1a898519cba4f7c72a584f82220bc413c984d890e36aac22c1d13089612e72998498ade39b2c23c75d1cc161162b78e52a46b48d47295843839a07e40e881cf1ca6395409985b30ede42541df83a6b08324bc730583f84fe3962c1ed19508e560e62af84831cd524bec1c8e57038604cc4978e551cbe076c0ec8e6d1cc6103c6dc983b8d3e39c2c1cc1cf1b6a3952497cdb51caa073c0ec8e571cc6047449758378c6e10cc2768474b06b4e34b8943a387460f1488258338c761b1ab54c3c50162072aaf5cc4527aa567aaedc47d090e38f2ae0d5db290f5704a2bd5eb0b122a3a7d3c58928ad341e2ff8fa699bb27ac4f7858513e5328e683948698e731cc66e83cb1945318e63983d1079a318a5dac5610aae1b1a5d3d6a9174e2ed41ea8bccad535aa45d983cb177d60c62b3856d22653eae7958fab14e13cae7958a4ead1732ccb45503d996660c41e68dfd07a240f2c18cd4f0b0a60be63883d5195d60b667d8d050b0a3422103c107040d43be1de90eeb05716146118585028a2bdac14ccf915f2051461358279e3e2a522b9c5730d8d60967ff93a0b04705b43738578b043286c4ee8145141d31fe2e38c7eb03f174c268581d9a0e3beac0dc4c3097239a2c0cc3970529605e011847aa89f03fca27581580b2055ac09cdaf105560460308156b01f27e4501814513b56036a1f943905b55fe62779180adab4594ac99515802a11ba877d0ef03da0ec27dfcb952a293caeb6a8a3e9e3f40e451d4dfd879a0f446304df1940e27f410189da9b5b3cac6f88dad04f23c7a6fdc139031d37c6bfc827b1b3537b66fd8dfd1f7e37b46fd8dfd1f7e37c2c05c53308fe29d262cc3d118b1602664a8cd1079633eac03c6df0b261bfa6fecdfb05020a0c13b8dfc9bdb09ec6f658058d020af2c01c4c90b525dea996c145265a43fabdcc3cd2f716006101912eafff147c94a578d828a43fa886d08b221a421a452c8a52f195bb62e784612dd95ff6364957a9ee73dcc6dd55c38e221c4cae157fb8132027438982daaff309f41428f12ac470ab41558f0aa8f70eecb575115a22a1692a04c67f28113dae19a96229dcf51ec7734e879d0e3dac0cf8ef49f7f09f414282831f7d5fde3ac97f5a32a5ca2778c33d2d5d3a2604e809b067a43ba740c19f1d1137be7408ef09b1337bcbfa8d8305523622bfac2ab055a37c29dac24127695fce3618652afe317042de57ef8a3e16442bd57ed833a08223fbc09d01361fda705c3bb076937be6c38def055e382abf5c037006a0d1abb4c0350a5a4d04bb485b6afd30ef416282f9076e07b407d418d877a063414c95d6831b00e40c695c8afcf00d414e834526be19e487784f5031a12d27d0c4651f415f9614e83bd09fa5f8e16d811701815f861249392ac9b0f34b269688afbf0f34b8b9688afbb13d494f57db8bae4e1abecca272faf29140a289e0afab079c9d057d383324cf2be8c40f1b715f3e0918160846308ac1188348af9b1b54a2d93f8af97061c9f25257a4ae5ca2be4c29d27a55f1e4088808a67b0414b9484bb26795f160ee8250af87042cb8357c18daa4d9abdfc11703955c9e0269726af7b1b941c246398db618e2bddd1cf2ce9186e1d7861b0d8d4d3e1e5908707fe0a349a757b98e1642aabdbc3c526215ed69a0971182b216daa2bd4570b0e5c42bd9c29921dd5e76bce9394af631c2439c5037892240dabd7c5cf08c2152ab88c54b151d5bd6b158038aa5f13ecb7a54578b0e147c5474da7895e369a7e3c3d50daa19847e3945723913fae27d84f30ce53f2e0f78fca9fa7149caee4fc784ae5c426fdcfc72a5e37ea7e3cfc704f209d47e94fc79f8e09fc7f557ad8bfe082abd5c0670212))))) (q (q (q (ReplayFast.packedGroup 6 0x1040218e591cca08cc13582690dca0dcc0b393e2810701e472987ab1ce2190c6bd81f701061d92590c64504d507de7298079039a03d46bd8765020e07dc735816321c21d3c040807b093a12240208e6f1cce53dc72c47abacde038c01090bb0f56394c0fb92331cd51eae11982391cba08ec03c80e31cae078c0f38e550772398c73083972f2e397472c8e5f05ae0aa459047659cae079c73181e91cda078c72a80f51eea09a4b3783511ce245e427782f30efe1d943d5810923013dd672b81e71cc6078c72a8079047608e4b418e5c83ef35ec03c8107241e39c4b3782330472396472e804100f61d243a887770f9e3dd473181f712365a4a7bac1cd1ee94cc69f591aca41f35ec0838079039a482404193310006001402091ab1cb20b9c176920f1cbe62b472e533180f2020c08381cd266201ec006943aa663019c03c81cd020e020c927917f1caa0bcc0f68e62a16b038c07a951080f3190c03c4f75a35a07b49f5464381c6022a03cc1cd01ea35ec03c943304d650fc1378e592ff239741a8987b1ce202541768e531cc20d9c7ba8e57311e042c0f193eb235501e685a8e6f1af6019c0e680e301ea18b431f86450c8639c473384ed00f2394c0f881eb03ca398c72a8e5705e6024c08393310ec639948cc96ff04d25d841148e5d051e0a9c18b98198652397ab7fc0ef01d20994c3d837302ce4f8c72c4079a16a39bc31f8e710c8a399c2768d7b00f235ec07180f504d208cc72c827f1cbe0cb46bd8e6104fe397c20f840d1eea395a03cce671ce218b40e6835102c61e0440d847308ea01e4008801523560bcc17698571cc542d66bd80e301ea0a0c1428e591cc2397c6ab836b06ce394c0fb90b51cad59be07a826b0c7e39bcb7f8e6704d20d4431681cd01c659bc6bd848b303239b4275985b1ca66294239581983e607d40f48e5303ee395ab37d0bb29fa0154313562b83e259ba919cd7b039a08cc72c80412ff258ac73181e703e207b472b8e5327d6041c919562b9af608ccbfc82391cba08ec1e4962b1cae078c72a968387725a0ab15c2391cba0bac1e48d7b04665fe404a8e590082019c0e6810700f645fc3a787510f3a1f3c48d8e5f303258ac7368e6f03e607dc7295819839a17f42758e67041a192c1fd9752aff33964141827f2d2739bcb158e5ea87b1e0440d8472a41313b42778e670ab639b28c0d2091cbd020e1a880e301ea09a4bb082331cba396404a82ed23025fe40418d7aa3030d44bb08e5d05da025407a826904663964010826f01c642ec6bd81f7230239bc27686451ccd3dd60fb8e6f1af6041c73181cd01ea019c7ba83511aae5d841378e591cba191431f8e671ce213b4c3e874d090e5e1a7bac1f71cde35ec0838e6301ea483c72c827f1cbe58ac73882f3287a399c322826b287e3974c1880951cda13bc7ba562b81c603d431f92ed065a50fcc34543d839a0bcc27695931eea0254933c0111cba11d4316943ea41f07dc7378d7b020e03d4a7b94331cce18b431f8e7109da4cc43dbc6211cc907de6bd81071cc603d40fb8e710f6e483c1418e591aae50e4c5883510c5a399c245962b1cda07bc72a91790f02438440d874f00fa0024446520f8f6e07dc7388d7b020e398c0e680f500ce483c1a891431cb20104ba782692ec201ec32582291cba1d243a68e6705d661f48da84eb1cda07bcc0c8e54a41f35ec08381cd241e3964020989300f5483e0fb8e711af6041c73198b11cce122cb1580811cda1d240f78777231b45e472a47b783ee39c46bd81071cc6073407b80f51cbe0ff4142920f06a246343d587cf266a499c1ca82a71b621a4c72e864b072e399c3db8e552c5607bc736520f9af60a1473183fd05ca041c6ab8e590082483c1548e5d21324214733862d0ce23cfc73441f7b13635ec08381f71caa07bc73684ef3166073407a80ef01d2019cc5a82831cb239841198d5706a20db41b186c702764f8c732920b287a5a4c3a458b59cda13bcc5a8351228639648c098b7aec2025472e58b59cc639b408381cd231a1eac90458b181ea192ca19562b820e073407180f5091613ac4c782e505d6397c72e873385820ca20fbd8b3039a35ec04981f71cce18bc276848b0e661d9414182331cb107de0fc815b02e207dcc188127316603d46bd876509d239a4c588445039a03d407794551af6355c1a8943d1cca018cb1596948ecb049c04981cd01ea1d92c59c0f51af6033c17682f305ce39747318e5f047207c40f68e531caa62b4c58ce5900820a0c92798af86a209a2c56d14307da5052c46c10b24455fe60f381f51cae5fe4736424785da39c41708e5f048e6232c2bd8571cb962ae3169224b1535d8472e58a789e639b2c52c81721c2058ac51c2f7287209bcc3d8e58b14304743b3589f89ba10d4251550589be20b48ca9504b13b19c472e589b8d3a397a965d2cb02c562660ee806906aa47bc8cb91ab2362004c13051ef801a003c8f7589784c21df48bc4ddd851a1a4433a43759ca60dd473142478c7e39bc07380e301ca037c1238d7b31066182123c22d0c96399c31f8e6f01fa0104245828300fe1d243a58ddd0f46397c15482469bbb3774c24c4df09c6399c3258e709bbb010431698491bba399ac24c11d1cae03f403380950c9639c41769181103a394c0ea9848b12b137cc48c4e13092399ac46c11b1af6) (q (ReplayFast.packedGroup 6 0xd5e1a98e6306ae39841b4892e86af136c07383531cc61d7472d806b0266395404980cf0ed6208c1ab8e710d3e397cc33832c86af136c27c84fb09ea399c73687191cd10d4e3ae8e5b00d604cc72a8093019e07641a9816706ae136c27c84fb09ea1dac7338e6d1cd2208c38cc59d22450d5e09b8135252a0d5a35fc7a90917466414a443b80f209ec13e8e5f310635ea1abc69306a7059c73881331caa07643ae8e5b00d6024c0678d5f1ac245bc3c5876924ba465c8aa8855232a1c647338637306e373c23a8e65002e10ec21c826106ae0d4ca7e8e610d7e35ec43c848909161bac7358e6f0dfa2a9238cc1331caa07642b785631cda39ac38c8ddea2df1b8c87bc1371bb704d4363478b826a04cc27784ed1cda43dc733475db0b61d72326c64d0d8d033ea4c80cf05be1d76019826887df121cc388d7a82fb376c72940cf9cb60ba472e82ef1cc60fbc1d68035005a009c00f95c50066033c736852b202215c409e40cf9cb60ba472e82f11ce219c473482ef1cc60fbc1d68e55072a0b8c72f802d019e009c6e48e5701b6035c09085ff0b3a05f4ade878a87df396c1718e5f00f200b416f80cf05de398c01380fb05d239740199105064652641f740cf9cb60b8c72f82ef1cc60bc473880cf05be048403c84fb1cda1d741fc916f07ea0d441a08e5707f610342ff967106f24944729475d85e239c427a8e6909f2399c21b84fb1cda0ba472e82ef1cc6036c0908395075a39542ce817d0f16208c252453f85be01e43ae836922a6395409085631cce121c29f8e692e52204c3c2918da60605f229fc36905be463472f840d0a7d463617382e12319483e0f0892f06d2398a8c6d89d1ce146060ef81db03c2394c72a98471cc5451e11c8674885b0cfcaa6842c911b07743a6806902ce61f472e87491022003400a881d05de0b9472d8e5f003635eca1f862d0c96223473350b783ba3dd4c4990b582ce01f424384991cce2ed47354f7583ba01a40b3800300120014020815d1cb21e048c49439103618b44468e670c9639c44d4c4e305e6465a0d7ce6303c2074c7368e57023a06ba49ac06b1cba025473187490e9a20746f28e6d1cc206be73181dd1ca6076472a813303a6395c03c892f083e491c1b28225035e0ec42f59094923709e4b9248cb8a2212dc3b290ae902b13e403c82fb28aa620a3b2c59b0bc91d86083807c8c871a0c73090b705ea19d212fc25f03c207547318e5730ce4b9a12fc48702ce13b403682ed012a497440e876b21c21d2440d825f0c8618dc72d9439138239641a8804100fe628c72995151161190e04a82ed09da01b40b3881484bf01b40b3876b103662aa0f8c2ed0521079e72f8e6f0d3a39c20e6d59308dd020e04181cd1cde008c0438e5f2ef21e8472b810d088a39a404b843f1cca134cc0d84dd0ab639ac300848d0a2226a44149845103907360418445087e3994269981b091e29ca041d68f0106396c32586451ce21a6c737408389ee15bc72985672d1e18b43d08e5700de01e40f38167010639bc31e90df1ce20bc4b829899039a3954731988501360eac85d967d228d020e0f384f70f42395c03c94550106073416f82e33106397a0e6d68f0c5a15bc72981d1039a398c0b3914f2e0a39743b08e5483cf1e8472b856f1ca607442ad968f0c5a036c2718e710f9639bc04181cd1cc64b2c1a88db91cc21044869838e839b0d54465825e810709dc13d8e5924be397a03ccf750106059c0f88e6700f2396c07b84990922126c7358e651cde42b42ad862d0c7a158c7368e711ca6246c17898992e0a398c0f68e548107020c2708e6d03e2399cc4480791cb6020c2708e6d03ea398c0f98e5306aa07a472b81ef27d6059c30081cd24a1020e0418f74839b038c07a83fb07fa0cb472f40ef85de6262041c16700f2396c04180930006003472a81eb03da394c7318935263d020e0b3808300f2396c0e681e71cde09f4077924883cf079c72b816703e2399c03c8e5b01ee190c738863d215a39943b282ef05d2398c72e81f50ce239b4b83981b0bfe4b223b2c0f703e2399c3218e710c7a42b4732816700f2396c03581cd232e1d34b83464382ce020c03c8e5b00d60734178919724921d3413a8255ae0e1edc72c41e782ce01e472d81cd03ca078c0f38e531caa4fac731809305de48c20b3c10b021e059a041c62d010609546bd4259b026144212ac1f11cce03dc071978f08f5020e31681f11cce01e472d806b039a03dc041847b277e10c421f8e691cca025ca058043245d020e03c8e5b05de096412a8e630eca020a239c095012e0a3c72e41f180f2396c85a8e5303e2398c17781cd03d6395404981e51cae043c03586431af6121c26f9197232a03dc07a8472a1e311f4969447388e6373c31686931ce142d685a8e5709be043c9978f74a16b137c03c8e5b0f42078c0f38d7b1caa398c08590f0923713ac48d8e669eeb190c6bd491b89de139c3d5ce711cd211143e540ef85de398c0778765a2ba0202147c6711cd107de086810902cf395c3d08d7a81df07340f881ed2662394a074c1092ee9020e0f881ed231a394a03cc08300f235ecc2d90b480f303a404181e51cae041c0f58e5503e2398c03c80e301ea01ec3a48751236a1f3c07782692ec208a41198e5d1cb2246c14792211cbd03bec2d808281d3020c07a80ef01d2) (ReplayFast.packedGroup 6 0x9b413583510606058c0ee8e62927f22c44e0492fa5e239b2458ce6106a20dac1b383631ca642dc73147ad808203f43b0807f1cae09fc08e8e5e8c8709e40fb874d010115b61a8816e891710fc3528e6f0d3e1f2c73844759cde18f473844739ca6077491a43798c7a42b43144353a8aa03ea17fc3050c7e533a067c43f0f95020e17b8082804f159c2b686c6800f001c73384df004e122c72b4027800e399c17f8e5b30ba00b401384751ce20de4736952f1cbe190c3d08d7b127e18b41a98e53019e01a40b38473255207749678e628c8711d473882ff1cb60de47368027005a122c72b87a12a5e35ec13c8e5e8917059c0038e6706a6394c00f932f125d11d60b380071cce0d4c729801f0d3e397c23a8e57265e42f46bd447588ea1a7c72f83531ca60bfc72d8167019e001c73386370f5911d617f8e5b000e399c1a98e53019e059c23a8e710c6e626473182f930d911d617f8e5b06a6394c0678121060e0c047318e5d03ba0d5492c42ff88ea0bfc72a813b02724a5223ac47505ee397c0fb83531ca60c0c73181dd05fa397404a848a88eb0bfc72a813b006a007c013802d006609a4b3e826a86f300cc1bc8e5b0c860c0cc5783791cb6190c18183531ca6077c0038e6705fe395409d8139019e048401988b10f02206c0b391ab002211d4316827106ee1b1a3bfc62d04d5190e73180071cce04841a98e530c8622c43c0881b23120de472d81df00d2033c0b391ab30fa499a321c3791cb60d441a980070bae0bfc72a813b00663d04136437986a6394c321835506f2398a321c0071cce1dfc738863706a6394c0ef80cf0242059c8f791aa86f30de472f80071cce1dfc73886370c8601e41a88ddf1cc1190e1a98e5302420bd417c8e5d1cc60d5432188b08f5b62647318e61081a477a3bfc47302ce1dfa1bcc01f125e07dc1a98e5303be001c73380cf04f20de431b8e7108e61dfe1a98e53019e077c090916486f34d24bab847485ff0d4c7298093000e399c067816709be55c20f3d2271cd1020ec2a8268800f36ac6bd80830c5a001c1a883531ca6033c01a8027005a079c72d83551cc6398417f80cd03be07440eb8e6d1cae395427b840f027204ec9ef8dc91cba397c117827904ba45d43a4808121be156c1bc8e6e85ff0d4c729800703ce396c73083551cc636ac6bd877f010618b41a880cf00f20bfc3d68e5f1bbf10341fb47ad86a6394c6d58d7b010618b4067812103ee09e493f87ac85ff0be417f8e5f1cba07dc13c914e83cf020c00383510066192c32291d503cd36ae00f80888eff007c3bf892f811235ea431d7610ce91dfe3bf84db0106001c1a8802d006601e449780e510c639bc142827d1cbe490c72d492f84d2396c13e8e6f10c718f42718e708eff1dfc06880d9010618b41a98e53019e048404091ad21c21eb472d864b0c8a39c4737920906f11dfe06c83531ca604849164083806a020c23d44ed8d3e4b3c7384161875a3972041c3531ca6033c09084db09ee13c47368e6903be025c0b39164800f0d4c72980cf0242001c26d84f709e239b473481df012e059c8d54007806a11ec31680cf02ce218c736855b1cd6020c6bd892f02c2126472f877f21c213b48aa874f1cb601f40038260925f218c736855b1cd6033c0b0877f21c2455424c874f10aa1e2c72d486382ce00d423d862d0a560d4c72980cf0242077c27091ab012647bc72a8e5b0272193242ac1f72e0e5e247328573ae6239ba276c0330ae60bdc276475d8eba01fa3c5c27912361d76003825a82c30d4c729812102c115ce1a98e53024200d42b982f705f20bd472d8e631cba11ec31694d90c871df447b457386a6394c0678121006a009c016807901f6620c07e811d1af6395c0e8815d2356438404980030e9e395403e81390276126c86f8e6e89db138c738864b04d5122e0678121006646ac1a8826c86af0c14325827106a245e21a9c135026e0d4c2b98e6686a70d4c2768e71060a396c17d8e5f019e01ac0fb835702663954049848b09be1d8a245c35309da39c41838133060239547318e5d072e0c1424544ed86ae0d4c0998e55012604dc09a80cf0d3e397c17a82f71cba396c3ae87a90f1618b483b801b1af609f473784ed21ba399a276ce5b00d613b43b181070c851e2e1a9869f1cbe0bdc72d81331caa0be473182f51cba0e5c09a83b90f16399c31b8a5c8f170d4c07c91a88ebb04cc72a83530d3e397c17c8e6305ea39741cb82f70917396c11780cf09150de624e8e6a86af0d4c07c80e5026639540678027005a03340ed81cf03b239b472b8e6325ae1e846e483031ce235ec72f8e5b04f215bc7338dab091261d21a9c3531cce04dc09a857286a70d4c738878b005a009c03c835701f603f43ae8e5b0266395404980cf0c6e13b41bc8e57039e4d24a8c437981fa1e84c2e8dab1af50d4e1ab869300f204cc09a813706a6398c1bc8e690c5a191c42a8e6686f319c41bc86c690ab1e2c016802700f20d5c07d80fd06a6398c3ae8e5b02663954067812109ca21547368863039e395c3d0985d0e5a35ea431d8392eb12156035809303b6461492e835122f646323c5c02d004e01e41ab80fb06a6398c3c58e710d3e397c7308369081a59623c5c02d0eba396c1ab843b1cde04dc09a98330d251c661b48e6086f30de4431435782ce0d5a321c6431cad))) (q (ReplayFast.packedGroup 6 0xbf417f8e5325fa026c04f8e551cd210dc32187bb10420a540ba84a485ff077c9678e6c85fb059c72d809509be01bc6bd848701e20b8c13c81f704bf019c95441e782ce396c117809509be01bc6bd848701e20b8c13c81f700ce4aa426f806f1af6121c07881671cb60b8c13c81e704b61ec48ba87491236002498641e783ba204a0b3c16705fa0c1433a41af893e19ea0b3c0f10616059cc308e6e82cf03c40b3863f3075059e0b38e6701e20c2c03c986d04d60dd4a6741679642191403c84f9299d03c60378d7b1cbe03c473781e702ce396c322893e82cf397c0f3807500f211c40b384e309ba39c473482fb013e03ea0b3c4711cbe079c03a807902ce39c417d835282cf397c274825f1cba0ba40b3806f1af6019c0d78095232e46c447b87690f7e1dac3fc822f05fe0be4346829507aa398a0d7c25f1cc2397c96d81ae88e3097c72e822f05d201bc6bd8e6102ce397c0f3806701f2136c27b84f91cda39c417f920f03be394a17fc0950ed21efc85e425f80de35ec12f827521b9097e0b38e5f03ce01d427480791cc20bfc925825f09b613dc27884f91cb239b47348e710456025ca8182f122aa1ccc8ce42ff9cc2059c72f81e700ea13a40788e6f00de35ec03380791cba025417490772362455417f847101f6136c27b87691cda1cce90794e71ca511c604f92e512710bfe72e809502ce01bc6bd806705f60be47388e63035e26a212fc7331cbd079e0f38e6709d201e412f8e6905fe397404e924b2486396c49a80711ca601bc6bd84710e6e0bbc85b447183a207743fa42ff9cce13a40378d7b04be39a4913881922aa1dec17f8e5b05d223dc238873710270d44c208e5285ff0a3412f81e701e239bc03c82ff0cf51dee12f8e691cce1dec8ec8e5a8ef70a34274806f1af6489c4099199045e0ba439b877b1cc239c40d781f105f2480a12fce6709be01bc6bd848702ce079c274806704be24d472e832d1cc20be473181af307a61f249ac0792a4a492a12fc1e700f2027c9218e5b1cce13a412f8e7105f603ec0388e53313a11c626f806f1af6059c033828d1cc2103473181af06aa61f48d888f684bf137c0378d7b090e059c274806705e2451c13a8e591cc2107c2068e571cc6074c3998e5d126a61f48ca950d08e1079e73380f91bbe0cb491b84db09d201bc6bd8feb1cb6618c72b810704be39c427d84f503ce39b47349195012e379485bd8671cc5097e0378d7b05e2451c13a8e591cc20b042068e5d035e097c39b90b6a28f01bc6bd81673099079e0378d7b09ea079a7f5d2370e2a03c4737980d0c7e39c40378d7b1fd639b412f8e5d11625d826efc0f9065a143c7304815890e617a3fac7f51cc513a66ef877b1ce2205472d86371cce18b49df8e6900de35ec2748e65215a03e419644e989d2010c248981b29f5377e40a8e5b0c5a377c97683291ce20bd431b8e67277e19e26efc8151cb60c84153862d00de35ec6ef8e670c6e121c7388f411cb20b04858912389ea19e27a0c27504560104971985e9bbf18b403c93bf1bbe3cfc27c8e709e7f1a0c3394ddf80ea03ec018847a902b18b479f40f180de35ec078862d1bbe205279fc06f127e35ea6efc0f128aa01e431886331ce2399c0bec2fb250903c6730817d1bbe03c48fe4ddf80de35ec0398e5b04fa01c40b38e6305de11ca40ac93f1cb51926899826a82fb05f434d8e7082fb51540378d7b00f20bec07d8167093613e427a8e671cd2489c40d875302fa192479f80411cb250e440a8e5a8c9301bc6bd827d0506396ca1c8e5882fb51540378d7b09ea39a427c8e67244e206c3a984fb1cda126c0b388151cb6192403e806f1af6001c00280430082399472c914304664f8c1a8837302f920560378d7b04fa02023fac4131cad01be3fa862d22de448c0378e5e8feb1fd47379147102a399c3fa8e6f22e6396c319986100df20547338f411ce21fd473794550f42395c037807905f6377c07d8e6902ce137c24284fb086e39b423885ff232a20b4288808d281545ce7a08e710fea39bc18295df22de5d7c3529818a2df1fd473791478236618240acf411ce2205472f91238fea61da86ece5f1cb21cce17a8732a17b0ca415381f0a16f629c73447f59e8239c43fa8e670f96008c04447f58f42395c3fa8e5302ce006c72f977909be074485b98712da942de00d8e5f2ef21fd472984df0f42395c0e88167002261c40e64dab89be07442418dab00225b527a0c01b30d936ae2418daa8feb1e8472b800700f21fd40ea81d3039e39b47318e550ade15c473398731cd213ccc2185b3096a42541d594e09bbf13d417d98828feb619400380790fea399c730808b02de0224073856b06ca008c86f47f5b0de137cbbc87a11cae059c23e84331bbe157c73685ff0fe9377e219847d0f42395c26f977902ce39ac30087f59cc201b43d08e57000e01e40b7915306a2398c23783fd102e46543ce87f5232e082c99a8093033261fa6d5c1d103991d7626f847d251915b67338e5b05c601b40b384db0d3e39c427a84fb1cd239b404b843707de45cc003807903aa077c72b8e530f4235ecb948819103645543a9856d0eb90dd673884f51cd213ec73683ef086e025c036816709b608e472e82e122e64ca40ef81e106e92c868a38b2090ab24fc2ad8e6b093213dc72f856f3062394c42a87490eee) (q (ReplayFast.packedGroup 6 0x11d4276425b81e2059c72981d11cae077c73680fd00de35ec040985d0932622473342558476397c0b38e5300de4ad46bd425382ce394c07880fd00de35ec04a809301a6397472a88af0f5d08ee0f3800f02ce394c07880fd00de35ec08e8e5703a21ebc7308351081a07dc04a809330a107de0b38e5301e2047472b81d101fa01bc6bd80672561079e00781671ca603c407e80e701ca037c0378d7b00ce09e421d82751cbe39bc72c8e61023a103472b81d103ce20743a481f683cf059c72980f1023a395c0e880950126614c0f341f781e203f4037825f1af5003e0b38e5301e203f4073806f1af6019c73181dd001e396c1aa81f6801f003c72f82531cc6004e0378d7b2286396402080f102ce394c0ee80fd00ce4754bb0823b1cba61f43a690b4801f094c0378d7b001e09fc13c82ff1cb208cc72d400f81e203f40378d7b00ce059c7298e6303ba003c8cb91b12312095472d835504b6004ca6c425584a601bc6bd825500823964134c23301e20394134425582ce394c73181dd00de35ec03380f101fa45fc007c2531cc6059c72980f101ca0254001800f1cba095472c823505fe0bf43a4917504b6355c72d425b86aa096a17fc0f101ca01bc6bd827904d2396a17ec0f101fa01bc03d8d7a84ab094c0b38e531cc601bc6bd827f04aa396c1aa892684ab62dc129ce6304a6396c17f836d1cca001c04a8e5d0472025c73480f101c25cec72c800d00060d440b38e5300de095472f811f05fa1d243bb94d885fb01bc6bd827f01e203f4073807f30d60bf21bac15d22ba5dd21b6c2ff001a000c1a881671ca6077407880fd00de35ec248943b00f90bfe0b38e5303ba03c407e80e500de35ec033881d232e1d248ca825505fe397c7328375092a09fc7378e5929ee50cc733862d0eb90bfe0b38e5303ba01bc6bd806701e203f440e874901ce038406f800704aa397c08f8e6106c60db41308e59008209fcc35922305fb399c24d857284c308cc9f1425580de22c46bd425386a2059c7298e6303ba03c407e80e700de35ec03381f7ab1e40ec13e8e591cde079c40e919723561d248d8800500265c1c03e82611cca121c31690ad1ccd079e07881671ca603f40378d7b001a057431090e11cca1d3cb83416783ce396c129989504aa03c40fb811d1cae03f40378d7b00ce059c13a8e591cc20da473181d305de207404a8e5d282a0bfc1fd82fc85ff079c72d806f1af6059c13a8e5903ee0a3e160832682cf079c72d825306a209548ba80f103ee047472b80fd00de35ec0338167118245343a68e5d0e32398c0e982ef1352207473884dd051d0bf60f38e5b04a60d4412a87f101e207dc08e8e57072a0f8473181d307b9094e0fb806f1af6094c72d893f0dc60bf2129c0f103ee047472b82ff1cce15bc73681d509c2158c735860100de35ec24c88e904aa03f40338b7518fa26bc129881c85ff095440880f103ee047472b80fd00de35ec003848709be373cb948e711cd219c472e82e9131e075449742fd84aa204407881f701ca01bc6bd893f0c5a53ac2b58e67312a489212ac1f700de35ec12a8e5b127e1b8c17e8e6b0ab244cc8ea825530f10bf6078806f1af607dc12a8e5b127e1b8c3a480fd01c2037c00384990f5a5c1c72c8e65228608cc1b993e284ab1d2407880fd00de35ec0b3827d04ea0954737425fae0e1eda0b3c0f103ee047472b80fd00de35ec9568e6b0ac6157c7338e6d09be07540b382ef1cc214fc73141f783ee399c2b18e6b00de35ec24c81f71cce15bc73685631cd601bc6bd8e5f03ce396c07880fd0c8620b427085fb0a22122c352940b0d3e1eac73741f783ee1d2440883ef1cbe079c72d82e300de35ec078827922ea001c08f84df08de005c12d8351038507de003807902de01bc6bd8e5f03ce396c13c80f101fa038406f800706a21b9c0fb8e6d0ad2157c73584890f5a01fc72c804305fa43549f18e6483ef0b8c0378d7b04f213ac0b381d51cae617440a878b00124c343d8416781e203f40378d7b00ce121c0b341e7800e01e4c2d816e82cf4aa4001881481e3079c733847101e213dc8c08e6c81e3079c733807500de35ec07881671cb609e40fb807905fe398c9f88e5d04be18b483b91750e9212942b192ad1cd5129603c81e71cce01d417f8e6327e2397412f84711ca6075c72a809b1bba03ea12fc2ff1cc611c4078825f1ca6077c2768e6c84bf097c0f38e6702ce396c07881f700de35ec2b1856f1cd639b424c85fb277e190c734882d0a22122ca0542ff88e2079c17f8e6688e311c472e809d03ce399c03a80f100f2129407d83013075129607881e71cce13e4c1d447184be079c73380f102ce396c171806f1af609e40fb8067012a453c8cb862d0e9a0dd4732843f29f260ea1bac0430922617a1a9c1d11cad0bfe0ee81e130950bf6003807902de0d94730425f80f2079c733807505fa136c07881671cb60b8c0fb806f1af609e412f84731cc64fc433a42fd89c239b407881671cb60b8c0fb806f1af609e412f84731cc6079c733807528aa4b5a12fd89103cf11a407881671cb60b8c0378d7b04f207dc03c984f0ada121c26f8e710e5a18b40f38e5d013a0c0407d80711ca60bf4453825e85fb077417f8e6283cf059c72d806f1af603c413c82e309be07dc243872d0c5a613c73884690ada08bc0f38e63060e) (ReplayFast.packedGroup 6 0x3dc444e88a30fa61f9c40285b10f91246e36c83d106661b34383885f0e1e1c7c87f87df0ffa1fbc2ec93990b635a2490096a686df51d49bd40738b124dea00cc30703ea24bc49a893900320fe40c387cf1229006618381f5125e24d449c83c3039604b41f096970032026c3738073259e5a841b7974b2d46017c31240738dce0c1c0fa892f126a24e41e181cb025a0f84b4b85b30b62006448d809b259e18f4c198371067e15ec039975d023e105620a871680e70534938401992720f2434180730cae00641e1892f279501ce967830709f601d403986e32f21006600c89b107e626ca49cc30703ea24bc49a83f5030e36e427d83bf03960eb40c1833d299219e449c8d5d09b126a626f932e927f07441044939a3ea12d249ac1c72f0255d2497c5c70b9a245248dc1f5060e13ec96b93f101364b74bc094690b8e46da474c521095e5ed42a848b19f4a5a8a457c63f2e9d229e896889d111b1f9c4239641073521560c7819503de16da40cc0a105563f22409c0e525d51fe60e88e468feb27c43f8ca91028a28da3e7c727299503462c5883d108220443cd846f01b2034410447b787960f5467447b1a576456495147af824a105a3d6c1c700b207123d5c05f00b607223c5c13123c11e262f786148eff0ef414e97e70b1a4a723bdd7110f791dae09681908ed304b40f181908ea301640604737aeaa08847da47338caa194c341865711511cb66598ca48e3319e416d84f529e117b62f68c7e8d1b00dc15283010e5519ee7098643892240822b9c049020206749fd817a8adb1c2caa74559853a0ef416d453f8cfa3dda276c6cd215513a69f293d307c204cca1f838489b70f140e244a58da22a7224ac3172ce9122eb1286a688eb56d41d84473806a008c0a744718c8a4efa21dc09f09e6506a207c1ef21290fbeaef867487bb576c2488e4487471b84894931306fd0dde0f1821e84c301cc130436d8eaa1d2444485072f290d4e28f97ae85ff0514a8f853c85fb0ad4147d26b069109a6341867484bf446c438425ba1ae55fa12ac67f0e1d094e3c4817a848f21fc1ea81712712226211dc29d0cf1081e257867883ef0efc98841e78e0e1a14885416789c2078440e4161860e507a078c12d2e6903867958fab07a20f5452840838e22524a03dc10f25fd01e602e969480df448c349401381320efc009403b822e0b14a0b401381725b22007c4a90ce5001e003835102c2396c0b38e53001e03c400991431cb2091cc54401380de038411d400780de0384078811f02c2396c00781671ca603c403d8e63000e39741238e590466020a003c07b1cc6058472d801302ce394c0378d7b01c203c407e800700f208e40f38e55249e00ec0208e590582093203dc0f102c2396c00981671ca601bc6bd800f01b6035c07e82f31eea39c403d8749111a56220f3c3ad284a4f7484a85c72d51058673080f1001e0b8c72f82ef1cc61034b2c81671ca601bc6bd80f101fa058472c92110e921ddc00780d72375058600782ef1cc60b8c72f840d05d20a3c72e4013801e01bc6bd80131cb60b8c17782e904ea397c7318e5d1cb23984206828e8027003c06d806f1af6058473182e51cbe22c40094161801e036c0f340e1801e03c408e8e5f05ca398c1708e5d05ce39c41718e5b01b601bc6bd80e125de1d22070c0f1023a397c0708e67001e0b9473182e31cb661ac8be40e1801e0b9473182e11cba0b9c73882e31cb6615484c400f82ce03c407e806f1af6003c0fb80e104a6138427181611cda39c472d84731cc25f4473140e1840e397c0378d7b04f2038472d425380de081c11dc11f01e103861038e5f001e01bc6bd80e1307d081e0fb800f09be399c06c81671ca603c407e80e701ca037c0378d7b09c639c427081611cda396c730988b1cc6563c21d8e6f0c7a42c20fbc00f09be399c06c81671ca603c407e80e701ca037c0378d7b06a2058472d84e309ba39c473484450f5e10ec3e58e6e82c3137c733806f1af613842718e6d1ce2192c42a40e1846603c4072984904d5003e00781611cb603840f3d85502ce394c07880fd01ca01bc6bd826f228a396413f82831cbe39bc08e86451cae4cbc73340e182ce394c1038353040e096c3a48811236a059c72981d71caa003c0b08e5b03ce07dc72f800704760dbc1bb82531cce038472c93e11cba08e4a1293dd07460b72070c0f101ca038406f800704660984732877f0eb9094e0b38e5303be39b40378d7b10aa159c326423b81e2081c12d8749236a059c72981d71caa003c0b08e5b03ce07dc72f80fd01ca01bc6bd800700f2094c72e823b22f9094ea12821727bd08ee116927c840f003c0b08e5b03ce059c72980f101fa01bc6bd806722fe001402091ab1cb20d4413441e782ce394c07880fd01ca01bc6bd800700f2025404b809301a6000c0068e5d1cd2395403d8239075a50943a493dd212a1ddc2d6815d2d52102c76e416183ce003c0b38e5301e203f40378d7b00ce357c6b0823b1cbe05841fd82550e921d3c3a882530f3a1f3c72b831f03a2081c33f881d01264ef212ac1e701e203f40378d7b00f6096c001825484a7103c73041618476397c0f3800f02ce394c07880e500de35ec03c825304aa075c0ef8e551cda096c3a4917504be399cc278e711b720d441fa914d02c1097e0b38e5303be39b400786a50d3e)))) (q (q (ReplayFast.packedGroup 6 0x31d419a871526d605c47ca976a98d731ac56993b318d931ae36a86ef20f221ec43c8e570fce42441ea887f22fe21c21acc715233a0d6452845758dfa3c121acc3590aea28a251ecaed19a24f4466f457594c2097c51e8a5b291e278a1acc3f10b0216541c6835917ea3174632840384be43321acca2902a60ccc12f8ee31e5e0d641e8917519bd097e4f1814514ad056e49c867d078a0ef41e087150e2631ac0ad825f080648446068cc115c60514a4787d5240e3312201c4a70a4e12bcba8957d1caa43e49928e5906f2189212fc5271952129c25793872ea239542fa8dfb2529056e63583bd07821c541e289390cfa100c678815b07aa33ac60e8af11cde05142eb825f0f91056e49c83bd07821c541e283f1080631ac33e8cf107aa489c8d884a709560ce4293847b223e1b7c2ba857b0bae056c7b851b187821c4c3718e61223f0e2c817904a99e3149c9168cf088070ef41e2867d12721c5463584030b3639bc2eb85b1244a48422d8c3cb067216c46dd4e6f8a4e4dac2db93251aaf15e42be844509e24392201cc6b07961c541de83c50cfa447c2018c3d158e39bc10185d7294e4dac3fe81711aad100e1de83c50cfa31ac88f85272fb60f2c293840323625daa201c7ef0fce228c3fe8dbb159e080c201511f8e2a149c917922718a21b649c39751040e175c0b8911ea45f1c543898c3918e317ac3094c6b87820ef41e2867d127231c46358527245b4e1c912c4a70a4e17d425797510ce643e472a8dfb306618928d8c1712ea131ae6458c6b19062fec56a91b118b531c638a871318e2322c6358c8317f62b5462d8c87028a17ac30b81f91ed531c638a922718c230046388ca10e260f3491286df0dfe19b464e953316a1489e2558577a63a17ac2bb5225a2064e442268c8f15b631ec17f51b1828a46c28d5c4dd235548869928578a42334ac5848c3d1992322c0a2833307960d2c3e887d3234a1ff4b8f840102e2080cb5c8d36a413175c9904e6f9b7639bc44e8c390fce5c3cb5c520783f25af21c0c64d070145f61e08392a23f0a34aa94f758dbe5e842bd42ef85de0bac7ef49398e261c541de83c52412118433e83c112724ebc8c08f752f32175ca4c917c92730f0433e920908c21c4c38a83bd078a1dec293859b0b02447c2eb85f50aba1b1c6fd8a65151624e48f08a88a2fb29945218a8b13d239bc542511f8e2a4dac88f83bd078a4674904845f08ca149c903857f0d8e04e48be52078e2a0f1490483bd0e261dec33e85272dd61b0c37186e711b2481c01983c1071a1184136866f0c4a0b34a7e8fbf1401481e22f84650072481cb6852098a4e0f1438a86bb0aa248442ae9208a4231c542938551241f0f147d09776a4133e84bcc814e8aef149c9b593250aed481e310829b047e5d3c33a52038d8615ea3bdc5270dbe5554b1898070b26119422f877b21e619b42bb968f0af548061b083f0a3fb5c84abb51ef83365a228f0c3cd113147660f68dfaa3ab304c611957718a1474eb5c85eb2e6e18628ddd7551df546c61018f6aa33b157c992936aa31b1c541e29185af323dd28c0d6b90bd649528bfc171271145f603a9695046e08f431290778f9619d23bed76b07324a243be9076a2eb520460c485590aa16f28b9c139032945be285916d8a0e34b27dcc1cf1f71457633f949a89d30d042745159839e5b626d5c10f1b5545560e89206895712acbb4514f812a5eaa8a6c1092f113eee1e18fbaa16b173485a50ab8e0e42aa8a3c279285945162729572a28712e4c4f454d8b921532878c4df21e144ce2e79642a24f03fcbb75123807a5e5200ec0310039447e2e1936e8ed306ac3b4510b8a3e5e7a0cbc1eb032d4416383951681e711f4079501389e6404a86ec3bf2d91435e1a09670a17b1b349ae50b78d964c0285ac7132d8942ae366963e804b1744949401d803a009280bc6e7202d15562e385549e933d241285099822a4cfa835c6c90d9a31220b2c11502c93fae02f91269f730404bf64f75829e054c03086ba9c730aacbc2441580be00e40a793fd08be5d02204c409082924ee360893a87bb0f7424195da87bb0f7424684991c710f761ee906a86070c0c1374f2b8e163ee2497c1b30a01218649788609dbb4f34ab54d578fce5daa327c6dd0c9e194c31283051aad39c63e382be9cdf080c7b94e6da87e0ec2735c265047d15362cb854c9cd31c9c2e6861c9ccf501c376473f8e7e51aa72fc6d128d6397c4424e658cfe3dda731c6dd1cc319b437f4e5f900a594a72ec69907fd100e35184029cb719fc39c47a9a3ae5a223d1c67f2bc90cde0a2853c834705140d142459a9a05cc58e4141867a04e4b9b406b84e608ac03582af008e02443d492e10eae1e8c397916d0a72091419b867d028243fa72cc6e30af5395e67d814515f52d4e5a984b101f631fe2fa8c7e8147028c84e82be9cab19e4729c67306021a4a3dcc0950f71391e08e82249c8b5fac2234de58af604acb2f4ddf854608fa6eec0610a8e43f40aa434d866a0d326e7c37f07020c0c3244db98d964dfa6bdd11f06b9358636a8d5f8d92474a4d9c9b3142d33a611a91049643149c9c347478e0e1d1a4d9c583143526c6366870710be226ca2387fd0bfa1002129d2c12d4e094c9f049af80921154bb380a692732964bd48a54926b0cd438387152c8924be40296888b63) (q (ReplayFast.packedGroup 6 0x1604baa93f48403269c6828afb0d9222443c993af19f660b472b81a3257e3b947a581d3040246aa301c0750ef61b241de83c50e16217c42d814102b2175c3018c51159e55ac2c08585275e311a301c70b0ef61b241e281410bae0f0403a86030b025d549fa8aa28c071c2c03a83bd078a1deca5182410d92222c8d281712e260f24764828d066a05042fa8dfb02b24c94293857b275e31ac58c85b1161e16143018b1a98d71b244488793078a5e3467581a52ffa028418582d68ef70f141de814102b2175c0b88253078201d43bd8b1d1aa231546848cdf04061b3438593f5112216043c993af034635123bdc3bd078a05040ac85d702e2094c1e08075054e1dea430c3cd0e0e222c38f91a50d665a9a3bdc70718d64ebc2c089390ef63484613477b8ef6313c566956b040621823bdc3cd0e0e1b343bd493999b242fc5758c17040624e2635c7071f0e217c39c888b1122227488391a50f2631ac66c90bf15d6305cac38cce98d70d64238c3cd2d6a5a9a1acd8290f92309a0c4cb1d18aa337c6a2870b06b105060c485270e2a16dc1e283bd264a15fc22284f10af201d4635865708e205047bb8581077a298432b8075195105061e083bd0a4e437c1e29201028205c412980751992313c5668c2718aa305c10183cd0e0e35a493b4cc99992348636687071116469453796c114bd33266a8850b1a4132a63858e9298d731ac0c44b21820202a2255cacd1d2e2b3a238c44509e24c9423890df23b20dea0c4c527078a0ef4992857f0af20f0425580f501c606245908bb5068e0084a1a90d501824cea396cca918ca1cb4b894ca9995221fcb8f8d089953337c85f951d15d52d0e74b92bf18cd2cee1e5976a8957149c1e283bd09551dee95997128b630f341e58ade84a70f141de82530dbe149cb5c85eb0b2a4882129c7130e2a0ef41e285b10ef601d41e08253167630245608c19181e304c3838e9104061ff4202831b16652cee1e083bd078a01d42d882530e261c543bd8b3b19a20f141de87130e2a1dec03a87070dbe149c12f959b21fd2cee1298b3b195232bc2828ca69677094c4f186cd1676224441c932d168633142298cbc96871b343878805040655444fd4b3b828a558c38386b71992336c1a58203216e130c0d442538e261c5412946ad99da114c67242538ef6094c4ef870b16861ab474887fd1676500cb4446ad8e16311c62083cd04065a2493b87fd0ff61aa435687e72122447490496a684a71dec1294aef95de160c57b42538b360cd4366870b04a65e346cb425393d60cd4366870b2946222c38790ff1f22469440281430fea40e436b89e5079a1c7c8f3968903aa094a7c8d4a304824712737ce910ffa277c51a8a3b158e28aa6cbd1710e1e2014583c9eb304e299c5478ac784065a2249cc6cd27e922c67828d97050a3be233dd01f0d3e413a2d8c6df0a4e0f141de93872ea217d4255cdfb0d8d0d660a2917082b70f34a99407580ea17d40ad83c5077a0d642d880750bd6175c1de83c502b61b9c49c867d0a4e0f0438a87130f7a12ac33d944b0dfe19b4b5093bf2cd512ae38a83c5077a056c46c85272dd612ac458467b8442054c1c995c10cf63e447da819b1e6d19ee5718af1158e2c2458383350cf522668b193b907b919ee36891e1290233040a28ae28b6301d42f589390b321c541de83c500ea17ac49c867d0a4e0f04aaf85b1006e00d401184ab10aa4edcb4a86fd0c5202241668a0114e6299418d867a8b6301d42f5955f0e2a056c33e85272dd622c4542850b14e501d60ad86e70a4e1c54b7583c5077a4dac2db9325274601d422285b1297a531c44c91c48b6316c429387150b6e056c1e283bd26d64c949d183c118d611c41c9837a98d7149c38a85b7078a0ef49b593252746111403a96eb298e189444cc24b1ffd193693d96c08c0719341c245b182b60ef438a936b078a07b41accdfb2d41056e0ad858112720f141de83c106b231ac44c85b107960f3456f9809028a4334396859502a60884baa83891df516c638a87130c0607e42d885eb0c3133ae6a18203161d16c630183c1078a5d54301889918d60f041de83c51272056c1ac85270b361c5467582031cde5c4c0b885b90bae16c44f04e6f878a31ac4f087e70ffa1fbc4518e5d23a133ae19a859b149216c42eb81d526d605c4b8f87e90fde441c3f088a306965a348e88c7589de3d22301c3c1077a0f1449c815b06b2226419a8c6b0b02149c2cd871508021ff440187d30fce21741a5971302e25ae42dc85d70c0631d40a28b190b622b6a63acd430b62323a44cc899144d1ea63d4937a91330f041de83c51272056c1ac858118ea226451d4c7582b631d42ca8a3898eb0f141e08221146a0f144ef815b18d6080c1e083bd078a24e41ac83cb07e20e247d74c6b878231ac51548998db20f5438a88990dde175c43d936b0fce5c3a635c3c1077a0f1449c815b06b21604293871518d60f0451f83c1077a0f1449c815b06b233ac73785951a1232cc63a4e6f8e2a33ac9b58171078a24e41e083bd02b60d641f88e6f19f62bec81c97551ee344240d14e6f878a0f041ea86d910fe1fbc451871d0d0639ba771c14514cd39be0a9838919e23ce2675c3c51272054c1e083bd02b60d641f885eb071233ac1ea8f2f19e340145334ceb844233ec81c91ba98eb0f0449c83c53052) (ReplayFast.packedGroup 6 0x5d4575433b8e0e2b3456086d12a9e1bbc1e688852b3a201434c91e683ff050403a85950b2201cc1e283bd054e0d645198a2914720f340b988a70bc2177c36883cd11921ea4377959d03fe21ec3f396a7073a0cec17687b886b30d64255814504be19340b98a8c86b30d6454995bb14ad0d668668a9b14be519c19a817310664694b5341418b2216540a08a3b152a05148668aa884a710043fe87ff0fa621f49b84141878a2b3c2ca83c50b2201cc1de8141161d06263328e92828327b40a0840315d505060ba8141095505d6a8f9466828340e4866410187360e640ba822d0e6901d62c8859500e60f141e0807513ca16446148101276633ea080c5951a1101d61e083c5077a0a9c5158a6f13ca1c1c7c386d114d2234c5338a5102e614540a2853726fe20cc41d9091222246943ca87db0b4a16842d39713225e4d8c1a685e107ae12fc0238101234d01ce1e283bd07820a9c03a825300e617ac0c482010b021c4c38a814114e21c1c7c38739220e3a5c1ac42018e2a1c4c309418980e608042c087130e2a0ef40a096b902e20f1403a81890ada0e04c13864d04bd15b60c482010b0201d42b6460393ea277c32689e28adb3e341c0ce97147506261e282530e261c541de807302825ae499285eb078201d429381890ada1b9c9d194bd0726054c99283811bf607b41bd864b09563ce22b6c15307e20e346598f2f09572a4c4f98145147108061de8073078a5ae499285eb263a149c6ab41418b224604892407387820ef41e2825300ea149c38a80730d9e1b9c1f88141095615b4383867704021aa4301871f2c922b4238fc9351d2d180e38386c907e2525462c86028d531b2474b8589158a180c1e883cd17e908062b683c1077a0f1403a825300e61b9c0a084ab0d921b3c1008e9718122fdc2c083d50e3e4ebc2eb918c84031c1c29387150402592462b46778ada0f041de83c500ea094c03986e7028212ac36786770ada0f041de83c500ea094c03986e709561b8c35446778e2a1c1c29382012c9231822b6c3c1077a0f1403a825300e61b9c0a084ab0d9e15b4628820119b515b603986e707820ef41e287150a4e01d4129814109563eac33b42018e160cd4100856c8cef1b241f88677159e180c61446778e5a32d433b8c768e5b1b241f8860315da2b7c33bc70b2c91180e9ad838d1aed12ae2558b1d1aa231546848cdf194a080c366867689572a84659870707e212ac3018a6f0e0e4d6c48d4603959a4d6c61344ab871a35d20a0c0730dce1b8c367825307820ef41e28075054e180c0a08f8709561cb449c885b0ef524e657c891b95d6246c56e477b8e0e1dec2c293528ef726c4579472d8e0e1c5442f888b0ffa46943bd885b0e3e175c9b581710e5a5c4c9a985851955216e3838cb3207a4d4a3bdc70710be1ff49ad8ac7196640f45a144ab8e0e3e1c3bd84ab26b632cc81e8e9689572b34255858515911dee6138e970b0a307a301c3c1077a0f1403a825300e61b3c37186e70282180c62786a9989a304cba18c008c0701cc37383c104a60ef41e280750d9e1b8c0a0870713a6180c574978d1999180e03986e7077a274c1e08253078a01d436786e302821c1c301978d162e2c5456d8fc71565180e03986e70782094c1de83c500ea1b3c37181411a8234fc6478fc7170d05060a08c511632336c6a189d30e165e320a0c1891f0e05043858a3d183105060a08afb18524dd467d414182822b3ca008b0e8283080c9a992770b0a6022039c3c1077a0f1403a80730282180cc1386a88c073064623870b1cdd050603987150a4e05042dc85d704a60f041de83c500ea180c3bd85812eaa2a8c36493f50e1629823bdd3af027e28ec354d18714c119de38583cb24ed180e2eb8b1d1aa231546848cdf04061b3419a870b27ea08062c09633275d01ce0a0825307820ef403a8073040229bc301852714be24d451c46038e0e1c5429385b90bae094c1e083bd078a01d41538939079a180c35486cd223a313c76e8acc8c071c1c550885f10b655ac4f942018e0e1c5429385b904a60f041e28075054e3e1c39c910704020d661ac90be84030ef41e2807504a6175c1008a5f1f0e1c1c1e695fd13e63e1c101869f1e5508067c387070e72441c6a08c4f19b25bec58b40738e0e1c5429381410b72175c03a86c90da2217c30183c100e619dc100858514cd19de03983c1077a294403a8677027e4ebc2c08e968cef01cc1e08a2b066a1c1c03a90fe8c074e147b24201878229ac039c7150a4e05042dc85d7077a01d444d8f77079a01cc3338b6080e7149c38a83bd028216e403a85d70d921c1c42f887b113601cc1e68a5282830f041de83c500ea05c40a085d702b21dec36482010e0e217c42d889d0c06218433b94470b024ebc65c4677a3aa2b04ab585810b0a4ebc607460380ea1dec36483c1077a0f1410087070282175c0ac885f113a19dc30191d51d2e16042c293af183d19de57b8e970b0216149d78af28c0708043bd80750e0e1b44bb683c1077a01d41e2814102b21dec10081710bae16cc30186c90e0e217c44e95810da24ebcaa786830b0a32ac33b8ec88c071c1c65783352f1a3a5cab38cf485d755dc8f296c084030ef4530877b0d920ef41e281410bea063c09085b302b2175c992817104a60f0403a870b111646943018d0518523b24b8982eb0402))) (q (q (ReplayFast.packedGroup 6 0xb0c51d982713ea2a743548a9485870f14389871500e2160430985d72d86079c16183808bdf0a3433a42c38cda0f3416183d713b627e450496fb223641421ebc3cd063654cc8f387f5146e0b1ea4187fc85872a44a998a0283cf0ef453083bd14520ef41e28713058e1c54038858128aa1cd42b6861303ce0b0c38987150b02184c2f796c30cda3952161c67105861c1c1e282c70e2a01c42c094550e6a054c3e6833107ae43fa3e6c2c71b661f341e083bd0be24de4b6186e7070a19b4a1f47cd8dce1f320f3c1e70cf11f362b495e08f73111483b4735ad861b9c28f910b224a551439a41e787020b1cb61945500e2160437383c5077a1c5446789fb0636079c28f910b224a1cd6bd085791eea11cc2f78fff21bd079e1de8581119e1b3432b866d277e294c52e81e70cfa29542568899095219d485894991f4a556c16b46cf981e161c6054603806a008c0ab43d78d461a5c79642c7a2fa01c42c087150e260b1c2f8816d0c2e5d1cbea42c7878a100c389871507820f140388581077a01cc0c982a702a615b477583d71b3e019c30e806502161264b368115023a3cbc0038f2503b20b9401e84511e6a180c1638f2305261eec3a6807c8c073c9416b86710d3e3cf21ebc3d700e2160430143d7878a1c5408c806487030f041de86cf0e6a1f343898715078a01cc03885810702449409f910b054e1ee41a587d10fb64694442883310b60f5c57c485b86961f6c44287d90f261f4488891c915f63404897817303f2185c2eb85a10d625682419ccb5239242fa3e6c33106660cd4a648c5687af33fc68481732e260f5c65947b98cae1c4c38a807300e21604367959506a6189416386132ef619e23bdc4a52b411cd61e083c50e2a01c42c086cf0702309c61487350cca306a39ac53f06a630721c0d1252216147c36f83812d851b3e03885810d9e0802396c173028a3dc238fc6910ce51b3e03983c5077a0f042eb8a6914ce2794528851502e6168442491072df628aa33bc1730ced1aa60b985150cef581c3e445b182e61454b9c976a8b4f05cc45340db81d63ffc06d44c5828a333a25fcbf515a2051462e438d98322bb40a28cd086ab301c18fcadf028a3252138cd01185233ec72b817484a701d45704177821a0c7c3e6820c80eb16c403a8afa81b71b9c8bb982480eb0f54569407180e60f141de83c10e2a1c4c153807500e2442c892814f116611cc019802d025604bc09680db1ea201a4aca910b0a3e184c30e85f10bde204ca56934707ea507407e81191d0a3e4c7c48dd305ca077401e84511f3a53bc25b91a71156137c7cf8f9b0c8e11ea06dc071224a0f14885814f025e04ac016803308e622cc03a95950a3e094c1de83c10e2a1c4c30188130c26175c2f885ef283a52b41fa811901b6195cbff90ad02ee3dd4bf786830dce22a41c68cb3209505de30985ef224a442c0a7812b0066565428f90ad1eea5fbc373838d04e238a482b90611fea613c81340db87820f14153807300ea01c489288b30c06204c389871504a6442c0a7812b0c2617bc2f89347077a0fd40198473005a52b408c941d025e565428f85f901b605dc25f835329dd05de34983551cb1036e07e80db2ffe1a4a06dc0db1dbe1a9476140db82ee036c70f84bb11121d7c418851109361a2c83f44bfa0821a7c83e417782ee07640eb8f5e86ab191c349417782ee386c3528e4e82ef019c01e845080e3094c0bb807500e60f1438a871302a612fc2f885ef06aa01c42b785a71e8e187403683bd078a064c779807107821c54153881300ca433c9a383f501fa04746d488ef000e137c794803d03b20b9422891a7098a3d2a2d3c3bd078a064c0a983c10c06204c9a385a707ea23ba301c7150e2618721abca8d028a28ca1aac3bd078a12fc2f8807507821c5438983552cda087430e4355877a01cc1e284bf0be2064c2f7815304a605dc03a83c10e2a1c4c153861d00ca03f408c8115023a23bc2d38ef31dca3ca46d4800706ae00f478e835504f245e43bb836c8b4f15b41e68ee3145515b612f8a2886af3bcc7728f291b52001c0ec806905ca00f42288f4b098a22ac8d388891e9a137c3ac8f47231260c41ab44c5896e130ca778f4488a312ec22844bf80ea0802129c0750e2a1c4c30980750e2a1c4c30e8073077a0f142f88a3b02ee01d41e087150e26019408a825314c1114626e91a684a717c440983f5278a064c2f78a71066a07e41298153304e001cb7b8d3d21fe0bfc262844d218234c2129c1f90a3e442c892814f027e43cc09784511f2605cc12992c31a991146892813f0a3e4f2419a83cb2dee326c37383852fde5cc4c038d4d094a52020bbc3c502ee277a1c0cf752f420e020bbc07500e60f141de83c10e2a1c4c0bb4403a21644941ebd499029d0d6636f8c1482ef27b44f189f513ca05dc36f96c306b25e8428f96311eea442c1c0c57908e6053c27b812f21bd0d66b6183cd066a0d640fc96890ff642443368f8313e10d661e686170bae0d643fe91e70636276a1acc9eb0a2a1f9c42383990b3e0cee14681ff893e19e20bbc9e513e61ea48f0814183f25b5a03ac5f900e60f141de85950b2201d40a081ff06760d6436886ef10f622144f689eb13c622ec45b89e70c061f9c41a880502ea11ac0a38335079a0dbc3d491e702ee1144080c10d02010d6658984ab161a) (ReplayFast.packedGroup 6 0x2902100c14100e201cc1e28a9713de05cc3268aa283cf1b9c0d7c51f0aa21194b5b8d4a82830ef40398715028204fc0d782010a3e079c2a842018e1229620f3ca530cca3a4c33e846114a906be1de81af00e2304c2858c0a835f0ef41e28101097e050403981af028a2b9c484890d0e12145455586670de23a4c43d867d106a2b8c29a844d293218a47d2824926e643e20d7c3bd078229440a083bd078a2b940388ccd04062d7433383252aa105061de83c5027e1c542c0939500e2050412f8c0e828316145748145182504061de83c50202278c38a83c1077a0f140808a5106a204fc038856d14b64e54101858101c23ea2080c3c1078a01c40808141305601cc36a86ef10f620d40d781451846142c60d41af878a0f0457a8ac308d641ec94d4147848218a20a0c07100e60f041e281010e161b5409f83bd0e2a079caa7867d035e147c0a38140835f0d4467a8cf315e606bc13841e78e2a0f0437480710b024e5481741af9a9e17642d341478daa1bbc43d87e706a2051c070976a828f05cc534414195e64e94578410186721b5415383cb0202422c7d48efd10f621e416987e70fba1de40a3908682030f2c19c86d5027e01c41e28715054e16049ca81010fce421cbb58141080251343ff92890fc21de40a3c35d23320ba4117829082830f2c08087e72ed61ba40cd8cdc82030f2c19c870b0daa1b243ef87fd10f6470c1ae835f07fe1bb432c86a125661df2038c073078a0ef4038838111324f1408081af028204fc8928f8703ce08042c083cb087a1c54389885f028e07e430b85d70f9a54d20a3c6d50796051cb264201827e44940f3820105d73c7c5874201827e449410083cb06721aa40a287df0ffa21ec8e18b8a84030f2c2c087150e2608045678c4b188e05cc2d8976b0bae1f9c30b87fd23c508061e585810bf210f43f3976b04022b242c38ac4848b13d425a420186721b548908173033659347b98c752899079e09f9125095505060808381035e0f2c19c87130e2a0ef4038858103ce226403983c505d605041a587d10fa642443ee91a50ffa421cbb58d8d048a1b647b58d391b765a348f384ef05da5a020a0cc5518922b340b9887f0fda1fbc3c988a3040205046dd42eb82020e040d780730e261c540388581078a0bac1aa839a887b1c5438987fd113a10040a0957687371b541e597c10dda07e443d88790c2e1f9c84885d72ed655dc567817318950d561c08101035e572c175c6d507960ce490e834b2b421f443ed87d30fba469444287fd2bc6470c32c877c835f04041de87130e2a01c42c08899070206bc17586d506aa306419995a10cca32fa1aac6130bae0f4489695ab113a1f4c332947d18150bae66f8c170faa51f40fc87d10c2e4244b2b41af877a0e040388899020201cc9e283c5027e44941c68f8707a21b6417581af0e3a0fcc44e88a310be20143509652835f0f440d785d72a6a1a74ad541af8b021c543898617035e07e493b42eb982e131457541af8b021c54389861703f2051e34a97c0820322640f3838100e201cc1e283bd078204040a3813f224a12fa0a3c38103ce0ef41e083c500e601c444c810117ea319438987150b02319c36886cd278a0d5430b81f9035e051c39092770d2a1c720a3c073077a079c1e083c500e20e0444c810118be1c4c38a858118ce2fd4632835505d617842ef861703f20e6c20287fd028e1ffa1cdc3bd17ea31943668c67278a0e6c442870f0d4247221cdc3bd18ce2fd463283c515a24f143ca87db03520d3c1cd887b23920a045a3439b877a25dc02383d3054e040c8d38bf50d9a1cf2175c1af2b02185c0fc82eb0ffa21ec202869d23910bae34187d3108e0d2c35e82ea86ab0e040f383bd07820f140398071113204045fa8c6518be319c2eb81af2b020e6c43d87d31da20d521cdc3bd18ce1b44a358b4686ab1a0c2eb884705d75c642cf41af913a227c0a3c7d310fa0d3c8e691c882034f141aa83cd035e175c0a3810123fa2b7464c817310b65b02080c3cd028e17e409f91250201051e5ff8abf0b4e3012080c101028a0e6c649819b05d5040619a8f87079a2b64483890515ba2b5c36895770a2a050c0a3889d113e228c43387d30fce211c40283490b3e5a248f3843d020106be1e687130e2a16049e2861703f206bc09f91251f0e289c1cd8add0e421b44b26869524ed0e6e0a28c8d02e65f7a0d7c3cd1ed62ffc55f8c0502e644bc368878d212244448d2871d07364ea434186bd051a06bc2d2435599362b7c603835502e60cd43e487d1234a03841cd4355827e44941aa46a986721f4c3f3834b2ed604fc0b991250d5122660f383c12809216e3f687ef1096228c94385a0906717c4c1147cd8d4256aa390c40123ae4722354cd3d028a312a201cb0f0b0e2c02161c69d23cd0806624912f1599079e0f380710b0201cc1e287150e26100c10082c30c26175c4fa8a9d152a1aa451d42c3878a609a100c3c50702079c16184030e4212ac10085d7079a44b4451880523ce56ac350889a8e6b05cc1ab420180e21604100472183ce0e041e2807300e20b0c2c087150e261c842eb86128e430f34390873514711c861e687c90fa21f4c84887fd0e42479c34c96268e6b277c2d38a32858701c42c083c50e2a0b0c88591250e6a00b40a742c380e60f14389871500e2160430985d703ce)) (q (ReplayFast.packedGroup 6 0x409a42dcb2d06322db23f8c5c10e4631c23eec61d03d2184a3eac72328211c7e38f8e548f9b133c99f47a9847613d49af477d853619d2208c4112cd911d6366814527ed0ee623a83b88e7b02746c5472d8126498a129c1ed075637ea03ac25300ea2bb2356c3bb07611936845909323a1185e29385788b4f588c003457587e257149e3453b812a0b848cb44d193662f9225ec09501223aca1ebd145249a5ca2166d1cf0515089e361865083f7135411384d083cf13d4a7741758cfa222a080c17103cd01ce14d823e80e30f1408081fb13e601c408081fb154204040fd83bd14be07ec08080731536185c0ba8173040604042d381fb82ea185c1668071078a0ef41e087150c9a07ec25e83d70a7615d452b45e99af610022bac3c1077a0f1403882cd0c2e05d438a864d03f612f41eb853b040605ccbef8a948a77080c3968145040608840a98efb028a080c4fd8a5d14a6160c33185751ea90f5e0ba83bd078a1c54166864d13b6278c1eb89f4897b01cc1e289ed0e2a0f14166864d00e62a340fd817500e601c41e283bd059a185c1e0814504061c54326822102a63bec25e85831e061bf47828a990cc6281225ec145040632ec7b58d1a83f701cc03883c5077a0b340ba8617054e2a5c38a864d14b627bc54781730a2a051439696fb03f61f443ec9111234a1e4c41c934b0b425b049b1853b09ce12f40248b210bd2213c3aa41758c2e0b34080807100e60f141de83c10e2a05d46578cfd15ee340c0b9864d19ea5bec0a285150fa21f64888879310724d2c9b1853b093e028422684d70d5905d60ba8073078229a20bac3c1020205d42858ce684d30a34134472188c219bc31141758e2a0f041e282cd02ea1934533417580e20f041e28617077a05d45288aef02e61cb4b7d85fd2c6e1f420bac3c1077a0f1430b8a51200a05d2377d45f28cd1aa65168a350b0628c2351c7090e163042326c51f0b2658c47ba864d08e65a3a34ac28d0739193636f851f0b26193232fc1950326434409d803501ee11ec2bf43258b260d4a166c10100e201cc166865f189e312419285d918a90c9608082cd077a197c60b832500e631240b983c1184e01c462782030d2a22349f346a183de064a34acc17184e0f3462a465f80e204041e28073059a0c941e082a70cbe42fc67f81730d2a60a467c86a1281a212441b902f28cd1a866938d0883471fa43f688370f26212ca3381a30bfa503234ac3c102020b34153865f217e0c940398cff02e601c468186e31a121a5433e8cef241e560a34ac3c1054e42fc38586cd1d92222c14682692c5d197e192807302020b3454d83bd14be05cc0388aa10406169ebef8aa8859b1b8c38985a70cbe185c19282cd078a0f0438a86950d4204fc0a2963114cd1a86922817514ce235cb1895552ffe11cc030812f29be00e234ac2cd064a197c30b8071078a0f0434a87c902e61f443ec91a50f265b04baa912e8d2b0c9430b80710e2a04fc0a29631151e1c5409f96310c2e0c940a2850b14e9197e03883bd14b6142c529464daf4215e230bca2d00e217862858a348b4f160473042cd80e60f0453483c100e20f143898073064a088454b8a05040619b48e29807059a054c8d9835711610c9603883c513de0f1428589e684e31b54ad04141a2561f22080c141064a0cd408080730f921f4488891a504e2169cad086b1094a05cc9aa833b0b49169e33285a68bbf161c37842718282040419285a700e20f142ef827122b62c622efc14102020c943e487db110a169c2c495b68b4f0504192810100e60f142d385df13ce1f243e987fd0fb21e4c56398011a35177e1e08a628b4f01c41e08ce500e20c9403985a70bbe05cc68c45df80e20f1457f45a78282040419287c90fa24694b6080711a3d0c962d3851f02820ef4038832500e6334c38483c502021ba465e86650b6219f466284612726560c31190f52ba116c63648d948b4f05041de8071064a04046668cb92199131621f968e864b0f041de8a51077a0f144f181410202080c19284c5080a476c3fe86b32a5513163518f8c864b0ef42c48a52835f316465f4141828201c403983c102020ef45148a33146a28ac0b98f590f26200c5638a3a82830f144ef4101820206bc03983c5064a05041ab8aca864b06bc0808a30828301c40d78a3502821ba41e08e4914560c9451d44518d6651aa080c71500e204fc08081af12ce147c2a896b72b06119412f94550879097e6008bf90a0a2fea0d7c101027e0f0438a81af04be147c2a896b708ca235c9228a3f087b3ffca64425f878206bc12f8a6687370a3433c425f878201cc1e281af028a2bd4038982b0736090431286570de2097c43d439b87820f140d7814500e260ac0a0836f15f50e0636986610dd90d7e1e6872086ab19bc31243258bb24782138c66b15650806082845083cf5c5c20041af827e1ba40388715035e16049ca95c0835f0f140f389110402050419a8101027e01cc38a89ed13c2279c0d789eb13b64234335906d10f6090412fc8352c0218a20d7c6e7117a06ba0f3c13f02020504100814500e6097c46c8203078201c41e282210dd20ef438a827103ce0e4c7da85990a3e5adcbff8fa122e63dbcc0e8173013259f452341e7827e23d43f881e7149509c63d4813f0cbe221440285051516560c583425f91b21c5446d8a7503ce) (ReplayFast.packedGroup 6 0x35d468950058da228ea7ffd6c123de1f227f5c67f1abd3f2e7bb8c950b0e32027dac24105793eae63c8589190d3ea61209392914f4e4c23097e10496229a7d3d1631bfd302e6528c0b00713e7e8b1932305b93e7633796d09f371a647bb4f97851a5e6a7cad57f16cd3e4e9e78f9195662b7458d4f898e525eda612c2571849302e0c18c0b0ae93e1e13c901e9f07370c649938e9eff043cadf4f75a806277a4f7c3c113dd1fc62ca87f09c7303fc71c4f63821e3d8a7afc10f1ebd26a608389a89da3150c7684adf83da2b7a45bc093116d3dc629191328e331c6433a43a3870e0e8a657d6eb195d112601a844886f313e41bc4f6f8e46593a664c09919913db62c08fa68c9f19b43274b538a4e2d4a40cc30b103123a62e288e89ed70434c40407b83aa01ea7b1c4df25a93d7e0ea97ac8fef1c2ca51418d8fee063265ad5c719693d56533858714c53d4623c8b3e9e971b1c93a85432df13d1e2c38a949e4b00d423c8f249e8b0c648f3432f859e0cba79ac5c10f9d3ba6593844f16cd3a0609f8aca98e707b491e418b831631cc2dd86c51f9531ce0c585bc98c7318c6394cb19dd232c47408f6c9e5b1b54a294c9d993a16146484f2b806a3c96294965e9e47008c05f4d39877634e273bce7705a93c7e0a294609e1705c40d349118dc6147c2c8910b2b2a117c4884f038da21c72358c6b11dfb1ad429a4ef3a4261c72775c5c110a93b9e22f8c709dcb117431142f7a87e0bda09bc13706fd3b8e02d805f03953b1e3338ec69d0f14ac7434bdd8cfe19f45ee4edf911616da76ec06f0ce93b2e3338eca8c4f4ff46ae86269da304c46ae4ecb8cca27fa763c65916810bde13582f705a9225633288949d8759fc5974407880e4aaa70fc45f2ffe0cfc2328e1e9d6b11746a24eb38cae188a74ece87029d2ad60a28ab487df50fc1f74e9789ea19d2736c7131cd93a463858cd09d0f1b9cb734e8593e2080c54f4ab5956a1a0457e4e8383da4a0a73bd36d05b139be232843c9cd346cca7e862a9cc3586c3124d8b827e362c5634e578b821c5a724d6e30c9131fe2938c7e9c6f1484363455180a6154270fcc1319790e36385838c9bf70fac1f680fa9ba701c416d4dc986f60df42b197f29b2f161c5164d958ad6327a6c5d3612a5935ee2f5942a81471a040514d77a37e4f548f34d758cfa5ec26b4c265193d354634e83fe9a9b1c1c89c4d4b87d203ea6a2cc6b113534fe1c7905e9a7331d465a4d278b225652690c5eb0c2d346e2e5861c9a3302f42e981c6994f0f5484891a510e2175cbb58171117131a610d8e688f6f1a3c34880fa835f06bc3db8c688ff301043fc47b7835e1edc6534c598d1e53cc2788672835f06bc1e58c591901342622390de9a0753342d24cfd81ce03dc10e4cef99de12ec25c8ec699df414c2618eca95c32b840e44ceba79e503c5594b1b878a2c6a672d26105a9302e0f695cc93c7302c4f348d991b2278a486c8d91219229e46c88a68e7b236439e48f591b223d2446c8d91119222e46c888a9137236444d491191b2244221ec8d90879337e46c8fea81b7236406d457591b215d25a9c8d916a5105646c84148877236421d478b91b21e2a009c8d9002501e646c807899bb23649f14cd991b25cea0b0c8d902c1333e46c982499932364bf4418d91b2063265ec8d92cf932ee46c9010996b2364aeb4cb391b25c0a657c8d92e9932a646c952e994b236486e4c9391b25a5263bc8d92d4531d646c92d898e32364a444c6b91b23ffa633c8d91c6d319646c95c498af2364ae44c5591b255ba012c8d90049313e46c94ba989b23649254c2391b2507260ec8d927e1306e46c8dc8983323649a3421391b2084a60bc8d925ad03ee46c80fa8073236401c4c1391b24222605c1451459302698b85ba980b0ffc146830b29512fd65778e928d6350a4358954e96870f0c2e993ca96431f1c3d14b1d8792502258dc0bd05b52c6609a9152962f41d4838859d1f2d2c568d2817493630ef44d84b0f91b20efc0c3945909665722586c46529ae1542580c52116012c1e02d8628960323642e083bf030e59742aa84b30c1a1eb4ae44affad3e47ca57dc4fb0fe52be62e0930e95df1c1c53f4aed91b2222cb9f8038868b0d140a74aeb86322c8a39fc31b0e7d2ba6227961722b92b86b6781ca8fc7116c3f1437582120dd256fc3ad03252b7608e8f6295b70994b2a4ad388661152568c6c5240511b612b865d08d92b3e2e683c326992b367898d9d04ea3c2a565c5c327552b1e1df947e958b137c2374ac38b3612d2560c5eb29792afe1e596bf210d09c6199827095670f1405e82dc9557033403e4a4b83aa082251ec5471ab9289e13f8e0693df085c9ed49e38d8a222c4e9c2a3076d26ce030960293630a749c583b5067a07d491e935e92ef1b1c1d7977e92cf1b0c36286532c3a150249cc6730cf20c04bbf493588c2188a48dd0b706961adc35e9058922355b4808490d982a150c7f5490984661892482c4bb111123be4778ee691eb026c7bf48ef9d0e06840cd8e7691a713c47e942a985523a72467c07105b92326385867d29450736b6a8011039922de04880971d0516be2d784f32bb922cea1e91ac9157137425d851123ba02a2454c0950122025c75a48a7a112154244dd6c72de922660cc8dc4911b1b1c445c52f0a5a00e2433d0610d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493403590fd2e0257cca52907f164e0c9c374838b089a5154a4582b31c96023402b90c301ca222c649907923c218ec4bb85bf2fe216f465185a915e22c249048e9285671bc443d883523fa41b2035c62520fe0c9c374838b0c524964035425daf4e15dc394406b964e170c314845f249a5154a4591fd00d6493c48885810aed01ae374948b23fa41145c0862900d6119422f93d680d71ba4926862520fe18a423294a5064e0e2c3168fd91af23fd415990271d9a08ac931806b04b92d363718cba964f189483f86e907160c9ca458629089a49849c992591ad634f493b8587164e49ac5a65277964649c67328b7a9ad71b24378887b10fa20d48ec8ab11ad619fc593526b8cfe3582933d2511eed498e314845f0c4a51546329245182660ca930c6250c5241fc374838b064e522c92a9259a9fa392a92ac6e923fa41147bb8507170949161a192449d875ec45c74d6b88d60cdc59e4ab1956211ac5574ab58dd21bb443d87d3106a2ad47bb90451717161c5c54b7d9eee3b0a55acb7d1ad6161c55a92f6a49f1ba48228f770b122e4a836c6b120d935ae59c8681163d2df6593868116f934f669e8d638b0e2bba6adcd731ad6358c6b7924f1ab54946910867f0cfa161c5e741fb895e55f48bc81fa9a2f14d49108f651a2d493e1578f409dfb3bf442f524d8c4a3cfe374866e99cb127c79f42b387e218a4a52948b1af23f64766904b174e0acc7494263a87e098c672524b853600aa924c63d215e19ca923c0b1016e1edc8f045a98bae16a479f8f98a27338847f68fd520823d020d7d139035d340633e96fc99af2214402887b0fce2d545b1934f16dd326e442880510f61f9c64d8cd7269e340268bcd2b0a0e345a922c62520fe377a921d43f2bfd48dea1f8edca46b50fc1f782631db921d643a8674a4673d1c53f4b0996121a0455e52318e4e395a78bc46b07aa0f4429a8cad0a264e6a5aecb5d16b22d7c787c58708d53b0e5aa8ec31ac1368678b8da104ea3c3a917d6cb1fa93d260ef8f48a45b19d433982a501f253ba913c67f0cfa2eda7f4c27d1fd1485e14d871890b7485c42d40eb813a026406f80eb267538668b184d89c0b13fc70282731c3148962848a00a42f0c6c90b4c45895203ea15bc2b72c7a311215cc3170571480e33f9202865f016c19752218cfe19f45eb521dac8e0afa369ce930da6357a90bc317179548461cf833b2695483e136907f1211482618d8d7295ef1bac9ac887b0e161ad441a853516b92bc6578850915ed481e384870b1775480e18b8e66a40319fc33e8a18a3fb19fc33e8b24a0a719fcb044f439e86414a8f1c4630c513bde18391e29cff39fc77b8006a3df0a6c8b8478b80721e2c095857899635f9402c855895cb422465848158082205256bcad715ca44345794f098b4e3c228f2c68d0071478e90696d30b71478633a809d2d0a00e264ec4fb1ca91b4e36986d5193937f62c48aa299b7336c6fe982ea3bb174c25796df16a5476e2358bd8a3b31ce43588d3c9fbb16245ed4de19bc212447ee51d7847e41e2253c4a7095e39528eac45d0071473e341957ca387084c99943f787620fdc0f6c3b103da0eda8ddd3bf252219ca8d8c5c10aed44be89789f2a35703dc81a518d88ee39528c0c5eb15d945fe0c385c70a5a12cc2de517d81f24a3a682c52925851a3634690f899b7336c68283cb194145e607280e70d2545de8d9903ca2eb1c1c90b51738cfe2fa269ec7070e1234f28b8d7e305a944e6b458587226760246a7cd4f079a0f4462e50818cf20c043394d0fa102343a897caa1040629ba896d68f2e8d448601a85c309662152742ce8514d9447e31f8674a23b5b740e3511b89624c9a884d5d50dd918169488604a1f312b433c50f5a8aa42fa7e2cfc518f14376b47847b211b42342bc507788f2259a81bca4304ae2a1a801d0772005385e81b8499091a385a81bd0371c35422e0f7857ca0c7187430a85f12f4539361ea89f491df23bcab44e418b3a393268ece41092e3472717ce2f0922422a717ce2f090e418a866cbb50ca53bfe249956893e3095c4f84eef9bde55a42408e7f000e3bfc0ce8eeea17f5accb1d8038a16f4efca7c8672a06b53bc72a4f438922121c81a4f01b036502c7a14eff9dfe12047804d999b3209cc6cd4e419a3a123424c8e40a1275984511508d81ee45825c0c50b0a0e2e026fcca0b0b12281a68ecdf9091e12447274d0f9a1e142468e504596f23ddc5bd425daa0609741719044996329cc2848a7891df23bc13a8cb0a11711f47184fd1a0823f42844c50b0a0e2a1283fd761115e19d27e2c50918f937067e28dfe9b7f36fc248847d1b8141f62e494c4a02356a48084e039c0a11fc70150798c52324c33c507789321234701507393ce141c4f44fd1a0ae121c7144fc5890e3fc271ec11d2ddd0c0618082a49bf341cc24d8e3c944f289caa38df904f23f42513cfe9144e3f12801ce070922400a83acfc11d4a0ab47ef5071a0e2381a803ce07090e401a830d02320421204709505fa0be4182838d0030902401a836cf6517154186701847d1c09417e24884872001416601f803d000d414e70b847d1c31413e083820ca07b599481e502fa05e5592820c4990906389281ece2d090e416a808d01120a940e6336949ea05f5564ab050119c52120482b4d7588ca05345654d139a16) (q (ReplayFast.packedGroup 6 0x1ac41e2858d1f3e19bc87e95f3068e392c015969f15ba00ec19693331e96537431d86728d63189483f8629064e0e62351c06b159e574c5c0438d986a142462043378cfa303218fc14529823b4c37542ff8d6a3a4a12fc67f0cfa2eaa12ecd23198248fc58141af8d623d94623406b84be01ac0d786e918f6522c378825d10f620d4314844d15fa2bc417f867d1d261ac43858c5c84bb30042858bf880d70e3431481af04be1134035948b04ba0f045789231278a0c7c33e8c8318f2161c17fcc8315aa0bfc62d425d84ba49447e5425d8de221ec41a825d066d0e3612f948b17f614fc603425f8dd218943378629035e43f4af9825f0d462bc41a38b05290e1b54a4586ed0c522bc443d8835089a2d2c36a86ed10f61f4ca3e8d5f1eee0e325a5c67d1696583429a4b4b9a4a142c6854b058dd2097c0d78c2d160a522c5fa8f770a163142582d5d316a11a8e0d7948b0daa1bb443d825f0d461f4c57e974524a255fc5a54afd835e18a4226883504ba18a4226948b066d1a8e3748c2d1811097ea458629035e113403586a304be0f0457892310e320a349e286d50dda21ec5828d5f0fce1f4c33e86cf2e2a161c57e4b05a78a1b54376887b1abe20d43f387d30cfa1b3cb8a846b16091b3e695979b1981097e035948b0daa1ba431281af0c5257cc83f86cf24a2097c1cc8b4b9abe3ddc5c58aee8d9f522c36a86ed10f620d40d78629089a097436a86ed066e21ea351d48b0daa1bb443d87e70c5206bc03586c916960f0457892310e321a8c3678ba91d1d1a8e03583c10c521c6457886a329161b54376887b0fce2ea47494c0d986a11ac61b4ba98cfa30325a5c1af0c521134a4586ed10f62adc5a5925128de3ddc8518aee96972e6c19b441d8d9247621ccc38f24b1097e18592391cce1a0c33a86732d3a3cd4a7741af883a522c12f81af1f56142433e8f77194106be12f81af00d61074a4586d50dda21ec3f38b4b078218a42329171051a0a741cc858918712d2e5a5867d0daa141c577946e84bf107412f8ba9187b321c2858c789753097c0d7806b1752522c378887b0fce0f04314846522e20a34285829d187332dcbcd8d109753097ca4586f110f61f9c0d7806b078218a42329171083a0e66146829d198a5e6c69b425fa916107412f8c391945097e33e825f0a0e2bbc95f425f883a097c20e8399035e01ac1e0862908ca45c4a4586d50dda21ec3f38ba9181b0a3414e8c0d2f3630f25d4cba9291630e633e850517e92ea620e8b819872141c6174b718d064d7a5a5c41d29162e045778b710cfa2d2a5b1ce710fad06be20e8c9b29162d8c2c48fc50b122bbc0d78d6096c710745b18c9b29160e645d48c871947141c63e4ba98b021b54376887b0fa655fc6158ba89937522c20e920116c6326c6514d798daa44acabf4ca3883a30225d8d45b2afd2ea65d8858915de35845d44bb197621b54abc8d61027e1c249d78bea9937326c6518bd197a2141c5ed43998732141cae98c2e9947142c5fa4c9b848642f2615c67d0cfe2f6a604d48b17362fd4ae9850718712e6e33e867f17352d4633e8c3896973a4c6b08b510b122d2a5b1d48b083a47f43748b631bf22bbc6b08b4a96c747f45c08bf4964f1b8cbbb441d8b9201ac39390e9164e16042e4806b0e4e2d8c20e861c96c71ba41c78b392916189483f8e4b24a92ce6a7e8628964f1724035872720fa2c9c71e946c964f522c035907d0dd218942e487cf240218a4a7e907f071e392c7bb8e930e162d8a55bcb390a0e2cda2d8c67d18b50c7e7bb831f0b610e6661c858918550cde41a86c910be3d9435a8aef0a6a141c695425da44219f433f8ab7066e2e6a0d7c67d0cfe3f745e74075994641ca035c6e90c52189403582a704ba11841c5907f00e23e7c1cc87a500ea0fc40d78fd51fda388424c8f40873301c49c8872926ed01d6374806b04ba0e2c314862500e23e7c83f8fa508c21134a2a948b0f4a1c6490b83f1051a493485f83310de221ec03a87e7106a48bc1cc8b5c80eb18a403587a510f2424443d883504ba1184226913300ea11ac19b8c9b1e2e2ffa56bc4af2afa171411d8e5509f603dc60447a5877a0a7438c417785ca0ff40bb425d80d6189431494550dd22b5c12e907f07162bc41f882a72be65c0487e81af068e19bc37190bf0d8e015c02e8527245e06547978ec51f1638840cf87a484bb01ac0388ad70b0218a4578862528aa1ba47d0845f22e20a6c01c845f164e170c12e4b0985361df433c868f09692b5e314806b15e218943748ad70a4e2c246b5d5f321fa0d1cae84b0980d601c456b86e90c521894a2a8fa108be5e9c8b8829b00722c243944d3da2c64c8c16b4b7da08e121c7104ad78dd20e2c314806b15e22df487e819500e2485c1a397010e320a34226862528aa522c33786f1217e1b8c43d805d0d8e20d416e851315ba14d46518ad696fb18a40358071242e1ba431294551f42117c01c8b279612147c337872924925ffc38b81350a8a3962584d1251eba3052578d7e5156b01742ac406b8c5218949268b2700d6117423184af2afa18ec159852712710acea2a8c65248a2232035d24d0c4a41fc59383270dd20e2c314844d28aa522c03595f321fa0acc2c08ab51c96015c233888b1926478421f868323724c742eb8f991f9d2ad68fe8ab50d5e2df2159c6290c4a) (ReplayFast.packedGroup 6 0x6563148195007606be232945508be10f20cac06b0dd206bc3148727159e0e3419183c124621c641659455298a2bc431297010cde43f40ca82eb082601d2175c7270852085430786070f6e3cdca20905d05d50e361e082dd213210ba0d7c03b159e01ac1e0862924621c641468af1089a1894a4586e90cde3e7c37281810596103420f8323035e1bc443d87e7106a2adc5ae8ab1066a521439a839e835f18a487e81950c4a1ba43379249278a1134a2a803b29161bc4749887b0fce20d419b81af06c6531c289853504bb19f412e41af8dca054c32a88ef0f6e27d439985d7133106061e08acf0e4e0b7484c805d08560d84985406b959e1c9c31486250dd201ac38a83bb030218a487e91d280d748c403586e90c4a18a40c0c66f2be648b4347869129de552a035c7270e2e48c401d8acf0dd20cf41f093e521a218a4312866f21fa531cbde97a30c7e03dc7e98672807701ac01d948b030206bc1c686c9083a0e6443d870b10be19f461e441da3921bc4650858919010e6662d850918c10e363149455077e163492285ec835f01ac01d85d1159e10740c086e907322374a458b55168e456c598403ba9160604314844d00761a8c03584250b1a4f141c691c90da221ec41a81af19063214643858508d51a8e01d806b0dd2171c35184250e5242a2212c1810076522c21246a380d6060401d945529162b54212c25f1eee0e366508509191500ee314818100d6522c3748acf0d460e3421283c50e3200ec14686b0871b0604035948b0dd216341c646a380d62b3c212802b051a515431482b30302522c35186b196922d1c598916716a91a8e3518425a91601ac0c086e9071b1ac412f8f7716a906be33e8d5e830301ac212948b0daa1bb42c681af03020e32212d48b035e06048fe8f77084917b62e8846508be31c401c8547030657d21c6c87b0fce0e341238425972614245c2438d96c214245ad41af871a01ac1e281af0b9a060436a948b0dd21634a6286ed084a17b2308cfa11dcd17b643c909107e218a431282a7071641fc66b8b571de61a0c33990af29de039c0469138884b522c1c6806b0b9a5314015829724961634314945503021b54376887921220f142e68cd716ae3bccad586830bae19cc8c78aed096201e403091c2871b522c1c681810daa1bb443e86c923fa3ddc761438d80d606bc2c090b52916060436a806b159e1ba4376887b28aa18a415987d3071a51f409f81af0b024ebc312907f23fa0c9c1c58885100a1734afa842503f208640d68ee9011a161c6ad8d60884b16042f58614871b522c36a86ed110a201459a8b1f16663d145a241af884a06bc03583c529161b5437585cd03020664314858d0e322b3c1c690a8884b06bc03583c529161b543758181033248c4a90802b0c5216341c6c28d071a0ccc1f885f90dd20e2c66b8f9f16ae3f548258e2128ba18443fc8fae871b2cd48868b3286730ce41cf41af835e01ac567948b0daa1bac43e85cd03021b241c6841d278a47f439c441d8c52119422f9455077e4914605854718e10e360d78629089a06048fe948b0daa1bac43e887b106a10720d7d48b0daa1bac43d87d3035e51f409f912500d6522c36a94550c520acc226818123fa2bda123d47904d25e6a0d7c06b28aa18a415985cd035e1484a4586d50dd621ec3f381811666091c5a241af973618a4226948b0daa1bac43d8835035d0ace56785cd077e061c8bf89b318ae23642f68574830306041c686d500d61ba4312907f073251ac43d87d32afe0acc21284d189a22f42159c6e900d606041cc945505665edc56a872885670e3436a946b10f61f4cabf887903021ba403583990c4a19bc15984d18a12142c5e742b38c52119422f86e317e20acc6538bbc884b189437486290cde119422f94550ba20f14bdb8f9f16121ca401c84252a0e5ffa1cccacf073106060c084d100d60f1437486290b1a1c64146803b15ba1b54a35887b0fce4f1465c979b28de19f436785851a6d2b76a4586d50dd621ec41a87e703021ba403584d100760f143148719051a11342c68add2f361b549e2946f0cfa34c423586ce95bb21ec41a8add0a12330c2358cc095bb334c2358ccc8077173401d4ad598fe2b520c0c62900d61344312907f29161b541e295210dda1a8c43d87d30b8e0e3437487291f76023421281812a6e136a0c0d7fb03022b567dd85c7078a446c5a98cb3052e0b52212c4250846392a351c06b0b8e1ba401dd4c50075134637486250c5241fc56a84d107160c9c72590fd2be6015c046969b20f1134656a86e900d61ac4314844d071a1b54a4586a315ba2ec490384d10b0a30aca3746a387861b542e386ed10f61f4c3f388352afe1a8c2268bd717b62edc5f08fbd027e21fc0b895f48d471b54376887b0fa655fc2848c2b0d452b56374806b0d6218a4226838d29162bf456a8adc95fb1b54a38974495bb1b543758d7910f620d456e850923b62f5a56ed61917c92b561df85c722fe061cb7c95f48d632b3c35846a39eee2fc21c6c06b0dd21a8c1c683991f122b521ccc6250c52119422f907f28aa0e64193969f065a0f149258219016252bc01c438d8dd21a8c36a948b15ba0e34376887b106a30b43748629089a189403585350a261ad457e858d1ad52bf6a458b9b1d252b76374803b00d52b5637486b080770e2c312907f0c52))) (q (ReplayFast.packedGroup 6 0x164c36f95972c96117c86e8de49993197418b82572f7655fa662c3c9166103ae33f920301d6583a660d40927b2427a65fc667240532e633397cc8d830c6ca6d438d8d8a1b041c641b983720f1a65bc8050fb61fbc7ff4cb1986646fc65f4ca78496092401c4ca387121b841c94ca18e0e609c6b34c9da0b201f264dcc7702dd322e36390d502723362040c1070101320671a8c81050a09f47f24c819c2a09ec7004c7b80da025c272919698f31b9cb844c71825649d466f4c61a9fa46cc3144c5db02e022262dc57b0afa149c8764c5184e6385216dc713064e481462682da987b159c86f4afd95fa2ad20fdc5c515ae07ea1cfcb5d073709a484f41a3866a05cc61e81a3093e0e6c1cf4c45863635da57ec3bf0b8e12bc6d3818b15f916a633c85a9282530f60a28173069a3f6c9a54c398d9a4fda3aec4c321661d72419c87b10f2211c84888328207040c29d4c35a72600ea60ec4dd097244fa606c3ab27d113ae3bb881109d654541074c0b862e0c6c50a4c09a42659e215bc315056d301e07c922a93e327c44f04c019c8e03d48ef4bfb84f6386a16bd76113820b5a5fcd4e109692fd6609854e97c33fc42758ff697b73b2c1f94551a17602342a849fd93ee0c644fe4bd785320daa5e8c9f312f627d25e7c529167e15fc27985f6978739fc452847f1bdd2e4ea1f9691076109ae22e84631a8905aeb6880390496189206dc16b1726036c1354239849208e25dec2490c512ec67d08c129753171493c4b938dce435a09bc1370d8d2b7656e8dc297170d047fe4b858b220d4a5c0c67f1ec924e6293893890ab1714257885496c30cf4b504b5b8cfe19743428b5a96bb19fc5add4492c1d0fbe11983ee8b8714842e18e370d622c346354b578cfe60825aacdb1223d2d4e22e846318d52d46383870b177d2d2e3708e4906f5169e00385a7055e3c825a4d55d1b450e8e19e83e1074526ce2398f70895b17440a689b31cf1112e23c84ad08b6112a5a3c68522e92d162568b9096671c1c7484b31867a4d5a49cc4af12712c3e9c384af15f52c2619590b92f7d2c16be38ad284730dac19f823900e52c0e395803889af173c87c845b095a0b2426b4add817a0f142e993cf15ba071a580c29b16352bf686586730cf202cc39e4afb993a19ca57bc4ad00712ad61df8ab48f73149c3dc4aed8952607a56ec12d1ab92b063958675054600e255bc6750ce60a846224ab58ba612bcabe8da7030e062c57d48d991b2329231bc5d1030e2c3c0a689b31595069605081a489fb3aac31b8ed886f30ef414e84fd0ab243e404c80bb18ca32d48be8378956305cc6f44999a39e474246cc2a3196922ae6b08c9490eb201c9404833af4a3394a5547f9895e08ea05ac29d26ae1ea405a8c748fc7332cb8a8ae68f7355f49c3868320510fde14e935f0d220fda19bc591066d1cde1a18dde8e6b21ec44287d30fce20147ff43378bd60cda38fc7070e711bae6cb8a30884b4c749df84248d9f2c046ac46b18a4244822f6c0351d0d148e29187e286db00f41b6407580ea2bb22d4c0f90e3d068e0a281a28ae7073c2b94379822e332219bc5c3230a4eba051c31701450bfebf28af11962008c565823b0f5212d212ec6d5192903ae359886b0fa6567a05bcecb1eed01d604d809f0b7501ae1e19520807700ec035924d05fe01d47d0862908be03ac63597fe80eb0cdc92682ff0c5257cc87e806b01d6189401d948b0dd201d42c0825d24920e4c6ae92332b8202dc20994ef0ce61a0c31f8f9907e6175c1e492b684bb160407586250c521b9437485271aba570498e96b91af6348441987b9264a0a5c1bc407580d6493419b82ff0c5243f407586250076357403a825d15ca02de1e2924921fa173457080b7277202c42218673202e1eda12ec2ff00e2522c17f80750de221ec41a87e710fa09721bcc5c7078a491c0e591df05b901d692682ff0c5243f46ae95f300d603ac374807100ea171c015952118fe446c14b8729248e470a03ac2ff0c5243f46ae86e900d60e4c19b862500760de4b4f832d01c6047408b818f00e90de6293807129161ba416e93b90ce63bac42a83790b3252cc2d48736866f493417f862900761b9419e8ab526150bfe01d924d05fe515470f862885ff522c17f96611cca48ca17fc06b0c521134a45803b066e1bc443d883505fe345a19bc44d24422e6c8fe86f110f61f4c3f388350a6a144c35e94c72b3e0cf491385ed066e1a8e33e8be085ef324c76f426384c60bda307c105115517b633f867d17851616a2a81950c5113fe364841d10f61bac35795ee883b20d477e43379f620f34146887484bb18a4578844d0d921c648ec8337083a0a3412e44258dce170410a919d1af5107629e846b06ae27b2209ccfd0f110fa607c9136873313fc7028df6871b09941c2436b867e39aa175d0bf00721b1423c857e85974494885851f0b2211cc74e42158b822b020cac45f1cdd06066359217113501ae5728629007606bc0ca8581159e1c9c31494550c4a00eca45818100d60f04a62838d24624c8c19187191e7e4924b8092330596085430384130f6e1b248e48f39208221f44f18d1285971c9c21483e90f1230720c0c03b0dd206542c0862928aa1894a45866f0dca0b2c1e094c5030248c420f832324920bac339865530060dac80542ebaca21eda165d2672465) (q (ReplayFast.packedGroup 6 0x372c2cd859d03322b7c7be4df781ce037c21f803921ca30526f7d147224510d60dd81131bfe10d48a68ff8886b3fec0dd80cf1fde010c25c843508ad377e0dd80fd0a2212ec25c8ea51fde045c7f182e71bbd37a603f8cfd9d4a045c06e8fe287f3158c7fa40dd8d3e1a947fd8ff90c7a45e203fcff709c206ec07e809100fe3d5c03481df01b901fe0488ff709c206ec07e80e701ca037c1fc8fa3023262846ff8fe300ce00f403f872d02ce3df47f68cfd1c86130c7f7869f1bbf1a947fd80cf1ff133f60998dff007a3f8c0dd80fd228e449c3a5875719fa1a7c6ef407f807a06ec07e8749105201fc288869f228e377e2618ffb019e3fba4d6cdff007a019c7f1809109c206ec07e80e50976183c2888e43054e0aac4148e4b1fbe1cb40b394131efa0eb47f643f99fee075404884e1037603f44d680dd903a0374414859b0a2212dc25d83f8935b07e40dd89ad0ac618520ddc1bb1fea12642468483092e37fc7f78ff11ff2046c0678dc38f4e3f8a6d2cf151b2f22d47f941bb83763fe424d8dff19df046c4f5c6a51fc50fe68578ff2837735ec07381bb019e18f47f789eb277e046c0898ff319de3f8c7528d6b0eaa201c8a141bb9af603f40738ffb09c6365c7fb8da51fde42b421f8bb50c82158c7ab806903be06ec6ff87a71fc6045c08e8ea51f4602442ff8da71e2a151c0308c1507f260447f6819905e62ada6d3c1a122d60b4a1fcc0e301ca037c6328c6b07f11e9e34f8ffa8377138c07e811b022604647f18ea51f460b9c04887a7037536962488dff0236368e34f8fe29b2f156c6bdcdc11fe211f4a7e8fee9af319c47ef862127c23f020ddc0571ad612dc25d8ff3088206ec23385471e2935ae29c91b31f8106ee0dd86211f81359e249849d09123fbc7fc80cf1fe122d60cc819d1efa04b445a4d5ba89e35661558d458ce23f7a69bd7291a6319c47f94d1da24e37fa67ec0a9014e0aac0cc94251fbd33962af8f569897451c5a2c6211c952c6e42b8f1493d737fc6e08491215a3fba497ca8f040627aa084c7970212180418d820c8b7712bc57d85bb125e1c5a580c9b10c492ace12196ac8db71b6c1e886852b49108e21181c4936312bc2d44695830e0a744d8435f878a47241af83cd10f622140fc87e7100a34641ff830b02e21a54a5449e3879604020c2c1850a5e5d4203ad31b2206081c151846300e9204e18c94da8ecf440c103829b2736118c44542138dc241945a995fa8423278c53a413d99fa204c47a8767027904ee635838280570f1401593cf1a3204b4109402b8276084c60a82110056174c1e287170dbe1ca2109cb1b1f4a51546538b01007104ee58d83c50ba600ac38b821102761ca2015d4550ba60f1438b8211017a00aca588297042504ee1e285d3017a0724a2a8ab3027604e49614b1b806e00d40118f82956708446538f908423174c05e83c50e2e515455989350c4a5b349848217042252a414b94b101f52ace7d29455078a2acc9e78d19025a2d1458d8629053647525a2d4550c422d146534ab38ba64c2455986211b8530ee2c680b486775bec3e89111234a4d2c19d935498275a7c73b4c058cfe2fbe48d907b08e926c64d88da48203040409f87c90fa21f4c8d287fd180a4b02080c5d3017a0f149e781c903f2040248dc6cb1235229e2e788a697bf0f0414e935f047613d48bc90b11ced2d8e33f83172afe090c5b14b938d9a1ce2586c5cf161a10f25c7c2430f452e0e383951296c32f6c8e48885100a3e6c1ff4ab7820e4a92470c3690af918163028d1c915b18fc18294328d332e0c61d824317bd193632686992ca5219e2d997488b4f169c78447b780424be2274d549200d00664708018892b305c04c801887c3478c672401387764f4c151833d00262e4cad684e90e2e108c9f283e10dce0e145b090d128f61b1c44d8ee3015e020c7688628815f0174314401396c21b9427493d305460cf4a3d93e507761b1c00987691da202bc0d884952d9a18a224ac14d182502bea64815280274f9419e86e5002619cc5b097c907c202bc86883850c7e58a2057d3e5067a004c33984e927a60a8ca3d83bb02fe1edc10b81cb015e226a009c4e907761c5c24f8b610dca4f940b8833d2f920f841d187270d8e144c00990d1115a093c4338ecb156e21ec44088470f6a16945c784951cca2faa5c7c5a5092a3ddcbff867f16ae2e7c99c8be2892b2fbc5c7849518952ade8e486f12ffe3f3a433d7ff09562a6c2d28849220e288c51c94211415004e9f2833d27a651ec15097c900260ca433884e907760e8c0bf8ab729921c9c3388d3123f25b3421195c10b32219a698c7270b5700ec6874013a7a62d8437284e905460cf4a3d93e507c20eec07180e70d8e5384aee908f0026236410b83a700c23b8c31444e989d24f942d58d2b867a531a274c71109d253a45678ae489d30eec1f093e52f921c44695833d28f60644847801f006a32f437384e89a57487c7e14d23a43200ea690c03120ee42fa68bc6c9296e51ba689c5cd2d99343636e95b09a1719fcb074ce5a432329266bc70f29a6357a578d1190f910fde9c989350482195c4bd40b59f4a0ef43fc829d26be08ec87c8cb518ca5f749c580b521de0fdc8478cbc8e071c0cad88e6c8f4b163414e86290f4a081c578487184423bea1aec6d906ba34344384cd38a3e) (ReplayFast.packedGroup 6 0x1804013804101ba1d847f6874f07fa074cbb9402789be009c7f840dd85263a9406e8fef00ba05447fa820b1bfe04547d18601022e3f8c00881bb01fa01043b087530d3e1a944188ffb1ff2144496784b7088660ca020c0dd1fde0a4c75281151f46082c6ff801101be001401f80411e2a3f041eb8ffb08163fc44d48f570ae215a4638440b81ba3fbc1498ea5022a3e8c08b820b1bfe00440dd80fd0ade033c7ab8fbf03a24a621ebc2931d4a045c6d1410980ce074c7b5810881bb0a4c75281171fc603743b2429388163fbc14980df01ce004407283d71f46308c7f1820b1bfe06ec893944f0e920aac4038fdf0d3e3fec33891431fe5102e14980df01ce004407283d71f46308c7f1820b1bfe06eca2782af1f8218842f3436d89ba3fca149c0df01ce004407283d71f46308c7f187a7096e004425d8ff309863fbc22088671efa5dec2d7980301be039c07283d71f46308c7f1820b1bfe06ec3388fdf05c20aac20582930f7646d43a6836d168a37ba205c395072e3fb42058ef687af082c6ff803d02a23fd400881bb0c021d843a5874f0ea61d5c3ce88311f723df41eb8fef086a12dc25d8b1a886b06ec07e80e310ae029c2888f1509ba365a1ebc20b1bfe05447fa803d03761d843a988310e961d5c300801101c6130c6e58c1d10ae3692105c1511fea00440dd80fd01c6044c08c8ea51f4618041058fef09860f5c0cc81a1033a3c547be88b50ed63fcc2cd84dd10ea12821ebc1131d4a082c7f784c302a23fd408c8fa30c0206ec07e8dcb0eb61d7c3ce88310a22036495d420b84163fc408d8fe30022039c21f8c3d0bcd082e0898ea5012204647d1811b1fc605447fa801101fa0f5c7f78435096e12ec7f984410b5e5dec433859b1efa06740e7820b02f6049c36385711ead082e26f806d0c0245ec3c1925d0f2e0c4c105443589be04647d181511fea00440dd8f63105a20ac8ca881f0eae4a9c0898ea502323e8c42b8f1501fa038c0538adf033206742cd84338ed63df21ebc1191f46044c75284c32a0a3d8a0a8c0110c1e3fc44658ea5086a15747f7801982363f8c3d3806d09be130c0a88fed037603f400c89150bf23474288415182323e8c08d8fe301223dac3aa8d6a8033130c21984df00da06ec2cd80191efa16cc1eb8ff28033012426181191f46046c7f181bb01fa06748c18573135e0b9409081250a623fb478a801900a605422aed4fd086b232c752860f1fe2004407380e501be37fc67e8fa318463f8c2ae85e70a7210d47d181bb0866205489188891a1334243ac488981be039c0728c231fc60c5c4444d1d905a34268ca90f0902b00f492045399fc63f0440a91ed0a71157625b801111963a9425d8ff30b5e15743634cfd8f7e37fa64dcf7d16375df47f94adf81fa038c42b80a7228a3692465c0110c1e3fc40898dff022a3e8c3dfc55f13523d5a3b2c1131bfe3fc40dd80fd008601f43a4875d902243c2307c55b0023039c7fb80110bfe17ec7d18ff5023a3f8c0818ff10bce15842ab8d088bcf1a947fc41039fee14240818ff301c6039407385ff1f463064752811d1fc6179c15588ca8bcf038c07280e70bfe3e8c60c8ea5023237fc08e8fe3037622243ac91950e9a37bc40a90f1086b18847f741038bfe3e8c08e8fe301c603940738c191d4a04646ff84e1037610dc08197f71209040e25d81bb094620843a68317224500467fb84e1037610d47f880111d4a1d747d18119023a37fc7f1803d015a3fcc25d89ad0c1e0c3472140ad823237fc08e8fe30bce13840dd80fd015a144441587571ab22222056c11d1fc60464048806d09c206ec07e80e701c6037c25b84c30ce23fbc7ef844129de0b8405687bb23321efc3a6876329ce20540ed8f5700c63df40998c9a815b0aac170806d05224f8411480171f823364056810303b6077c7be81331ead1d762f3809100da13840dd80fd03aa1d7403d91970ec620a434591990a2237fc25d84c302363fcc7f78fe30d4a35e47fc475d8bce13840dd875d1bfe046c7f182e11fbe1d9441691951a6d1d960dd80fd0a2212ec698475d83aa13840dd80fd01ce1a2c41688530a2212dc25d84c31fe63fbc3b294ee8d1706ec3a691268bcf13840dd80fd0bce3fcc12cc437097609622f3cffb0d3e3f8c08d811d00da2b7c34f8fe3023a3e8c0ea84e1037603f407386870d161d747f78b1b105a214c28885e7096e166ca774b1b83764654c2c4adf9bfe3e8c04881bb00f61d248934011886a3fc47fb80111fe610dc0898dff1fee06ec58d8adf1fdd2c6e0218c1d09725c8c4164adf9fe610dc08a8fa303aa045c7f1806d09c206ec07e8adf1fbe02b429d4adf9fe6045c0898adf102a0b243109628902b37fc72588151f812b7e21b84e10376555a465c69f15bd004608a8fa303aa045c7f1806d09c203f4352869f1ff23fec3388fdf05c214ec00891951195004608b8fe300da03f400884330ec63fbc8cc8d78919706ec270846e886b33f47fb8de9086a3fcc4658dff02363f8c17382e115bf35147fd48cb886a3fcc06b84e1037603f456f87490ea6213c41888ca95bf06ec893443589c206ec6ef882d10561d34406881f0eae10d47f1811702363474752443583760b9417382e11fda3fec7ef84351d4a12ec29c8fc1046a2b7c7f780cf00c637bc6ff81191bee2c6c7d14adf8942)))) (q (q (ReplayFast.packedGroup 6 0xc7fb80051f4607542ff802709c200440dd80fd01c6014c7ef8047054e0b24725808102ee1d243a78fed0f3a30341068f7d06261cb2029c06703aa17fc270914f0a761e743a6820d06360202023c0011d4a044c6ff8067022e3f8c0018ff7000a3e8c0ea85ff09c2004436186c501fa039411e82a512ee0ea47be8fed01260ff48b4400180063fdc0028fa30bfe13840dd80fd0122014c288882b105220bc3ab879d00fe3d7c0538001008e00f403d8fc11bfe497c7f1830f015501fe03f8f15000a3e8c01380e30332067421940538986014c7f7407f80063fdc0028fa30bfe13840dd80fd008a068406e8fef00a658e40534053804e039c25b84bb29de3fca002c0031fee004407380e301ca306408e8ea51fc6014c78a807f0f0e029415382ab000a3f7c7be81db047a0a940cf8125252d029603f875901c603940738c191d4a04646ff803d004e03f498c890501523fbc7f984b729dd01fe07180e501ce306475281190d1637fa029c0e301ca039c60c8ea5023237fc01e811d004e000c7fb80110d861b140dd80df025e1da47be81db00a601fc11b8cdf086202947df824d0c420a9c7f784c326325d9c22b40a5802201fc11b80e301ca039c60c8ea5012204646ff803d023a3f8c0018ff709c206ec891988d0e960b9417382e10eae3fb47fd8fdf07520a9433882a7120a3fca03fc0e301ca039c60c8ea5012204646ff803d023a3f8c0018ff709c206ec7258fc122466234157874b05ce0b843ab8ffb1fbe24146984053823a3f8c07180e501ce306475281191bfe06ec02f80611c963f047f79123055e47b498c402780060044362859b004e014c7be85b90e2a171403f8ea5033a067c7d18f15023204747f180a500be01847258fc105ba3fbc15784c316490296008859b004e014c7be807f1d4a067c78a812f000622e4950407f800600442cd805311723df40138199022a3e8c0cd8f15025e6052029c0270332000c7fb84e10022038c09c8253031e3fb41d781e11fbe014c7528113022e04546ff8fe31f46453c2ff83fd0f3a413a029c011004e06641298fed0272038c0c783af1fbe000c7fb81e109c203f40298fe3023637fc033868b30f9014e0088027033204e4071818f075e3f7c04a82531fda0bbc0018ff703c20c2c155807f1bfe04647d181a11e2a014c1a2407f80063fdc27080110d861b140dd80fd00ee019c01e988d0402469c7258ff30986322c7f7402780063fdc27081bb01fa009c75281511f46046408e8dff1fc601fc2fd81031fea3fc405685631eae0294bc180d71ef9029601e806701221e1c8bd874d0eb64974891830d0149035e08e8fe3023237fc0dd8005112d02b600181031fe23fdc2fd8ff503be158c7ab407f82a23e8c08e8119004e3a940018ff702be035c03f89ad1fe202b47f9415f81fa06ec0018ff709c2009c75281511f4604646ff811d1fc6179401e885310a21d343ab9123062e02920a8c0031fee138407e85ff03aa179442c879f0411037626196391b9501060368ff0804f000c7fb84e10022038c08b81151fc63e8c2ff81d5004e01047f683fd1ebe1e5c42785e4808304d41b8816e804f000c7fb81151f4617fc08b8fe3022637fc0dd80fd01ce3d5c49f879b0f2e1d3427597c3004e3fc434f8fef215a18f47fd4019a2b23df2002c0110d861b1407282a705560372001c01100063fbc00c8dff2f861d243a7875310221ddc403879d106243c47f8855b0ade3fd47ab800525123fb47be97c503ba04e478a80411f461da42cd85b309423fca020c6011bc630740cc8dc51fe500660018fef037603f408d8113023200647f18ea51f463fc42ad856f1fea3d5c30081d11b4e3c5402980410eb21d6c8c488410f3a4a242c5893f1efa14c40cc8f52808300443618dcb263206640ce82ab1efa3f7c30d81588033000c7f7811300323a92001c00301b2138c26f84dd1ff63fc47f980cf0ab615bc7fc8ff51eae33bc7fc80e701ca037c0208fa3184627aa06ec9771fbd01066ff8601004e1d243a787770f3a057c9448de3024222647be40279bfe06ec89380811d4a045c7df40038022000c0138ff50ab6157c7f88f5729fa37fc0208de71f46438430592891efa094c1d582172d61009e00180270b02004436186c501be015c06e857b087e3194635914881bb004436186c506e204d42b7965e804f000c0088dff004e03747ab402782a23e8c30083c9037603f46b68d6f03a200143c0918921c220c43cd874f0a2208346808080800b05447d181d1002206ec07e915502be4a241a880051efa4fb41fd802682a300440dd80e701c6039460c8ea5224e1d243bb81511eae4a247be82530756085c9064151802203761b8813525e1000e00886c30d8a06ec07380e501be3fb40018ea501ba3e8c08c8c231bfe3f8c172815103b207747be8f570ade3fc4893874910222b14b9484311fe6219c64584b70a7105466ff803d1fc602440dd80fd1896488a06ecfed01ba0426a7e8dfe81bb074c0018ea5012200440dd80fd00ce00f40208ff50c02009c3b087490e9e1ddc40e879d05de0f3c7dc8de302c63df40cc8f57075e4c92001c1bb01fa044c08b81151bfe3f8c7d183fd03a601047fa8deb004e000c08440418ab61efc7f840278c0248ec3b04011837603f400881511fea082c6ff82931d4a045c08a8fe31f46) (q (ReplayFast.packedGroup 6 0x3d5a023d45500021a9434d8fe302fa3fea021c0091e2a07cc0f481ef1eae3e8c7be819b127d00f6be1921b18390026004803d0086349c0a940098012152401e8059302100260048ff1008e3fd401e800109060204416874d014a3fcc0568ea5224e0542056c4cb0ea102060048ff1010202b40238ff50906137c02185f902c637fc0858511096e5be206ec03b0b1d02b601e8602814b011c7fa84832fe902067f880471fea120c26f803d008617e400080810882148c7f9933f1d4a041412c40818a8614c47f880471fea120c26f80430bf2162c41e8841102220b4b948ff3014a17ac04040a596ee1852040c4f32e9253c425b8ea5020a1442004c061000202b40048ea500b210fc023803d0086020425b84bb1fe6027c27890af215a604448885768103011c7fa8499224e1d4c418874f0f3a03fc01e80430bf2144427084e309ba3fdc7fd8ff31b8a027c6ad8f7d1fc63ee40298fa28013011c7fa803d00021d4426584b71fe6137406e8dff02161264040882d10561d3440f800900f901660008121025604b47ab8f7d03ae016475291ad0f0220c40548081807a00043a880471fea010c2fc810b093202aa02cc12b1eae04b47be81d70242011c7fa80430bf246b48c490e10f361d3c7dc8fa3234237fc24c9126808f010c06f803d808617e40cc803d1d4a01640db81b11f463df40e780811fde043c104879b0e9a5f0c0238dfe810300f475281b71f4606c47be81cf0126066402185f9021e08243cd879f0e9a20c40528ff100da137c95294c31bfe3704040978701560c447e0832f1fc5029600080a5015302346ff40a5807a3a940db8fa303623df40e780430bf2066408782090f3e20c43cd874d00ee02a404097871f8202ac19780a4815712dc265836d0a2102a621f803d1d4a06dc7d181b11efa073c02185f90332043c104879d037e126c24c8ff91fea151cb7c86211a3202a201ec043033217e40ac8fef02be37fc01e8fa301563df409680e9093228f47fa40e981fe449c074874f1fee1e7452541279fbe38e47f140ab807a3e8c0af8dff0142010c2e685f902e23ee40e3879b0e261d3489385cd0c3a52fc2ad8dc0807b057c6ff803d02b23fbc0308199008606ac7be81271eae04ac93780ab02ee04ec25d8ff3013e10f40aa41779bfe12641fc8dc0824f049c0eb92291bfe00f407f87550e924ffc05391271fe612dc24c844127ae3fd20afc1591fde037600080dc82b3000490a81991b8e37fa09dd12701fe4bca098c2df01f5002600484a281d3043c01e91270e961d3c3ab879d014e4ffc7dc84b71935012699b9288808700040748fef026248546ff80431f465f0c3a488110eee43c47f885631eae4a247be81ab06ed010e021804902a5010e00092151bfe03a47f781990086371c752404382be0664000805903623df404981cf2176043c0008dff00ce010cbe191af0e921d3c1fd879d0412140c40e82df06260cb47f14131809204c4ae08ff4826304c43748ff501d23fbc000944b0e4a12340b18dff2f861d243a788110eee210c878858f1fe218042b78fa31eae07a4944822303563df2098c00102a23fdc7fa85fb1fea03a47f7849314f103a607481311fe20124095812d21fa3d5c7be84b725121e04870883102763fd46f38dff23423d8c7d1413b80920d642cc4131809204c4c08812f2d6646ea098c04900c210fc233802b01d24d1460a86250c8246ea074c0491ab902a63a7810700ce024c0008fc10c4a03a40678fe31ff60ca427182df24b901260988ff5027629e40248ff102ee10fc2a181631bfe04c47fa80a91eae04ec00086010bf63e8c7fb84f703d243940ac8f7d251243843a791271d4a06dc10f415980c2026c0d5812d18aa05620bbc1631bfe04c47fa80a91eae04ec2988fef0d765f0c3a48777033a18040bb419daee25f0a0b1c001242904ee000848d09323fbc6ff80dd80c242ea054c1311fea0004054848d09323fbc6ff85430a921542054c1311fea01247f8856f1fee17ec53c404982623fd429880010906147c09d81630c0217ec7d18ff7234207a406e926f0ae237fc75288db043e012401e8199029a3fbc0548c6b0d8d04ee09d851f02623fd424184691eae15f42bd85d70dce06746ff91a11f4618046d58c2f1a3e31f41ec833306b906766f389a921c205de7d192890ed23df209dc1311fea120c26f84690002519409d8f570afa17d42f980fb05be36ac7d191a11bfe042c4c7970503ba3df47f681ab02b20f8c788413b82621aec03094651fea00040b186010bf63e8c7fb91a103d2037493785f31d4a089405580fb07ce04ea0b1c1311fea120c53c4049a1e201242618b048263058c2c9813082c7151c7f7815f0a62000453c92151bfe010cbe187490e961ddc4058ad308aa3fc400a855b14fe158c7fb85dd235a3d5a0afc0010922054690a8dfe8263151c7f78581027e130c2608ea522c637fc2488a2d1f1a29f2081c153029e04c42a540df8b22054a06ec05923f5035e34d8ffa815b42ec6ff40ab9bfe00f40308441087e3fcc7f88dc12fa643ca054c449087e3fcc99e8ff0814b18847df407f8eba2022029c4e309c23fec6548ff6808f000485d4027898626ba008c001011a3fbc2b191b300363fc48b18fc11fc63a9415780f2800b458c7524003811600060008ea5022637fc03381171fc6) (ReplayFast.packedGroup 6 0x116200bc4f300123c540058f7d024a01247528ff5000201ec7f78017018a030cb6e8199004637fc95187af096a1db4066859b2589005e0048f1500f63fbc279800b1efa01247528ff500020a9c00b802300a2016c25a8dff1f82166c24991591f4610ec16f82971fbe08b414887bb0e9a5f0a00bc07b1fde002478a800b1efa04940248ea51fea0004060819925461db403f8fa3037a005a03fc0091e2a3fd40058f7d024a073c3d8401783323df404f80090002136c21d8297002e3f7a03dc04901523a92020c07f2e4d005e96f8fed182e19d2005c0491d4a027c000800b1fee13cc2d981ef01f6005c0cc8dc50326007c09c80bf26ae305ca5a40179fea0124752800b1fee13cc2d994f11fde12340048f150a6601340f78001013e03ec0208f5702464a8c3b68775236a2044407972b1fe242bc25b8455002e01ec35081ad1f4618047bf407b85be0e5415082951fbd01060058ff70b6613cc04f80010266065c978833d1bf60e0a005c0491d4a3fd424f80091e2a17ec00c80cb01a206b47d181d5014a043c104879b0f2e4624420972f1eae07ac099800b1fde132c082807b09e2010406e407b813e000405680fa8017043c2fd81d504121e6c42087710f2e027c24f80091e2a000424692a30016003406e813100f5034606580491d4a127c00c80511fea17ec2eb80091e2a22fc26584cd1fde54c42998b0b0c2a4e740968af3155e3d5c18d813b1fc6021c7f840cb80923a9424f80191fea17ec27080091e2a066445f84b709963fbc0268533091a032c288882d101a1162065cff500923a940cc849f003222fc2658fef091a002478a804d096e1cec2fd84e102e2032c064810f02223e8c7f1812d058a466c7ab8fdf1f8208b47a4851d1a0500666ff810b003102b616f80512dba00e4153829704521df47ef82912cd202b2052c5fd00123c542188441088a3fbc7f8853308fe0342024c0091e2a01240938fa28093002478a80491efa067c00a4049893e000c0748ff70b6637fc7fa80491fe2122427980ff002a06643b790db014a3d5a024c49f000603a47fb81e9000210ec2798dff1fea027c004844500923df42d980150332423c0c88193003e04e41508d390279012622280ff00123c540cf87af01be01247f741499fea002478a80012176015c7f7939f301504eeb9790e32e59029626f80091e2a00042fc80a51fee16cc21d860d0c0e1a8416f81cd03ba1c5c1d28fec814b048c26f81df09d622cc0528829107a14442c786590a7d04b60f1876f219e431c09997a3273904ae0048f15024f068400a40e99bfe03fc00ccff51fe6002478a8dff007e019c24c85fb00fa1d243a7884301ba00649f78fee81bb213c40884e10bf63fcc27884f51fe23fec34d98590c6a1a14562858f0d0e1bb42f184390e5a443a00ccff50bf637fc24c84e100123c5401f807d0ea620c428884b70e921ddcb978f570e9e210c04f8067000253bc2cd93af003203ec16f872d1efa04ccaf98cd901b900660048f1503ca07ac00c8fa2814f124c022c53314e9009e92b807c802b00540538ff5008a04140138dff112e0a9c0748063024e3f8c15591f71fbd049e00096ee81d30a9c050800101d2505c83a4109888223148574105890601247f84045814e00540048f15008a3fd47f984bb0212126409d40a7820a002478a8045004e37fc0538ff309764ffc09d87591b824624090c55b00b23fda053c08d0029009ea7e80159fde371c6ff801508fa12347f880a71fe900567f78dc71bfe002478a80151fea009c0538ff0804f34246e540159b961d643b881050a664a8c00a802681bf027c0048f15008a449c09d84b7215e219c2cd80df1ef9029e08280091e2a01142ad85631fee3d5c02c81230ef21d5c8ab8dcb014e05247f784b70a62015c957405980123c542b1805881d337fc7e08fe31c96596a054c0e90002002405440e98996017422093d715c902360048f15011a01242ad85631fee3d5c0ef825121c21d3c8938108811b0424082808d1fe2137c0048f15008a379c03e877322f61d243a588110eae11bc00a81211eae157c7fb80e91f46049c7be81db033e3764a7680a7112e05e4298859b096e0a9c1ca95f303ce48b2074c0091e2a06842ff80e8824f3fc4046810500123c54022807d09be1d24408846f002a04847ab81eb0abe3fdc0368091013e000409384f501f6058416f81671fd9049e7f880091e2a0114082807d0e9201b40488ffb024e3fb41798166824f4ba46d141219bce438404f80091e2a00044d497c5041e3e8c7f68ff70876305c17c8dc28153132c99f95a327710236a7e8dc0809300040248121015101260008ff7024e02340244127888213c409590af0b3616b40048f15000213840968f571e9214342ff8505024e3e8c75281ad267d04b6004856302ee4e5402b8466825713c400084b709963a9408284e1024e3d5c0468176824f02440048f150002048c0ef916504a20b7c3bc88f50eae215c7d140499bfe04840048f15007e3df409384b7099605dc75281051eae067c02480a6824f4efc22090af2d7222e42338063238a16aa090c55b09323fd206fc0091e2a067c09287490e961e0c3ab817b00123c540cf800103b607647fb8fed09e6313c60d8126815b0bec1838fe31fda043492d40a5824656cc1074081ae5a582c9514059ae5e))) (q (ReplayFast.packedGroup 6 0x201472e4017802e2f945988d4307922dc45ed4019802e2f9400c97c91999006600b8be50782350476589c7003219f46928fa51a8631048e4897b10f2090484886291a461d9c0c04017807e009c67a8013002e333201fcc8f188200fc33f8041170d010e3648d5f239a427a020c6cd04b5009e5c38027007f1c1c6a140278632009c620803d8cfe1b34121839e804f19a468a40199d963ddc6a140178cfe31043fb8243170d00561e895a4802301c457d84f329de17d465980fb052e39da005c56d069d002686a86248007381c5fd8e4e8003000c6ff80011fde12440058ff700023fbc0018dff0022002402c90e10e9e5f0a004c0011fde002478a8ff5273e0112005c0011fde000c6ff801100123c542ad85671fea153c0534001801600440008005819e19ca000cff9002200147d180011eae07940234001800637fc7fc849b00123c5401f810b00fa1d243bb874d28aa00440028fa30002094494481df1efa3fdc27b804111e900466bd8011000a3e8c0cc80151d4a005c013810b0031009e0058ff31fe25ca440d8753002200147d18199002a3a9400b80091e2a59ec00cc0851bfd004600b8ff1000a3e8c0058ff300123c5400890c71bfe370401f810b004d004600b8ff10bf2006400881488033002c7f98ff109ca37fc6e080051f46002c7f980091e2a00fc085803d00fa3fbc3a988310a2212dc25d90991d49005e00b800b1fe63fc421b84e50086002c7f98ff11eae005c21b84e50032002478a812300da025c00097cf25125f141a88f7d1fda462c7e0804b09462084398822d237a3f7a00ccf571fe2002c7f980091e2a37fc01f8dc100325ca2021cdaf0ef1005e00b8f568033205c40d90e10ea62aac1284017896e002c7f980051f46000425d84b91d4a3fbc02e9099286e05940cc8f7d002e042c9398dfe802f075c0048f1502463fc40028fa300163fcc00b877923121e1463d817b05be16747fb81e9183213ec7fd82e705da3f8c1628fde802f075c00482511e2900160958ea5000a019c7d34005800a17fc087800b1fe6139c0ea809700123c5400c91970ec64a948cc819903363df402880171fde043c0058ff3000a139c0ea809700123c5421f80432a523d5a021c00102563a9400b8fef00ba02fc1538099026643449928039031a0e541d6822923d63f7a00cc12b1d4a005c7f7805d013200142eb800105be00647ab804900a201347fd82e700863f8a028c12b1d4a3fc402891631b81014600597f51fe5013621f9291019e13e437180fb0ac615ac363982302d218946328237068d01260958ea5002e3fbc02e8099000a17fc08781d50bae002c0048f1500021e6c104820d0332066c18980bf0f9a3df47f182c5059e04cc86882f72a1216da00cc2df000a17fc08781d5000200647f1804923121e6c8af404980120b4c78a404385be04ac75280171fde017400082f305da3fb47ef9427058a133c204832a8033002478a8123000a17fc08781d5062608343cd9189041d005e0958ea5000a17fc0058ff3007a3e9a002c00b1fe6137400c8ff5002e3fec0218d67000a37fa021c0171ff601247f681d300323fd47fb800b1fe6025c0048f15000200146ff803f020e1d84026874f05de1e7439e86010085005e0288016809b019c026405180323fd402884991f4d01460248fed05e6074c0058ff3012e002478a91631bfe019c01f8107009b452c3b0404980323fd47fb800b1fe6002478a80010256043c3008ea50132305c7fd80051bfe00fc01e84990ec23fbc3a487530d3e01748da88311fc602ac0619427065e0a9c7ef8fc1045a07c2002c12b000900667fb855b003204ac0028dc080333fdc2ad8ff100163fcc0048f150abe5ca40248f56801700647d1800b002f04ac752400b802e3fbc00587492f863e9a024d0e305a5010607a8dff0216019c00080411fda07740248053189a61f47ef404993d63fe2020cff9060e035a00cc0171fde002c3a497c3003237fa005c0171fde002c408877721e204847f84019800a000c0508091002e3fbc00580091e2a00046ff80ff002a067c7be801909e211142ad856311ea3fdc7ab82df00b2048c0ef90e122ca1d3c277920b1ff61f2c7fc40199bfe005c7f7800b00123c547f894a1193a1d24408877725a603645f0825119c9005e00580a9011a3a92005c00900923a9400c80510082002c7f784cb0211002e02681990032002c7be80171fee076c0048f15024a01247528ff525461db43bb972f1eae1ec403f404d80923a9400c8051002e3fdc0058f7d1fea002478a80010182132c7f7848d0bf614cc2c580091e2a049441f883d22ae1ddc951972f0336021a020c0491d4a00640288ff500123c540008ff1009a030425b84cb00823fba026c0171fee3fd47f880091e2a002c7be812500923a940cc808101523fba00cc0171fee127c00c401780123c540058f7d024a01247528ff50002005c26584cd1fde013405e807b1bfe042c20b819b1f4607a4032407b802e012475284cb1fde12dc7fa80091e2a01ec0208ff0810f3d5c03fc0851f4501ee00b80491d4a013405d84cb088a01ec31580870f96370a03dc001231501360048f151fea0124752801709963fbc299804d091a12dc0058f7d024a000403d80bf03324a8c3ba880f08b101ee0048f151fea14cc026848d00a237fcbe1874b1016) (q (ReplayFast.packedGroup 6 0x21f42288348807f090c3fb4015802a00fc520838714fe0e8c529818100861fdca4e86570cda07ac53d92350d0a000413980448303010c33e867f14e6285c0158ba924f2173c12889e6807f29fc0218aef03d600fc50b80a38cfe010201fc01511b600fc1ea8a53033a163461d8bde807f49e40f5835100861c942368a7b0dba19b48e290650dfe09042a2864f0aae156c9fc96c3007e4e1c3e88a7914ee4244b79401594c6010c051833314fe0f440f5831b2bd6285c1e886d9002a0ffc34187fd26be19d43f38f9714a5028e1118a63044a285c18c867f00861b34577818114a60efc0f589e70486028c23a8a7314ea24d432b803c8447298c1128a17063219fc52086e100862bbc53f818114a60cf40f5950b04a6010c36688db15de19b48e2906518b2030cb14913b268a09848fb85b51ec2577465a8a770d06011c1e4822314f106060c08a7e84a729ec32e803c84a329d40438a76844b29040f5804314c629fc46d8225048231145298c3b032108968e287a514f6056c529419d8cda0672111c5d92bf9085e1ea95e6841f341485b420b944e0e642448e0118a237d2104c0612eed05ae383885f113a1ff439c87e107a22e0c200831d02d50806b188711226907ce662840083d7078c0f5859106a627fc2838a0083d7280c0f98a0b03d602dc50641eb83c6230c33e867f03d628044fb89db272228140218087187627ea0f9ca030d96078c39181f30cfa19fc50080a513ed07ce0f196c30cda28244ff85071402172c3ea8a0d0bae1b5c5a341f1a44a281a0f5c67d0cfe280401589f683cf565c0ca8cd283c7281c28589fe83c31bbca3e41bb8b8206ea096d45502590416391810483bb1b5465f41db929a0b5a0ecc51f0895075e1df863683a31a0426341cdadda229a007c68f001d06fe37182ea837b1b2c20e41bba8a246020dbc6a10cbd06961b19242834319fc9b2419fa60a57020ced6d101862d3485f833d1a41062633f818883370efc6704197ac621c44c0341938cfa06120c8c33d00da1dfa0c2c6c919ad04865bc8121166e06140c883c1125a00ac556926916ea4f445b988a7027e2dec05a915b16b106461e08b3700563acc556846116e64f449348b74830b2de45918ecb030906369da8624830b49c45bc412196f22dec0908185239221f459186c915de396a0c2cecb16f104865bc8ecb166e2de45bd91c916ca0484556873516b224b461d412196f600ac5918b7902423b2c33f8b65125a4724acc8185110a1a0c5ac88051ef21cac1df932b11b105f636a94db07a209040be418596ca4724442880506be04848f34181942e298c55989fe82fb522ca71417b8da205620bcc6cd1cb6090c81f41779d9647220b5c33323a236ec882910109de07541684169863603720b3c173222a4ea20b2cb7123a1058e3108161a36641820afc7091cb50566376887b11021f0c3a08155a10609a48ae415199be560a0a4c5211596375447481b12ea104f607c84b482771c4c3888b0882671b3433f8890826309043d2412d80da1e92095c31706322dba093cc0b13f90496151836a82432bac5b241119dca05aa087d16329fa1362085c31704860b34acf4109848230d2083ce130dfa3872082c72519b503fe27e8ee081d31b3402140d793ba23bc4fb4043809a28e406b804308c228b42858d271469037e341867523f21362026c043064a013203dc31b2f71010e021804d945e141c51640498b7607ea021c04300923a3451d86a90b965b0c39186570cda28dc4fc86850e2e28ec383807116ba283a024ca2d008628c47468a3b0e0e233403d8c3b141e19fc02485c5009a4fcc515407b808601ec03880470bc101ee02186df14623a3451d8707141e24e433f80499466534422690650c4628dc32b868516ba27e2021ca3901be012451d86d1145a444c43d883510fa28c47468707119a4e44519846b089a18a402185290a56329c72d8a0e808728e40248a3b0da228b4889887b106a28c406f9391146611ac226862310fa3a3438388cd13f219bc021929513be0cc472d8a0f187628a40b9807a81bf178451640dd8e1e201420281f92ec503662e5936881af28bc33e8a2d147619947bb40498b020d4c37540438056283c33f95cb062e1bc444087411a161a0c0248a3b0da219d4146804281a312fc1a740cd828a246a065c365071d03165328a8b145e1bcc521405f80be4bea061d6990c4902ee13b8d84815b3a8475582751b2102ae6488b89188655fc5f340a9a096411c2448e20814f1b5cad240a58b9602660388716811b1a0439c408782e60cea042c3e52a4502067c38e2080ff1b9cb52407d8d961b345fe407b90921fa4908406d8476092412597e7096600e2032c515106501665cd8f7680a7349c885851f08b632f4165405184ae0002026d3911476149cba88171270e175c02687ed1142200c2388a29156a1fe47ba844f141d01369c885272ea205c425788cd00a201340c284af0a024e3c8ee80b923ca0a7c103404d8f263dd402689de80a31e4c02493911476149c9c385d72ea205c40288a35156a1fe44ef8b571eb1014674684af10c228a455a8f7513be22443c9804d834a1402024c7071475009e7658026808f1c8c84d404590de35f201fd065238a193c03192ae803305cc43f40179a82006467a8d431d96005c66683cd16c1009e5ed91c9110a) (ReplayFast.packedGroup 6 0xed41d986c5026a597c07e9416817f021489480110dbe06a436f9129243e21a40b74011aa7e0214206841905ca1b7c8948dd3002202fc0d481db0c52073c363801f08c6149c8d5816e83b70b9403941cf8dbe44a4a2a86292376363c10a8038817f36d414c83b30d8a04d4b2f862904124362008c5591ba60c8ca2a8011017e08f403940bf8dbe18a489494552376363c14a40118c5244a4010801f08c60d1c10780110af90216467813f0dbe44a4042828d017e00c4085d8210086090c59087d72afe5f5a06bc145148902fe04282e50e4a1b7ca9f9129017e035c0e191532a45035e894953f0dbe0b9404280bf013a00cc00f8035197502fe09f81a910d236d40e1816f22a603d4071801504a65dfc045856b11de0bbc105408585ca04fc39286df0dfe54fc89480851b6a042c0d48253039e070c0b780e30086005404580bf01ad073e36f886883531b1409a97eb03ca597a085c3bb076e2c641da4085827e1c9436f86ff0062608474f8211008602fc12980850d8a5d1c2bd968f0046022424c8d88810b1b7ca9f87250776539404283b70d8e03b6293908e817f3a7c32b83350932042a018c51f273e15ec2628578800f1b7c002953f2252001c842895704da0c0c4a6826f1382008401980370f6e1ab407280f501f205bc23d857b0afa144c29385d70062076c2d3804304a6277433b8a1c806302fc03882d4800f1b7c0029129000e00c400d80ed039e1b7c39286ff0c4244a436f801b0351073e0e791290dbe006c07682d32a7e1064106c725022e1c5c3e68628839f44a4a9f86df003603b40e7820d083e0854b2f821f0a4e27c447790d12115087eb2f8527211e23bc4f8420da25254fca2a841f0dbe006c79587250dfe188410a965f194e149c90f908f04190856295898a839f44a436f801b01da1c940e786fe841b005418689f0839f006c169862103532d2400a40eda9fa458c045808901c6046400f965f0a4e423c00a8bc313e100c636f80052252031c1798030818f11cc0a9847b2d1e147c8464031800a03b436f9129273e00c42b5856f035201c406391291b6a4efc2df8ddb0e4a44a40e1871709a618542ea41a98e4a06a40b781c301ee11ec1768e44835300d49a2847b24720b4a07ec0e301ce46a40b740c7a25254fc104856b01da4efc39286df01fa073c05f80c7022e4d0c0d44209803e008c0f2d54302dd073e894953f01fa15ac39286df00e206a419082c51db906a62158ddb22a503f620f81e503860454169821f003e4d1493280c08063001407693bf000e54fc894804313e200c420f82d304820d3c3ec879305ee07e4a114031aa7e010c8948005000e27c400a80ed277e1c9436f83fb04120eec17d80310a5211dc223857906620d2c3ec8793061e02847858215034e06a40e782df08560c4463a85f901fa083470b879b04f246249448d9285bf0eec20682de86230eec47e842a842b005410a934121110c3e89482f6861b39fc77f88a485f744a4a9f86df01da27c410483bb002a11ecb47912d01ee15e430b908f076e0ecc20682d31c2e47e413c956884134efc10480a105ef3c04269903685bf045c1d98e0b225a0b1479142098086094c3e487d90f263914b478617034e05cc54c8257148d03b639286df0dfe54fc89490ad087e03b407380f709ee082416f816f0af25d1c30b908f0c420b4c20c841f081a0ecc6d0825305de23bc3e693ca85df39344f042df8a56376c2bc42098f6e01843c540078dbe0014003820929fa366c78e82af89320052079c4890029001e177800705be005200dc29702a5001e00d9163298646cc789800701e60abc78342ef85de0bce045808901ce605a177d00300290016175800485db487c0424005800a2d0c6348a9f14f6141454342eb8e4a398a002c62d0e4a1b7c37f83c3214a44a49078acf05d6022400242eb85d618a4a7e800485d70154002c015000a095c52185051491001600a862d09d2400c9df800485cf1c1c5ad40f3800e3c6c0798f1885cb1c9436f86ff225222bc842867485c339d468542dfa0e2380c249848920010b5e3e48a5a85a72b346cc827f04f23c1a166c27f1fad0b2e4ff83172c290aae12b8c86852f147c6f24295ae7a00e2149c9dd142a080c50f4291925e299a13bd1bf14b509ce33a8edd22f2304a12dd0f9196a31cc33a42598a160052129c01501be03a62858a5a80932c04336804881bf03a4530870701be002c1298a130cfe21cc3a096c30cda29740f586851a15094e12985cb00161c8c04c4253802a141c52a419fa42e00e206fc1eb00cb19a400a400b94be3b2c0058a550cfa019443d8a5f275a2982032ca612392297a005ca5f1d96037c52b8a6114be47240058a5b00ca1ee452c400b94c2297c8e4887b106a037c52b939114b2002c1208629089a3c3c00a400b94c2297c02191c910f61f4c0058a5f14c21b440158acf1426056452840df94be29842308b850a3e173c759819f14b652e443c9091273618a452c80df2f49094635982259d961bb2111c6d50205060622980148207441c43e948d27f10056021801514fa236c111867d0cfe29cc50b8c3b14a60cd401589e7020629d49e88087030229e2081cfa5005630d449a81cd0b9e1184120865710da040a111c01514fa2bbc11182411d960612111d48b002a29f47bb8a7e83034e4453b4045a20e))))) (q (q (q (ReplayFast.packedGroup 6 0x238c0028581012602440a293630f2220dc29e80b18302237a024c0050e4a01244cb8707016203fc2c9899081ff258c04980911d7e01ac48540b18cfe19f44a38ba913190126392804900d6010c0498091012a36343f6879326c624742848ec90cfe02c2024c0050092164c5474049800a14242c98725136e17145d4804881fb23cc048809501fa042c7518ea70ce218bc75640fd91e603f404880951d7619c407f410b812218c43198edb0ce212f207ec09701223b5475440c792e6031c48f8093012a03f4015858d137a464c4ca40fd818e247c4b9895b127a024c048809504862d8c4c297cb1f6e2652063c97313b21c1c04980910d9a031c4ad80fd0e1e224475f8795104e27240d380bd1d0103f633f895a818f03f406389c881fb024c04893630f1a46946c6899501af1fe409640c793aa14244de87f908c2052205ec44d012e074423089bc8163244c5d4890281530f9c6a5409f85ae010a012c071003a1644693912522160d4c22f80252fce04bcb5991b1082640d2012d455194e47bc01c401d813e00942e88071003a072405e851f2c9639e489280b1013a5adcbff8d0f00760b2431089670ab64dac09a409f816202741c7809f004a1744038801d0a3e12b473c816d038a02c404e866f2da24c241368fbf03d5027e063801d81fa027404f801d004a02c403885d10a3e12b408594ff0e2e052c05494550dc6035c6c7890d15a903f604f80b10a3e53fca2a81a881af0274038851f0dc65ffc07e834681531ca4b5c80a901c20fc41c8813f1c42412c00a8043001612748ad8271149d02a61f883912d1638848258015008629bc00580a9093a04048dd92492099007628f809f29fe052c0388025095a174404e801d13de32bc0898c5701ae4a2c1f294692dc25aba089c51f08be53fa00ec071003a035c21f965f0d865c6cb1593c6813f044c2c880b100e200942e8871704760a743d48729013e382cb318c74822751542a3814b0162147c0388025095a02745de862300720d1cb1d866e8217468485d8113038d02c6acb85d12c62027428f86df0b26379421f814b000a026439195c319be47140f34025813a147c04d8db5021605340a581b1004a164c36f95970af610fc01c8cdf016106a67ce8610804b0274012838f036d0096085814b013605340d5809d0b22349c3c48025053a0a6c1a38039035206ecb1d9034804b02746da8591021606ac3c4907d0136053403881b10a3e0b6433c86752d3e00946ab8c73005217c40e741b78216052c04d814d00e2174438b81b1013a36d428f8729036e0b6433c8dd30cea0c843cc806f0dc643540df41b780e2174438b87290216052c04d814d035602748de829d0536109c1a38039058258ec1aa416da4e642ec08981ca821700ac8928ae4818f1744b1880c681fb435490b40ef944e120c1cc40c1a3fe0b72016c02f005a030206bc03918ca5eca058d4351ba50276373851f29920cfc1a080fd02da027404f8c930072349c25984450162468406b857f03d22f3a06bc365021d02c62c2816d29920cfc1a0809d192603f404f8039088a053cacb97b70ba2147c259810b1a4e01c40e382c9059e02c433a81b701ae175c07795ae836f1b9c96684950afd035ea6485850a3e02740b6833f0682027c01c84450966042c07e814f00e217440e382cf1926565cbdb8d2701ae03be1b284270e51035ea6485850a3e02740b6833f0682027c01c84450966042c07e814f00e217440e382c90cea06a46498d2722c654042c09597067a1b9c2bf91b701ea035c1b1810e81af0b2433a868322c60b3c120835106f60e4c7598edd07f6343c316873301ae378482f8e2f1b7e3d0c086888f01de0f7c26f8e0e813b19e404e8195036d073e2f58c66836f05b4a64833f068219e404e8039167e11dc23c8e528353063c33c809d007211cc22d8b90831f027c57b416da9ae03f67d080fc826b19d4122867881fb03f42c2410b86820cf42078d29212903f6a2a94c9067e0d0407e81350482449419e86e70072135c08586b1032a2fd42c9855b0abe188c8d98bcf21da07a49b68657002a3bbc0218bd1001504d6038851f0ba239e40e48c93059219e2085c1952992042c1b2833f17ea158c8d9810fa05e0052085d4c9067e0d0401c86e70a3e15fc0df8445231903f6a648341067e0cf4373851f013600e407e81ef02da34a40df843f159639e40db40fda9920cfc1a0809b00720cf40c785d12d6d035e3788f9910f61f4c65840c7a24a01c43948716818300e4983814e817f12ac87f40bb8aca4e82056c6e31e49021657e8187223900c605680311b0609f474c4031850602ea00dc5cb021d0046bb089c105a9001600281ea800f031c00d400585d6001439291290dbe1bfc003813f05ca00448d98621273e1fd410897d904ae400a008c011010a01c410680310022021439286df2a7e01c489480bf085643dc8a940bf80e204540e190c5003e011c06040318dbe04fc01887f5225200448b182e500865f5c12b82110c5246ec2744085802204fc89480850fea60840218cc92fad02169cf958b2949004609f87250dbe1bfc32b9129010a0c2c00880bf00621fd4c10804302160a3407e82532ce61f5c3da96751992035c4f840fdaa7e103435683312e8e567c2eb87d121224144c1340bf802254fc042840d08321b7c8948db5017e) (q (ReplayFast.packedGroup 6 0x124104803c80bb024c04a803d00ba4d443c691a52752424447c800d011e142403087f9133225e41098ad680c304b44c6405d801a22ea01ec8f9001a01240498091007a243c4d187230b824da44c489651b1a1fb43c99363133a54e49e0403d81ae23e401e87f114b500f6049809527521f9c3fe83cd11f21fc48e08936806300340248093012a242c9d4890e801b003401889cd0092269401e895b00ba1f0488887090126025c0b686ab0b4900c602e87c710021f048d28049001a269401e895b0062024c04a89d90e0e4ea44ca83190cfe4f0c4e4932b0d9d0176006803d12b601240d889a4807b1634006899500c20124006803101624694385802513921b2c0ba4031801a27544b9803d139a017442687ef006236344ca4031801a00c42c6895a80c300ac4de405d8126025c9c189d8807b0124006803112b600f434a8994807b012400689a512e61b34018895b012602543858d8d018e3edc3f391a5027e09043fe8ceb02ea26f2018c00d12e6003401889cd0e1201244d286cd02d900c60068093012a25cc01889951f6e090c49e4031801a25cc3668049134a00c44c28ab5158e26f44ec83c90d021c1ca87893c806300344b9800d13aa00c44ad800d007a265402489a50d2a273402e89d8807b003402489a50d9a024c38589e307965dac58a89bc8063003402489a50122025407f81130fad0036024812f001a07a40dc803113ae25644c1804307a20cccaf58936806306e40f48031001a00f46bf8060807b25544c0896f007a0cccaf5893280c3024404a806100ba257c4ba86cd029101860498097130e25140f2896080bb0f4404980972706471cb79403d93020f444e8400d83a20cf4370800d00ba0eb401e8d5301761c0a01ec0af03a20cf4370808529c20034151808f007200f403c8b06807b07441df81b9001a01741d68085015e0cf437094e100620184151808f00720324b1a8bf901a635fc04186ff0cae231c02681cf007a2302069c33d0dc2159437e838518b20692064c085001a074401882a3011e02bc19e86e129c200e4a7a8f7917f1021600681d100ba0eb40bf81e90372025c04880c91d9e021474a8e47039e3b02042c09701220212064c00d03a201741d68061054207a40dc83bf012e06d40d68717027603248248fb307fa4092064c6f92c51017600681d1067a0d4406480d50126025cb8d805d116e3e3c1b391f922c63e047bd903b1ba1017603081d1067a1b8401883bf00ba07240e085d329ea2fe202ec0af03a20cf437094e1001a0a8c047803900ba2c1a057c06103a2060c5c5408587fa0c9c760406183a20034151808f067a1b84a708c1500720184a6a400d83a20cf43708031077e0664064800d012202541db92c7076202141b38369015e03c43b488a91ce63a2c8098eb91c123adc37d86fd29d22fe485794f301f902be0e883bf067a0ec40dc80312a4e023c0488095015e44ec33a8679026a13d4a748dfb027602cc0e78eae815f07441df833d076200c40428367076e060c370808f0e6e02bca708038815f07441df833d076200c40428369258e1b841a8800d01a6024404a80af1ce63a6c0eb8e472eb63abc1ba8d8683af22a4b1a8e9717f1021619e83bf076e025c0488095202a3ac480981ad2032025468388f0806307440c381b9077e075c370833d158e07bc1db83ed06ce0a8cae78877010a230404880310df25482018cded03b600c2042c5c7077e5d6c04241d783a206e457e81e9011e075c1058a8f13ae25644c186cb18560c645c1420b841614244a741d7830e45fc1df852103ae12b463f85748417082c33f8509137e25ac3668d808417024404a811283d307444d181e913422bf4104c509133507a64d181b903d225220f7c33d077e023c04980970122171cb8e818707da0fac7c78e7b076e12c460c82a30f5a22320f4c9650e12024c04b89a703cb04cc425938283b70bd48f941d18372076c0e888c683b706e44a48989012602540f241d183a2076c46841e7812a1f0c0d041e592ca3edc121892a83b70f340498095073a1fac3e38091034107460dc895f132e024c04a89752a3625020e7c8c7063223520ddc0c712e906e60158ae4835736344ba41a9812602548d281a9134227449d48992835346948888093012e02549c185a526fa265a097d765009216540978965128633841df8963035206ac4b641b796762582097c12f19c106c60488095034104be1df812e83570efc2e687232c6206e430e41a98e161b2c0b6c091012a05260d0867f213904be048809511aa231c4688d8d0fd6044e3e381a0817b090c4984049809202f4085c595000902f64b9810b123e044c4ad80930122025409783bb132a36343f587ed0f8e20943c99363139202f4314867f1f6904be085891f00921c9c049809701221c5c91885c9139a27249a5884526c5044e08580490e4e0f0483e89c91cae247c0498097012227349a5884d0f2a4d8c4b9410b959e0122058cd8d12e5012602480b113b2012447880b112e62734049809727061764424884d1096441c3f788a11b1a265400989850db21c6c341935f12b603feabf893c8163001447580b10b26238a058c043012e024c9a5884d0fde00142c0900927021c940a28d8d11a222eca7480b0818f4e346c64049818e012439280ff00d622ea07fc3bb0e4a4fccbd385c50086) (ReplayFast.packedGroup 6 0x32042c7c3006200340488095186a090403cc1a1007a1f4c006894300eb09441a4403d80861f9c3e18031012202546c68075007a06844a3403d80f201d401e8fa9096e1f9c6c685310fa60d3c09f80d480f301d43f38d8d007a1f4c4c68079128e02d49fc809d12f101e63e1800d021203f203ac07900ea003401e803b0fa61f0c12093f92a7625f407e894480f300f4230803d0fa600c403c8241069e04fc1a486bd00ea1f0c0488095159602144aa9677126502164238093012e169203cd393007901d63e9803d00c31e94120834f069204fc19881cd00bb04b43bf403d8fce023c01e808500ba26dc0648c3b1321017643c9091007a025c0498847269602143f3800d011e0184015805d0f4a01e403a876712e901864b589b91b1a018202ec02b0492092c0478c3b00f20174445910316a6531a042c085048203fc03680b081ff1f0c0188091012a254c15a8315126102c64a780999286025c0498847269625543f3878f012236349b1894715fa240a042c8470fce1e3c0068093012e024401d808500db02440f38030807b2214402800d096e03fc01e803b012e024c423934b0fce1f4c3e1878f0062024412080fd12aa250c9fc8d8d26c60d3c4a289471b16240a01ec4b70162090425b87e70fa61e3c089803d27f2363404c858d12f100f642387e70062023c04a8961007a421c0368962822712dc08987e70062023c04980950322258c9d489748227003476587d306921adc0c940ff896e1f9c3e987c3001a023c01d824101fa254c4b693f91b1a25fc0c8899081fb024404a980481e316040068353136a161c4e540d795b63ad2018c00d0062089400686d111fd034e7db8996819336344b640758fce1e3c04980911b1a01d203cc8470fce024c04b803d0192363403c40c9908e1f9c4c88d8d007902660498091120e4d8c4bf4079a696264a01ec093012e01e2018c8d5007a00c202ec7e70126025406489610672258a018c03110f2424404780990d0601744b08975042e258c61d896b0a0e25a202ec03110f61f9c6c680d30b1a0172069c87b01921f4c0478c3b0f4a01b412095a70efd03263f38d8d0fa61e3c0068093012225e448593f926c6090461a8990818f0a7461d8272813300c443d87e701a621ec06487e71b1a1e3c04980910cfa031c04c9363034e04fc9af80d5931a07344c840d3812602544b0897526be0e844b140c990fa0034364871f11fd031e9af805c81334d7c4854075a6c6242a018c093001a21ec42387e70f1e025c0488031128a01d401d8c35010b250c4a98d8d26c64d2c4a3890315fa255203ac87b0fa609049fc8942806300c433f800d10f61f9c3e18091012a363415d82bd062e09040428099018e12bc2e28929249a1894abe867907762bf40c5863b001e1f3c03a861b0fe5031e3e1867f012a024415e80b5848202c601d800c815f1b2442f8d6303790266006948b186a18a44e1844d1356161c27f4085801a21ec3649444806321ec4b089250cfe211c3e1800d0126025c0ee80310d060904339803b186a12bc03cc96d269625ba01ec8d5008621ec3f38d8d007a004c3f38d8d0f8624a403c89470cfe090c018407980f21a1447986e50fce3634423878f011e024c04b809100ba242c9b1899120fa170c52d9383132501e63f38d8d125200343c7809301225c2c4a3805d12164d8c04e899080bb00ac567898d0093142452d403d8026265a018c091012a0ae2006c04911aa00c400688c68063230401e8031008500f6121804280631b3418c8091012a0bf435b816c801b00f40068093012e024401889d1124201744e5934b109a1e54042405d91f2017401889d70e460262018c05d11e200c401e80490126025c04880af134201e49a5884d0f2a4d8c4b240af91f200c401e8d7f0126025c0488095016202bc05a83cd2752059c3f687e70a261e4c3fe81a7027e15348e08930816b23e4391800d011e01c438b909b0b92264414e87a526be5b0c13981910c7a193a057c0b10126025c365934b109a44443ca807102ea02ba058c8f90e4600f40498091126602c44e180b50b9626e433e8ebf12dd02d601e9369132625bc0a280c6816300f447c87230b92165c9b48e631326056c47940af91f2024c0488047015e4d8c4b540af91f21c8c38b80470b9226da03cc8f90e46012404c899c8063003402e891d015e212c03c8030815f23e4391803d001a246404980972696245c04cc5c9013100c600689070092243c3f688a102ca00c203cc03d001a2464057884b00f102be04980972696027448b407991f200f43f68031077a0cf4023877e80bb003445d88ff007a024c04b804900ba4d443c69111270625bc3c9880303521e44883820300f2270c0a2948f03e6260203cc03d001a023c05a808f05fe09049fc81911301017602488d4807b00f44ba8079007a23e402489a700ba1c8c4eb935104061e4c40195511281017601e805d132e0ef402489a700f202bc4eb93512f4e1e444e59369220e20dc0a285c525ee26fc22989b4815f017401e8997077a2be447c4079807a0034490405d807a0034490803d11f2017403c89d7278204fc0dd4079807a024c04889cb00f21fb43c98085a6c625d203cc03d0355017601e805d26a21e348d281aa80bb01244d3403d91f2003401e85c50ff212bc36f85270f7a445c42a403d80ba))) (q (ReplayFast.packedGroup 6 0x4b60069792825700341684113801a224a083c00d22c90406006872e81fb003492e40f1867a50bca638d9501e21b94009833d06fa0f24a1794c701fa18a4a7e856b064e425c0699023090e384a07ec0f10dca004c193833d06fa0f24a1794c70c4215ac84b816101a704ac5e6831b165d015e3728013067a191419380f100ae03f40694057a8aa015c01d862908c6348c1328b4c81ff20d442f85350cfe2ae207ec013024d034ea2180fe80af034c009885b064e040400986452046093c32b80570792041c07e8c2707fe1ffc24387b30511041e1e480131ae235cca048b6c80af0cf4372837f0c8a0994a2a80ff217e159431480571fa10406193885b067a195c0808bcb165a0cf432b86e5064e216c1be83c907fe1ffc3d9810704821884321828a820f0c9c5968b391c9504064ae902b0dca099432280ff1f9a18a4283869908c642fa07fd3452366098483040fd90b60c9c07e82430c8a058c7e640fd90b60c9c07f80fd0c5a196c337902a81fb0cf455286e501fa0df207fc67f0002216c1938351072a2db41218669205619bc31680ff05d223dc11786be81ff35c46b9909e81fb35c46b98b1c81e303c4069cc3117a619fc372801313fe0c9c16582431f9a03f4069866d19ce03fc34185ef048619fc84182b70f8a0f243d98d53049e59d207fc48b205a0f244568d5281fb004c165833d298e195c31186e528aa195c4ff832704863f349a28cdd04c235a42b5942e81e33b2c0788ecb00262bbc4ff80d3059603f45ea82430cfe345a07ec01302ee21ec44088850f861ed440280fd079247045ed8bc10d0602d605a867481fb3b2c19e86e51aa604dc127863f050e59d4120894b007618a42318ac081e32bbc6198b990da23faa06acf85201e0e5c80f40d3864e0b2c8154011929a004205ec33306324af4aa080bc81932f8c55d81450ef5025e376887b0fa646fc5738097199502fe2848d48817b0a3c84140b5851a2e3a058c2230e710266b089605178d025e0a2834f094a516a04ad3bf231a42da049c1071c35024603880c6811f3f2440c82ad1f9901ee03d8279050a403203dcfe9208501062878326807b010c0208253011e01ec120803d09560d343ed809115420254049409180860104129807b0482023c01e84ab069a441c4f98a930e161b340d187391cb62a6c33e8a230a4e2a2412582492ea22154253813921e900f603d8241008601041298335292e00f4544867d00860104129870b172500f604789f30082094c01e8a6f008611848818a9b02e602443e887db222246949aa828d012619e483e849f15424e0c55440938082094c021870b0d9a0954511409180f609040218041010901ee314809108c201ea048c0911542024c04780430082094c19a870b017d025601e8a6f0e4e023c4f9804104a6010c1e0907d1cae2a4c0438a9a812700f4537867d0cfe2a249328a22812318a4226808f13e6010c0208253066a17e42848a892726570478f8a92811f00f45378acf04b22a82020caa900822a2433e8043007a29bc0098a4d06661b3438f910703d655fc1a481311445010601e8a6f00262934554870711f630ec511867f0082010a042d1bf04a501060208a0a807b00f403dca8900f3141c00a403d80f2094c5548043079a00f4080807a807b0f3401e8a9b008627cc0b98887306a09049c984aa80f7288cb438a0a80f301e41df803d1536010c03d8a93010a023c0158a22811f1c24366940902660f2442583b502e207fc9a54085807a2a6c03c83bf0e12010c36688fb051a0a74511867f0632427ca048241079218a48f1845d11b101e603c8a9300f700f454d870900861b3447d8c3b126a4e4c5118657048219fc18c839b20a501e64f98043028a00f454d870911f630ec6028a22807b2aa403c800b07f600f403d87290aa901ee01e80791b6e002a01ec079001623ec01e8c3b00f2002c096803d80f2002c511804313e61c1c01e807b066e2a4c2558bee80f7010c1fd86cd225e58b203cca0b079a010c19a95eb144601e4544810113e631148e082410ffa1f4c9c996fb152501e633e80430d9a01ea036c317073d00f647d867f0cfa288c61d8a888063428c619400d8062003401e887b044a1acc76586f102ee03c401d89bf048203f414789748063003401e887b00623b2c3788177011e024c04a806d12ea03c401d82410322034a036c00d007a21ec0bb895e806300c403c8940806300c4042803d012201e4036889d23a21a0c9af8922812300340188085012202540d087c500f2088c4924085924e01e6006803d10f6199cbc591c9130d01b601e887b001a01b403c89790daa51ac4944079807a21ec3ef800d006202544c386d52e1a1f94376827b128101b601e887b001a01b48e48093012a00c400686d11dae00f43fe82c280db00f443d800d006225e48e4889d23a21ff434e9652807b00f40068085048201e404b806d02ee0cf4a6489ca80db0214120806d012e003401d803107f60de204bc7e70062024c04b8099036e258a04cc097010a090401e87e7001a36344bc86d529161bb204bc085048201e4036803d0fce00340bb80971b1a265a04bc09d12d9021601e87d3001a05dc112949112e901e601e809680db1f0c0188091012a01e4042806d12a602f44b6406d8482003401d806d0131025e006948b012e177c4da4097a392) (q (ReplayFast.packedGroup 6 0x172c00b8a69063219fc02180df008241bc06640df804e051c6d9803c8083090461c80411ac903262e5859708c25ebc9c985530a4a1edc20a409784a6036454140278192009c09b8075153a017455d809f07920f345988ae680bb3b2c54e8707094a3faa013c13700ea21f40138097153a1c1c364873501be2714665833d00ba396c5f140df9d96037c01341379d96009c04b801715ea299c06fc0df063d03260138097002e032457a816318de0514b0982708193009c04b8a9d094a03241e892f515b24ecc06fc5870029032604f946b0dda522c0ea824127f22d3a04fc7070d9221ec43c888510be42444028e5d1e05009e54e84a5002e30840138bff07a21cfc59e4027802e30844b88a9d026e19fc013867d173e0f3461b8c3b1821025e0218147094a025c04f96ed08c20734bf08bb11d6604fcbd78581028230ec06f409f807609045418ecb0321025e04b803b04823b2c0ee8132812f2e140a34053a38a2a62026ce89067a017200bc04d03b641ac01e8075153a21f438381e5002e014c72d8bea80a7025c00b81db007a2a74383804d00ea21f4765906b00a600ec120897b0026330c0468bba80a7172c02694550f9e014c04b801703b600f40268ecb026e19fc5dd83350191025e00b804d03b600f403a8a9d0e0e21f48358e5b173d005e0268013002e076c01e8a9d0e0e013403a887d20d6499404b93a7186d025e0ed803d002e499401d8241153a1b44765907d012d005e0f2804d03b600f403a887b0fa62a74383887d20d6010c58893a71a5a07a452d809f2df604fc0e6801683d3004c02641e7a8aa147c58641e58086076c01e8a9d0e0e013400a8589031207940f393d1033e2aea0f3ca9d033e2f8a0f2c04d013a28720edc10b028f00542858a96817f1df40c7404d809a051c6248c9920d602fc5f6867f171a55fc883871f153902fe54e804d028e076c6978c49162607940a28d3b20fa02fa0f2c04d028e076c697867d0e0e3124afb8c9883b701340a38c99162631240f28a9d0db2076a0f2c13f028a073469d41db809a051c6248c990666273c61d8cd507aa076c14686750d0644f41a541db87aa2bc4624414780862a743688707009a41ac0a381e50cce2dfc5a78103274d051e0a381db07822a749328ecb0da2515461d81e70482025a0f3d1c910f61f9c3e9862918761c6400a828d28ae079cbcd87e283cf2b6418f8c8c828f076c54e86d10e0e3b2c0f296ed0b9e073423097e1176204fc2a585810086051c81841e5807609046af867d186e5f3464241db943a19fc0ed8a9d0da21c1c026906b10be21ec00a86652226161c6b08c8c83bb19fc33e8bd883b72a740ed80150da21c1c33280430212325c5d785892bd1076e00a81db170a141c64241db8cca04245c28507186d013654e80050b2600542c0804d13da2a34523835703d60cccb8a8f1f0fae1f6422688651072419429b8a990d72198c3428638833b067406341d7806600843be8ac1078d07563e887d321221ff46a8871c83a32a3c7b38042839f123400a41cb84ea00020b2c66d02c9031ea2a83bd0b1a031a0e4c6850dae35320ded455012106ee342949a8363322465b88a282130424be641a19a1609a43d14045848601120cfc0eb00ea21e4848887b0fa651540389499033e090412481b0833f03aca2a86290076348c3b3819e82d756e408640b18daa553c36480b1185900363668747001905661df85d3039602840d082bf051a090401483e080f73b1c796816b00f605645cb8257163d056e374924d0cde056a0dcc5d70a26167a0dbc34313a506d68bf8c651119026e04d83bf007618a412d845d05460eb465241b186920cc444d41ad80ea21ec3e98ecb007609040c9813280bb30ec02e41ab848205520d4d29b04be42f20afcc3f02be2e720d3cc8d02be2eb2047cfc9011e0aa475e41a5aa7a4abc31141a3a3ee04d20c9cb9b237e489a0c8c67d0265062e3748d3e830b0cc403f417780ea44220bac277008501ee03d8b3482d72e8433f816b0e0e314a0b5c6c90e7221f403a8c032f162d02095c29d276e19e2086d1d11b7613bc1e88333100a1f6c3a283ff08024fe4880810d03aa04aa0a4c149067a3a24075889a82c731b460f833302d633dc374816282e70efc46c416b99f605ac67c8c6d0daa338c33286ed10f242444cf8173183e5f341388241027e00ec3d28f930ece32ac8998af3156233ca0b9cc1f178a05ac67c8c6d0daa338c33286ed10f61f4c7ca416d8cda1b747b7416b8cda338cb6181678a162a3a0b2c8630ca1058e5b3862d19f219bc1c0887b0fa6472c1a4403f8cfe00fa0b0d0ff0d7a36e203dcc2517ed000e03d800282b7030c8fb40f1a3c600ea02bc6e900ae03c20a4c24917ad048637482430312048209dc67f0d4504de03a887b1d961b2442f8f770e122a7205ac075110a201459e831b23ce2cc46084075826e02d45c28c35048204dc04e8ecb239201d45d186a3026501d61129005044a1abc36480751cb502d609b809d1d96472405a8bf1186a19fc1208133008502d676586f10b1204dc04e8ecb0de2160411286af23921b241a98c351a2209045ea80b5186504de76586f1239248ca075c24b1f4a00ea05ac08d00eb441c43e8074808b3b2c07580450d061f1405a4133830a1abc35b91a2801b00340b54131801a4ae2097c00d156d) (ReplayFast.packedGroup 6 0x1bb4abe80a510f6220434180af0e8257643534019802a522c61a803b0c521174078862528aa1b2400c8c3b18ca00c4024809f0b0e515c8e485cb0f9e21e4442887d02c642440d3816b02bd012601d94550c4a03c461a862908ba3194018800d1876522c22686f110f621e44418885106a211c848885d100a06242358e93175a2fa4024864d151e0264533403183f6081cabe82a3111660ca00cd48b186a18a422686c9006202d4378887b10fa1f9c41a80c9001a11ac0d386d52bd200645f440c98c4a00ec0fd957d0c7624e205acc3500760054a2b9391002a30d42c3803129161b24006809f239221ec43e87e7034e49ac00ccab900322ee204fc0150b0e45cc4554031802a522c61a803b0c521174078862528aa0294006809f0b0e515c9328163226602d40188403192a2ac466840b5a9162d8204fc015186a18a4226803b28aa1894078845d014a02d433a828d013d02d661a948b0076515431280f10c52117405286f110f620d4226800d08d61ba4067809f0a160a345478d3d24ca0e2c1f8913316f9027ea4586f110f620d4006846b0fce00ec2858a8f24ca058c899809f1a6902960fd82072afa0a6c31d80391116223409c97508133172c3e740978b8a0032046cc4727f23252024cbad173a25445f480491aa9017600a838f2022017c28c40538d9200542c48dfd0086292450f8a850e0e1b44081808c80971994af640498bb238442ec96f32f4a4ec428283db07b2138c286812d01fa208c8bd926d2706168428d84a2808b1b843804027a0b609f47124017802a4abc8bb400d802e009c00683c30e4a4294064400d94d2010c54e8049143a01140064049802e007401380172eca2a740248045148d012619983d1152e2a3402487df0ffa2274b46910107fe10046dd82e30bb617f4089812902463eb2024c3d10e0e1b3400b87d30fce217c9fc947d009209040a1804b07fe0c2c1588a1d078a0b549a7829d04a5012e10281fd06661ffc3fd87e121225a3488091d109c60bc40834049a8fa050c9fc804b0482239c1e886d90666009c7b985e90802177411887ff0fc25a3409885172156187c029400d8cfe00345234045808a287402480272eca005a024c045143a005400b802b22da005c01585a2808b011400a80490cd2078a024ca9d0e0e1b3458e8049153a0c6415380270dc20fec00b832720660f3407483bf1de20cf4b8d83b10c4618940c182a319b9012654e80270cae19b400a8049079201741e680e880bb009c00a866d002e48d4a8592530df253a48b740498cfe0c64245850b0d0a351a022c027002e173454e80450cae19b433f8319002e07ac54c82430d0a06ec6228ae905c221ac12981f9027e1f0c1df921c808b5b0c013404184860c543668cc0804f0104013804500922d3c5b486d5167a088c44f8a9d02fa56e48e8810d0d3a3bb2024c027008a01040248c6f2f1621ec3e98041004e005c610957f178e00ac2c6803b04820172024ca9d0636009c3338045002e472443d8881110a1f0c3a0880523ce012462f858d175e05541218bfe80930c6c72f8026808b005c022802700ea21ec3e9802b0b1a00ec120804900bb010461091bf19590126013807510f61f4c00b802b0076090402e831b0091017659e91bf16bd01260138075110a20141ff83c9002e00ac02480b515390126013803b048201d443d87d3069246fc35b86b30c12330a022ca1d004e01d4440874110f61f0c7658045009206ac01d4049804e01d444288050082026402283ff0792012400b40458082009c610804516d10126a2a807511021d0443d87c31d9605548ae82410d0618a407883551a4619d45a986e502e636c4b524041808251540248027008601745948bbb00262ebc65c82410c4a03c41aa8d2320fe319439b90f480bb017401340418082010a036c135282604f42d44041802e2b3c0248027153a010432b948b0186090489d91f706de04d41fb948680830e5400b8acf28aa01240138a9d0e0e47244bd887b048220d401d8c350c521894078868d002a11343379457008204845d78be3083632f2024c027002e00ac01d8241153a1634567806d008625ec0248cc280db005c2c68027005600ec120866716fe2cf44648b5e8083472443d87e7048d009e01380791a5d009e00b802b17da2a744e780410c522bb4120802719aa01b467f9131012e32644098c48812f0efc19e8dfb07625c6c150817f01f501b600b802719aa0efc0528014804f005400b802707860292013c01700560104314824117da009c54e4041802a005c0158bed153a010466a8097159e3124afc8027804e3122020c015008219a45c64041802e118c4e7845d02e60f24230806d00822a92036c017077e005403680a5a4d2025e2858d4880db118400b806d00562fb4b558c49002e00ac5f68cff0632188423189cf08ba05cc1e4867f153a536c2458c990d06035a036ca9d002e00ac5f696ab1a761b2c33f8707291601b45c640419a761b2c00b802b17da19fc0e48a9c804f33fc18c8d76802f009c0a3803d0e46010450e80170cfa02945414017802e010c5348147004e00f40208a1d0d9a1c8c0f58097151a17242cb9369278a05a204bc043028e009c01e8041143a005439189ed028a03348c38453012d010602080c980f22a0a020c9ed028e009c01e88ed054e03241ab8a8d02a6)))) (q (q (ReplayFast.packedGroup 6 0x1c8202bc1eb0cce003c0bb8885100a22043a0887b0fa61f0c374924d07de09040d0805f01a62f345d18bf300ae0ffc1a48bb30792061202fc1eb0cce003c0bb887b0f8622043a0924d0482068405b867d143207ac333800f02ee21ec3e188810e82493412081a103f61ba40078721001a49349a281eb0cce05dc43c9091002a19bc0ad86231cc258a433a8edd089a5f7407a809907722f9c5e28c891771016e12f8fc7244d015e330825723d20e02007c6e928aa00643729499001e00ec02d97ff2d8e1b1cb508ca7272e04d492491f700d6017c057805680b70064007803b04820cf403a887b0fa6002a007c09b001e118c078805b218101ae3488267233d003e37480190136027c00785cb28aa52640f580b1017e01ac3148d2316a632f401c91d7053e02d4062856b187a24ec1c6919117921852062d4550c522d4c039829f0b9600542168671018a15a463090cb273a2bfc07740c592760e342be81f5080e0fd205fc09f2932515431080bf067e31ac0c78f50817f51542e5809f0c423864a4c80b10dca1b1c85f82350cea18f401880b58aca24ec1c684070725027e2e586e528aa188c0618ee51d6a2d4c65e82651ad243346ca856712764e741c9409ba8aa006400a807510f6211ca4c86e51d960d44316809b0c4a188c061819528ae005c77281111d6a2d4c65e8c772c5247dc1148265219a144c6ca800d093e3da480e900d0b4a0ba4c4b40178dca005c98583630349026e00c809f0076026c12580b52d420cf402ec07510f61f4c01d824103263b2c0d6805c816b027c01d809b00aa092c01180210c4200643729249026a02d4a9d83012de102d601886e90b31026e04f803b003202d4052809b034502d601d8241002a01d443d87d30292142c0ba409f8032526404f80eb016a18f411c949928aa00e4135818f167d02d605f8672816318fc1328b02813f006404f80b100ae2d5400a945703d61ba463085991fc21884ac640b18032005404f9457293201d443d86e503d61ba4364839318c21664009893916aa4f1405886c70a2602d43148a27089a357471e969f0842487c1948117214e425447780fe816b1b943638b550c4200c431e856b0cea33a4bde40b18dca24e404f94550b321b145a980cb15a25884314863d0cea03d4a0940af80260e4a052d13b1a45027e0ec81e680171ba40058035a37e010a00fc033003e00d406d409ba88644ec63b406780ce04ba046d13b087901aea2a924d1a4603c40928b4c80c301ac006405f8042008c152813480bb1b2442f8f772d75014e42f870f0fee1ff43f78abe80971fc400640499b9a167471d403187ba0052012c6e72cd61b1a00cc01d00321ba400a802503d619ac02480310086012c0c585990cd60904029404b80961ba400c801d03d60054335838f009200c402180250482188402985992831014e18f8acf2f9a2782025c6e9003200740f580150cd60e3c024803100860c7c8d98025048238a42cc8acf25362782018c043003a00540f58019048219ac0184025804a012600a80190cca007412085870dd600c6be68a44804b005400c80250cca515437482410de221ec3e98043237e002c61d935f0d06141c0624025802a19940128019048200c450a8049170230a2024d29b147d00c601286f111021d0443d87c3003209040aa8a25004a1bc443d87c311021d0400c824102aa22144028a112f9a0f448e08b1e804b1ba400e8019048200547a38f55212619940bd401d803246cc00e80190062009483e805f224a00c2012c031224a007400c805f004a00c600a8665006216240218109149100c600a80190092199401882410de221ec3e98043253642f48df80610b6101260188053003209040d480428063007400c86e908c2188c33780311f422c9c0e64031801e11844d9934500622e1402e401d809200643748015003a012c310808d046a08dc8d9838f2c5219d481e93bf11a6191a025c04900962b3ca2a85d100321ba400a835b1eda0e3c0a6814b298640bc7f085630aae156c5da8561046e0d1c0da8cdf037e42bc8c6404b803a01242e880190dd200541c8804b01360d6c7b6814b298640bc7f08bb5046e0d1c39481f681370e4400a845f0c42023411a8237236658a433a81351c6e40f427a90e4811b1194126404b803a012400c8d2708be119412680190c421ba41c89455046a08cc8d983271d9619d409a8fbf20561a0c1598c0907e6034a024c4610ba21ba470c838f00321184576802b002a4d1489d902f00635bb4872851f02a10066024800d007618a42268c35003200aca4586c9002a026404f887d0062012c5d6867f0e3d012e018948b186a0054314844d0092003404c809f10f2424443d87e70fa600640b386d1007603c461a86290ba6522c567816323a20f446dd868326ce175c33a867303f20a3426586192f36020c389813f038e51f404d8c0e8063522c61a80150c521134024800d0132027c442880510f61f9c3e987c300760064015945500621ba48b9808d17d2311c64a82710daa02c409f8acf02c62afc0258319089e33441e481f902b1027e8e4825d0dd902662c387431e1d012601d8625040e12bc00c802b15fa420411e85272afa60cc58740318e121c34357800d0dda2bf443d80af1665006601d948b28aa18a43128c3501e2113422e80190e0e1c2438686af001a) (q (ReplayFast.packedGroup 6 0x2c37a8c14808f19f405740258b2a002a007c00b03d6012c030866d004a003c03c804680fb02941cc4047800a002c5338e8d152a2a4454083cd05ce011c12983bd1435018600596c3001d0096002802514ce47043fe8847000a002c36f8259151e16546d9801508260da41b08e55041e1b1c24f81b90af900960058153001e1c8c2ca8e630bda00943d0916320c639f2012c00b000a003c39185951cc636cc91a84131caa4efc63c8025006215a47e984c90c25012e002800b03d61b7c533831b152a012cac886db0d0601840b28c4280c300140058a6706361b6c3608241238a2a42025c00b000a1c1c0328a6700fa0964547872302da324417395330d0a2eb46a78f4f01b219f46414035801600146d98870802b012c0054005800a001c054800f84b22a3a002c00f0e12018400780050e0e001cc13400580161adc35a804321420012007c043000e02ac0078145012e00540e8850913d1005600580a3002a001437e806121ce002c00a8043000a1bf42c0846b10761f6c3128241006a0212051c0970156003c005801503d60e1c02184d1014601e45214097801602ac0f58725012e429c0058007002a0e1c02197d90146608204bc0ab012e002c02180bd04821fdc01a8252812f002c0218005002a1bf42c0867f017e49e404b8515006a188c3128253089a09048f840bf8016001c39290a7304102f60058015000a1bf431240ab8016005400286fd008616043128f5b0c45005600581eb000e02ac0028595002a02de12c81d0802b002c055800702a6001405b80151b3e1c9436f8701013601ec7988557215a188407c8f0d0c92072a00ad4fd0116022479880e70046005423d8f32817336cc00540b7a072002a055c00b0156086c1e18725214a2b92055c00b016e0f0c392842f01560cbc05c83c3000e344a05bc0b72cce02e60558ae4816f002c39283c3085210bc055915105f2001c00290390c5257cc6ee81c127ba3b72055cb43001502a6085800a80f7367c04e8f3280c3002c392806080bf46cc467404980be02a404c807b009102a604c807b1c7d017e055809b162d01660548e250152026482d40579c423f5413f901e80a702a482d4027800202a401340398e161b34029400d801a021c04b400d9f4a5bec04387d100be469433c828d05364d540b88059001a015c01c40ad864e049c06a8252815302a404e8e2c805b00ec94a4007801600b436f8593016e147c0568007052e53fc856845f01ee4584b7240ad8b26001405b8389040100b636f8593000a02dc731866d015a1c4c391819729ae188c312802d121902de0058593016e19b42f681af2b2e4e7ca6b814e816f002c2c980050dce147cb6186ff032e1c4438996db2aaa5e740168194815f060405740b5806600dc01c82a30cea19e427a8ac28163545c384805b0179017618c83b707660a341e4958480b3016402e800c815f01d4a68400f91ba2b3c085800e815739447208dd6802b11f400a40a9890a0052052c4830029027e2408014813b121c00a409b8922005204cc49b0029023624b801480ff198c00a407b891e005203ac583002901b62cd85f680d7166c84a400d8b7a003202fc4af00190176259800c80b7061c00640598a5a003202bc52f001900f62e3800c8077149c0064035a8aa067200ec15319410066a2a8ac08027181400a400b801600f2007c4ab0017006403a887b0fa6004c007802b0076090402c800a801f004c02b8acf001e016c44a817710f6211c3e9924d00b226c400685d30b52127c12083c300ba57540f5801d269605c43d591f70cea1a0c65f803514b6406c5df401d8026015c567800f00b622540bb8879212221ec3e9924d00b226c4006805d003a0904547947701561a14bd2405b80ba00740098057159e003c765817711021d0443d87c3249a090402e805903d606845a886d30276016c5ee4057801e017492682410dd2483c02c81eb112a05dc1c5887b110200043e187d30e8201ec0d0805680bb017c02c8013001e515492692350b5201742e9868d136212a49a2806b0786429c9fe8ae1017202cc8fc8c6b01523b7407a909508460e0a035c00f0dd201ac33780c280d70164007924d00ba1a3491a94550dd231ac8fb86751dba0c1c03f405d80b2017202fc0590026003c374805f004630d46ba872100d9017ea2a808d186900a6bb0826d060600a202cc013077e003c374858d014a056c3378edd0cea030c1838cb48027003c00981bd00b2007404e801280b300640f580150cd6003c374866f00b2188c212844d001a026402f405980b200ec12080430026003c0de805f1d9605dc43d87d3237e296c9e8850915c5017e009800f037a016401d8241008607ac3338177026621eca398cc680b3003c374866f03d6005433580430026003c3118625126a113412081bd03f605dc006887b01321f4ca3b819f27f246fc0684057a7f246fc5d240138086004c0f58667001e05dc440874110f61f4c3e186e9249a1c8412081a130420d3a009c05f0da21c1c02b81eb0cce003c0bb88810e8221ec3e1803b048201644bd81a12f9a1824009405983d6017c333805880272edc0098baa80bf07ac333800f02ee22043a0887b0f8601ac02f803b027609040d08133174501ae0f58667001e05dc440874110f61f4c3e1924d0482068455e8ba320d22fa202fc00f0dd2) (ReplayFast.packedGroup 6 0x38ac6cf804f00d2077c091815d0ef20404115822d000250fc70640279be6008462e401183d6000c002810b0022155c01385631b9e42b419e8020804f07ac0088ae50136009a008c09d00ee043c02c86211fae00b413a80d300220002013d3bf303e001c0a980b71e61008600280f902fe0552002c1eb0172096402180050272090455180df0d822922002c0050172009c010800106062704ba78029005d009e0f58c61000a000c01894e9005203140138fbf1dca059423d4031800a174c630800301ee00c484289c104de253413694a901f2015c01b847b0292051c03f808f00a6031438b81b3015900c62e9802b000203dc001858101a602045ca8fbf1c96051c31096e9062e024c811809f204100be12c814d0cf5008603c81f104b20aac6994005800e02e401080b700ca000c08481530b0200d479d8005012e060c021825914920784028803b2e65008605c801382a603bcc0781431df500260a580428007058c001907f02b2002491b80028013000c133923480070084009800922c6008402f80070c520154001824c804353f400481630c42392c0f54009825a00840b28159001100860b28020805b0b3481140218236497c8b1816c803350fc182806e8027004c0e782af1c45004e82a809b1c5100260048e290136027482a90ad20ad00260e782af014a388c8568e248007002401b90b70026000c01090bb020e025c0bd96d10e26034c48486252282194411b80190762041200cc71301ee07b409240138012000c01090bb006e00cc017810b18d60064b6881170c4e034c3888713021a242431286c70482004c56d8d9509f20e1418380ab1bf604cc0e281eb04a6010c6d68b570fed00660108037005e31ac004809702ed004e0048021006e00bc63581768013000c01090bb006e00bc01895f3003201ac004810b18d6004c0868d1b0b961f74309811701e218840c2823f026257c41c24013804200dc017801900d600246358003217600c401680d30092004c310829f047d004e07c80f5004200dc0178c6b021601ac8a080cb00261b1c01d830900da2382035c107012e194a024c0190092450464f8edc8093006401680d30042000c85d80310c4201f2016c019004200dc019802f2da2329c04b800918d601ca00cc909012e48d4004c0210146000c03590bb006657cc004807b029e4a7c00c400981460f240168003004242ec01b80330e26043465a80492282055c08980088147000c01090bb01ee038403dc07b055e0294718407b9c660274833406b8006008485d8030809300dc017802102e5000e00180210111011636586cd0145002605b807a800701240108037005e0114635810b0012039c36380e50d26000c01d806b0efa034a035c03701ce19cc3148ac30996047a024c00901ce03943498188808b011400480e7006600dc071847b02120122022c007021a039c01b800908f6000c68d95f30061002604b8008805b02bc0964009820e002408381170e260484016804500d635a42b5838d036e1042035c0af024101260b78c5a808b038c076402d8006041c016803b01c600cc0358107022e1c4c0178021016a02cc8988ed1074d00b636281170e261c440e281c701663d2c018856711a6012401d4003822a04740738045006e062c3e580bf0e260304054847b0c960084872811903f218948a08e610cf2090486a802d093e144c09a90fb196a05c41e485a5109221343d988050006096420080d08007000c0af808d055e0a2a09ac045006e039c08a90e503161f2c23d80bf023a0464003864b0c4a43542b587130182398409a97bd020b07ac6408003020a01d40a0418b806e039c022847b012e00dc073804521ca11ec4848650808b046408a8045031e004c084818b022d063e02281211ad202ba0c5c0070e2200c431295f303161352022c045012e04640188621023a042462d818f246a01f603e81ea831f00cc0e14045812e039c07281190062001c349802f2be6043484d8219008901f603e8a26831700c40318109042a324c0c4c2350ce900160028290830f001459540ad800a02b2022c00503ad002e022800a830b066c0054183800a3a12049c093001505fe00283e882fb0014741417b9cc6002a0bbc20f00150416082800a824f00140934175800a0a4a06ec0dd001505b600282da82d700146514169800a5ac20b3c005180105960028c0682c743ac005415f800a302a0adc00524090566686800a82ab2d2c0054151800a26ea0a7c00522f905360028cda829700146784149800a318a070c00501c1051e0028ba6828700146f84141800a44ca09ec0052b8504ee0029752827347140054137800a5d5209ac0052cd904ce002920c826300149bc412fa0ca002a096d44b001504a60029282824b001491e4121a192002a08bc6ff0015044e37c800a821b1c8c005410b8dc2002a084c6df0015041e36e800a8207001446b40ff800a299a07ec00519d903ee00283f481ef00141f840f1800a0872077c005044103ae0028a6481d300144f240df800a29aa06dc00514e1035e0028a6c81ab001451f40d3800a0c9a068c00516d5033e37e800a81971c1400540c9800a2852062c6f7001502fe869800a817b5d9400540af800a0e22055c005262902a6b61800a8147003c564401180e200141318010812f19b4005406188f6001c8fa404b947a))) (q (q (ReplayFast.packedGroup 5 0x904058400d8e12016a004c007001a1c1c021800b1d1a07ac09380d3001206640328e691c3a0074276957b1e9e074c1e9868904b2019a00ec00d0cfe096450f400d800e5b44005804328aa188c312800503d6018c1208eb5188a04ac129400b803a002c006804d01a9003602182530152001c08180ff003e03ac015800d01d1007e28480de8017001c064867f01b61c1c746804310e61c3c3e387db005203540f5824302be0b9c0bc8003057e007c06b813f0142002c0418007004100a638380c90cfe0632013c1610d6a1adca31402584b201e407e4023821a036200ec351000900060898000802f033c0004013801e2ae2005c097000e0004057801d002e000400980af020e5154312862329323984130800a804353a49cb8d2a803f0214021401d802600940774013800202bc0038107022e04340778013002f00ac09c812f0496005a009c107022e043406987a1002609640c3401380260abc0468e1c8027386c04c9042802336a479482791e39002e00080cf219900260778153000605d4c108f051df200241408ef4801346cc4584005815e0002001c043054e000c0f58005062a054c0698d6502f1001600181eb0086036c383817880070024001980f0fea0114173982680070004c07831511ca0a9c0b580af16ae010c1218139268a025c0978e61304e33743838d771ad2094c5da80bf0e260102000c0b900220004002810b0006025c00585630ca5004600080050022002c1bd9431012e0082005c00b0001004600080130017025c005801d00020164325801080270004005801d012e056c7df80070025002e00f80010046002c002802706e6001405d8002804f001408580030ac61952005c001003e008c04b80050016150409e84790186333a011c001012e007c0008023000a042c6e480028047000400e864b00b1008600280fb0252099c113942e803f001400e80010006008400580590e221c4c00f98870ac650bca188341044e05a40be80072c3d007e010801d003e0162010c0970001007e2ab8002803b00048d981388023000c2c0800702a6007412c8043151e07440b086971e79000600091b30022001c00f8d9f016e004400280030002007c0a880210216155c86a80231c460d446cf85631b7a048c2ad8e2b03be05743bc881f277e450c7134023800e10fc0318eb525a10086000810f0c42016200fc0050002001c00f93fc80030004630805918c2000400180210096043a010cc610022001c6cf80b718c2001c01081eb1c96059c0698add15c90086a1f80190ce9000600880030ab6155c2b180051a56009c01090ad000a0d44030847b004610c40448e231b7a) (ReplayFast.packedGroup 4 0xa002c0070fe9000600580010056001405e8024800300340038043000a03fc0a281eb0012005c005862d02a60004007868501b50006003800101fe01d403880df213603ac33e81810199003e7a6813b22f200640458010801b03a4002c1eb0016001400680070002003c00989f515462a5401590a91516011c01e4013aa660f3400e400f8c5a02f44fa88bd2a660f340488252801b001c02181eb001618b40cc800f028a002400b8153063600340138f2902761a5c7a6400d800e0664007862d00ea00340638015010e094a006c62d154606c40638a5a801707ac003800b0006002c4ee80070016004c004801701a6010c316814502a600340af8f2900f2286404a801b1e4e03cc6ce400d81de05d40af8ef88017002c512804303d6090c33f800d00861f5c1a486b72775003600486570f8e1d040d0400b83d60004342870700861b3400580090cae057c05383cd04a653a49008f4e8017002432b86850e0e010c3668b5d0191000600080098152002c0048901001a007c33e8a8b02225264002401f800a001c0058009001a3a340f5831b003e55ec09b802b00f22a2a00fc70b003b0134129400d800e010c512867f003a293c0f58003007e090c129833d077e0104006805c803b001c51283190cfe2a8c54a80391fce094c4fa83bf0c4a)) (q (ReplayFast.packedGroup 1 0x8c0158253000a001a001c001154e1c1c02181eb01ae0c6c00480170d9a288433f80030b9a0372005c009012e000412c8a9e800f0b1c8f34003800e) (ReplayFast.packedGroup 0 0x2c0048097008607ac00080d7154e0c6c0018079150e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42467 : (runProg 6 (evenMask 217) (s42467,get4 s42467 0) p42467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7605,(R u1 Z3 1)⟩,⟨Z773,(R (R (R Z4757 u12 12) u76 76) u84 84),Z773,Z773⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2472 40),Z6809,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R Z166 u12 12),Z3862,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z983,(R (R Z4849 u12 12) u76 76),Z983,Z983⟩,⟨Z1822,(R (R Z5453 u100 100) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2792 62),Z6925,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4048 u12 12) u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5001 u100 100) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5631 u127 127),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R Z3119 u122 122),Z7075,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z629,Z4339,Z629,Z629⟩,⟨Z1391,(R Z5141 u84 84),Z1391,Z1391⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3430,Z7326,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7689 u28 28),(R u65 Z22 65)⟩,⟨(R Z807 u76 76),(R (R Z4779 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1650,(R Z5344 u90 90),Z1650,Z1650⟩,⟨(R u114 Z2602 114),(R Z6839 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u117 Z1064 117),(R (R Z4887 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,(R Z5493 u127 127),Z1893,Z1893⟩,⟨(R u56 Z2891 56),Z6957,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z387,(R Z4119 u127 127),Z387,Z387⟩,⟨Z1210,(R Z5059 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R (R Z5707 u100 100) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3235 u64 64),Z7107,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z663,Z4439,Z663,Z663⟩,⟨Z1473,(R Z5203 u90 90),Z1473,Z1473⟩,⟨(R Z2318 u46 46),Z6739,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3488,Z7404,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,Z7719,(R u1 Z38 1)⟩,⟨Z864,(R (R (R Z4801 u12 12) u76 76) u100 100),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6861,Z2647,Z2647⟩⟩,⟨⟨Z295,(R (R (R Z3979 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨Z1103,(R Z4938 u90 90),Z1103,Z1103⟩,⟨(R u40 Z1936 40),Z5532,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u121 Z2956 121),Z6986,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,(R (R Z4187 u84 84) u127 127),Z446,Z446⟩,⟨(R u121 Z1277 121),(R (R Z5083 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩,⟨⟨Z699,Z4558,Z699,Z699⟩,⟨(R u126 Z1541 126),(R Z5235 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z6757,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3527,(R Z7491 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7765 u28 28),(R u65 Z70 65)⟩,⟨Z943,(R (R (R Z4825 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨(R u114 Z1755 114),Z5424,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2675,(R Z6891 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4010 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z4966,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5587 u100 100),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z3048 121),Z7036,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4255 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1368,(R Z5108 u84 84),Z1368,Z1368⟩,⟨(R u107 Z2223 107),Z6031,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3382,Z7265,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4736 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R Z5267 u127 127),Z1580,Z1580⟩,⟨Z2417,Z6785,Z2417,Z2417⟩,⟨Z3575,Z7571,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7615,(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1634,(R Z5327 u90 90),Z1634,Z1634⟩,⟨Z2486,Z6816,Z2486,Z2486⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3868,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z995 u28 28),(R (R Z4857 u12 12) u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1827,Z5462,Z1827,Z1827⟩,⟨(R u56 Z2833 56),Z6933,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R Z5011 u127 127),Z1177,Z1177⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5652 u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7083,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z638,Z4371,Z638,Z638⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5152 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z6720,Z2259,Z2259⟩,⟨Z3446,Z7349,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7694 u28 28),(R u65 Z26 65)⟩,⟨Z811,(R (R (R Z4785 u12 12) u76 76) u90 90),Z811,Z811⟩,⟨Z1655,(R (R Z5351 u90 90) u127 127),Z1655,Z1655⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6844 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z270,Z3907,Z270,Z270⟩,⟨Z1077,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z5510,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2933 57),Z6965,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4135 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5065 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5715,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7124,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4469 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1484,(R Z5210 u100 100),Z1484,Z1484⟩,⟨Z2323,Z6744,Z2323,Z2323⟩,⟨Z3500,Z7427,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7735 u28 28),(R u1 Z42 1)⟩,⟨(R u114 Z897 114),(R (R Z4806 u12 12) u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1703 65),(R Z5395 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6867,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z4942 u90 90),Z1108,Z1108⟩,⟨Z1955,(R Z5541 u127 127),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4203,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5089 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2180,Z5821,Z2180,Z2180⟩,⟨Z3351,Z7156,Z3351,Z3351⟩⟩,⟨⟨Z703,Z4583,Z703,Z703⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6764,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R Z7502 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7780,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z4830 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,(R Z5431 u100 100),Z1765,Z1765⟩,⟨(R u56 Z2685 56),Z6895,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4018 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z4972,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7055,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4267 u90 90) u100 100),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1373,(R Z5119 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2228 107),Z6313,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3388,Z7288,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4740 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,(R Z5276 u127 127),Z1585,Z1585⟩,⟨(R Z2426 u43 43),Z6790,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3593,Z7584,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7636,(R u1 Z14 1)⟩,⟨Z787,(R (R Z4769 u12 12) u76 76),Z787,Z787⟩,⟨Z1639,(R Z5332 u90 90),Z1639,Z1639⟩,⟨Z2499,Z6827,Z2499,Z2499⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z4863 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 Z1831 40),Z5468,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u117 Z2864 117),Z6938,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4074 u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 Z1189 56),Z5029,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u40 Z2052 40),(R (R Z5662 u100 100) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3202 126),Z7088,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z647,Z4383,Z647,Z647⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5176 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2269 107),Z6729,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3454,(R Z7358 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,Z7698,(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R (R Z5361 u90 90) u100 100),Z1659,Z1659⟩,⟨Z2620,Z6849,Z2620,Z2620⟩⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,⟨Z1089,(R Z4913 u84 84),Z1089,Z1089⟩,⟨(R u117 Z1911 117),Z5516,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2940 57),(R Z6972 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4151 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5073 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2136,(R Z5731 u127 127),Z2136,Z2136⟩,⟨Z3321,(R Z7129 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z4506 u100 100),Z683,Z683⟩,⟨(R Z1495 u125 125),Z5215,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,Z6748,Z2334,Z2334⟩,⟨Z3506,(R Z7446 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨Z919,(R (R Z4813 u12 12) u76 76),Z919,Z919⟩,⟨Z1714,(R (R Z5402 u90 90) u127 127),Z1714,Z1714⟩,⟨(R Z2661 u113 113),Z6881,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3995 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,Z4952,Z1116,Z1116⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5550 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3019 57),Z7005,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4213,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,(R Z5095 u84 84),Z1341,Z1341⟩,⟨(R Z2187 u122 122),(R Z5852 u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3357,Z7184,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),(R Z4647 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5251 u100 100),Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z6773,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,Z7518,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7806,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R (R Z4837 u12 12) u76 76) u127 127),Z969,Z969⟩,⟨Z1788,Z5436,Z1788,Z1788⟩,⟨(R u117 Z2761 117),Z6900,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4023 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z4980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R Z5607 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7061,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4284 u90 90),Z599,Z599⟩,⟨Z1379,(R (R Z5127 u84 84) u100 100),Z1379,Z1379⟩,⟨(R u107 Z2234 107),(R Z6493 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4746 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u127 127),(R Z5297 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2434 107),Z6795,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3606,(R Z7590 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7649 u28 28),(R u1 Z18 1)⟩,⟨Z799,(R (R Z4773 u12 12) u76 76),Z799,Z799⟩,⟨Z1643,(R (R Z5339 u90 90) u127 127),Z1643,Z1643⟩,⟨(R Z2504 u104 104),Z6832,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z4878 u12 12) u76 76),Z1054,Z1054⟩,⟨(R u40 Z1836 40),Z5486,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u56 Z2882 56),Z6946,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4091,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1197 56),(R Z5041 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2093 57),(R Z5680 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3231,Z7099,Z3231,Z3231⟩⟩,⟨⟨Z652,(R Z4422 u100 100),Z652,Z652⟩,⟨(R Z1469 u30 30),(R (R Z5196 u90 90) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6734,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3470,Z7377,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7712,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),(R Z5366 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,Z6856,Z2635,Z2635⟩⟩,⟨⟨Z291,(R (R Z3974 u12 12) u76 76),Z291,Z291⟩,⟨Z1099,Z4927,Z1099,Z1099⟩,⟨(R u40 Z1925 40),(R Z5522 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2945 57),Z6979,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5077 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z5752 u127 127),Z2160,Z2160⟩,⟨Z3327,(R Z7134 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z690,Z4523,Z690,Z690⟩,⟨(R Z1499 u125 125),Z5225,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z6752,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3519,Z7461,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨Z935,(R (R Z4818 u12 12) u76 76),Z935,Z935⟩,⟨(R Z1738 u50 50),(R Z5419 u100 100),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u56 Z2671 56),Z6887,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),Z4958,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5570,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),Z7020,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4227,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1360,(R (R Z5103 u84 84) u100 100),Z1360,Z1360⟩,⟨(R u107 Z2219 107),Z5963,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4731 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,Z5260,Z1571,Z1571⟩,⟨Z2404,Z6779,Z2404,Z2404⟩,⟨Z3569,(R Z7527 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z7828,Z160⟩,⟨Z976,(R (R (R Z4842 u12 12) u76 76) u100 100),Z976,Z976⟩,⟨(R u107 Z1805 107),(R Z5443 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6919,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4043 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z4989,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5615,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,Z7071,Z3115,Z3115⟩⟩,⟨⟨Z620,Z4315,Z620,Z620⟩,⟨Z1386,(R (R Z5136 u84 84) u100 100),Z1386,Z1386⟩,⟨(R u107 Z2238 107),(R Z6555 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3424,Z7313,Z3424,Z3424⟩⟩,⟨⟨Z758,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z758,Z758⟩,⟨(R Z1605 u127 127),(R (R Z5315 u90 90) u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,Z6802,Z2454,Z2454⟩,⟨Z3613,(R Z7595 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7608,(R u1 Z4 1)⟩,⟨Z774,(R (R (R Z4758 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5322 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6810,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z986,(R (R Z4851 u12 12) u76 76),Z986,Z986⟩,⟨(R u40 Z1823 40),Z5454,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4055,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5002,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5636,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R Z3120 u122 122),Z7078,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z631,Z4343,Z631,Z631⟩,⟨Z1392,(R Z5146 u84 84),Z1392,Z1392⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨Z3441,Z7336,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7690 u28 28),(R u65 Z23 65)⟩,⟨Z808,(R (R Z4782 u12 12) u76 76),Z808,Z808⟩,⟨Z1651,(R Z5345 u90 90),Z1651,Z1651⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6840 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u117 Z1067 117),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),(R Z5502 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6959,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4123 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z5061 u84 84) u100 100),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z5709,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R Z7108 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4443,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R (R Z5207 u90 90) u127 127),Z1475,Z1475⟩,⟨(R Z2319 u46 46),Z6740,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3489,(R Z7413 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7728,(R u1 Z39 1)⟩,⟨Z875,(R (R Z4802 u12 12) u76 76),Z875,Z875⟩,⟨(R u65 Z1694 65),(R Z5377 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z6863,Z2648,Z2648⟩⟩,⟨⟨Z296,(R (R (R Z3980 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨Z1104,(R Z4939 u90 90),Z1104,Z1104⟩,⟨(R u40 Z1937 40),Z5534,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2957 121),Z6988,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,(R Z4191 u90 90),Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5086 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z5773 u127 127),Z2171,Z2171⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨Z700,Z4559,Z700,Z700⟩,⟨(R u126 Z1542 126),Z5236,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),Z6758,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,Z7769,(R u65 Z71 65)⟩,⟨Z954,(R (R (R Z4826 u12 12) u76 76) u100 100),Z954,Z954⟩,⟨(R u114 Z1757 114),Z5426,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2676,Z6892,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4011 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z4968,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5588 u100 100),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4259 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1369,(R (R Z5114 u84 84) u127 127),Z1369,Z1369⟩,⟨(R u107 Z2224 107),(R Z6063 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3384,Z7272,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4737 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1581,Z5269,Z1581,Z1581⟩,⟨(R Z2422 u43 43),Z6786,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3579,(R Z7578 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7616,(R u1 Z9 1)⟩,⟨Z782,(R (R (R Z4766 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨Z1635,(R (R Z5328 u90 90) u100 100),Z1635,Z1635⟩,⟨Z2487,Z6818,Z2487,Z2487⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3873,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z996 u28 28),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1828,(R Z5463 u127 127),Z1828,Z1828⟩,⟨(R u56 Z2834 56),Z6934,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4067,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1182,Z5014,Z1182,Z1182⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5653 u100 100),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7084,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z641,(R Z4374 u100 100),Z641,Z641⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6721 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3449,(R Z7353 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7695 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1656,(R (R Z5352 u90 90) u100 100),Z1656,Z1656⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6845 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z271,Z3915,Z271,Z271⟩,⟨Z1079,(R Z4907 u84 84),Z1079,Z1079⟩,⟨Z1902,Z5511,Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z6969,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4139 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R Z5066 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5716 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4483 u100 100),Z679,Z679⟩,⟨Z1485,Z5211,Z1485,Z1485⟩,⟨Z2328,Z6745,Z2328,Z2328⟩,⟨Z3501,(R Z7434 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7737 u28 28),(R u1 Z43 1)⟩,⟨(R u114 Z909 114),(R (R Z4808 u12 12) u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1706 u113 113),(R (R Z5396 u90 90) u127 127),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1110,(R Z4944 u90 90),Z1110,Z1110⟩,⟨Z1957,Z5543,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4208 u100 100),Z473,Z473⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5090 u84 84) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2183 u122 122),Z5830,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩,⟨⟨Z704,(R Z4587 u127 127),Z704,Z704⟩,⟨Z1554,Z5245,Z1554,Z1554⟩,⟨(R u126 Z2388 126),(R Z6769 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,Z7508,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,Z7799,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4831 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1768,Z5432,Z1768,Z1768⟩,⟨Z2686,Z6897,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4019 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z4977,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R Z7058 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4271 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1375,(R Z5120 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2230 107),(R Z6363 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4741 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,Z5285,Z1590,Z1590⟩,⟨(R u107 Z2428 107),Z6791,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,Z7586,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7639,(R u1 Z15 1)⟩,⟨Z788,(R (R Z4770 u12 12) u76 76),Z788,Z788⟩,⟨Z1640,(R Z5333 u90 90),Z1640,Z1640⟩,⟨(R Z2501 u104 104),(R Z6829 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z4866 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨(R (R Z2876 u120 120) u127 127),Z6939,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4079,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1191 56),Z5034,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2083,(R Z5664 u100 100),Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7096,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z649,Z4391,Z649,Z649⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5177 u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2271 107),Z6731,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3456,Z7366,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7703,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6852,Z2623,Z2623⟩⟩,⟨⟨Z288,Z3967,Z288,Z288⟩,⟨Z1095,(R Z4914 u84 84),Z1095,Z1095⟩,⟨(R u117 Z1914 117),Z5519,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2941 57),Z6975,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4159 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5074 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5733,Z2151,Z2151⟩,⟨Z3322,(R Z7130 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z686,(R (R Z4510 u100 100) u127 127),Z686,Z686⟩,⟨(R Z1496 u125 125),(R Z5221 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,Z6749,Z2336,Z2336⟩,⟨Z3510,(R Z7447 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R Z7742 u28 28),(R u65 Z63 65)⟩,⟨Z922,(R (R (R Z4814 u12 12) u76 76) u100 100),Z922,Z922⟩,⟨Z1723,(R (R Z5411 u90 90) u127 127),Z1723,Z1723⟩,⟨(R Z2663 u113 113),Z6884,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3997 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1119,Z4953,Z1119,Z1119⟩,⟨(R (R Z1973 u104 104) u118 118),Z5559,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z7009,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4215,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1352,(R Z5100 u84 84),Z1352,Z1352⟩,⟨(R Z2188 u122 122),Z5957,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3359,Z7195,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,(R Z5256 u100 100),Z1562,Z1562⟩,⟨(R u126 Z2394 126),Z6775,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z7520,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,Z7813,(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R (R Z4838 u12 12) u76 76) u100 100),Z971,Z971⟩,⟨(R Z1790 u43 43),Z5438,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6905,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4031 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z4981,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5609,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,Z7064,Z3102,Z3102⟩⟩,⟨⟨Z609,(R Z4307 u90 90),Z609,Z609⟩,⟨Z1381,(R (R Z5128 u84 84) u100 100),Z1381,Z1381⟩,⟨(R u107 Z2235 107),(R Z6495 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3417,Z7299,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4749 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u127 127),(R Z5306 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2438 107),(R Z6796 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3609,(R Z7591 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7667,(R u65 Z19 65)⟩,⟨Z800,(R (R Z4774 u12 12) u76 76),Z800,Z800⟩,⟨Z1644,(R (R Z5340 u90 90) u100 100),Z1644,Z1644⟩,⟨(R Z2505 u104 104),Z6835,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z4881 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 Z1837 40),(R Z5487 u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6947,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4094,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1200 56),(R Z5050 u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2100 57),(R (R Z5686 u100 100) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3232 u64 64),Z7100,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z653,Z4427,Z653,Z653⟩,⟨(R Z1470 u30 30),(R Z5197 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6735,Z2295,Z2295⟩,⟨Z3471,Z7379,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7714,Z35⟩,⟨(R u65 Z851 65),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1675 1),(R Z5371 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2644,Z6857,Z2644,Z2644⟩⟩,⟨⟨Z292,(R (R Z3975 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1100 u30 30),Z4929,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z1928 40),(R Z5524 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2946 57),Z6980,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4182 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5078 u84 84) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),Z5766,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3328,(R Z7135 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z692,Z4546,Z692,Z692⟩,⟨(R u126 Z1530 126),Z5227,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z6753,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3521,Z7470,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7752 u28 28),(R u65 Z67 65)⟩,⟨Z938,(R (R Z4819 u12 12) u76 76),Z938,Z938⟩,⟨Z1743,Z5420,Z1743,Z1743⟩,⟨(R u56 Z2672 56),Z6888,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u118 118),Z4959,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R Z5571 u127 127),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z7021,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4247,Z493,Z493⟩,⟨Z1361,(R Z5104 u84 84),Z1361,Z1361⟩,⟨(R u107 Z2220 107),(R Z5991 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3376,Z7241,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨Z2409,Z6780,Z2409,Z2409⟩,⟨Z3570,Z7532,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,Z7830,(R Z162 u12 12)⟩,⟨Z977,(R (R (R Z4844 u12 12) u76 76) u100 100),Z977,Z977⟩,⟨(R Z1814 u100 100),(R Z5444 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6922 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4044 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z4990 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5616 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3116,(R Z7072 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z621,(R Z4322 u100 100),Z621,Z621⟩,⟨Z1388,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2239 107),Z6713,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3425,Z7314,Z3425,Z3425⟩⟩,⟨⟨Z761,(R (R (R Z4754 u12 12) u76 76) u84 84),Z761,Z761⟩,⟨Z1606,(R Z5316 u90 90),Z1606,Z1606⟩,⟨(R u40 Z2459 40),Z6804,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3614,(R Z7596 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z7612,(R u1 Z5 1)⟩,⟨Z778,(R (R (R Z4760 u12 12) u76 76) u84 84),Z778,Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5325 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z6811,Z2481,Z2481⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3864,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z989,(R (R Z4852 u12 12) u76 76),Z989,Z989⟩,⟨(R u40 Z1824 40),Z5456,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u56 Z2830 56),Z6928,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4061,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1174 71),Z5004,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2041 40),(R Z5637 u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z3121 u122 122),Z7080,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z632,Z4363,Z632,Z632⟩,⟨Z1393,(R (R Z5147 u84 84) u127 127),Z1393,Z1393⟩,⟨Z2254,Z6718,Z2254,Z2254⟩,⟨Z3443,(R Z7343 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7691 u28 28),(R u65 Z24 65)⟩,⟨(R Z809 u76 76),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1652,(R Z5347 u90 90),Z1652,Z1652⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6841 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z268,(R (R Z3895 u12 12) u76 76),Z268,Z268⟩,⟨Z1070,(R (R Z4896 u12 12) u76 76),Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R Z5508 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6961 u28 28),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4127 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R Z5062 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z5710,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),(R Z7118 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4463,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,Z5208,Z1476,Z1476⟩,⟨(R Z2320 u46 46),Z6741,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3491,Z7416,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7729,(R u1 Z40 1)⟩,⟨Z885,(R (R Z4803 u12 12) u76 76),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5380 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6865,Z2649,Z2649⟩⟩,⟨⟨Z297,(R (R Z3982 u12 12) u76 76),Z297,Z297⟩,⟨Z1105,(R (R Z4940 u90 90) u100 100),Z1105,Z1105⟩,⟨(R u40 Z1940 40),Z5535,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u121 Z2963 121),(R Z6992 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,Z4195,Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2173,(R Z5788 u127 127),Z2173,Z2173⟩,⟨Z3339,Z7148,Z3339,Z3339⟩⟩,⟨⟨Z701,Z4560,Z701,Z701⟩,⟨(R u126 Z1546 126),Z5237,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),Z6760,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7497,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z7776,Z88⟩,⟨Z958,(R (R Z4827 u12 12) u76 76),Z958,Z958⟩,⟨(R u114 Z1758 114),Z5429,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u56 Z2683 56),Z6893,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4012 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z4969,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5591 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7049,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4263 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1370,(R (R Z5115 u84 84) u100 100),Z1370,Z1370⟩,⟨(R u107 Z2225 107),Z6127,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4738 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,Z5270,Z1582,Z1582⟩,⟨(R Z2423 u43 43),Z6787,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3589,Z7579,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7628,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1637,(R Z5329 u90 90),Z1637,Z1637⟩,⟨Z2490,(R Z6819 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3874,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1023,(R (R Z4860 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u40 Z1829 40),Z5465,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2851 u53 53),(R Z6936 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z342 7),Z4068,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1183,Z5019,Z1183,Z1183⟩,⟨(R u40 Z2048 40),(R Z5655 u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u62 Z3181 62),(R Z7085 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z644,Z4379,Z644,Z644⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5170 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2265 u12 12) u43 43),Z6724,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3451,(R Z7355 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7696 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1657,(R (R Z5353 u90 90) u100 100),Z1657,Z1657⟩,⟨Z2613,(R Z6846 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z272,Z3923,Z272,Z272⟩,⟨Z1082,(R (R Z4909 u84 84) u100 100),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z5513,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2937 57),Z6970,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4144 u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5071 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z5725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7127,Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4485 u100 100),Z680,Z680⟩,⟨Z1487,Z5212,Z1487,Z1487⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,⟨Z3503,Z7437,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7739 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4811 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1712,(R Z5398 u90 90),Z1712,Z1712⟩,⟨Z2659,Z6872,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,(R Z4950 u90 90),Z1113,Z1113⟩,⟨Z1959,Z5544,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6997 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,Z4210,Z484,Z484⟩,⟨(R Z1312 u28 28),(R Z5092 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2185 u122 122),(R Z5837 u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3353,Z7169,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4643,Z705,Z705⟩,⟨Z1557,(R Z5246 u127 127),Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z6771,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3548,(R Z7512 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,Z7800,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4833 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1771,Z5433,Z1771,Z1771⟩,⟨(R u114 Z2694 114),Z6898,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4020 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z4978 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7059,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4275 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1376,(R Z5125 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2232 107),(R Z6409 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4743 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z5290,Z1591,Z1591⟩,⟨Z2431,Z6793,Z2431,Z2431⟩,⟨Z3595,(R Z7588 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R Z7646 u28 28),(R u1 Z16 1)⟩,⟨Z794,(R (R Z4771 u12 12) u76 76),Z794,Z794⟩,⟨Z1641,(R Z5335 u90 90),Z1641,Z1641⟩,⟨(R Z2502 u104 104),Z6830,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1834,(R Z5472 u127 127),Z1834,Z1834⟩,⟨(R u56 Z2879 56),Z6940,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4082,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,Z5037,Z1193,Z1193⟩,⟨(R u57 Z2089 57),(R Z5665 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z7097 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z650,Z4415,Z650,Z650⟩,⟨Z1447,(R (R Z5192 u84 84) u127 127),Z1447,Z1447⟩,⟨(R u107 Z2274 107),Z6732,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3458,Z7370,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7705,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5363 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,Z6854,Z2630,Z2630⟩⟩,⟨⟨Z289,(R Z3971 u127 127),Z289,Z289⟩,⟨(R Z1097 u30 30),(R Z4925 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,(R Z5520 u127 127),Z1919,Z1919⟩,⟨(R u57 Z2943 57),Z6976,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4162 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z5736,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3323,(R Z7131 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z687,(R (R Z4511 u100 100) u127 127),Z687,Z687⟩,⟨(R Z1497 u125 125),Z5222,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2339,Z6750,Z2339,Z2339⟩,⟨Z3512,(R Z7449 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R Z7744 u28 28),(R u65 Z64 65)⟩,⟨Z924,(R (R Z4815 u12 12) u76 76),Z924,Z924⟩,⟨Z1734,(R (R Z5417 u90 90) u127 127),Z1734,Z1734⟩,⟨(R Z2665 u113 113),Z6885,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3999 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1124 u118 118),Z4955,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5564,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3022 57),Z7016,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4223,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1358,(R (R Z5101 u84 84) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2216 107),Z5959,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3372,Z7208,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4667,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,(R (R Z5257 u100 100) u127 127),Z1566,Z1566⟩,⟨Z2396,Z6776,Z2396,Z2396⟩,⟨Z3566,(R Z7522 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,Z7815,(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R (R (R Z4839 u12 12) u76 76) u100 100),Z973,Z973⟩,⟨(R Z1791 u43 43),Z5441,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6910,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4032 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z4983,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,Z7068,Z3105,Z3105⟩⟩,⟨⟨Z615,(R (R Z4311 u90 90) u127 127),Z615,Z615⟩,⟨Z1384,(R (R Z5131 u84 84) u100 100),Z1384,Z1384⟩,⟨(R u107 Z2236 107),(R Z6533 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3420,Z7300,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u127 127),(R Z5313 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2440 107),Z6797,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R Z7593 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7683,(R u65 Z20 65)⟩,⟨(R Z805 u76 76),(R (R Z4776 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1646,(R Z5341 u90 90),Z1646,Z1646⟩,⟨(R Z2506 u104 104),Z6837,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1838,Z5489,Z1838,Z1838⟩,⟨(R u56 Z2885 56),(R Z6949 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4095,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1202 56),(R Z5056 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2102 57),(R Z5691 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3233 u64 64),Z7103,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z654,Z4431,Z654,Z654⟩,⟨(R Z1471 u30 30),(R Z5198 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,Z6737,Z2310,Z2310⟩,⟨Z3472,Z7384,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7715,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z4799 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1678 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2645,Z6859,Z2645,Z2645⟩⟩,⟨⟨Z293,(R (R Z3976 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1101 u30 30),(R Z4936 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1931,(R Z5525 u100 100),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6982 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4183 u84 84),Z436,Z436⟩,⟨(R u121 Z1274 121),(R (R Z5080 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2162 u46 46),(R Z5767 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3331,(R Z7136 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z693,Z4547,Z693,Z693⟩,⟨(R u126 Z1535 126),Z5228,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),(R Z6754 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3522,Z7472,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7763 u28 28),(R u65 Z68 65)⟩,⟨Z940,(R (R Z4821 u12 12) u76 76),Z940,Z940⟩,⟨(R u114 Z1744 114),Z5421,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2673 56),Z6889,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4006 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),Z4964,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5580 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z3046 121),Z7025,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4248,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5105 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2221 107),Z6001,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4734 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z5263,Z1574,Z1574⟩,⟨Z2411,Z6782,Z2411,Z2411⟩,⟨Z3572,Z7548,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,Z7839,(R Z163 u12 12)⟩,⟨Z980,(R (R (R Z4847 u12 12) u76 76) u100 100),Z980,Z980⟩,⟨(R u40 Z1819 40),(R Z5447 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6923,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z334,(R (R (R Z4046 u12 12) u76 76) u127 127),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z4991 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2031 40),Z5625,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3117,Z7073,Z3117,Z3117⟩⟩,⟨⟨Z625,Z4327,Z625,Z625⟩,⟨Z1389,(R Z5138 u84 84),Z1389,Z1389⟩,⟨(R u107 Z2240 107),Z6714,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z768,(R (R (R Z4755 u12 12) u76 76) u84 84),Z768,Z768⟩,⟨Z1614,(R Z5317 u90 90),Z1614,Z1614⟩,⟨Z2461,Z6807,Z2461,Z2461⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7614,(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1633,(R (R Z5326 u90 90) u127 127),Z1633,Z1633⟩,⟨Z2484,Z6814,Z2484,Z2484⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3866,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z992 u28 28),(R (R Z4854 u12 12) u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 Z1825 40),Z5457,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2832 56),Z6932,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4063,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5646 u127 127),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7082,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z635,(R Z4367 u127 127),Z635,Z635⟩,⟨Z1427,(R Z5150 u84 84),Z1427,Z1427⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,⟨Z3445,Z7346,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7693 u28 28),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1653,(R Z5350 u90 90),Z1653,Z1653⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6842 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z269,(R Z3903 u84 84),Z269,Z269⟩,⟨Z1076,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1899,(R Z5509 u100 100),Z1899,Z1899⟩,⟨(R (R u56 Z2900 56) u64 64),Z6964,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4131 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5063 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5712,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3306 126),Z7121,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4467 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1481,Z5209,Z1481,Z1481⟩,⟨Z2321,Z6742,Z2321,Z2321⟩,⟨Z3498,(R Z7424 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7734 u28 28),(R u1 Z41 1)⟩,⟨(R Z887 u50 50),(R (R Z4805 u12 12) u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1700 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6866,Z2656,Z2656⟩⟩,⟨⟨Z298,(R (R Z3983 u12 12) u76 76),Z298,Z298⟩,⟨Z1107,(R Z4941 u90 90),Z1107,Z1107⟩,⟨(R Z1949 u46 46),Z5540,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z6993 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z460,Z4199,Z460,Z460⟩,⟨(R Z1282 u90 90),(R Z5088 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,Z5818,Z2177,Z2177⟩,⟨Z3341,Z7154,Z3341,Z3341⟩⟩,⟨⟨Z702,Z4564,Z702,Z702⟩,⟨(R Z1547 u90 90),Z5239,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2384 126),Z6762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,Z7778,(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R (R Z4828 u12 12) u76 76),Z961,Z961⟩,⟨(R Z1760 u100 100),(R Z5430 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 Z2684 56),Z6894,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4017 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z4971,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5596 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7054,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z531,(R (R Z4266 u90 90) u100 100),Z531,Z531⟩,⟨Z1372,(R Z5117 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2226 107),(R Z6131 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3386,Z7276,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1584,Z5272,Z1584,Z1584⟩,⟨Z2425,Z6789,Z2425,Z2425⟩,⟨Z3591,Z7581,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7633 u28 28),(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1638,(R Z5330 u90 90),Z1638,Z1638⟩,⟨Z2493,Z6822,Z2493,Z2493⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1044,(R (R Z4861 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u40 Z1830 40),Z5466,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u117 Z2863 117),Z6937,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4071,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1184,(R Z5020 u127 127),Z1184,Z1184⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5661 u100 100),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7086,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z646,Z4382,Z646,Z646⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5171 u84 84) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6727,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3452,(R Z7356 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,Z7697,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1658,(R (R Z5356 u90 90) u100 100),Z1658,Z1658⟩,⟨Z2619,Z6848,Z2619,Z2619⟩⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,⟨Z1088,(R Z4911 u84 84),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z5514,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2938 57),Z6971,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4146 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5072 u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7128 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z681,(R Z4487 u100 100),Z681,Z681⟩,⟨Z1490,Z5214,Z1490,Z1490⟩,⟨Z2332,Z6747,Z2332,Z2332⟩,⟨Z3505,(R Z7444 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R Z7740 u28 28),(R u1 Z45 1)⟩,⟨Z917,(R (R (R Z4812 u12 12) u76 76) u127 127),Z917,Z917⟩,⟨Z1713,(R Z5401 u90 90),Z1713,Z1713⟩,⟨(R Z2660 u113 113),Z6879,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3994 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z4951 u90 90) u127 127),Z1114,Z1114⟩,⟨Z1968,Z5549,Z1968,Z1968⟩,⟨Z3018,Z7003,Z3018,Z3018⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4211,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5094 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2186 u122 122),Z5845,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3355,Z7181,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R Z5247 u100 100),Z1558,Z1558⟩,⟨(R u126 Z2391 126),Z6772,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z7515,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7801,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z4836 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1787 u43 43),Z5435,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6899,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4022 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z4979 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5606,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7060,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4283 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1378,(R (R Z5126 u84 84) u127 127),Z1378,Z1378⟩,⟨(R u107 Z2233 107),(R Z6411 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3413,(R Z7297 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4744 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,(R Z5291 u127 127),Z1600,Z1600⟩,⟨(R u107 Z2432 107),Z6794,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3596,(R Z7589 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨Z798,(R (R (R Z4772 u12 12) u76 76) u100 100),Z798,Z798⟩,⟨Z1642,(R Z5338 u90 90),Z1642,Z1642⟩,⟨Z2503,Z6831,Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4876 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u40 Z1835 40),Z5481,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6942,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4083,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1195 56),Z5040,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2091 57),(R (R Z5671 u100 100) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7098,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z651,(R Z4419 u127 127),Z651,Z651⟩,⟨Z1461,(R Z5193 u90 90),Z1461,Z1461⟩,⟨Z2280,Z6733,Z2280,Z2280⟩,⟨Z3469,Z7375,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7708,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5365 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6855,Z2632,Z2632⟩⟩,⟨⟨Z290,(R (R Z3973 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1098 u30 30),Z4926,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,(R Z5521 u100 100),Z1924,Z1924⟩,⟨(R u57 Z2944 57),Z6978,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4163 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),(R Z5737 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,(R Z7133 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,Z4515,Z689,Z689⟩,⟨(R Z1498 u125 125),Z5224,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z6751,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3517,Z7454,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7750 u28 28),(R u65 Z65 65)⟩,⟨Z926,(R (R Z4816 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1735 u50 50),Z5418,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2666,Z6886,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4000 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),Z4956,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),(R Z5565 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z7018,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4226,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1359,(R Z5102 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2217 107),Z5961,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4671 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,Z5258,Z1568,Z1568⟩,⟨Z2401,Z6777,Z2401,Z2401⟩,⟨Z3568,(R Z7524 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7827,Z141⟩,⟨Z974,(R (R (R Z4841 u12 12) u76 76) u100 100),Z974,Z974⟩,⟨(R u107 Z1802 107),(R Z5442 u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6918,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4042 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5612,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3114,Z7069,Z3114,Z3114⟩⟩,⟨⟨Z618,Z4313,Z618,Z618⟩,⟨Z1385,(R (R Z5133 u84 84) u100 100),Z1385,Z1385⟩,⟨(R u107 Z2237 107),(R Z6535 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩,⟨⟨Z754,(R (R (R Z4751 u12 12) u76 76) u84 84),Z754,Z754⟩,⟨(R Z1604 u127 127),(R Z5314 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6799,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3611,(R Z7594 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7688 u28 28),(R u65 Z21 65)⟩,⟨(R Z806 u76 76),(R (R Z4777 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1649,(R Z5342 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2521 57),Z6838,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z4884 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6955,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R Z386 u104 104),Z4115,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1203,(R (R Z5057 u84 84) u90 90),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5692 u100 100) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3234 u64 64),Z7105,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,Z4432,Z657,Z657⟩,⟨(R Z1472 u30 30),(R Z5200 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2316 u46 46),(R Z6738 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3475,Z7394,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7716,(R u1 Z37 1)⟩,⟨(R Z859 u113 113),(R (R Z4800 u12 12) u76 76),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6860,Z2646,Z2646⟩⟩,⟨⟨Z294,(R (R (R Z3978 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R Z1102 u30 30),(R Z4937 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1934,(R (R Z5531 u100 100) u127 127),Z1934,Z1934⟩,⟨(R u57 Z2948 57),Z6985,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R (R Z4186 u84 84) u127 127),Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5769,Z2164,Z2164⟩,⟨Z3333,Z7141,Z3333,Z3333⟩⟩,⟨⟨Z695,(R Z4551 u127 127),Z695,Z695⟩,⟨(R u126 Z1536 126),(R Z5234 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2347 u125 125),Z6756,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7764 u28 28),(R u65 Z69 65)⟩,⟨Z942,(R (R Z4824 u12 12) u76 76),Z942,Z942⟩,⟨(R u114 Z1746 114),Z5423,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2674,Z6890,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4007 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z4965 u127 127),Z1129,Z1129⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5586 u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7032,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4251 u127 127),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1364 u28 28),(R Z5107 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2222 107),Z6029,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3380,Z7261,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1578,Z5266,Z1578,Z1578⟩,⟨Z2415,(R Z6783 u28 28),Z2415,Z2415⟩,⟨Z3574,(R Z7568 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z7851,Z164⟩,⟨Z982,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z982,Z982⟩,⟨Z1820,(R Z5452 u100 100),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6924,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z4995 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2035 40),Z5630,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z3118 u122 122),Z7074,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z628,Z4331,Z628,Z628⟩,⟨Z1390,(R Z5140 u84 84),Z1390,Z1390⟩,⟨(R u107 Z2241 107),Z6715,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3428,Z7325,Z3428,Z3428⟩⟩,⟨⟨Z772,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),Z772,Z772⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5319 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2463 40),(R Z6808 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3616,Z7603,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42467 ok42467)
