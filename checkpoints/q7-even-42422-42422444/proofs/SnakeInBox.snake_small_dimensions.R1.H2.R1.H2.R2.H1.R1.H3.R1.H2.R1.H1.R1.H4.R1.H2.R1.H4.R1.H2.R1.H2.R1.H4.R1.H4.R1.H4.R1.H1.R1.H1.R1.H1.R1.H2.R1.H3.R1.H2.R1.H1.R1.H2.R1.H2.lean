import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s40113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 828759097586614280) (lf 57349)) (node (lf 55528894275619) (lf 83569997676568) (lf 882809986475393086) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 9372062976718496792620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1103489670241091596) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869320014209030) (lf 1143997877296545816) (lf 882806691430170636) (lf 79791760605869320014209030)) (node (lf 103915728511141) (lf 13690830900) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 7822338323837052616762) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 1130511268944838682) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 918828887084204043) (lf 96762392346646) (lf 5436088337)) (node (lf 12416606375) (lf 139653010145376) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865737) (lf 9150539933640156676168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 1130500274902138922) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 891813892295540772) (lf 50031738707987)) (node (lf 106115691421873) (lf 125351439925288) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 9371981940512506298464) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 16442392656) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335429) (lf 3441003) (lf 7305793433487435923464) (lf 1335429)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 105560230330420) (lf 1646665) (lf 1646665)) (node (lf 69826438324303) (lf 1130494775867523092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 13422362635) (lf 6272631656766815633428) (lf 1663115)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 9371927876426256826426) (lf 13893198023) (lf 13893198023)) (node (lf 893021) (lf 138001058627616) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 126453166161972) (lf 7453232287984164061210) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 1008900880973791272) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14698569931) (lf 9372062992111659581512) (lf 14698569931) (lf 14698569931)) (node (lf 3195157) (lf 1130507971886301232) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 125351439925259) (lf 792724799788285990) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1144008871808237612) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604257418382426148) (lf 1103458883646619656) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440961) (lf 828743704423596040) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 6272559594774731063308) (lf 4630585349)) (node (lf 1333088032240467976) (lf 1116976278525526040) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1663051) (lf 1008922871206674484) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 134701180551190) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 15301927012) (lf 882786896194338836) (lf 647185)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 918839884214009920) (lf 1745107) (lf 1745107)) (node (lf 9445858999802391134396) (lf 134702523777060) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 116558232961156) (lf 1144016569262653498) (lf 828752502127362080) (lf 116558232961156)) (node (lf 12685107373) (lf 954865381221548072) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1117004865827848268) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 16443179088) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 116558433779736) (lf 828759099868315690) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 900814490588217388) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 1103478674856214536) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 6272586614173472079880) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 7305604284502109274124) (lf 13221798021)) (node (lf 1417261) (lf 11543150636) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 1117018059967332404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056403) (lf 16844980246) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 109960223064104) (lf 765702099425329174) (lf 1302663)) (node (lf 864788446912544912) (lf 123159530176596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 9150620994035402981440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105537) (lf 1130500274633703462) (lf 2105537) (lf 2105537))) (node (node (lf 48929945329673) (lf 1117002668079775816) (lf 891800693055733792) (lf 48929945329673)) (node (lf 17114341567) (lf 1008922871206674472) (lf 17114341567) (lf 17114341567)) (node (lf 17114554575) (lf 9371981933915436531796) (lf 17114554575) (lf 17114554575)) (node (lf 3244331) (lf 134703328395332) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 7527046284777389129752) (lf 882802289893998640) (lf 2885984291)) (node (lf 125907571876035) (lf 8412697176895033917484) (lf 125907571876035) (lf 125907571876035)) (node (lf 16711999689) (lf 1103512759717183496) (lf 16711999689) (lf 16711999689)) (node (lf 3473749) (lf 7305649318299359805448) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548869) (lf 3375461) (lf 792708306576998408) (lf 548869)) (node (lf 55528894341157) (lf 837753100688637976) (lf 891820483728162884) (lf 55528894341157)) (node (lf 56629748359235) (lf 1008908577555300404) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693645) (lf 134699570298892) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379382255801213173892) (lf 11543085067) (lf 855760900920426508) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 15301640244) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 918836585679126586) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 134700509888538) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 981879282806915083) (lf 107758045659158) (lf 11879456909)) (node (lf 12349489318) (lf 139653278580836) (lf 12349489318) (lf 12349489318)) (node (lf 53332287234073) (lf 981894677043822664) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 1103489672254357546) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 7305793448880598712356) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 136347495776296) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 9150621013826612281444) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 138004682096728) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3211631) (lf 891787498379329544) (lf 1597575)) (node (lf 10847144904496058220550) (lf 9150539907251877609496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933703852103) (lf 981894675969933364) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718439) (lf 1103486372243030036) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 14227767303) (lf 738671708655091732) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 9150611983537613340730) (lf 16040714439) (lf 16040714439)) (node (lf 2056413) (lf 1130512368859136032) (lf 2056413) (lf 2056413))) (node (node (lf 945853788618653843) (lf 918836587893719098) (lf 7231889373497756303386) (lf 945853788618653843)) (node (lf 103916399648923) (lf 1116987273641295912) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 9371900864724097204300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 1130514568956166192) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 1117019160754192486) (lf 909828290939273254) (lf 12819112095)) (node (lf 1597507) (lf 9150422824656682041388) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 134699301388296) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178821) (lf 666607517547266056) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 7231790286609372577804) (lf 2483200005)) (node (lf 58827831877675) (lf 12482723880) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 1117009263874179124) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007715) (lf 134701583253526) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 868359) (lf 909808493958610964) (lf 385055)) (node (lf 35737416572945) (lf 13422641224) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794259) (lf 8412670166292385923136) (lf 1794259) (lf 1794259)) (node (lf 1720444884832141374) (lf 1103489671851704356) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1252013892092182534) (lf 954868683179196480) (lf 828753601639006240) (lf 1252013892092182534)) (node (lf 35738356244527) (lf 1116994970222805032) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843419) (lf 9150566961834990714964) (lf 1843419) (lf 1843419)) (node (lf 3227941) (lf 134706147819630) (lf 3227941) (lf 3227941))) (node (node (lf 106113677861009) (lf 126454038577176) (lf 101166478983210) (lf 106113677861009)) (node (lf 42336097181763) (lf 8043699245025388494892) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007335) (lf 1103486371437723656) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 693629115311538184) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 10201653272) (lf 7305631306099873546252) (lf 188423)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 136347495776308) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 138004682096662) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 119855827861544) (lf 90165859352598) (lf 1695903)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 7822338331533634011208) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 1130507971215212582) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349909) (lf 1026932871938015243) (lf 747687704002871332) (lf 101715631349909)) (node (lf 12819325087) (lf 1117009263874179112) (lf 12819325087) (lf 12819325087)) (node (lf 1144037465285836958) (lf 8412724223781565628506) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3391789) (lf 1130534361507938372) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 8412490000317058220056) (lf 96762929479728) (lf 11208532131)) (node (lf 117111747322053) (lf 8486511174787770613804) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040009) (lf 134699569823756) (lf 2040009) (lf 2040009)) (node (lf 3227993) (lf 828753600028393480) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 909828288926007304) (lf 548875)) (node (lf 125905692565667) (lf 864774698452910104) (lf 909835981749305414) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 1116994970222805044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941733) (lf 1130534357749841932) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 12482723847) (lf 747678904554274836) (lf 1138699)) (node (lf 8707655931444491223180) (lf 17046683700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 1103472079396962336) (lf 1040507) (lf 1040507))) (node (node (lf 792721505079361672) (lf 94565113888779) (lf 130849266401302) (lf 792721505079361672)) (node (lf 16711688377) (lf 16643981418) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449987383320) (lf 9150593976835685220424) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326221) (lf 1130514568553513002) (lf 3326221) (lf 3326221))) (node (node (lf 981871590588432522) (lf 119856096428122) (lf 891802892078989348) (lf 981871590588432522)) (node (lf 106115557171361) (lf 918828887084269612) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 1144040757645885542) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 6493884492663606050824) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3482023) (lf 74772696924168) (lf 1335443)) (node (lf 15503515811) (lf 1008889886529028120) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1144024264971190324) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 137998642053140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 14630838362) (lf 6494019607249497178132) (lf 112711552835717)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1144016568390074426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105565) (lf 134700912541728) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122309) (lf 1026922976333217803) (lf 7231916395095520575514) (lf 46732801122309)) (node (lf 105015911211163) (lf 119852807651368) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 1008918473831350348) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 138000521166896) (lf 3326231) (lf 3326231))) (node (node (lf 1564831) (lf 1144050654123114616) (lf 7231979452087373643814) (lf 1564831)) (node (lf 5033746499) (lf 8412580083304722071596) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 1103469878763061256) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 747672307484508168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 666609716570521612) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 14227767336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1035947767908483124) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 16443179030) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 16644104312) (lf 765696601867108374) (lf 1187979)) (node (lf 11215908654132681310224) (lf 119860458373196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 8486484164185122619456) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 1130514568150859812) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619768341) (lf 1116998270033264704) (lf 7305703374689027883040) (lf 18143619768341)) (node (lf 69823350956063) (lf 105560230330408) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843407) (lf 1008922871877861460) (lf 1843407) (lf 1843407)) (node (lf 3260711) (lf 1130514569895690302) (lf 3260711) (lf 3260711))) (node (node (lf 864779649745617040) (lf 774702701744554008) (lf 909828291610361904) (lf 864779649745617040)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 1103490769484300296) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 7305631303900850290696) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 83571943833624) (lf 738667310608580620) (lf 1368199)) (node (lf 11068532859376786292772) (lf 125355869110316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928820162629) (lf 864793390150582330) (lf 59928820162629) (lf 59928820162629)) (node (lf 958565) (lf 1130494776270176282) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 126452897726504) (lf 91264834125846) (lf 1140957193)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 918844282260521032) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 1103492970520854566) (lf 3293443) (lf 3293443))) (node (node (lf 87971199090824) (lf 112159515033676) (lf 8781415881189735350308) (lf 87971199090824)) (node (lf 17114325151) (lf 1035947767908483112) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401323098192) (lf 8486529214475047567450) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522861) (lf 134703462678598) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 9371720692151699734552) (lf 107764488208452) (lf 11476983971)) (node (lf 125908377247941) (lf 8486529189186280128556) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030211084331) (lf 1130491476795719692) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391835) (lf 747672310840082440) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 7231979435594699227144) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 9150485864056349065240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 981890277923356724) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 1103469879568367636) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 12886007872) (lf 828750302298767380) (lf 614411)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8412697184591615311930) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 765699905435287584) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 105562444922932) (lf 7453223280784909303834) (lf 1812127763)) (node (lf 1531963) (lf 864785690750451752) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 1035937872572366920) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260687) (lf 138000118513706) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 765703202024013862) (lf 1302559)) (node (lf 141300197695649) (lf 1026915279751774252) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 138000521404464) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 5903624711100845686792) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3375481) (lf 5682263784414951669772) (lf 1089541)) (node (lf 22542605918217) (lf 1026904285038542872) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1035940071326974004) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958065) (lf 134700509380630) (lf 1958065) (lf 1958065))) (node (node (lf 918828891648401546) (lf 15033491552) (lf 101165002522644) (lf 918828891648401546)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632368042000) (lf 9150485886046581620800) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007229) (lf 1103473179177041956) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235077) (lf 102263641948218) (lf 855768597501820954) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 136347495333928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406669900) (lf 1026932872340865100) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3195163) (lf 134703463465030) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 102264782405656) (lf 891803991053746214) (lf 53330676293657)) (node (lf 15235326147) (lf 7822320301741961707564) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1103473177297993736) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 891787497707847688) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 792710503452557324) (lf 11074117765)) (node (lf 783720904639398026) (lf 15435874344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 1035951066443415604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 134703328296982) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 17046790270) (lf 101165807435798) (lf 1695889)) (node (lf 106114751766673) (lf 13691076684) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995624981) (lf 9150593972437638709312) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105593) (lf 1103512761596231716) (lf 2105593) (lf 2105593))) (node (node (lf 48930482233367) (lf 954873081494143048) (lf 7305793446681575456800) (lf 48930482233367)) (node (lf 106115691405487) (lf 954875276826345512) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114603679) (lf 1026937270387376212) (lf 17114603679) (lf 17114603679)) (node (lf 3457321) (lf 1130534361105285182) (lf 3457321) (lf 3457321))) (node (node (lf 8265006124671624741008) (lf 1026904284635398168) (lf 7231979457584931782704) (lf 8265006124671624741008)) (node (lf 97926090784102505085681668) (lf 8412670155297269645356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999717) (lf 134699301863432) (lf 16711999717) (lf 16711999717)) (node (lf 3342673) (lf 6272631650169745866760) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926082057) (lf 1008889888475185176) (lf 765688908372852748) (lf 40134926082057)) (node (lf 103915728511147) (lf 139649520484396) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 8265042167208377647162) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007269) (lf 138001058578458) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 136348770959400) (lf 93463857414166) (lf 2214731785)) (node (lf 1387172460461703188) (lf 125359358771296) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1720518) (lf 8265096218100487585864) (lf 1720518) (lf 1720518)) (node (lf 3449251) (lf 134701315194918) (lf 3449251) (lf 3449251))) (node (node (lf 828750302635262088) (lf 1026937272601968724) (lf 7453277329477995986980) (lf 828750302635262088)) (node (lf 1441187619047604256) (lf 1026943867054456872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944727638820388896) (lf 1144034160576118874) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260721) (lf 138002265931850) (lf 3260721) (lf 3260721))) (node (node (lf 15235113123) (lf 981868287690702872) (lf 111063023091786) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 9150620983040286703660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176133265261609034) (lf 1130494775330652172) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342685) (lf 7453250292487068925960) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7010555456314998652936) (lf 90117)) (node (lf 29140078370853) (lf 1116976278525083672) (lf 891817185193279550) (lf 29140078370853)) (node (lf 8412670172896167501956) (lf 900822184887795764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315742821) (lf 1103490769752735756) (lf 7315742821) (lf 7315742821))) (node (node (lf 110511187370117) (lf 327687) (lf 891813890684928012) (lf 110511187370117)) (node (lf 97318390243469) (lf 14227767348) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 8043699252721969889338) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 1130512368456482842) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 918828891312324652) (lf 96762929217558) (lf 5436219409)) (node (lf 12819308711) (lf 126459138850916) (lf 12819308711) (lf 12819308711)) (node (lf 48933972287513) (lf 9371900862525073948744) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 134702523826218) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 1117009265149542484) (lf 101166076264484) (lf 10404224882845061103626)) (node (lf 106115691421857) (lf 1117018059967332392) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 1117015860944126048) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 16845045840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3457387) (lf 882780299124572168) (lf 1597573)) (node (lf 56628003282983) (lf 8412670144302153367576) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 1144019866924613684) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 1103475377126588436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 13422911560) (lf 6493992585651732906004) (lf 1155085)) (node (lf 3154468903) (lf 12483117114) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 1008908578226700346) (lf 1695947) (lf 1695947)) (node (lf 1711434936395595868) (lf 1130507970812559392) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161191059) (lf 136348770959412) (lf 747682206444732442) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 1026915279751708712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14698569883) (lf 8486457149184428113996) (lf 14698569883) (lf 14698569883)) (node (lf 3227925) (lf 1103489672657010736) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 855785095410728998) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 7527109346167288709164) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134568224772871192612) (lf 1130480481410842632) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506497) (lf 7231790284410349322248) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 6493920523659648335884) (lf 1409392645)) (node (lf 1333091880732508168) (lf 1143997876692402200) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 58829979623499) (lf 1026937269984591924) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 137999715434518) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 15301640203) (lf 882786896731209748) (lf 253963)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 9150503900445091135552) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 138001058660388) (lf 2089087) (lf 2089087))) (node (node (lf 116558434312324) (lf 900825483422728199) (lf 7231862355198526914592) (lf 116558434312324)) (node (lf 12953559213) (lf 981886979388424232) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1144026463994724428) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 16845832272) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910169) (lf 119856968712216) (lf 7231916403891613597738) (lf 106113677910169)) (node (lf 15235375299) (lf 9150485875051465343020) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 1130500272620437512) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244363) (lf 6493947543058389352456) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7453178237092054122508) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 102266124582956) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1144039658134208564) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 16442392598) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 109960491499560) (lf 792723697592205334) (lf 1433735)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 9371981922920320254016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248821441) (lf 134702523793446) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233353) (lf 1144024265844047944) (lf 87966836457504) (lf 48930482233353)) (node (lf 140200686117039) (lf 1026937269984591912) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114554527) (lf 1117009263874359380) (lf 17114554527) (lf 17114554527)) (node (lf 3309867) (lf 138001863278660) (lf 3309867) (lf 3309867))) (node (node (lf 6644080675) (lf 7822194189957278826520) (lf 891809488611885104) (lf 6644080675)) (node (lf 117111747289283) (lf 8486484153190006341676) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040037) (lf 1130534357481406472) (lf 2040037) (lf 2040037)) (node (lf 3490133) (lf 738665111048454152) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155655) (lf 3391845) (lf 792708307113869320) (lf 155655)) (node (lf 55528894275589) (lf 7822284261949826400280) (lf 891820484265033796) (lf 55528894275589)) (node (lf 12027628456416746422278) (lf 1026922976333217844) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693613) (lf 137998105182220) (lf 7315693613) (lf 7315693613))) (node (node (lf 900799099506311300) (lf 1105972) (lf 891789697402585100) (lf 900799099506311300)) (node (lf 130303739076749) (lf 15435874356) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 9150503897146556252218) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307144792) (lf 137999044771866) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10805715081) (lf 1026915282100977708) (lf 108857020432406) (lf 10805715081)) (node (lf 12752191654) (lf 15435907174) (lf 12752191654) (lf 12752191654)) (node (lf 66526963769369) (lf 9150566955237920948296) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 1130511270018580522) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 1026940568519524363) (lf 882795692287361060) (lf 120409073901723)) (node (lf 141300197744817) (lf 139646433312808) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024035) (lf 9371981942711529554020) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 5460866824533992112136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3285391) (lf 891787498916200456) (lf 1204363)) (node (lf 10847144907794660253702) (lf 9371900836136794882072) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120453641) (lf 1008916274136809524) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 1103489670777962516) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270128132100) (lf 14228185172) (lf 6494001592850987663380) (lf 9887797121270128132100)) (node (lf 7449468967) (lf 112163071557696) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 1035930175990972474) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 1130514567882424352) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 954865384912748602) (lf 7305676349792728727578) (lf 1220629)) (node (lf 103916399583387) (lf 1144008871808172072) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 981896876067078220) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 134701986218032) (lf 3227927) (lf 3227927))) (node (node (lf 1319071) (lf 1144040758250029158) (lf 101166210482214) (lf 1319071)) (node (lf 4765294659) (lf 7527136367765052981292) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 137997836271624) (lf 15369789637) (lf 15369789637)) (node (lf 3195205) (lf 8781316786604770230280) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 7305577262904345001996) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 12885426216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1144030862041055284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 138000118136854) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 868363) (lf 81369766690836) (lf 647199)) (node (lf 91880723694654925561987088) (lf 136352864600136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 954868681233039424) (lf 1728707) (lf 1728707)) (node (lf 1720444884832075838) (lf 1103490771363348516) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1252017190694215686) (lf 954868683447631936) (lf 7305658338692754096160) (lf 1252017190694215686)) (node (lf 35738356244511) (lf 1144016568389681192) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101288655) (lf 9371927890719907987540) (lf 15101288655) (lf 15101288655)) (node (lf 3162407) (lf 138004682702958) (lf 3162407) (lf 3162407))) (node (node (lf 123705863905425) (lf 10201415704) (lf 882798990822244394) (lf 123705863905425)) (node (lf 46734143692867) (lf 8265060173910305767468) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911047) (lf 1130507969201946632) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 6125039683181291503624) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 10200743947) (lf 828752500785184780) (lf 319495)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 139646433312820) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126034062429536434) (lf 1130491477735243802) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1695919) (lf 123154362794024) (lf 101166210138134) (lf 1695919)) (node (lf 1532083) (lf 139652204838996) (lf 1532083) (lf 1532083)) (node (lf 121510330671253) (lf 8043699260418551283784) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 1103489671985922086) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 1035940073541779532) (lf 7453250307880231714852) (lf 101715094446217)) (node (lf 17114325179) (lf 1144030862041055272) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 8486511200076538052698) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 1130514570432561222) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 8486276976612030644248) (lf 104465953390654) (lf 11476967587)) (node (lf 125907840344261) (lf 1008900881645305900) (lf 125907840344261) (lf 125907840344261)) (node (lf 136354878750920) (lf 1103466580496564236) (lf 136354878750920) (lf 136354878750920)) (node (lf 3277145) (lf 7231871349203642138632) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 101164197216264) (lf 286739)) (node (lf 125905692565637) (lf 7822320290746845429784) (lf 909835982286176326) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1144016568389681204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 134700106694676) (lf 1941709) (lf 1941709))) (node (node (lf 106507) (lf 12483354682) (lf 101165002047508) (lf 106507)) (node (lf 8707709976289488486540) (lf 105565599039546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 954865382698156090) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 1130493677161185312) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 94567328989228) (lf 828750302701420570) (lf 1204243)) (node (lf 16711622809) (lf 17046683754) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9371954905720602493000) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 134701583564842) (lf 3162383) (lf 3162383))) (node (node (lf 981886983952621706) (lf 1117012563684425818) (lf 90165859713060) (lf 981886983952621706)) (node (lf 106115557105825) (lf 954857684640104492) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 1144050653250650218) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7305541231908302716936) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1071931485487497224) (lf 1597587)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 981896874993221684) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 134700107235348) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774698310208405636) (lf 14630469643) (lf 765693306419363860) (lf 774698310208405636)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 9372062984415078187066) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 87969185333280) (lf 2105533) (lf 2105533))) (node (node (lf 10182836929063844724740) (lf 1035930177937129530) (lf 7453277323980437848090) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 123151745187880) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 9150593979034708475980) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 1130534360165761072) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 10200875032) (lf 855775194571587622) (lf 1318945)) (node (lf 13356277955) (lf 864785693569187884) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 1130491476527284232) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 792708304429301768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 8781316788803793485836) (lf 11074084997)) (node (lf 96218878664867) (lf 14630469672) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416455883) (lf 1117012562409111604) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 16845832214) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 16643981323) (lf 855768595756695574) (lf 1187975)) (node (lf 106114751783085) (lf 123158993305676) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 134701180911652) (lf 2105599) (lf 2105599))) (node (node (lf 13745439023113) (lf 918844280247222279) (lf 891813892027105312) (lf 13745439023113)) (node (lf 11732417495893935505438) (lf 1116998268757737512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 2089185) (lf 9150593983432754987092) (lf 2089185) (lf 2089185)) (node (lf 3309863) (lf 138001460625470) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821472912) (lf 83566373699608) (lf 101166881570864) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 9371864818334892130348) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1130512367248523272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 7453205256490795139080) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 864774695634010119) (lf 828753600296828940) (lf 1630343)) (node (lf 11068532857727317475340) (lf 126455380754476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 7527172404258653405242) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 1103475377529241626) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 126450682626059) (lf 91265370996758) (lf 2214731789)) (node (lf 12550824083) (lf 14630600794) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 9150503904843137646664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1130514568285077542) (lf 3318163) (lf 3318163))) (node (node (lf 101165808427156) (lf 1117004867103031372) (lf 828759099465662500) (lf 101165808427156)) (node (lf 9371810785588751483038) (lf 119853881704488) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585320401323098144) (lf 1026940568922259546) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178801) (lf 138001997561926) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 837753097467363352) (lf 909835988728627270) (lf 12013854883)) (node (lf 117111747289221) (lf 1026915280154820652) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930564976683) (lf 1103472078054785036) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 6494019600652427411464) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 7305766411889671651336) (lf 1106053)) (node (lf 125355399856260) (lf 9371846792941266337816) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503777987) (lf 1008911876090232884) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 1103472078591655956) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 12885426187) (lf 7305631310497920057364) (lf 1155211)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8486484160886587736122) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 1130496975696117792) (lf 2056411) (lf 2056411))) (node (node (lf 3422773267) (lf 125353386082356) (lf 6272640667264605274138) (lf 3422773267)) (node (lf 34638576115739) (lf 918828887084204072) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 9371981927318366765128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 1103512761998884906) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 8781415882289246978086) (lf 2214846491)) (node (lf 141300197630113) (lf 1035922479140732972) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930162520101) (lf 138001863581764) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 6051198663690790535176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3408249) (lf 5903624713299868942348) (lf 872488965)) (node (lf 26940786663433) (lf 1035911484293300248) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 112157300195380) (lf 13490512009) (lf 13490512009)) (node (lf 1941681) (lf 137999044263958) (lf 1941681) (lf 1941681))) (node (node (lf 918828891447050372) (lf 15033171979) (lf 101165002588180) (lf 918828891447050372)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 9371846814931498893376) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 1103475378200330276) (lf 1941725) (lf 1941725))) (node (node (lf 83572884127876) (lf 102261695397899) (lf 84668301574170) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 139646432870440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 9150611993433217990732) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 138001998348358) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 105563317338136) (lf 891803991590617126) (lf 53330676293649)) (node (lf 13624729795) (lf 8043681230626878980140) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1130494775062216712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 909801896485765128) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 76971719704588) (lf 13221601413)) (node (lf 837765199746654346) (lf 868392) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 1117015860944044084) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 138001997414422) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 94560953106443) (lf 855771894291628054) (lf 1302667)) (node (lf 12953460909) (lf 136353133035596) (lf 12953460909) (lf 12953460909)) (node (lf 51133264076821) (lf 1026926275271098432) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018081) (lf 1130534359360454692) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 1008916276754251848) (lf 882793493264105504) (lf 48929945346057)) (node (lf 140200686117051) (lf 1026932871938015272) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794255) (lf 9150611997831264501844) (lf 1794255) (lf 1794255)) (node (lf 3522857) (lf 1103490773510832196) (lf 3522857) (lf 3522857))) (node (node (lf 1008911880453030032) (lf 83569997578264) (lf 855780692129726512) (lf 1008911880453030032)) (node (lf 97926681079912863791333380) (lf 954857686116761644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023753) (lf 137997836746760) (lf 15504023753) (lf 15504023753)) (node (lf 3375445) (lf 6493992579054663139336) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79790579942186610048679940) (lf 1026904286984699928) (lf 828759097855049740) (lf 79790579942186610048679940)) (node (lf 97318390292621) (lf 12482723892) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 8486403096093294919738) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007253) (lf 1103486372645683226) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 139646432772107) (lf 93464394285078) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 126458870415456) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 8412670170690432434248) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 137999850078246) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1035944471588290644) (lf 792723699739787300) (lf 1269787)) (node (lf 175926223028272) (lf 1035951066443415592) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304993) (lf 8486529217773582450784) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 134703731114058) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 1008889885857579032) (lf 12348751952) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 9371981911925203976236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 109412288176133265261609002) (lf 1130496974353940492) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 765686708812726280) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7231916385199915925512) (lf 155653)) (node (lf 55528357437477) (lf 1143997876691959832) (lf 891817185730150462) (lf 55528357437477)) (node (lf 1630279) (lf 954865381221548084) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1130512367516958732) (lf 7315742797) (lf 7315742797))) (node (node (lf 110511187435657) (lf 1105960) (lf 909828289194442764) (lf 110511187435657)) (node (lf 103915728511117) (lf 14630469684) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 8412634134196832010298) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1693419988264583256) (lf 1130514567479771162) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 954857684640038923) (lf 12348751894) (lf 9731940489)) (node (lf 104465954128038) (lf 15301689444) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526426865689) (lf 8265123239698251857992) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 138001058709546) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 1144030862645379156) (lf 101166076330020) (lf 10404368998033136959498)) (node (lf 106115691389105) (lf 1144039658134208552) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1144037459111002208) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 134706147213392) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3506539) (lf 882780299661443080) (lf 1204359)) (node (lf 10846892702916925472774) (lf 8486457120597125791768) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933166964805) (lf 918844280247222324) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503516619794991923246) (lf 1103478675661520916) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652990688889487364) (lf 13690830859) (lf 828752501322055700) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9150593969139103825978) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 1103489671583268896) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 139646432870411) (lf 6494019610548032061466) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 1035922479140667432) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14698504347) (lf 954875278302806092) (lf 14698504347) (lf 14698504347)) (node (lf 3277077) (lf 1130512369932877872) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 1144039658134208523) (lf 882806693175001126) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 8043618180232095678508) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604253569890156580) (lf 1103463281693196296) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 7305577260705321746440) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 828743704692031500) (lf 2483134469)) (node (lf 1333091880732491784) (lf 11543085096) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 50033081278531) (lf 1035944469373550644) (lf 50033081278531) (lf 50033081278531)) (node (lf 974931) (lf 134701314785302) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 15435874315) (lf 891794095449096212) (lf 385035)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 8043735284817523802176) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884832141422) (lf 1103486373316771876) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256524826167014998022) (lf 900825487650652224) (lf 7305649331493499338784) (lf 10256524826167014998022)) (node (lf 105565801365676) (lf 1026922976333217832) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832804045) (lf 9372062994310682837068) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 16443179096) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954585) (lf 123155503644696) (lf 7453277332776530870314) (lf 123705863954585)) (node (lf 8338874188302428700867) (lf 9371846803936382615596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 134702523547656) (lf 16040911075) (lf 16040911075)) (node (lf 3293515) (lf 7305604282303086018568) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 83571943604235) (lf 693631314334793740) (lf 1105927)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 126450951569460) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 16845045782) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 112159246352424) (lf 101166075904022) (lf 1695879)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1116998268758081600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 101166210834470) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421438472) (lf 981896878281670732) (lf 828753601907441700) (lf 10330573015638421438472)) (node (lf 140200686117023) (lf 1035944469373550632) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089167) (lf 1144030862041235540) (lf 2089167) (lf 2089167)) (node (lf 3326251) (lf 134703328460868) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 8043555118842196099096) (lf 891809489148756016) (lf 2886000675)) (node (lf 125907840311491) (lf 981879283881033772) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876169) (lf 1103463281961631756) (lf 1876169) (lf 1876169)) (node (lf 3539285) (lf 738665111585325064) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 882806691161735176) (lf 155659)) (node (lf 88255274378863047984037892) (lf 8043645190834743672856) (lf 909834882237677636) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1035930175722176564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 134699570364428) (lf 7315497005) (lf 7315497005))) (node (node (lf 900803497552822404) (lf 425995) (lf 891789697939456012) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 868404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9371864826031473524794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140754200461496) (lf 1130534358689366042) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11879456905) (lf 1026915279751708683) (lf 108857557303318) (lf 11879456905)) (node (lf 12752142502) (lf 136354877866086) (lf 12752142502) (lf 12752142502)) (node (lf 66526426767385) (lf 9371927884122838220872) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 1130512369530224682) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 1035947770391609434) (lf 882795692824231972) (lf 120409073868947)) (node (lf 141300197744801) (lf 1144050653250650152) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 1117018059967381604) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 6051162634893771505672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3309935) (lf 8781541966586139164680) (lf 1335435)) (node (lf 10847144907794593103878) (lf 8412724187497681911832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 1026930672914726964) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718415) (lf 1130514567077117972) (lf 17114718415) (lf 17114718415))) (node (node (lf 112709673787525) (lf 14227767307) (lf 828753600833699860) (lf 112709673787525)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 9150620990736868098106) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 134700912476192) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122323) (lf 981886982408585274) (lf 7453250302382673575962) (lf 46732801122323)) (node (lf 105015911276715) (lf 105557411659816) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 9150566957436944203852) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 138000521101360) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 136348770959466) (lf 101166210547750) (lf 12819095707)) (node (lf 5033730115) (lf 7822284272944942678060) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 1103466580228128776) (lf 15369789605) (lf 15369789605)) (node (lf 3227973) (lf 720650709317632008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 7453151215494289850380) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 13422362664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1008926169741606964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 134701985955862) (lf 1007667) (lf 1007667))) (node (node (lf 647215) (lf 1138794) (lf 1071938082557329428) (lf 647215)) (node (lf 11215841098488869093392) (lf 139651399532616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 9150539929242110165056) (lf 1728659) (lf 1728659)) (node (lf 17114718399) (lf 1130512369127571492) (lf 17114718399) (lf 17114718399))) (node (node (lf 1252017190627065862) (lf 1008911876090232839) (lf 747685504442744864) (lf 1252017190627065862)) (node (lf 69823350956091) (lf 954868679756480552) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603739) (lf 8412724220483030745172) (lf 17114603739) (lf 17114603739)) (node (lf 3211559) (lf 1130511271360757822) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454617) (lf 136349643374616) (lf 909820589123387434) (lf 123708011454617)) (node (lf 55530236715075) (lf 8412634126500250615852) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911015) (lf 1103489669972656136) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 828750301493461000) (lf 3359055) (lf 3359055)))) (node (node (node (lf 581639) (lf 10201686040) (lf 7453223273088327909388) (lf 581639)) (node (lf 59926672416805) (lf 119858310889516) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 1144050653250650164) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 1103472078994309146) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581133446) (lf 125353386082344) (lf 882796790993436694) (lf 7600842271574581133446)) (node (lf 1466531) (lf 123159932829786) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364932) (lf 8412634141893413404744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3252619) (lf 1130511269750145062) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349897) (lf 1035940073810214988) (lf 765702101975515172) (lf 101715631349897)) (node (lf 140200551866543) (lf 1008926169741606952) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800609) (lf 9150593986731289870426) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457325) (lf 134703462613062) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 774702705905336344) (lf 891820490707484740) (lf 12013838499)) (node (lf 125908377215173) (lf 9150593961442522431532) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030211084387) (lf 1130488178260787212) (lf 61030211084387) (lf 61030211084387)) (node (lf 3342681) (lf 7305658325498614562824) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 101164197281800) (lf 548883)) (node (lf 94569074278532) (lf 8265042148516679974936) (lf 108857557385286) (lf 94569074278532)) (node (lf 13490512067) (lf 918839882200645684) (lf 13490512067) (lf 13490512067)) (node (lf 1941677) (lf 1103466581033435156) (lf 1941677) (lf 1941677))) (node (node (lf 221195) (lf 12482723851) (lf 81369766215700) (lf 221195)) (node (lf 8707709974640019669132) (lf 109963645616186) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 1103473178908606496) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 7010483408616565243930) (lf 1543675923)) (node (lf 136902151184537) (lf 139654620758136) (lf 136902151184537) (lf 136902151184537)) (node (lf 12765696388745191374922) (lf 1026930673317609544) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211535) (lf 138000118448170) (lf 3211535) (lf 3211535))) (node (node (lf 981886983751221386) (lf 1026943867054456843) (lf 828755801064947750) (lf 981886983751221386)) (node (lf 106115288670369) (lf 981879282806980652) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 137999045009434) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 630578720528236552) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1071931485487562760) (lf 1597603)) (node (lf 1035923583015338118) (lf 9371954879332323426328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 1008918473160097844) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958125) (lf 1103512760522489876) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 14630871130) (lf 792714904183635988) (lf 918813498284261508)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 7822320312737077985344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007277) (lf 137999447425056) (lf 2007277) (lf 2007277))) (node (node (lf 10182981044251920580612) (lf 1035930178205564986) (lf 792718202718519322) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 126450682724392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 138001461477438) (lf 3522841) (lf 3522841))) (node (node (lf 35736342749209) (lf 94568200896536) (lf 882796791798988838) (lf 35736342749209)) (node (lf 13624713411) (lf 9150449846254446313516) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1103472077786349576) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 101164196741128) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 738667307118805004) (lf 13221568645)) (node (lf 102816082665643) (lf 15033172008) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 1144034160575987764) (lf 120410282221763) (lf 120410282221763)) (node (lf 111830139851395718072385586) (lf 134702925594646) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302673) (lf 16644137080) (lf 909811792090447894) (lf 1302673)) (node (lf 11879702701) (lf 125358016593996) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 8486511185782886891584) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249067233) (lf 137999715794980) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346069) (lf 918844284475113544) (lf 101165807829024) (lf 48929945346069)) (node (lf 11732696719070832476190) (lf 1117002666804314152) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1843359) (lf 9371954912317672259668) (lf 1843359) (lf 1843359)) (node (lf 3326247) (lf 134702925807678) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453079192) (lf 954846689523728408) (lf 101166881636400) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 8043735273822407524396) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 1103492968507588616) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260753) (lf 720650712538939400) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 900803497418096664) (lf 7453232280287582666764) (lf 1122313)) (node (lf 11068532859376786243596) (lf 11543593004) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162573) (lf 7822320309438543102010) (lf 59928820162573) (lf 59928820162573)) (node (lf 958517) (lf 1130496975293464602) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 9060565032) (lf 792726996127137814) (lf 3288473613)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 9371864833728054919240) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326211) (lf 134701315129382) (lf 3326211) (lf 3326211))) (node (node (lf 101165338624136) (lf 1008922873824018516) (lf 7231916400593078714404) (lf 101165338624136)) (node (lf 1581121) (lf 1117012562409111592) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 9371972930014716657754) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211569) (lf 1130534361642156102) (lf 3211569) (lf 3211569))) (node (node (lf 15235080355) (lf 900803493190074392) (lf 108863999836230) (lf 15235080355)) (node (lf 125907840311429) (lf 9150611975841031946284) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 1130493675819008012) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 828755799051681800) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 855758701360300040) (lf 1138821)) (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 1026926274868150324) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1130493676355878932) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 12886040640) (lf 720657310145576980) (lf 1269899)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 981886980462428218) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 1103478676466827296) (lf 2056379) (lf 2056379))) (node (node (lf 5570256915) (lf 125351036878859) (lf 828753601236353050) (lf 5570256915)) (node (lf 34638576050203) (lf 954857684640038952) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853195) (lf 1117002666804592712) (lf 14832853195) (lf 14832853195)) (node (lf 3326223) (lf 1130534359763107882) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 1144037459983581280) (lf 828759099599880230) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 94565113954348) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930162274341) (lf 134703328747588) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 6124985639985762959368) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 6051198665889813790732) (lf 1409359877)) (node (lf 26940786647049) (lf 9150620972045170425880) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 1117004865827602484) (lf 13490495625) (lf 13490495625)) (node (lf 2105521) (lf 134700912082966) (lf 2105521) (lf 2105521))) (node (node (lf 139275) (lf 15033524320) (lf 855765298966937620) (lf 139275)) (node (lf 12819226791) (lf 112163608428616) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 7822338327135587500096) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 1130496975964553252) (lf 1941693) (lf 1941693))) (node (node (lf 116558434312338) (lf 102263910383674) (lf 1071941381092212762) (lf 116558434312338)) (node (lf 9224227823600260169882) (lf 900822184887795752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 9371972922318135263308) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 134703731900490) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808763408) (lf 109961363914776) (lf 909818390100131878) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 8265042159511796252716) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 1103475376321282056) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 74772159578120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 6125012663782550487052) (lf 11074183301)) (node (lf 837764100167843978) (lf 16643981352) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982156300426) (lf 1144037459110920244) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 138002265882646) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 9060122664) (lf 891800691847462934) (lf 1433739)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 9371972915721065496640) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018049) (lf 1130496976098770982) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619751945) (lf 1008916277022687304) (lf 882793493800976416) (lf 18143619751945)) (node (lf 12953575599) (lf 112157300195368) (lf 12953575599) (lf 12953575599)) (node (lf 2089179) (lf 9371972926716181774420) (lf 2089179) (lf 2089179)) (node (lf 3162411) (lf 1130512371275055172) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 774702702281457688) (lf 7305793455477668479024) (lf 1335331)) (node (lf 112713432342723) (lf 9150539918246993887276) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040039) (lf 134699301928968) (lf 2040039) (lf 2040039)) (node (lf 3391829) (lf 828752500516749320) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760533807327459983364) (lf 1035911486239457304) (lf 7453277316283856453644) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 12885426228) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 900822187169611834) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523817079) (lf 1130507970409906202) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 94567060111404) (lf 882802288551657494) (lf 5435957257)) (node (lf 1387172460461588500) (lf 15033253984) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 8486457146985404858440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 1103512761730449446) (lf 3383707) (lf 3383707))) (node (node (lf 50029859659795) (lf 1035944471856726100) (lf 792723700276658212) (lf 50029859659795)) (node (lf 175926223028256) (lf 123152416636968) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821409) (lf 9371972933313251541088) (lf 17248821409) (lf 17248821409)) (node (lf 3326257) (lf 138002265997386) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 1026904284635496472) (lf 7305793463174249873470) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288167125515646877738) (lf 134702523580428) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 765686709349597192) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 7305703361494888349704) (lf 286725)) (node (lf 55528894308389) (lf 7527109335172172431384) (lf 104459510874174) (lf 55528894308389)) (node (lf 43435608825923) (lf 981886979388424244) (lf 43435608825923) (lf 43435608825923)) (node (lf 7315742765) (lf 1103492968776024076) (lf 7315742765) (lf 7315742765))) (node (node (lf 684626317392527492) (lf 327691) (lf 101164465651724) (lf 684626317392527492)) (node (lf 130304007577741) (lf 15033172020) (lf 130304007577741) (lf 130304007577741)) (node (lf 990904631520952460) (lf 8486421110491804434490) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161204) (lf 137999044706330) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715085) (lf 954857688331354156) (lf 104459510726678) (lf 10805715085)) (node (lf 12752191666) (lf 136354743648356) (lf 12752191666) (lf 12752191666)) (node (lf 66526963769417) (lf 8412697192288196706376) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 1130507971483648042) (lf 3293449) (lf 3293449))) (node (node (lf 10404369013426501148682) (lf 1144030862041055243) (lf 1071957877390688292) (lf 10404369013426501148682)) (node (lf 106115691389089) (lf 1117019159478976552) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 9372063005305799114848) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 138004682096720) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3244397) (lf 7453376393276635529224) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 954846691000483864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 954873077803057204) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 134702523645972) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887797105876965343236) (lf 13691347020) (lf 7231862348601457147924) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (node (lf 1695943) (lf 1026922976736215098) (lf 1695943) (lf 1695943)) (node (lf 2056429) (lf 1103490771094913056) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 864793392365174842) (lf 828755800259641370) (lf 14161240211)) (node (lf 105016045559963) (lf 94565113888808) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 9150539935839179931724) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 1103492971191943216) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 1117019160485757030) (lf 891813892429758502) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 837764095804915756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076771388835266596) (lf 1130484879457419272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 666607517010395144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 7010429357724455305228) (lf 4630618117)) (node (lf 1400875) (lf 426024) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 116555346772020) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 137999849668630) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 15436177510) (lf 891794095985967124) (lf 647179)) (node (lf 35737416605737) (lf 126457259802696) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 1130507971080994852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256524826167014998022) (lf 900825487919087680) (lf 738678305724858400) (lf 10256524826167014998022)) (node (lf 1564735) (lf 102261695397928) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 8412697198885266473044) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195173) (lf 16845832280) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 125354526933016) (lf 792726998811541546) (lf 123708011454623)) (node (lf 1613893) (lf 7822338316140471222316) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 138001058430984) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 693629114774667272) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 9060024331) (lf 8781343810401557757964) (lf 73735)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 1144040757645852724) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859763) (lf 134706147213334) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 116557561364520) (lf 882795691481792534) (lf 1433759)) (node (lf 3557187619) (lf 14227947604) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400518164) (lf 1144019866924957760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 138001058676774) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 1008918476045942860) (lf 7231871364596804927524) (lf 88520954912905)) (node (lf 12819325103) (lf 116555346772008) (lf 12819325103) (lf 12819325103)) (node (lf 2089119) (lf 9372062998708729348180) (lf 2089119) (lf 2089119)) (node (lf 3375405) (lf 1103512763743715396) (lf 3375405) (lf 3375405))) (node (node (lf 3422871587) (lf 8264916047727113371672) (lf 909823887658270768) (lf 3422871587)) (node (lf 125908377182403) (lf 8412724198492798189612) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711983305) (lf 1130484879725854732) (lf 16711983305) (lf 16711983305)) (node (lf 3178841) (lf 6494001586253917896712) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 891813890416492552) (lf 286731)) (node (lf 88255274414894044026257412) (lf 8412580072309605793816) (lf 107758045757508) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 102261695397940) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13429720636300764741676) (lf 1103512759985618956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900803498022609030) (lf 1138740) (lf 720657306387398676) (lf 900803498022609030)) (node (lf 8707709976289488486564) (lf 16643981364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097415308) (lf 8265096210403906191418) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056315) (lf 738678307671015456) (lf 2056315) (lf 2056315))) (node (node (lf 11879587985) (lf 1035922481355735084) (lf 5906235414) (lf 11879587985)) (node (lf 12953526425) (lf 139653412798566) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210304249880) (lf 1008916274808094792) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244301) (lf 1103492970789290026) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 119853881704459) (lf 891802891542118436) (lf 837756402512576650)) (node (lf 106115557171377) (lf 864785690750517292) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 1144039658134257764) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 6272523563778688778248) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3342703) (lf 909801897425715208) (lf 1597579)) (node (lf 11745419427) (lf 8486511163792654336024) (lf 11745419427) (lf 11745419427)) (node (lf 48933703852101) (lf 1117002666804314164) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718383) (lf 134700107169812) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552868493) (lf 14228217940) (lf 747678907909849108) (lf 112711552868493)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 1116994970223198266) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 137999447359520) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 981886982677020730) (lf 765696604417376282) (lf 46732801155093)) (node (lf 105015911276699) (lf 116553870114856) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 9371927886321861476428) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 134701986283568) (lf 3293463) (lf 3293463))) (node (node (lf 1302683) (lf 139646433312779) (lf 1071957877524906022) (lf 1302683)) (node (lf 6644342851) (lf 8265006130714777223212) (lf 6644342851) (lf 6644342851)) (node (lf 125909316706469) (lf 1130488177992351752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260741) (lf 738665108095549448) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 666609716033650700) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 13690830888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1026940568519524404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 138000520839190) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 16643981319) (lf 720660604922314774) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 116561923440716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 8412697187890150195264) (lf 14698569923) (lf 14698569923)) (node (lf 1153061709118554302) (lf 1103492970386636836) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1253401) (lf 1035933476740448320) (lf 747685504979615776) (lf 1253401)) (node (lf 69823350956079) (lf 1026926274868150312) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101288607) (lf 8486511196778003169364) (lf 15101288607) (lf 15101288607)) (node (lf 3227943) (lf 1130512370872401982) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454609) (lf 139648178307096) (lf 93464394596394) (lf 123708011454609)) (node (lf 55530505150531) (lf 918828889097732140) (lf 55530505150531) (lf 55530505150531)) (node (lf 15503777959) (lf 1130511267736879112) (lf 15503777959) (lf 15503777959)) (node (lf 3178833) (lf 7231844327605877866504) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 83571943735320) (lf 738667310071709708) (lf 1122439)) (node (lf 11068262641749675245580) (lf 123156845821996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 8486367067296275890234) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 1130493676758532122) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 125351036780555) (lf 909818389160312854) (lf 1187857)) (node (lf 1466515) (lf 125358956118106) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364884) (lf 8486421118188385828936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3285391) (lf 1130512369261789222) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635262088) (lf 112157300195339) (lf 765702102512386084) (lf 828750302635262088)) (node (lf 17114325167) (lf 1026940568519524392) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 9371954915616207143002) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 138001997496390) (lf 3506477) (lf 3506477))) (node (node (lf 15235063971) (lf 9150359763266782461976) (lf 909834889216999492) (lf 15235063971)) (node (lf 117111478853765) (lf 9371954890327439704108) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030211084363) (lf 1103469879031496716) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 747672310303211528) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 1071957875511640072) (lf 548899)) (node (lf 125355869642914) (lf 900803495471939608) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893181639) (lf 954868679756480564) (lf 13893181639) (lf 13893181639)) (node (lf 15906676941) (lf 1130488178797658132) (lf 15906676941) (lf 15906676941))) (node (node (lf 352267) (lf 12483387450) (lf 693635712381304852) (lf 352267)) (node (lf 8707709976289488437388) (lf 112162668904506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 9371900854828492554298) (lf 7449747535) (lf 7449747535)) (node (lf 1007675) (lf 1130494776672829472) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 102263909990452) (lf 6272631660065350516762) (lf 1812111379)) (node (lf 136352328261784) (lf 94561490010152) (lf 136352328261784) (lf 136352328261784)) (node (lf 12765696388745191374874) (lf 9150611991234194735176) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3244303) (lf 134701583630378) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 123152416636939) (lf 7231889380094826070054) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 1008900880973856812) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 137999716098084) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 666607513118081032) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 666609712141336588) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 8486529178191163850776) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 1026932871938015284) (lf 13490512069) (lf 13490512069)) (node (lf 2105583) (lf 1130534358286712852) (lf 2105583) (lf 2105583))) (node (node (lf 7527046280383705464964) (lf 15033171975) (lf 891813891221798932) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 12885770304) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 8265042170506912530496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 1130534359092019232) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235091) (lf 102261695397895) (lf 101165405241370) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 7113965608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 8486529206778466173004) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 134703329247300) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 10200973336) (lf 882796792335859750) (lf 53330676293663)) (node (lf 14161584323) (lf 7527172396562072010796) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1130493675550572552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 882780298318888968) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 765688905285681164) (lf 10000375941)) (node (lf 102815948431523) (lf 15301640232) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300482) (lf 1026943867054456884) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056437) (lf 138001460477974) (lf 2056437) (lf 2056437))) (node (node (lf 1433745) (lf 17046683659) (lf 84668301131798) (lf 1433745)) (node (lf 12953460911) (lf 126457528238156) (lf 12953460911) (lf 12953460911)) (node (lf 51132995625029) (lf 1008911876761583680) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249067201) (lf 134701180977188) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619768329) (lf 954873081225707592) (lf 101165807894560) (lf 18143619768329)) (node (lf 12953575611) (lf 1144024264971190312) (lf 12953575611) (lf 12953575611)) (node (lf 17114603727) (lf 8486529211176512684116) (lf 17114603727) (lf 17114603727)) (node (lf 3408169) (lf 138001460691006) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880453079184) (lf 981868287690604568) (lf 1071957878195994672) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 8265096202707324796972) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1130514566271811592) (lf 1892581) (lf 1892581)) (node (lf 3293521) (lf 720650713075810312) (lf 3293521) (lf 3293521)))) (node (node (node (lf 40134926016521) (lf 954846692946640920) (lf 7453250294686092181516) (lf 40134926016521)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 8043681238323460374586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040053) (lf 1130500273828397082) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 136348502523944) (lf 882798990016725014) (lf 5435957261)) (node (lf 1387172460461703204) (lf 139652607492186) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728711) (lf 8043735289215570313288) (lf 1728711) (lf 1728711)) (node (lf 3350935) (lf 137999850012710) (lf 3350935) (lf 3350935))) (node (node (lf 101165808427144) (lf 1026937269984591883) (lf 7305703376888051138596) (lf 101165808427144)) (node (lf 35738356162593) (lf 1144034160575987752) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 9371981937213971415130) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 134703731048522) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 954846689523826712) (lf 108863999901766) (lf 12013887651)) (node (lf 125908377182341) (lf 9371972904725949218860) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 1103473177566429196) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 7305676339897124077576) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 855758701897170952) (lf 1204357)) (node (lf 125355869642884) (lf 8412634115505134338072) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 1035933474257109044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 1103473178103300116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 13422878792) (lf 6125057704176870785044) (lf 1400971)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (node (lf 12322920481182758551622) (lf 9150566947541339553850) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1007725) (lf 134702523744288) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 126452897726516) (lf 7231871359099246788634) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 981879282806915112) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853147) (lf 1144024264971468872) (lf 14832853147) (lf 14832853147)) (node (lf 3178773) (lf 138001058758704) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 1035953267681312868) (lf 7231916401692590342182) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 1116987273641361452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604257418382426180) (lf 138004682154094) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408193) (lf 6493920521460625080328) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 6124985642184786214924) (lf 2483101701)) (node (lf 1333091880732508196) (lf 9371981900930087698456) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 110514207752328) (lf 1144026463994478644) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753462198448) (lf 137999446966294) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 253969) (lf 15301640199) (lf 7305793440084505690132) (lf 253969)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 8412634137495366893632) (lf 6107586579) (lf 6107586579)) (node (lf 1810621) (lf 1103478676735262756) (lf 1810621) (lf 1810621))) (node (node (lf 954846693886673028) (lf 1116994971498381370) (lf 6493992592248802672672) (lf 954846693886673028)) (node (lf 12953559227) (lf 918836583665713192) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 9371981929517390020684) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 138002266783818) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884619280) (lf 112160387203096) (lf 91265371340838) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 8412616112101741101100) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 1130496974085505032) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162443) (lf 74772696449032) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 6272586616372495335436) (lf 13221666949)) (node (lf 837765199679471754) (lf 17046683688) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981896882577490058) (lf 1035953265466703924) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 16442327062) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 105562176487464) (lf 87966836064278) (lf 1695883)) (node (lf 12953460881) (lf 119860995244116) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632900) (lf 1035933474525855808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105569) (lf 1103478676869480486) (lf 2105569) (lf 2105569))) (node (node (lf 48930482233365) (lf 109960491778120) (lf 891800692518862880) (lf 48930482233365)) (node (lf 12953575583) (lf 1117004865827602472) (lf 12953575583) (lf 12953575583)) (node (lf 1794207) (lf 1035944469642133588) (lf 1794207) (lf 1794207)) (node (lf 3195179) (lf 1103492972534120516) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 6862963498122637312024) (lf 882802289357127728) (lf 2617548835)) (node (lf 117111478853827) (lf 8265123224305089069100) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892553) (lf 137997836812296) (lf 1892553) (lf 1892553)) (node (lf 3424597) (lf 7231862342004387381256) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605864921497911300) (lf 1116976279532273688) (lf 792710506137124876) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 13422362676) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 9150485882748046737466) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1103489671180615706) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 900814492802809900) (lf 909823886718533654) (lf 3288604689)) (node (lf 12819308723) (lf 136354475212896) (lf 12819308723) (lf 12819308723)) (node (lf 53332287332377) (lf 954873079279550536) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 1130534359494672422) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 116555346771979) (lf 882806693040783396) (lf 50031738740763)) (node (lf 175926222913568) (lf 1117015860944044072) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589652128) (lf 1035951066711900256) (lf 140752589652128) (lf 140752589652128)) (node (lf 3375413) (lf 1130534361910591562) (lf 3375413) (lf 3375413))) (node (node (lf 29139809902627) (lf 1035911484024455192) (lf 882809985938522174) (lf 29139809902627)) (node (lf 8412670170696942895236) (lf 1144008871808679980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176132714901618730) (lf 1130507969470382092) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408225) (lf 8781415865796572561416) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p40113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c75b4f4b8dde3b6c77f81df25d6026c0c986ab0d4e1a74161828f0572097c01893011d1a025497e92f501fe3adc37c8f4aa5fb1a7415c92eb0136097c01392cf092206c407652f5853a4bbe03592e5a5ca033a377c1b10ddd4b1697a874a8ddf4bac0c982831e664bf46f186ef04764adc77f46efa5de053c96e8e8d25fa378c03386ef0dce1c9c73492c51c6f06840a246efa5de053c975819305063ccc97e8de301f6019c3778eb704fa3c7414d82610d3a1a6433186ff0ee601ec165803d06ea38dc1b98169264f0af418452ef8dde3adc96781d10dde4bba97ec6ef1d6e4bac02c92471e951bbe975819305063ccc34d869925b203fc37780e301d60af477f806b25fa378c993814f1cd24b140a287270dce1cfc0df856b0ad14bf637782bd1dfe4bac0c982831e6608ec13e8f1d03ca0a6c97e8e68a64f4bac02c92cf010d4c96165926f04494c8e423874a8ddf06cc975819305063ccc13e8f1d00b24b3c35586a50d3a1a641b983a7061e1bbc6f1932180de021a98fc8490e714bae0c9931b05661a7434c92eb263b06c41b952eb83264bac98dc6ab0d4e1a741498297013e0ae498c52cf83261aac353869d0d32034406a80d706e60b649678293052e4c660f5825ea59f064c34e80d50d32035c1b982d91e660dd406c80d104c21aac352869b015e041c082845d1f0e3adc1d38de31efe4b64181806701323bfc14e823b259d4c5e42387b2a62b1bb43db840aa6271ce4988c8490e294c3e0d4869d0d320acc986c38906e5064e0c98f4aa6171cfc0df52e5a5ca1c6a963c6ab0d4a1a7434c92c6a6074b4439f52ff8cc601c418441938d3a1a6497f86f903263ccc1c2837325f7035417046f98d3a1a640d4838706e5064e9748f1d0df2098c76d82651c22016404d829b0d3a1a6c75b92d92606378c05980d503260c0c7468e691dfe04640f292fa8ddf06c4377530982324c1e0678717260b1bb439581468ddf0a6c34e869906e60c0c1ba8e691dfe055c377530380b2026c08280b2a60306b495e52ff8df24ba478e80d701ba0acc799826304ca3b6c708877980b202ca377c23b01fe4b640de87450dde1de416852fd80d608943a586e70dfe03ec96c92fb02ae001403d52fb80d6055c11d8145044a1cb6396882b0ea14be60a2807b25ef1c9c97ac8470dfd4bce3a092f190921c8237cd2f11e960e147998a450df2085c76d823706063bfa978c1b10d3a1a641b98a450df20af41598eff1e6608dc10b8edaa5df3adc1c38f4aa5db216c41952eb870a3d2a974c69d043f027c10f52e782023e1a962c11302324b12972c22525c71bcc3a952e1909e207a96fc753019e1bcc38d421f8572096a10bc2170042087a96ec69d0d364b6e04e8192a5b3067473452d783ca089296ac2cb25a7033c3b992d1908e1c4a967c69b02060b2c3b986e70e26033c249849525954b3602b80b2a5973dd493a8f7ea59301bc04652c781ae04341d38372a43f19f43638d9fa43e1a1237ccd9f0bc61be45fe4bf9804600d410a46f99b3e17947c48699178630042eb8bf90d021624963885f0df220642df84291f0d4b1e34c8c010d1e0d1c36352c5a57a3a32961c68125831b1c37ec8590dfa212e42586a2a57f042c04352bd8d3a1a6c95dc09d032d367e1a38d9f0d1e488434c8a78a44319f491052b9894e107a95bc3031e954ad634e8699058218cc07483728d9f1b4c31486cea5670c3c1768306a56319ec1f4854509d94a6694c878a83e707cc0fa866a8d1313843f186890df71bec42152af878e123a956c67f0d094aae33e929ca55320ec3c0c84f0f014a9e41e86f90f420dea94fc2c306f515d63518575253e2132346c6770dba0c4434652a583de00da951c6fd0f394a860dc837ca53f213c3ff529d8d221b223c1c78306fa1be43d0529b90b24a6642d877ea52f0be4929c6a324a61e0a94ac6130d811f7e41f87dea5271a6436747338df61cca948c05d04311fbe42d87eea51f043c170528d8d3a0cdc19c82f104b14a2e941866aa51320fc3c1528785be0b5c07652858c6a1b02941c0310066165a940c1f90576096293fc2b704b149f62a2861707e21212400c571107a20fc400527b803e00cc1fd527983da07ac936527780de04340435235877648d293ac0a109420eec2305273827600c410d5271859a49be3a588470ee50cee34e8341067549b634e833aa4d71a6436b926986861b02933c0d901d2074a932c06f0216059c04440018012001400084950852102c0a392638f724986415872ca4bf01cc250925d883e496e2e3866a9257027c19d892aa4b3037c0728036a4af19c42d492558d462034929c83f10a107be0f681ef0cd54946050924f89461182926c4ab01d9492e2a1848aa493124c25a5247821601bc0b68086a48b05a40a152438a86123a0edc0d301c2075a0eac1db01aa0752920c6770d1948fe07381d6a47b01bc086808aa47701bc21e808aa47312c43d99237908e1f3a91ac0a109421162919c1ab03a2074c371857b0d8148c6351837b109a213c3cf522f8a621a5422186050a2a1a8c3f7885b109548b615d825aa45719bc34385a1245320ec405c84f1015489e13886a30eda20c442952258a861b02911c6950a62110c28d52218d0e1b1c90fc839243b216c42c521b824e064290cc66f0a0e1a2a90bc4c5098e00da342c66f0d09) (ReplayFast.packedGroup 6 0x21c06b808d0c7d2826393878b1c2e28246d7806f00a24afa504ca011cee1e2c70b8a5b0d52195c330823d047639e47378e7100ba07a410d85b309da4912393c78b1c2e1c9c0b48e788e4f296c3c58e171402053c73b8e3b26c201a40a58727108e1bfc5048daf047a08ec7378e7100ba07a4745821b274616cc0208e80941305ac73c4a018f16385c354869b0cc61a643528661140201bc028810d0116021c0b58167060e335c1af84f9082e4e0a500cdaf19464a8c651878b1b2a198c34c869d1c760c1c1878311072a39ac0ab8a431412290450082e505f21e243d3884527114e7616d8214a7331f643cd8710a72b1a6434e939c99473a2c66b93a11945335e34c869d05664c72651ce8b1cfa328c9b5806705624e549d2939900fa056c71d4ca39d161aa434c86a50d3a043c7438e6b0afe15bc6518d85069a335a9ccc703106e1f4c31c8e871d1a125c25b856b0ade39ac0d581d6a72b00ec01f8ded1cde4e16084828305c11e2e52d812b2732053c73c878b02da38ec6d78e8b00d200f49ca8e7d034a4e1439388470dfe4e8403e93a581fa3a1a9d1c0fb00fa4e8621a8e86a72b0c0c98793948f174e8473c9399061e1a3c34c869d151a2adc5898aa305ca0d343c553a19cd64e6473c830f14b61a3c34e8a8d156e2a8c1bb8e431cfa08dc1818e70a73f026c08482830ef14e6e41e87a0a7334e6c9cc539d948628241a68a10a73704ac35486570cc213bc9c85399940238ec0aa8e8aa72f07c415b825ea72b39c411d8e76a7272a349c8c9cb025e2b9a378c7fb0de14e3e343938d8d4620ec427884ca56f1e143acc8310eb13ad606792b700f938fe75a8e3f02c636aa75ac15b02b236ca732ce651d6a055c6ef46898cde12f4282852f0d111bee37d87e2a7170b0499e53898cfa1a1a9c1c57f0ad11fc642787f0907b20fc41e471b8e36033a3eec84f0fb94dd633a82e505f14dae331830ca5470e1473c478b86420dec951878aa6a30b9417b53019ea2126c7ac485990b6216495547218e42212438052f59cea17d47424447888e4e0a963c0d502164b1a223c4470cc60c2416086990b9a4bae25586329c430a6c14e8edc9c3b12ac2b444478586111c99e82c11c3a1be471083031c8e3a5c0468dbb02ae26d2046c0510119388616086f90606391c74b938b1c413a4e08292ea9c3b0b0c99e83470626187470e4447868e4e0c30e844706263872721c67526d53876347869914c229e453b86752441111e223938305821be4161808d00a2014c74989b526ea38740a88e42811b01bc34c8087011a03642ef8632888f4e249c182c10df24ba49b28447003e4c04997935125ea4b5411d93771b6636ac02e8da7271705444da5351a7060b0434c869d26a1111e9c182c10d321a74223935183620c3c1b94447a5d2111c980932f27060b0437c936527124bd496a823b1b6636ac4da81591bbd4cd634c863309224cd297acdbf1d36392c11d815713a14b56160829d00d61a640f292f5092218cc2dc92712689111e0d88033005600c49c182c10df24d949c4829d044201ac974869b0d321a741b98375042a4ddc58f8b2711b64b5424884470c6611842dc93511e214e269c182c10df21a6c34e819925b64d829b5c2e526d54d869b08e3b033638fa9c3ce9b033a392a9c2c1450232045470b538385864cf29afc24d019e4c443af475d908e1d7275ecebd26be37ea9c0c69b1e2249d4786532b80d60a84995537f813e0ae434e825f03ba4bd29bec1e50b7608b29bdc8370e9d4de608c86eca6ef08dc11d8db69d7b09ac1328ebc9d27013c029931b1be23a4c1359375846e29129b9c74326e320dc381536f8d36375c93a8dd2a6bb01ac11d935ca6db01a40a346ed80d21bb29b5c2f725320c829b4c85b0f154d9e34d92751edd4d9607f80fb1b654d8e33a82f725521a1a9b0c19d034239aa9afc2631be949960289264a6bb00f403d535b8cc61be418453599de616ec7b5470d90921c32969d2d305991bf634d8e711d0a16ec93a8e828d931bf436453578cde1bf495552ed8b4219549768808a6ab21243af535380d64d129a8cef31bae4d1407d9270a69f1c4c423870aa5d7026c97546e780761bcc03f82270dfe005c37387b308194cce24d849d1ed51bde3de80cf0dee1c72379c74b0ea61b9c37986ff0f764cca9a6c717019d4cce999807ea69720dc3db53498ea61fec3dd534780d601b4777534583ca089a9a1c5bb0762104a9a0c03104bd4cfe03d800502894cf635386a50c7d4cee4248774a66f4cdc0675339906e1caa99bc72b106e1c5a376c0cf0e2e1bb4395814ca66b033c38d82cf0ef71bcc3bd533380121032998c5f51cb94cbe04a80971ce94cb608180fb1bb54b3604d92cca613211c39352eb809e02ca96cc06926114b46034803f01f2055c03d92cf819e4ade96886fe8e7b20ac39e4193a56e064a377c5b90825064e3778edb25d64b3c3308eff032608e46f1806f009e022c7a5c43b09f1064e3778edb1dfe077c035819304c21aac353869d0d323d2c05f80c903324b6475b930f1e660a3c15c837325ff0dd499252fda4de0b2a7a5c6ef1db63bfc0ef806b25d6026c96781930d3a1a647a58f33056609ec78e809705464bf40d88373070a08943a7883725fe1c5c0768491019d4cae067871726531bb43a792d6a5fb3d2c799930f25cf)) (q (ReplayFast.packedGroup 6 0x254a139429a6f2392aa13c6990576172c319542580ce1a747778f0d1e4a027c15d825f0476077411354238d3212ac03393310762104c20585b9085a18cc15d8f18a84317542dd8caaa75b0abc9d6541f84a2004c0c1541d84c20974a0dc1dd044950661818f429d5f4c3c75754179e9e0dcc1c28f3aa82b396c34c869d28233ba4a088372a8270ed4084848ea7ab4f542305411870a3b9a7acc1931eb1503e0338eff1eea3ccc7b4823b0082109c03f540d807602a2a05c2b10c7d5026157863ea80f0c0c79f526f847649ba9fec49300ce0ec49fe540180ce4ff6215840ca4df49bc96b5305a60a033a9fac8470f9e12ca972c23b25c94fa621584271ec54f8e00a840aa7ab00a407653bd84c6111a9dbc69d013e0aec12f80350d361294230533180ce1a747888f79013e282415d80fd04be10ac77981eb05523b440678239007e4c1638b937100fd396e0d58e5a9d6f4f0c7b74e5ba76e4fa40d780e901ce1a6c9de8e5b1d0649d49e194009cb706ac72d4ea9863a062272dd331277a06bc9f493a3265e066407480e700ce1a6c34c869d03624fe49ea8e5b24ea4f8c9fa873910921c54067930526020c746508c9d1d52188475b53f5830a061c08c831d1cad4f8e07380e927d24ef40d893f9035e4e8c997819900ce4f8c9fa80cea7ab039c07493e92786396a9ddc3031e094e569d18f048e3b1c74067533183564ef49f4819901d2039c34d81b127f24cc49fd8e5b24ea4f0c980831d260a3aa49dd53059cd2126c72e4ea980ce4f5272dc1b1277a06bc9f493a3265e06640338ea91cb64e5408c815726094fee9d18f0d27864f8a9fcd3f9054a0a9c7a793c31eb14fe69d18f071e1a4f0c9e0533183624ef40d793e927464cbc0cc80e901ce019c34d80cf0e2a212439c875f272a49d49e193f527f2060c009811904a24cc473453f9a7ea1c5c41b872b036206640c0831d280e3a8a9fac717106e1cac9f493a327f14e5672d8f0d1e9e04649ca53bba7763ada9f1d38109363c729dfd3c128154b2e34d92caa77b06bc9f493a3265e066403393bd27fa4f8c7468e75277e0a9c06753e3a7f64fd40cc806703624f8c9ea8e56a7f74fd49fe93bd035e4fa49d1932f0332019ca04940d27ea06bc9f493a3265e066438a88490e72061408c93fb1cad50269fa93fd277a06bc9f493a3265e066403381812812503606781b128173c1c1538f58a8134fd40cc8717106e1cac0d893e3280f501472b53f5a7d24ef40d793a3265e4ff40cc80672782033c9df81ab27e94efe9fe93bd27d206bc07480e701c2036c34d940108c24efc1da8e80a7eb06bc9f493a3265e4ff40cc8067277a4f040678717106e1cac9fc81af27d24e8c99793fd0332019c9de93c1019e1c54424875f0e720c740c18013049609849fa53f9a7f23a6aa02c06702ae051aa01c5d704354fd60d793e927464cbc9fe819900ce4ef49e080cf0e3220ac3cb93f501aa039c170837506a54e2e125938b06a550069f493a3035e4ffe04692f51d19113e2fa844ea7f306bc9f493a31cea066403393f91c954f0615293c0a77f1c5c41b87b7075200d40338427277e10329fed3bd27d24e8c0d7819900ce12747468f1d03263d640d5831d1d6e4f5473453fb8606394a9e1c69927851126152831d002a005c0c4844904a14f560ab93d4a77706ac9dd53f982ae4912999d3331eea12647bf53f78e26033a9fad33d277b4ef49f453f3a78a0a7c78353f1a65e39d40f292dea7df172c79253eda7da0aac1568ee8a7db3bfc1548f58a7d7098416652dfa5be089a9f4c66303620c329ddc69b093612749dd53e7a4de08aa9f2c5f51e0d1de61318dff0ef23b1a937d26f05a14f8e0d581b11d454f8642793df906a19529eec34706194f6e0338239007e01ea9ecc31d06a54f5e9b88776a7ab046404a93d0a7a74b3c04053d183064c16982873aa79f02946fc53cd807602929e5c15701f208ec14e92f8a79316e431953c79e3a399476d53c5854a0a6c79053c38ba618ca9e0c2ad1e394efe2dc8234a77b03a40738699267f173431952f980ce4cfc3fd8753044a004c00392f8a67f019c383872f267d4eee75592751d514ee6033815702954ede07c80fd1d5d4c0e067930303814e2e1ba8f4784c20b8278fd3390e7538fe9c5823b1c7e3c7c3318f471d424c3c18253118032033c98886e8a76b1fec3b14f4782c63d1a98cc09f263138fe341938b276a01d471f4e6583d639929dac23b029e4e9c0a793b31e420e1c18b53b3868e4daa3d6c8370f594e2e773938b26d54ec60f58292a717391c0ab8e97261e4e2c37c53af8f361ef29d6c09b0d3a09ec12d53ab88c602d29a7d34f019d4ea638a80cea6270c740679313030548de067923709614e9e1ca8316a46f48dc38953a59e020c7479053a3813e28229d0c10905c1399634e809f04ee09720ded373037938fe71f8e648f17055c3c5539782d20c5a9cac31d03054e2603380f1014a01f495fd3710e1d491608c81449c2f0c741254d95812e092a66bc66f2711328e163837e94870d341bd4a41855e097a504c69d272d023604681af25ba0232500c85d0f1b213c3c6478b80ce03e40ce81bd028a1c9e99c8742811b296c35586a5140239dc3938a091cd602346d7823b1cf239c41818e7d074638ec0ab9394811b1c9c500878b1c2e1a94353806f00a2) (q (ReplayFast.packedGroup 6 0x5fc0678717106e1edc21583b1081531ee0a3874b094603ac72d86990d3a31ec6438f5106e60e1479f4c878956129c32f85d5028e3d640758e5b0d321a742fa8cab0b76504263dc14709563d643a582a7092203ac04a806702fe033c38b88370e9e4df4a0a474b89561a94353863f028e1d2c9d193bb1e0d1d2e0a384ab1eb2128c253849101d6037c04a8e5b00ce197c2ea874b1bea321c63d93ad1e0e3b7498782ab26864e1c37b4c7b828e37fc63d930f033637c2643c6a90d4e028c234848b190d37d634c869d1e223d4412d82db06e5321e34c869d1912323430f8c868e97051c24880eb012a396c34c869d02fe37d43a58c7b275a3c1c1b983851e0931ee0a384ab1eb212446fd8c7b1bf137d60a384ab1eb2128c2488f111de631ee1558df48e9700ec1d88469014e1c3c41b87b71c09051e72d814701de03ec07880fd1e5a382c04d874b18f64d9c9d94c7b894e3dba3a5c14701e203f4705809b01f63cb47b9831d01de396c03a869b0cbe1a742028eed26ce18e43a58f870baa117477b847f0b764fa421f8c7aa6cf01c415880ec9ddb128c776474b8c723de47c385f50e953dce70593ad1e293bb60a380fd01e203ec06080671c9e3de47968e0b07624eb478a831d0bea1dcc42487b508161a7403b8b468ee71ce43af8eec8e97101432f869d28423bda0a3c1470882128c7b9874b0ee64d9c7aec699092e50bc965477381421a6c2518461076a49d47ae86991cb615a42b5845d08c63bbc3b986391e4a4d9c11d804100ce10c403f8703106e1f4c25c47738d3649d422092cb092e3dba3a5cf730d32051c2518773093a12547c3942f01421a6c2518461076a18e415280671dee3cb47b1823b0082109c03f86ff108e1d2c96b5373886212c27bec0a10d3611841da802908ba1a9c15880ed0212490a7b9c14701421a6c2518461076a49d434c8e5b0ad2117423183a90ee60a9404a81a300ce033c38988470f9e1c5c41b87b71efa15ac9b38f73086a12c27bec06727d2102a0a3c773063a068c04a8067028e39747be811902b64f42723c2bf2785051e0a3942d0922126c24993b31f0e0afc34c86330b963dba2ded3730381051e3b982a50346025403380cf0e2a1c5c42488370e721d7c39585bd1dda397408c814702b63df22dec5bd0ee60a9404a81a300ce033c38b88370e56207c7c493c71c8e3e0c72e53c78d3250ba7c4c0671cd204640a3815b1f11391e34d86991cb6207c2b4856b0ee60a9404a81a300ce033c38b88370e561c54424875f0e26211c3e7831d1c8e079412884431f064924730538180ce16e496f823b27dd3e0e0d1809526f1207e25384ab1ee916f63b982a5012a068c03380cf0e2e20dc3db871510921d7c39c831d0b7a3bb4798881f08153cc62168f7c903f1ce404a881e9ddb0c7415281a3012a17d4a0f481f802a060a2dec6990b7a207c7bf84ab285d207e3b982a5012a068c03380cf0e2e20dc3db871510921d7c39c84491dda0afc79845bda7021dcc15280950346019c0678717106e1d3c38a88490ebe0c7434786990d3a3e0c7798f2903ca08ec128824b268a181c2c485f90b7a207c427885d0d8a2d2a7c1c773054a02540d18067019e1c5c41b87b70e2a21243af873908923814205842d1f053bb63b982a5012a068c03380cf0e2e20dc3db871510921d7c39c84491c0a3bb29c0d3810c723dfa9c0c773054a02540d18067019e1c5c41b87b70e2a21243af87390892381477682b51e634f1c2054eed80ce1a64727840b082610b42dc86331f11393e2558f869c0b019c7274773834602543b984411c0a3bb49db8f312596125c9b34f31893a12547c34eed88824e0424a8f149c0b1a6c25180a108c20ed41d4803524ea0d1c033869d1e6228249db825f27da0abc06787130e2e211c41b86ff0f6e503c7768e051ddd3bb6033840b0826109c2dd8eec9e631a6c34c8e5b094615a42b580a108c20ed41d4845d08c611049c08f0b1e62109c3d988470f9e12c478a4773a8461dcc24b849b1ef11dcea1182ad0346025403380cf0e2e20dc395877327463c667258119028e056c78c53cda7460ec4798c067081610b478c4e4f8856102a3b9d423055a068ca148df503460ab404a8067019e1c5c41b872b0ee6391e0338e470232051c0ad8efa8ee7027c1568067019e1c5c41b872b0e26211c3b9869d1c9e08ec79893eb04b93cc638b88370e9e019ca0d4e4f80ce3cc4727815b0295381604f8717106e1d3c38988470ee60ab4033869d1e4a08eca0e82ad059937d604f809500ce033c72d869d055e39949d6825b04be098401381dd1bea3814766c6a90d361a6435284a70ad203b4087857e9c0b1c4c423870b012a3b34702803f014937d604a8067019e1c4c423870b1bea00fc9e780670b7608e496f4df58e26211c3858095279a37d2a14c2ad012a068ca14534380ce4d0aa11d4231efe50cc2498f86a8673c7404f8a09068e4fb40d1809526f239a29e3c42d1f113bfe38b88370e9e3c7404f8a091dfe0d1c9f68067278e08e40ef8224a8471a642559423285f0afc99f54238956068c31c942b284650bca138edd1e323c04725815b286308ec97c542fa85a3dac2498f6ea85b126424a8f78a8570a7c1548ee0a84718e425581a3012a019c34c80cf0e2e20dc3db874f284650ac786942505764f22a15c4ab0346) (ReplayFast.packedGroup 6 0x391c7be8f6a8893112422b81a31be9115e2248eff2832112477f93a3028e019c04a8f531e623c52224c4490346068463d930f1cad11262248e5b0d521a6c34c86a508ae4c3c9c1445788923bfc1588071028e025472d80670d36115c9fc80cf0e2e20dc39593c70f823d647a792751d9a26447a847c185624e8c03881471cb61a6c34c869d0ad23e247be87c1063a327449785f51d9a3daa3e0c0671e31115e2248eff2746051c04a8e5b00ce1a6c34c842b0c724efc067871510921f0422b8f071eb2113c2b48f7d1ea1115e38b88370f6e1c5442487391dfe051c04a8e5b00ce1a6c34c85691efa102c79f80151d51112677f93a308924c3c1818c7b08ae3cec0c9809500ce3c1415380cf0e2e20dc3958e53248a055c7504f3b89523cea22bc449261e31ec04a8067085612ac0c984a308ae0a9c0678717106e1edc3958f62889f0ec42274f63881600541d8814d1cb9115e77f83032729112622b844903463d8a224c45708923d8e2538f4e88933bfc9d184ab277e025403380cf08ae051c34d86990d3a11247b1831d193a32842fa861f1936173c2518f6a9ec7129c786445788ae3d0e0d181a11cad115e77f93a309564efc0a3809500ce033c38a88490f823d0c7ac84a31ea20ec422b4f439dfe4e8c25593bf012a019c067871910561e5c38a88490ebe1ce406c82b1028e3d0c18e818900264e2a7a1c4a31e7f1c5c41b87b727464f347884f31863a0a94067871510921ce40c341818e2e20dc3db871510921ce49fe940103023d4277fce5b0cc61a6434e936b05660dcc1c283089df7396c34c82b30d3a0dcc1c2930f1d413bce15192d693231a6c04f93e513213bb63da8eaf90921f0274bc09f055e03b2702c0a108b937e69f181889be30abc34e809f04b631f616e80ec88af113c2258f0708d24eb46ff44498e2a21243af8739034602549658eff08921c5442487c10922036406f8147012a4b2c225846308ca11a47b48e1100b602d2207c0670e2a1c5c42488370e721edc20581818346051c04a80150762062418e9330828f051c0c080f901f603f47a98eaf1e59060634c8181081e115c6f882bd267e4cf222bc4570d361a6472d81810ad2051c63e440f88ae103c6fc8e971c0a025434d8ef71e5a3dbc730823b24ea06847bc849b26564dfc78a4e059d2e396c0c08e049d2f37e430e840f028e1a6c7a78e9724ea4c026fcc457081e06040a38f590c7237c477b8f2d053a1ef26f8c1471ea6115e0c08457278e4cf40c0869b0d32396c2b484570d521a941588df9028e06042078457278e3d6424b93f91be1115e72d8181028e1a9435384571eb2125c74b8e050c7d3a5e9f68df09c0b1a6c34c85690d521a946fcd30f0afd37c60a3809500ce395c7ab81190342056c9834457881e060434c863908ae0a6431985cb27de0a747774457828e060431c840f0d361ef47a7845724ea124c7a847bd9cb6019c34c869d05820dcc31983750b72172c9f78eef04764f9a22bc147012a019c7748f210476395c7ab81a102b610d49e9440f8302115c20793c726791df6004840a881f115c99e8df108ae1a6c0c08df90f7a126420784271e62028423083b51ec5103e0c084571be2051c7028df91cb6019c34c869d0c6616e47a98ef71e5a3a5c1b9823b081e0dd43be4df99dee0a7479647bd9be2115c34c8e5b0302051c033869d1bf210b47ab82c106e618cc1ba85b91d2e3bdc796841304761df63de82d10f361df274bc3a9076232ac7bc4df99be2115c0c0809500ce37e406787130e2e211c41b86ff0f6e102c1d48009076232ac03f8f2904763bca6fcc14702fe3cb46fc8e0585823d4a6fcc6990d3a18cc2ef8b3d04763bda6f8c4570d361a6472d81810ad215ac0a3933d0f6710ac24a80670f660b043a5840b07520ec46558f5088af1a6c34c8e5b030215a40a3845718fb37c43c54c7b82f64d823c5c6a90d4a15fa22bc4570562396c34d8699030215a47be93a30ad6051c04a8067092a10ac3d98f590f163d44788930f054e3aac0cd93791cb91e2e03381810d361a6472d85690ad610ac24a878a8f67125434c86330b7231ea22bc181028e025403386391eb2127422b8c7d0f661edc41b8717019e37d60cd8df11d5e3a8a6f8d30f1ea51ece24e840500ce1ecc1d483b119564d64798841099571a6c643c0a108c131f61558ef68f671274033840b082610b42dd8efa88af051c0c086391eb2127434d86991cb615a42b5809500ce10ac3d9845718fa16ec6438ee9054e4c3c067819b1d2d31f603381810d361a6472d85690ad6051c31c8f59085631f2643c4050d361a749ac85bb0142118476e8035148131f624e8c7b8e96104222bc49d080a1a6c3898717108e20dc3e787b70962102c20884630752115c9ac47b38856051c0c086391eb2127434d86991cb615a42b580670f170ec4205874b8f66211c3e784b683031a9435384ab0c7e396c34c80eb0d3a051c253941709561a94353863f1cb61a64075869d028e06047a98373070a3d0a0c0c4ab0d4a1a9c31f8147094631ec0c094071ea106060c08c7b028e12ac7ac874b054e10ac24880eb01ca025403383b10bea1e2c11a81dd04a24c543b0478b8d3a10ac2ef8c7c8303128c07581471cb61a6434e8181190e3d441b9930f06ea3aac3c58e5c990f124404a814709563d643a582a700ce)))) (q (q (ReplayFast.packedGroup 6 0x39da373c6f71dfe033473b8e851ce21b9c2498e868dcf08ec0668e850132023403380cf26fe1c5c9948e74811b033404686f71cf91a3e99e845d894a4f1a046c69b011a49d420741978d3649d40668e5b00ce12949db8cab00660ed495e8e811cee3a0c738932f0082109c07d823b00fe1bfc4238713019e1254743408d811a4cf40668e5b0956065c347808d1cb64b74a1580cd1cee39c407d823b1c763a2c0d2815b25f1065e72d92dd032d103e33084f8832f12ac0668e850762126404680cd1cee03ec745869b0d32396c2b4856b019a019c216840b0e963a1a0c0d3c527e63c02046c0cd011a396c34d869d0c72103c73e8f59013a065c01981810bea493c7a84181881e06041578f06881f18e472d86a90d361a9c20786e727464b7422480a108ba1184a0993668dcf103c0668e5b0d361a74373872b014249d42308e830066065a395c6e70c72103c72d92dd019a396c741844900e637c2373c63927da103c0668e5b00ce1a6c34e86e708820284230803500660ea495e8e8d1ce21bf424e84130f761fec3a98a41019a019c9be8e748dcf396c31c93ed25ba1b9a37bce5b25b91b9e2029333019a019c7468e711d0a11242dd83b11cca104c73787bb03be08e43fd8753044d112606693fe881f103c07580df019a023472d869b0d3a393c2518e871ef2065c2fa803104be3c52207c40f01d6039406f80cd011a396c40f8ecd094611242fa8f6a881f03ac07280df0c7203340468e5b0d361a7437381970062047c12f93c126d608d42dc84a30dee10ac07e849101d6037c033811b081e39747168097007a054c75a46f7834a39a472e85f51c951b9e066808d1d1a1b9c9d186f68dcf033474682ad085603f4248808d1ce216ec37386f789464bd2373c0cd00ce39949d68e6f1bda08e4373468f9c8e4b7474145f7819a396c07e92dd1d0d168e98b86fe8303033472d869b0d3a39f4783809d030111260668e5b0d361a7474181811e19103e0668e5b0d361a747428f1103034d040cb4147819e4fd4389411b80ce026437b93fc819b033407d80fd1e5a046c06680f91df5046e72d8147019a03ec07880fd02361a6c32f86990d3a3cb47a98f871ee60c7464e8ca10bea187c7bc8c9b24ea128c39585d48237033407e80f101f603bc0a38e5b0d361a747968f531c163dcc15a831d013624b492640cd881e1124066811b0b46060424880cb028e025434d869d1e5a4f1c77b823b25aa2d0c1248b728303060479645a3881e046c2488663278e0c3208dc44902364cf20c4c067047626420c0cf150572062208dc11b019a060414d80951cc204640d086ec88af1a74133c2c106e60dd4033926e83030604160811b019a062672d86990d3a0dcc1ba80671e2a027c50492e904be3bdc13081dd04760a749924181881e0334133809500ce046c224818127464fcc067871510921d7c39c84571ea603340a380950d361a7418e892f0312004c08b824b04c209941318e311c163b549e3805d01b202ca22bd3a31e2906060c0840f88924cf2133c1a31ea506060c0811b019a051c34d869d1dee099c7a941818236033434e8ef71e2a3d4c154809f0576097c0d181dd0301046e06684491e5903362248663023612440668495092e124c9658f5d0f7a0c32133c23b08ad046e22486a50d4e046c31f4181812a019c972411b8302046c13393c706063cea133c44904ce12ac3de8e21053a509c77742679e4a12a4a138e470f7a1f04780411b8236047625593c682373d0c0c0840f0956112404a80670d32046c7a78ee9284e08ec14e8f0703ca4e0431980dd01ae4b4c13082650ef1046e0c0840f0c3a11240a3809500ce1a6c34786990d3a0a7c06787130e2a211c42486ff0e721d7c2fb831d193a32846fc81890862004c08e811b0496099c131874f1936162434085bf102a205c42d884f101220d42d186551932365c2d98d9a8e9f172c9c08eee8bef112404a80670302103c14f80cf0e2e20dc3a784ab0bee3c3472980730b961084218841f07663c2a2fbc6990576509c31985b92849103e30e8449028e0254033869b0d1e1a6434e8f211e4a36640d192750952509c7948e471e024e94770942b03ca32746509381019e17dc64d87150d0221242df8739102e0624427811d02364f7a0c0c4490d4a1a9c31f8df50856051c34d868f0d3218740c08347058218cc2ef85d70bba34346838d0b0ce248820c0cdf5278e396c34d86990302068c2b4856b0f6506062158449012a019c0c093c5019e1c4c38a8717108e212441b86ff0e721edc2078df9063a3ba411d877d00fd37e60a3809500ce1a6c34e8c770312001403f807d0bd238fc64f440f812a019c22493c5019e1c5c41b87b70e2a212439c8247028e4e946fc41818892103c0c0942b053a3ba20c0c40f1bea10ac04a80670d32033c72993b705764f240c04e53812a019c0678717106e1d3c38988470dfe3b7411d807f000e0892207c4491e423c049db840e9beb112435286a718f712ac31f499181d6037c34e825f04b6077413093248f830a8c7704457863a2d0a207c42b08920254033942b081e033a224ce5b1dfe01c415884490922115c3e093fb1d6e26447ac849b0e5526460a38e5b0d361a7418e8f6f125e3b323e0c45709221264395c69b0d323de47be856888af124434d8699092a125c24992cb0ad2) (q (ReplayFast.packedGroup 6 0xcf219cc69d06710cd634e83349b37027490d4191813a06420c7c09d031d065604e819488af110422b4181813e06026ccc08d26dd365e029923c948302346f14a09811a377a4c8c08d1bb524de0468dd6925b02346e948f3811a373a41ac08d1b8520a60468dbe903f02346dd4817811a36da3e3c08d1b651f060468daa8f7b02346d347b7811a368a3d9c08d1b5d1e660468dca8f2f1b5436047958c2e1b020dec1bd00f51de604a811703051c0e38188370eee0b423b6c78510621db23b9c0fb26b91d7e1a1828e8ea7186c147474ba6761d7a39bc61b09091c660d1806b24891c5e02b813a8e2b15a426485288de31fec3cc43a58d621afc1cf439d874a1acc1ce44578cc6115c18446ef8f361f1a347c05324ed115e04382b30d321a741c2931c8893211c39b424f80321bc43a94087810e06bc96e8086828b04540a88144849700cc20041818d3a2902067c08d1b8d03360d792dc810f4dac9d180cd1d0a4ffc3a58e8300da12641d88181019e39dc73e8e79011a36bc08593a31cea0a94997807102da11840438e6f0072013c02a82631bda3a0471d80f508de06940cb40cfa7464cbc73e8e6b033e1d2c741806d1cea0a9473b80ff019e1c5c41b87b706ee0afc038824b03d21bbc11a424b9cee1d2c741806d057e4e8c73a932f1cde098c2e69334830303349b593a30c724ffa066c1811e6a06049b580cd04963c840468dcb02164e8c7838f5100e21aac35486a702da11840438ec7051e013c02a82631bfe093c7a6424b811a372c08593a300e21aac353871908ae0a54027808702da3cd20c0c0cd0cc61a3c0c08307021605b40c9c1ab03a10606066868f02161c5418e936b2746064c0c081a300e21aac35286a70d3a0dd41cf816d08c2021c147804f08924f643ca884904963ca475e8a6284971dcc7998edb03c2092a224c68f26d601c4066810b0d4a064c355839f02da021c01082bf08911a3e38a831d03260334347933c8ec707a43b1468fa6d61d8c01093a30d1e041c04d86ab0d4e1d8c0f4828f01651d8e15f874f80e21122347c08d1b86375c35586a90d361a9c34e82931b4609945d38ba509161a3a38ac0cd26d64e8c0c980711e0a02346df810b1e223c0435586a90d4e05b42308087051e013c02a8dfb1d7a3c2c127c48d08de29a20c9c0cd26d64e8c03886ab0cc61a9c0878639277e064c127871908ae0a54027808702da0c1a22bc10f05621de4170424f863a0ac40d193a3265e01c4046869d1bae378c2fa81ab127a1dcc76688491ba61c5441483b10f8202346ed80f71b461a746f185f5127a126c08782b100e2115c1708261049e18943b185b90ff608d43e28021275611320c9c0cd021e4dac9d18071011a36fc3a7804f03251d3e9b580cd011a4e8c6df8719021e0ac435586a70f2e1d3a38cc4610e311e5e9b593a3019a0e547824779872a1c623a7c29505c11c66331830688af02341ca8dc68893173411a4193810e05b4782411d8926126c7c340cd819a4cf408e936a819b03347a8936b27463c1c31c8f590bea02346e5810d1d4601c435486a50d4e3d4c22b804f011610f47ab857f090a3d342b784651a610336066874f011a375c086936b0c723dfc9d18f1103464efc158932f1ef2064c24b80cf08921c623a7c0691cb91c6608682b10e2a1c64424882b0ebe1e5c70b87b31e8d11269d18f11011a375c03881dd03c208d476880530df9033631c936b27464cbc3a78779019a03049d193bf056201c433092e70bea1dcc42488290c4a16e411a844909f103369d180cd1d351de69b593a3265e18e43a7810d03464efc0388779063a1ef43e084a704ce10ec2e78023083d1f0634e9333019e01b449b85f51ee91ef618e810d056201c438a8719109220ac3af87970f660b84130824f1c2e07740f082350dfa014c2fa8eda8f67068c1ba93d88efb106427c4779a7464efc15880711e3a3c5424d87791e1a11242e782348ef3043403683b1019e1c5c41b87b708164e8c03884210846022c02a8f0a8e9f068c9d193bf011a1a746f18dbf093617d418e89370ee6212438a8189019d1d2e2548e468e73027c916472b857618ca392c06f00a6022a125c31d012a1d7c3b9824b04ca3842389c04f0dfb177c04546f7809e491a373c719019d1a3e2218ba288c3014c92344579ea63d4435486a71bfe122c2348ad888930434013802104cf10ec0454197a69e02a20c9cf7902023aaa0c4c08d1b6604046ed40cd82023c52046c08d032e033498786f726c103360c4868f0199062637b80cd2746047422440cd8dee099c0508eff032e02fc064808d019a396c34d86990d3a39c473b81931cea0ae41b9825f06ea00d40c4846083273bfc0668e771ce208ec34d826724ea3a0c2208197019602fc064808d00ce115c0c986fd268a1bcc2158e8688af065c05f80c9011a396c34c845684cf1bdc13345f790561c92133ceff032e02fc064808d019a396c03386990d3a39c473b823b04ce027c97482b904be09841b981dd25fd099e0668197017e03240468e5b0d321a7422482671ce9065e72d92dd011a17dc38986f70dce3bfc34d9275011a0334033865f1ce23a0c73b823b053a065c0c985d5093a16ec9f888f326fd1b9e72d92dd011a1b9c389c303019a39e2373c5f71cb61b9c96e869d011a396c34c829906e60334738829d2546) (ReplayFast.packedGroup 6 0x4c4e1f884f2a617130427853018dbe15fa97fc7cd103a17f297ac4c109dd4bbe40a8766a5cf0fc42db478f8f1e4a249ba52e5868e0cda96fc7df09c14b7633e8684a5af0ae41b952d587b61eac3e852d190761a12965c5910b1e00da95cc2d518f94ac61a086c08a3714bc28d52a38c5e03b2940c77104e549fe40e87cc864b0b94192527383d60962937c099012e493a92fc83d104149769c68684a49f16142fe451b897a146a926c09b020e03b2922c01f042948ee35e86bf090948b629f8528a443016c05a521f9c0a321c1da9242a437017410d45a3881a168c03f5211808601a407980a5028a3e26984870a86a70a7c1bb83529f0f19e410d4f838082109c2068f7f8b4601f2792c0491e493df629d85430322007c05a4f79809e02d27bac02503213dce2918d9a9edf04347b5c05524753da60d2936c9ec7069c0c74f5d81ee011c23980a89eaf165c3354f53847236ea7a8c0e703a13d3e14286c0877b0efc1de866a9e9b4ebc2054f43812e0a949894f3f8a86121238cc7190e5a089279dc3b707f50e6e1cd83930d813cd626084ec9e670acc087838905c13cc625e85149e5b077c9ed8f29a58a0892792c20302653c8621b841e9e3b0e3c3604f19a57e029a78ac43500fa1c243ec84b69e2318f43604f0d821a39be0288e6e9e170a8c0f2809725dd3c1e29686f49e0b0ad41704f01892e051a77fc76126721c6277dc5830b4d3bde36b92929de715143604eef85d649b2774c1b11d993b8626092b09dbb15bc2584edb8756102a76ac5b9083d1d060df80a70e1a1d02768c3b707fd3b36160924c9d8f1c8c3874ebda5e204d275bd20d1cb6484275ac2e5063d3aae23980a69d5315142774ea38ade06fa750c1ef04353a6e396822c85170a2c14486c09d170874743c03507f939f63df871d0dfe4ebc73e4e81886a020273ec07f0012102a393c72726d939e63df930a9cef137409a4e6f82d64c826fccdf90e3d39ae0a781d09cd3009c10a4e6583de0872730d37100fd39762548e5b8766107a72bc0532641394e1d5840c9c9f0984059429180860292146c2910d7a0a32725c3b3086e0ffa723c7cf0961390e02c8107051202ca71fd2550b4d36ce08b8db29c7716cc1ff4e378fde1452718c3b307fd38b699c936c9c431a8c3d2837c8773150c0eb43b787720edc3354e1780f6384697b8db69c17125c2594dff8da249026fdc6ff1bf34c249b64df5821637c60b38ded80a24c826f1c827100615c26efc7cb104d376e3a892610299375e0ab8db69ba74ce40a64dcfa69210326e5c1190299065e04981969b8f01ac96f46c98d221b226e1c07324b9046e24c811a8de701b43794dbf833a4b42495c3bb24bd216e04b8e1690af03f49b9444f8132113a42ac2a91f05214e036937c90a31a449ab484f81264e22426c073257121263489220908f0274495483f80ba49ca0a2c19d02891c4e03787128dfb01bc37e426780e6099a41bc19d280920ce0ce93ca90631254a00482f81265032416c6971c85208e348921e90331a6c928407f80ce01fa03dc06700f501f6033807c8103019c04045ff8d2617fa2fec6930bf917ee34985fa8bf31a4c2fc45198d2a146228ac6950a29169633885a48b4f19c42d34183812a060a112c06b044902a604980a88157024c055424d812e09320c2c09503091036036840c814b024c052444d81321132205c06d0815104e0368412882301b42084187812a061a114c06b045108b6035822c844f01ac113422b80d608aa0a6c069029905260348148829701a40a5444b8132112a053c093014d0bee33a82fa85f319d417c42fd8cea0bf2271c67309c5139e33984e689cb19cc27244e18ce6138217bc67505ed094604b82508d0f19bc34346c58d221b1218fc697063d146e34a851a8a2f1a5428b43258d2e0c92191c69706450c8634b83208d1719bc34544df8ce6137a363c6910d8d1b2e34886ca8b5319c42d4459f8ce2167a2d0c6710b41203641f8818900b20fc40647f9909e1fe23b4c84f0ed11bae41b86ea8fd320dc3f44749906e1d22391c8370e451efe42393f68dcb211c37247a7908e1efa3d2c7a70f491e263d387888ee31e9c3b8475b8f4e1d6a39ac7a70e69200e40288028fef20143fb47e3900a1f8a3e5c8050f9520764188822903720c440d47c990621f22407c831101d195642d8654893f216c24f481590b620723cdc85b102914e63cd853890571e6c41747ed8f361fb23ecc79b0fb11ec63cd87b08ff71fec41647eb90561faa3a2c82b0e891ba642486e88f5721243d5474790921d1a351c8570d45209e42a86a28ff3213435147cd90a61a8a37ac8510d45195641986548c1f209c30745398ff214e224fc7cd093d006637a80188dd71bac00c46e98dd20062372c6e5003106f607c8067037936ee0358ef29b6f04646d9c0691c6d1de60cd87789b5f041402793209b5719d49a846cf8d321b3a6d3c09f2501368e04f927e88b3028422c40bb813602ea05bc09b016d116e050845a88bf028422f423580e208d212fc09f04bd096604f825884b7027c12d425d813e097219bc69d066d13be33d84ee8a531a6c294441f80e6107a044c06f0111023e037808e816b026c05a40b3813602ca05cc09b017116de33c85b689eb19ec27a44f18cf613c2276c67b09d913ce33d84f2811701bc045433d8d3a))) (q (ReplayFast.packedGroup 6 0x437c0a994cc90f7201ca5f887901c2034c037868d03b23f5c2f494b2900f52fc43c88070d1a0384069807300e2006c01381d910f610aca6991bb299e21ba43dc42100e601bc014801b2056108c81285e310f5534e039842b221a055c8b054cda99a4272a5fc313297d533e2f182390436464243cc68d299e17a443c54cf80de0c4c0ed8176a997178c1ff4f8387563e0aa63c07300e201bc21484351fd9201ea5f8313100d52f603984f8a12308dc11c900a92b750cc17b48dfa7ae0b3243dd4c507fd21e643c94c512b5201e403887a90f321e443a94c509f621da43dc87b298a532a46ec0e501c201cca5e487b80de40c4437801b004e21ec11c94a5232521ee2f1887a900f178ca6380e101a60764037801b004e086c84894cf29a240c4038823911d6237c46e93570aee437c3ff880702a61e043d282f906fa0b8c9ee54d180de43a47f28157228d533ea6285e912b5424600d8025229e5334848514f80e201bc7f890f302ae453aa66d4c5027d21ee438886f00e2006c013821b10f6081c8b454cb90f221dc27d94c98bd221d2848c07100de53247d8816121215326038806f02b605547ce54c7862252faa62c0732987130427c495ba986140c27f895aa98725d42848956a9831eac1ec54bf81ca038403992410da252f62b494bb899213e2a5cd01502b23ed2a5bd4b729723e8403781511f6952e6a5b806f1f9952dea5b815702ba424aa5bd09902a643626edcddb04594d5e47581b911bd1ff69ab87fca96b0dec3d28862a967256c43a81b9128951be13b82e0a8db0cfc1d1490ba8de21a247ed46d11fa080c103890aa96350749ba54af80e20daca56c2eb061952ae11d823922e552a611d886ea94f006c013821aa94b178c10d54138d72504aa51c7050f7210ac20594a1801201f21a9c19f06a51bce3798226a93f199433481faa93b0d0419b549b87561094205549983be525e15582269cc339843e95495809e04140445493804600a40178035242e13c2a48c7ad0f85496692c841ea91f12a420f548d8b9e4f92a45c47f29130ed422c45238a464aea3e2c44d0c4a1fec3e24dcb8342372aa43c1070165521626583c30cd5520e010813aa903149491a547f854608b2a3ec1a5029951ee082808aa8f309343b2882b0c4951de3e6881d0bf151d640a877ea6b30cfc9ac54739512271c0978ae2a8e301bc0e68170a8df222c09788aaa8db51b44768203123551b6104820511b951ae0388235005a03b2a34c83b1016167aa33c69d067e1b02a32c4c10cd55176304945ca4d31b8c934546380a24b2299dc3d52676138c32786530b4e50cc17c533b8fc21f944078789267551861ea945f8b0a167aa10c6450c8e5082a2ec3d30b3d516e0d49394a8b30f5498e54578a5a1452125c01f0495515602d80baa4a719d4929545390261d6c11f5451a32a46a42fa91aea89f1a4c49e544d868e4a4aa25c2050b5151269d28572a87f150ca1f544790761a1aa22c1cd074d510e3f184de92e318344b8544190761e049ba543f8c2650aaa1ec2f928771e2442286849227181448954398136007404f802d04360a52a1bc09b013e0a4c1468619280950d62d09433901e1e12a08c3430136027c16d9410a85f150497a5253a4a636aaa16c83b0f0236aaa15c0a10136122aa14c5850b4125c63038970a84f13fca12c4bd09c1506e050809d0a7a506aa11c86d111e04bc457542189c2507e17c941d8f121f92a0dc4c30a51506600e802d0429505e01d807aa82b1b6492054139f0e0a52a08c6150525503e3e6880f0b3d50362c6866aa80f0a54a02c01d005a086a93fd27f0bf5500634b87f8a7d71a5c9f553ff899214a29f9c2f90f124fca9fdc03b00fa4afc41753f9897a4b7e96f86f4a7ef4cc426f53f58cde1a1441d880b0ff219242d046dd8dba49029f9c8450d0d4fc615b81f104694fbe15893e4a7db130427684f9094e3c82961c6910c0e187c96153eb8c0e09244259369063d4fa60fb81f90cd54f9e33581f924d91c6e04b829b0e354f960f482349e430ecc79053e3821e0e5417053df8b7610429ecc15b02954f4e34086c6a7a3043c9e7c1a901d94f3608781ab01d94f2e1578258a793042c72b485990b220e2914d2290d0d4f1e2c285a6a78b11a42329048a41b0f4c221920c9eff3dfc20553c3a0a2056c81b53c1820e413a9dfc03b08d2029a884c435086244229ddc05d027d4ece0d0811903054eb615982e0a75712f491753a59006209a73bc04b1ced4e5604f82b901d91c8621984dd0e4201f29c5c115023240e2390c72102694e2638680a4a70f01a4983538380c24e062d9821a9c5b045439dc1a11c5a1cec0c1537f80c200da9bec5930cd51d2e16c83430c3602bc14942cb85360b2c3a58d94a6f316dc30b861901754dce07580d9046a0084045533f89424cfa99bc19d266e052a9b7c24706694dae1439361821202da9aed2890f414d661ab82eb06694d5e90e86c4a6a307349a7c5410afd4d262c185a0a5db160c97653458a821b029a1c54109d9050e08f818e827b050c00f813ca683130c276533f8776107a99ec80510414cee17d86510b4d100e30886c087f30fe40118402a66b1b64360533380b611fc1da83faa6631f8c413532b8a5a15ca994c53d098613ba992c60324dd4c763ee880b0b3e193c26f5315898613ca191c34d0645) (q (ReplayFast.packedGroup 6 0x194a7e43b981fe4e1a032c3992a1202aca73842100de40c42118495204a1dcc2d8950b10ca01940d283b9203d019608a806f00ca4c1c04980991f2a40bc23f950690cb01bc6ee8a0901ee040c7ca8fed20150ee6210806f015640c421190250b62542ca73812b03423f2419383b88b63542405594e7022a0e640379031092a16c40ed477380e201bc7f8829d0556402c31c90348b6301c40378ff100ca0e541c3900b203e0a7408181a5260e0c3c43243c98da61b021ccc06f01560e64812842320610e6603794e702a23f5c0a780e101a6074c21094e70256542403781511fae3774504950b0b620e641c883c90d8116c603794e7029e05447eb857d81c2034c0e843b987720f2697a85b0877301bc6ee8a090afa1b02143c11526d902ae05580732a320a1c05594e700e60ee41e491e5086a478a1e4c3c929ce02ac07d88e502a623a48dc823b053a1dcc383877b1f7123a6472815301f600f42108073237208ec3b987010e1a1d1ca5394ff11d2422c21a908c91d3077c014801b014e09ac231820d0b320ff2472c073221a10d488543c9815601cc1e443b9884201cc31d83b92a0254521dcc12b0772108407280730052006c8dc83c9078e0fec1fe93290b66175c22c94ff047223d447288e908863adc21a921287930f2421a843324110f26905843124290ee61ca807300de24b407183b91e224f8c14091b929fe08e444243b981c2034c1dc42878156539c0398df922a6393c8a883c92a0e541414380731d4e01bc4968f4f09063f127f6c63b1e9d0f2603990dd022a01c48a5812b213600f421080650052006c834809301e23fb438780a5014e09842318355228a4f6c0ef87010dd24bc41e4813522b2134c1fd4fed80e641a407890dd022a01c48a5812b213600f421093710e464f6c09a914509a638ec7e2d1590862457a727d4e71bf2393c0554fb981a6006ca724e4f80e6437408a812b213601c48a587730e021d1c978870d007a04d4269915f00e201cc8a5823b01f610840698029003610c48ad8e3b07f60ffc8a284630b32077c053820d1c9e41a27c9c53f09153dd61a6950c9cd301cc00d80271f0e3b2a6fcc0ab29ce0574095806f29f90d5600d8e68815701bc03994e70156403a128c04301e6029a055c07300de40ac03780731f72108407080d30052006c0aa8df909a613ec26e850120420fec7ba80ab0a86075c0e98315133102ae2d8806f00e6374449680ab0d820e642be81da815701bc0398fb9022a01c47f680e501c6038401283912a564db4394872f26aa1bc497180ab1f8a063c19383190656406c7fb82a906aa0794128822d0d86187c2dc8633205902ae03780731f7204549b687290e1a00a400d83fb08c601c47f680d3012a02ac7c993330166409c814827f050a124c803952102064b62055c0431c5a02ac18c8261068937e603780731f72055409589811bf23e4c069801b016a53ac4554f7580de01cc7dc8155025653f26fcc06f00e63ee408a8f751f8a06846fc952c93034ca42a4880712eb25d42838980aa5b010c09a432781c20094193552b80de01cc7dc80e1004a06940d0901b1f8a0c9e193818eaa1700a400d85412a153b1e02180f31d8d54a633284f2aa4f151427a55259f9e3f542118fd0aa47024c14e80f50e39548614e82a31fe502a613580a89f573e742dd8faa9e9f038c0698f1d05c218f47a74f1d872e3c7225ac71d0fb212d2a8fc1df04491bee37d868aaa3b1e2417e551b81f608ec14e87bf270e1bfc002807a8df31be4043550980e65424a8cd519085a47ee21591faaa3347dca8bc43523e954567b684311eb5371e0f28dc6aa2750cc2d45511aa023d929a9c2a326a5543e11c8f2caa1b216466b550b8a860feaa84c07300de403c80a84292025541e069801b01695416069801b0165540e2609342a9f701bca7d8834aa0300a400d867b0cf20ffa9ded3bd105153ee072807100de00a4655845788ae24daa12c52f284950eea1d9374a2b74564215915a91d723ac8c954e7a9f65314a7354c78a8a3cd28ddc64705f146e603980712376531c8dc54ffa32210d48c754fba9f601cc0378fa5218a10d486354fd82e221a2475c23911d553eea7d842d0856432aa7dc06f29f601bc7d454fb88523e9aa7cc7b9269649849a6800d26d953de2c286030b4153d633284f8a9e7160c2cf41bd81f201c488791bf2326055c0ce803f037a53cc1bd82a925f153ce03891bf1066443aa78d193047246faa77c6e128cd53b63c082fca9d7151497a54e9884e47c271dc029003638eaa73c02500360502a72ce4f0599529e2d994a6880719e420154e382ae425284dc07321ba054c84d54e189824c4e2a29312a9bf19f436254dd85524cdaa6dc34d25555366334830ca9af009400d813aa9ab0ec422554d383424b627bac0e11ee9534641d94cf8f020bdaa66c2071b555106a20868a9d8f029c76381348b4747b48074017802e001c2d154c988c61002a5fc04100fa0f6c3d58700a897182ca2554b3827e074ca5950bf885610c485f54b79f4a108c7d154b380de52da8f6c42b086247b2a52c6ff262e102a2d8c029003616c41ff526b8c3249aa9abc21b10f7186436048078d1a201a43cc12f09cd201ea5f887b100e21e49ab94c901c2034c0ec801b004e453c11c94a529a14d5e07080d303b2009400d886f26ae) (ReplayFast.packedGroup 6 0x4cd633b9334a8d3008c10d5465894a3cb2a30d2b9052d216642c8684a89f162430f85fea84f07ac2db541381c600da9efc3f527a3084c2db53c7907a335a9dbc66f0ce631229dac1a701d94e9616d8f2ca6d71fe49adc83b19ad4cde0349336a66704bc4e2482d869a20b2997c4fb09fa2b2a44fc065113d4bfe27392d9a83a0bf24abc06512ad442e338910aa57b06e44db528183e20adc12f526f81ae035412f8031031d471608f8140a2b3069c0eb5125857618fa885c6930c06442a88bc4e10ca60be2885c58525fd4376348867d24b941f69c6868aa0ef0adc18650678d2e1a4c60750618dc20e7a7fcc4fb09fa30ba7fbc6910d2631aa501c4fd09fe280a3e2c49b0f893d0e0d18f429f8303f47fb474181e61d027dcc6b528253dce07e94a2823703f408d4ecd8cce442a755c10f21b93a3604d8ecc815301140544e8580d6548a741c52f284d39d630194609ce319eca32492d893a4f7a489c0f71d551cee15993d08233046439d49098a5a146242dc2a510b5113e24c844e90a70a9c429484f8076213a424c66f109124160308fb88897124c2254719835e1c62480c603278d1c4e0828712828b01a40a24267821a099a417c0f1105d23be04a869b01323a1493a8e83012e39d49d18e71276e3a3432f890881cb1a7401380e304be009407092bd265e01bc3e087b3023201cc49680290d3603946438937093253ec038881f053a0684043935b26ca1bb23f7c6d722b1148e0d785228cb3172432c476f8db649023b3c60d12251b7634b944e88f7013ca3d4315862a1b72192c1af1ee509ce3689292843b381422d84c3076a13ca00bc5bb002d02de04a80970649023644689010d76180404a80990126025c04693330c22268410482730ed61d9c3b792890fde1f2c28c847b131e0f1c1eb897f09864b62046c88d0cea180404980970d26087404680b703fa1a8c9408904816f18ec04b809922d6024c83b86111202185423191c5016e041447740b78126025c04c9077016e013c477cff9047a23ba046c21d111a18546d18fc101ae096401081eb0c76184404c809320ce0234830906ca0cf240423180ba9f83223430a8da3043a18447e0863b042e024c04c906d011a1844830d07d046e23ba82ec4ab057603b27e0c90108c602e2477c8ef0412236a10ec88d0c2219d448086150d26118c30080bd0022000c06380950132024c04b84a308b6381401a8023076a0f0c1dd8525043a417482f9117225244ac05b936b020a44bc8928fc1084608f403f86ff262e10342c492fea0bb02540498da304b2035c15d80b720ce418482e89098b761754462490592021aec30080950132024c30a8611121a49bc41287cb0fee11ec28c83c707ae24249a08904a667185448853078d221f32977c20904e54b66279896f82560bf2480c6111202184c4b449018c2618543008093012e2404104896f04e64bbc93752a785d60c12909c8050b4146e62619342a2b30d849495153840a182c9a4515190161d5a8a5c031003e086a8a2c0310d3a0cf40f984c90321442e19b833d0682369a86ec39503ad426e07d8016a11b19a418446f3a5ee01f200bc0170de541d625581b10d9a15a2834c1e528fd40d602e8140a05b14bc29b8ad0a04f15042774523824e148a766c06f020a3b327fbc4350ade12da7f6c72d02953f160ef82a904493de60828f789f7309dc2d981eb0431050e0d78142832f03dc24b81969f2b19ac1db8f4f8b2a00da437c67d10dd3cb6370863e88970eb4232844a9e23172ca474da383e2368a75ed3e904bd3ade75b8ebd14c2081c5384ebd840608145444eb7948a295c1048a469d4f008c09d46598cb2197c3328e4f83e638ee15882349bf3016c0594d9f885e11cc02380f7092a0eaca4d87b526961eac3e983d909fe12c24ccc09502320684988498580aa10f4044498183a649a40e849758c12167a4a4c67f0b0651a434348eb8b061a1c41d880b27c21a7c2cf40ab8b76525a032c0ab00ca23ac216842b221d23ae0378fbf08523ef2474c54509e5239629784bd09bd21be6cf86c48e83010c3a04865825650ba3b9d2a70d151c9e9d285788e3314940c843b9833a0ee22d8c2150b6d06f60de81be83b736549da871a837b067408a8726811b024c04c907480cb539ca8480ab02561084038806f00ca10b4213842b02a654440de91bf241e542c0ed8171011a47a407d823b053a529c7969192811b023407180710c763c449f1828129e222120edc421037a02ac032842b085a109c907950b00e25444a738153011a542407186df0afe076c8f4863b1e2221bc9f1828129e1076e03891bf02a652a20dec0ab037a019421694e702a610aca84812b00de201c43f817103b601c48df839523d208ec47b41bd80ca02ac2158427085a108490794c51c7616c43458843108a200c3d281bc8b6301c48df8e3b11d506f603891bf232608e40de857687333af439440658156539c095806f00ca10a421290230b621084014801b073253141fd45b181560194212842900de408ca73812b084216c44688029003650bca6545b1884202ac0328425085201bc81180711fde539c0aa812b01c200942808981285e154c43b8e3b130a05c4a388fe32a1a335c0d989490322077c1a788451f8e1c643d2823706fd0e66a75880712ea13ec280899880cb0e6403794e70256))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a393c4af0e4d594e1818334aca31fe442e86c4a51b0d6c946564f8d221a4c6c9564d8ff22174365564b8946116ab24c6930ff1591e0978e82ac8b078437587611b2958860f593caab371414acd55798dca1ea41ed540d897a110c3e4c4fb07a212bc26f84770f921f82400c8010d092f1e5e3860d0c0a2f6a5e3cd250c0e2f1a61dd57918762e727fcc021006a0fea6aac679281934c6349962097d72fac302860717952fae698860d17d5331e6638a189a2313f428085051429331e27f85031a2132d66aa85071a0528a65148cc6985719fc6334c27858e0dea519ca33185e316c27d8c48946728cc7fc8507184d28ce6158501188128a62838cb4943328cc50c84fb145121d60328874ac8758dc19a564197f216da61dc60d187558fe29a852d186558f619b8339013e58dab1dc09d013e0ce2b1cc4c12a8558de17882f3006d58d62c881faa51b0ce404f928ca52f19d494b528d8dae0d6c94683392c670aec9495631866a369c33543c98cf218441e4562f85c658b633e943cac5758ac302860717a558ae5ff860d1a851c9e2848726ac5358a4302860717a158a65fe860d1a8154ae25d86532a55589e3089334a96b52d4363562584060bda9b7c2eb26dd54aea9584f2ac4707bc10a56218d221a546bc561f85d60dac19b561d85d60dac19a55a18d2a5682b0dc7f90f3e0dfab0cc69d006e0bc47ca5587a6b20d5cac356178a6a2b62b0ac3b508bd584e66b9611a45620ec32894ceac1f191c4ad560d8d2219f4304938ea9cb5394345560b840e296ab04c12b25e925be4b79328ac0f18549585605a8664d22b01cb050c1629d2af1c69d2bc52c86104820716414d0629e93409adb35b4298852d1a6535b66b685351a5958062ca866aabff151427655fd8412081c59455fb95fe14b457a4c35986a14c462655f98c0a2a02afbd26d066e0ae412c55f58cde41f2af9ca870a5a2a12af8c67b0c261514a7755ef895e15c29c7c66f271d57b61048b1eabd714b452955e9960214b457b55e78c0e2f82af2caaf0a5a2ac292ec66f24b9578e1758e70abc314f426184ed26520ed4aefc05f07f9577633e95dcaa7b130c29e953caaaf555caeec67f161d34fe33e867f1a7d576e0dc89ccabb3080c5bc55d78c06181c53855978c06565aa1ad43505f9552e175954aabab2b6c29a8afeaba72be429a8ad4aba304ac99455cf8a6a2aaaae6cb010a6a2b72ae5ca870a6a2a02ae4c53d0986571e030805d09e51fce3f9885f12124b96955817b25c90f0e30883c2ab8b0b1c91855c39a9614c469455c18cee1a74175866aa84f509c12c53a58c22381422f84a5274a0f0aadfc531159d56f633a87f8ab7708245b155b98c2a4e92ad8d5b115bd56de33f938eab6b200496e55b385d60cf2ad8c52d15c148a6301922928bd56be30587f8a887510c4084b198412081c58c55ada4aa517a270c12f09c1509e2c89426ab3f1e24acf55ab89f60f5426f4d2f8a5e14dc69755a9900a1e82ad3c06107fd569633f9556ab47187c34086c4ab4312f49fb559f8c8e0bdaacec52f0a662bb2acdc12f222d558e27e9562ab3300c412c55978c0e2ec25b1c20316c5139ea0f84e6ab2b081c595525fa4be17e23cdc79b1071564e2c1867f2455316627e8c58a53f0d1c94f4b2f840a2cbaac8d43305f91c9e0dc8726ab1f13f4561558d85d60c229fbc67327ed562e09789bcab1314cc54355879b464a9a3f2c13d1c351cd63f2873502c956163238686984719dca774c1f983e308aabbc5370c0a55daac1c67f0d0d16c62d8845aab030b0cabfc61d0c7d5476a8e86a2aafb1f3440e957aaae7180cab943c3806a008c1e145b181d603642d8557b8b12187c2fc55798c0e18145c8557787ae161434995758dea20144ba4d39867e0bac1ab8336979f34e43058609179d34e65f9860d1a7155ce3038605179955c615791248b630b84aae43c387860ed42d8556f8b6e55b62f283faaad755a4567853515c155a629b853315a5559e02c80b485f7204440987890fc6559c17d542189fa445ea109116983f187c60f55678ca61392ab2c6050c0634eaab1c67320f95586302860315a9557e22d955d894a18faaadc207269155663c387890fc61a8c32584e4929318244a455578cea4972aaac3bb0942116aaa9c4a50c653bbe0c88eeeaaa3180c3fc554f86d20cd2aa6c4bd288d552e1b38334aa931a4c2c286032a8f49542d05545858218faa3bc6930b0a180ca3b52b18d3a4ac2aa1c6990cd55506a728684a5534aa4345553f8a8a54f61f884ecaa771a443935539826e04a2a9bc27d091d54d6410880528bd54ce08f813aaa6319bc3388c60928b01944a2552f8066008c09f552b82560be2344c67d0d11548e33b86db0d811a260978688a49f180c9275521862e3b02a8cc3c3190d545695c863ea88f1a4c2c4867f27c2511a94cd2991d6954469ba92a919ad542e25282bb04be00d464353c7a78e217aa84c4cd006d541e27e85011a1d4a6e94d86c6a22f1a1441d87810fba445aa82c65309c15346a68868aa6d71a449b5550190761a2a8ddc7f90dea20ec94491bb0d0d53fe25294fda90a321a998d33109c90c5618a9390a9f74c8421f54e7825e273aa72d4ed1075532e01b82f32953133433554a7825e26eaa51c6650251525e2668128a8ff018410d547b840e2c12a38c103028d) (q (ReplayFast.packedGroup 6 0x1fe22bbc8450f4a210c40181bb0aee5c6e081837eae331e34190c2e506415c5e0a08170ae2b01c4b89c66706115c4634b82e50ca954ae3c0869705ca19543fc852b2a555c3e1e3843eae1b19a427c56b19c0a184c90f566d8ba63382127c1df049e3f127b9c4951ee517e630185f8ab63180cb3643c98d320f22aced59d2b614f7e30d93dea8bf180ca2f52e78c2e4b9a746c1b11d1902a607a80a8852303cc14855af8d225ac2a98c6752a6153e636d966aa28b0bc48a248eb8ce223aaa6ec06b29b94d463719350891301a4a7c448789121aec2434f7f8862010403e483782ae3dcc2159261106e00540028f7ea9a70254a6942d98ce256ba169c2d905a603b2b85c5310de95c263189292ae0f1af431f5633a5260aecb1983392e0b04940c852a38c5a4a8a1b2c2b527990d8e1b2836301d95986b3096b2aa0f15246a8d50719fe141c6a85703a17640540a99104ae030a5c14a82d304bd5bfe9ac835704ee0e8ab7ec05525915bee04d80a109195be604e80a10a515bde42684f8adeb33e4a5456f38cd20c1ab1fc2e5069a1e0a61ad63f18695bc663c8528ab4314bcad056ef869a300aa09c0dd28254c3e9878086addb199c183531fa63e1c02b75c4bd09c95ba6315825eadcf381404356e58b221f22b71d1eb0c7d5b8614a829705aa097ab6fc21503d20c2294dc34d253636aaa3ac24904e11ede12496a528ea17ea223c835088e1edab6ec2e52db15b6e4329374ada70fc424756b18d2e1a4c6584c138d2e304aa71c3e7098a13ca8bcc60d0c0e32228b7c647253945ae04e809f24d941b61a696b09bbf41b48bc826522d51f2630894e288ef12bc29987c908ee192c6ef4c79814231e283fc1b1066d41e634d96d2a0e341c48e3907f04d245f2838d07104c609ac83c5071a0e209948b756d9869a0c829dec835010e4ef440b45798a6615e2b6bc16b062d5b5606880dd05c15b4e67c96ceada30abc12d56cf899219aab66c3c308b549160759244ad97092418f52fb858e0912974c0e725f53c168f58f04a48b03641704447a5d2111c13288289227011c48951e783d609728dec1ad257540be0189244991f46f4817823b23cd31e61da803698eb31d463c8501191d31d627e8c74a9c7008401a956ea1bf437c84e94e31f515b269b6800d0f7d5b1e16d8296a1bf05447df815d21bd05460a881531fad5b168f58f2cad871b8416d828f07465b0615c825eaa9b55345cf53bd843e4ef2b5fc5f504995af66558086ad770f0422c56b98cca16da3c1c78305ed4ede33a93b6ad6f0c2418396b5857a08d2a8dc2c10c653006a8d8c00ad670d341be56b1984e4d746d556af88aa1212b56d00923be109c8f156abac9614a2b54d55d1c095a9e5aa8b7f095e2d7aa55ccf90cd51f162fa87c4a58719cc96147278a6a1c9a666cccd1fba52ac8b2423f840608fa63ac50718e95a961018daaad4706c496b569581ae03541b952c3869a4b0ab2cc60727ed5536608824918d1546e6c982491965511e337954c97732ef427e8bb899f30bb467c540d80e2038cb4a52b597862fb427d8bdca3d7035c06c8632a30b0b94800c66f288d3336666900099f30bbc01b48e180ca2382670c2bf046932b695a8086942b2854509850b19f1285628284fd14291b1636286cb0d0232b41a68ce09b0f01aca8d4d67862e033a663d1ad230a08e480a4a19998e2864b2c8d52983f307c6104d218c0a5032666c23d046e3fa265cc4cd05de19aa65acd2123d632d265bc2e529a128a65148cb9199a13ec66c4a299452140427e8cb69a4334846b384fb1b0d47ae28084fd1a2547568f591d506ee455ab50c34d063d40068ce94ab20015a7e02f813e82470484091866aad3b132c1e2569b86260c1294ccdab069a4a62b4cd42d19ad5a5e0d5924cad2712bcb49569581c20dcc1854c2b8d0e335c6154d2d9a5a570c697569387a213ec90755c3a78e537a697cd2f2b8500a600d802900de01cc200843ea86b0824a1a4451a496487c2289250ad230f54ad65513aa260bdab09c2092c2517e62c285f8ad1f12949ea568d86d61b3ab45c6910d263592b43c3d72d0d2cbe5978b92acd359a413a56899d5e1f426a4c6db0afd34b6696852f0a62349a696cd490a6e34b2b43c3d519e55a161eb83d519d558ce1b6963306695a0e37083a2ac1f583c2d04f4f8cd6164e2c98f4ead030f8c2794e8b80c23a2a2d3c60b0b4d4b9641d88390fe24874972851690b319f442c490192b624022d3c67104121bd4402928905fa0bdc09586510b4e13cab3fc0611cc959f6309848eacf71da43cf4bfd8c16180c5fe507d89fa14cc338907cacf3040c25956778da64a4aa9ad5352cd959d60f281db8536076a969c10305424b4ab39c60b0c062f6a94ac6d325295076a0e84e49c6f38dc40453d581424f52acac2092b2957b610395ecab2b56545d0550589fe04bc37a92970fbe5412881c1532205169e1e385a68ffb1ff42b95671a7523abc225566f8c264cd2b36c5850bf54f9e34e93e72bed59ae1899240ab5b1a4cad656698ee2204a4e9c20513a5599e104942992b650a2b32c6950d2635cab31d2a12cc34d7417c5573895609ca5e7d573179d597e3389548acbb13e42538568acb7015c09f56318d3a58c2b2cc5091a01437633790dcacaf128c7025655899619aaa0fc441078e1212741c12f283e) (ReplayFast.packedGroup 6 0x3b4a868347069a2e5c6484b418cba1ae433d88e7169a2dac076950d068e0d345a08b9784aa0cd22cdc55306fe19e426a84db172e0bd474e85ed0b36335a2f6cb09040e297a2cdc83b0cf219b4348867d2b864dac9f085ed0b362c125cbc67709b619b45cb978b2a922c425cbc9d50636196c2a9837f09b6135426e854909f252f40e286790cba1ae42808b9716122bbc66b92e52d322a7a5cbc66d2c1e5524bcb860b0c125cd45cb943f114d2e5e25386ad0d6a4ae431f85cb16150dfe4ea831b297a072c0e281cd0366154c2a48a7d0cee196c27c84a70cf219ec1bf8c4918c231b426e8b9706fa1e7c405945f18d12e5e32e86b90cee0d1c1a6830d172e30421bfc65b09f2129c32e86b90cf60dfc26e8c4b2a1a0d341a38c05061a2e5eb93833486ff19e433d837f1886312c33e9229188d0dfe32d84f9094e135426d8501172e106461588450f4a197435686b506fe0df41618347061a51ac62bc2bf0c7d2e5e32e86b9186230a466b950d25ca5bba599cb3318ae08145cb4b21964257645f34e9d8cee5e2c1038a5c9d2b194417b49d5863604ac4ea81708e273a5433c867b0e262c7274ac6790cf656ea4eac9d50cb63d2c35b86ad0afe27fe33b932f15fe140456149d58d6e19e433b867b0d6a196c4ff89d509f210ec23d85eb1bde173c74a8e9d1ede3a94756848f085e11cc6744e9d9bde07f435c867b0d6a3a7414b826b046e2c724ead79d13fe27542b78e5f00920c6c0a78115073205124ffc31b029e27fc9e48e41022a0514394873125e21fb4a11847b2a5a37caa11c4210a1e15bc76953c98cf2014c10d81eb042e23ac5024a178cf2014c10d81eb042e1ae435a847b1b2e0a4a502c65b09f127fe33c865b1d22085c029821b03d627d627c88eb8d721ad421d826708f60a4a389c20717b10c6e18d815502be38f418d87130a0a52f428594230d721ad44fa8daf2792042c47589d503565e540e880eb13f20b4c14b49f98cf23ada4eac6790cf635345b08207188123ae085808f11d627524fac31b02c205546d449d5a6424f2402a8ec891d736bc9e48df308763b4c6cf8eca8e275decbbf431b863619dc4e6431b8cf2197435c86770cf61c4c4fb8a0313fa27ec26e84d509b614042a989f5140a19f42a489f90bbe27fc66b950d11d620ec97287f113e60c6c28b4713af36285c33d89d5040e1adc35a9799078e564c51285df14260f4c219842f143a123c3898dd8ab2719ecac98603144d5e6633d89d5040e5e64512867f2f2e194c9b157998cf6177c50985071442154c515867d2452289a50bc50109ba5e6cbcf97990cfa48a450b579faf365e7c26a84dd2f2e177c517579f89b61354bcd865d0d72154c2a489b3139e270cbba8cd725ca26e2bcec6b726015e6e33c867b28e55e6633d8a150aa6286a98ec60b26395e5e2c1867f0d0e23ac41d82f510161692bcac55101d95dee33b85052ef55e4e21984351ec1089e14e822684a31c341285791815e0a5abc7d3170f5148e691c9724af1b11fc200578b8cf219dc5835789886e3732143c1a5050d5e1e2c1940eaf0b03f47bf578388c6092aad6c6032b595e0633c867b1c61353e6a7850b14495dfe33b867b15d128be27e8505145d5df6574977b825e2a3aa11c67b28455de60d58170a97b196ca5e5777839615fab91c04b2e455dd61039698aee70ccc1929630aee3047c38c43c187821484643544d8c3a513298ec2092c1d4b4698e92d0aedf095c19d576d9fc610b48c74e8780423a1abadd75b25e95dae103960ea3c310c48f056f5adea00da1b2c4ab06c95da60d7907eaecf1aac353828f277954e626182eb031a54e2b09c67d0c16584abb2d73306c24a4c1ce81c925455d8e33d869b0a7a1b02bb0c675151d524635d86bf05250f6e1d6844d29220f6abafd6bd076a021a71bc52f097a16141eb8975088638dabaed42f0a825d6e02f84eca4e309ac07a9270aeb30aa41154017893a005a38ec19f02021c72babc2bb04bd5d565c18b3904122ca2a5cc203040a31824d1c9a3122a0824491495f8bea257a882c03f00f943a6a5c816302ae44127d7cfaf02c643a27d7cfe502b23ebaba9c1f304695d46018813aae9f00bc1fe574d80760292ba5c5412601486e0f7921aa913128c2929488ae9307c43a750d3833e434a3d9c0cd0f655d1e38287eb0a1d5d1601d807c8f63007c3d85743835e063aba0c097012a417a165c1e104c60b2a3d8c03307f91c463d88710ae7f2bec4e481b915693a8e0808ea29b13014409f4d579af6355c27e8d88ae7b2aec58081b9139d5cee32c93ef0b6d3b762148edcae73125c2b8475f8c2a1d7ab08c12b2a21583eb0886432c1d5846b088686ae6f03ec46f807ea7eb124c2594bdd8ce24fd432186412a8d279eb9b89e709fa278a4f7cbdd17da13fc4f757378a1614145eb573594e61064533573383860d7c1ce5731899a13e2b41c34305b65a0ab97c06118f15cb630a94eeaacb03ec0818fc6a1370a7484d4d41aaca36343048d40a61b06a4986530580ce4c12b95c5cf1e414c7e01e811701f2061498f807cae531254a4d5727813e0adc076572589320ec42054721822e066c0c2438d807a1c821c1c38d07061b02b91c3ab084a13741ec5719ae321e7a874c15721d15c8607d807e8de703e40a2803d0de55c7e2999420ac5b0b94b16571d8a6a))) (q (ReplayFast.packedGroup 6 0xdfc14882db05ba19e48a58ec1007e5e84012802b25725e9403a8176af4b1244bd2814f03ae3d142b58f151e815e9633d813caf4303a41bf829100ea0094015867b2f421cec0bb813caf431974183437faf4219dc16d837f062e19e48a58ec11c4e19e433d9473136e5e8e10389b2af430a4416d867706fe0c5cbccce2702a63942bbcc5df04690dfe0a7837f052201d433c914b02263b5c01f81751cc602fc9b692610e0a543c03e80fd1f01543e1488033003e19e433d842107fe3d94064c4311f0102fe06480bf034a543c7aa83031df10dfe1488075004a00ac32d82db03ce389cbbc837f2571389e33b83171c4d3c5607e8f149bab079c7134291803e0a441338a04881b079c70f42919bb20b6c16e801f2f3200cc01886790cba19ec16a8291081a5e841ff440d9baa0a4416d82dd05aa373400f97990062197431c8de1092e1034bd0c5df046a0c24bcfc1692f3737740f38da4881b007cbcc8da9029e044c33c86770bd616e4bcd8dd1075610343dc926102915e6e012802b0cba173c186841d0e75375600f80330cf219ec21083ff1b9a10bc6ee429185b60b7400f97991b5219e48a58db5029e044c01986770cf636c4148842107fe17ac31c819d26da37342dc8de10e5e108c9718dd10b9e36e41558dad83be08b2148cdb105b60b7400f9799029e044c148811f1b5236b40d0936d0e621f646ea8101097215bc6ee4dd58066007c33c867b1ba90a466d881010cf2452c6da82dd003e00cc33d86391bc2125c14887d10966375623184011b9a11cc05a8da0852337846d280330cba196c13093550e1a0a446d0827b1b7a0a9c0f0824d0bea3754928852502515e669909788a7334e6425957978cf21ae433d82951f72569abcad3f127de0a52bc5c317060d5e2633b83171b893ee601a80231f713e267c4814aaeff016cbc0577b8d6e19e433d83f900c2122c1da83feae6b123c7008f5b2aaa20bc2348f5eae3319ec0a7813d03a20c5c74f815d1c4d5bbe07e91051efe3b22b39d387091200542055661867606b419a563d93922b940978a8aac3706bc28f92daabb3539c5485593ab2626caaddc53314a1564e52a81b9149555262b493c901d92d3e092818e965b2cb458c8b4e976f18245db552d80aa022aa94c10d011d147623e851d2c29533e29888a6a8ef028404f809d06720cf435f86690a51259e30b8966a8c322bc29b8533114e50fc45e49678a8a0fc4b7d492f8d2a1a5c4974965a8c2259c2968964a8c314c429a89889d070b9474154238cde586a9e8c3ed1e694f2634d80df266b036c050809d0e294b9604d809f0d5e1acc14a52bf854a4e1a95bc26904ca428a8b5c33f22d541de33894769fb70b94b304fd9a6965c927c8c2eb22d53e3e04f809d05d60cea7c6d2b71b5539267248f8f1f1a098c7c84f8f84ca09a47ed4e9d813e027474dc36b2b6539ee9a5840c9cab027c04e833f067139267c78fd904d63fca722c615266938e62a283f12a524b9a6d9ca9d0a662a62648c033099e5d0c9164c6995d214cc57f4c618d425daa624c53315c5311e54d852f15311e5e34c879698572a6c2968a9c980b00dc0c6963c972f14d454e4b4d8c320fdc9e84b41852a042405a4333866619aa58ec34d2e325aca4ffd2bf105d0de61bc8c4893ab10ac765437f894e13e21bcc3d718790c6ea8d863e83cf52f418d812b0cb60de40f38f4b02e9079e1bf89d503ce06ac75549799016211ea6786510b49079e1bc865b03ce1d4620b84f887331824b0741e793aa0c6c0b68379029e1ab435a865b035613e421b863f03ce5e246d484dd009604543a88dc907320a1a3a8cdd90d6e19dc33d86b5068e0b04366924d1b42123c2398d272a1a34a20f3c3790cb613e420c86ad0d6a18fc21b89d50356079c18d814f007a166c03e86ff0eba4c243a8884706060b0492682290d6a1adc247867b1cbe391472c8de9047613742398b58908f275418d814f0cba1ae418682bf27e208d49f2924d066a00c40ee818f108e0a1c7248e411bd238e4134885a908f39546d98e7a8ea30c6c0a782291c99166e07e80fb1e550de60f3837f0cf627fc55f422b8cba1cec9b3830c83cf0c6c4ea842100ca19dc1bf867b146606ac32d84f9094e166c33c85eb0b9e211c4bc84351dea108418d89d500ca19dc1bf867b146606ac32d84f9094e166c187842106362754032867706fe19ec51981ab0cb613e4253859b108e25e421a86790bd6172c2e785b90366053c32e8a29061a0d1c58e81e70ea2498472f8229822a05220f3c229045a08ac0f3823b05ee4d741bc4b1d85563e12114c1df047208a24bcc65b0cf619dc27c86790bd6172c2e785b913aa0c6c0b6814f1b5236e46f08dcd022a0aac72580611b6a05240ef8e9a908f05b4219842f1bb1166e09586b90d6a05d4085847b142e022c760801d00aa3cdc26e94610e250dfe32d84f9094e154c1bf89d5063652f40e581c5039a19e432e86b90cee19ec2cd8b4d108e25e46ad8d5d01da5a64a868c91068e41dc19a4847863627540e681c5039652f41bf865b0aa613e4253859b169a19ec5cb960f0c16180c602884716822c72602c67b1ac9211e32e86b90cae1ab433d86b52b865dd430e88470c7e4ae4b394b978b365dfa5a6c6790cee19ec5a68d5b040e2da25a6c7130cf2197435c867b1682081c4bc8cc91aba) (q (ReplayFast.packedGroup 6 0x3f4052807d0dfe4c243e28dfd105e37940f38e0c905f19dc9cb8de90e1637ba3e2c37f014a2752385c19d0295029622c80fd06fe185435c8147007e19dc16d8261029e0c5c7b380a50e1e4d2c9b8807f04723b8c31c97950b9e3d242dc8f39092e104222cc67705b611640a783171e8111661bf8261109e38221bfc1470cf219dc13084210c7217ac2dc837f1c123e1422c8ef50b9e3db42168f8088b303c401f823929324e243a6437f8cee19e421085eb0c72051c16d80fd086a10ac1bf84590e16053c18b8f448e1719dc33c85eb27b63be42e78f7088b310d421884210cf219ec13087010e1a20bc23183f91ec90dfe2dc8f671c1e380c0a785cf1bee08e49ed92c52931051e33c86770c2a051c385837f08b2108421886390f8a17aa22cc37f01fa051c38582771f7219e4a02845905aa0b6c7568f67029e381c7ad8e011efe1c243ec84b30922125473493cc9eb7051c38582771f720dfc75682db1ece381c0a780fd0cf219ec030821b03d237dc31c8e0f092e392c2598e030fa616ec9a59371294220c2703c6790cf6118c70380610801381e231814f01fa38042328f7f1c0e1bfc31c93171c1e555424b8edb1c053ab61bf81470e1609dc7dc824b05b609847ad8f7708e63ab40a7884e9d5b19dc7564f7781fa19dc33d8f7727f53d6e07e86790cee19ec030840108c64fec0a783172d3e5e621bfc1470e1609dc7dc824b0cf219ec16d861504c24c7c1bf979700c2108420084631c123c4e07893fa86ff3d6c3858277028e1adc33c86770c2a10842f586390b721f147048f13091e3e1421382a706fe3db27adc1471c120b6c125870b263e09840788f5b27f54c7e33b867b1eef053c18b93bb2f313d6e0a38f5b1c113d9e33b83171bf93d6e23181470e1609dc7dc964b1eee11bc7b04ead862e3cda385c1471be61c2c16d8779029e2756130884e8ef319dca90470b828e37cc07880930c2a1ae414a80670d6e19e433b867b05ba098421085eb0c723b4c76c84310856125c7648ecb1cd20fe42e7846309163ae441784a105561c2c74b81990f7d051e14189d51d5a051c21084312efe3b220a3cead13aa1de4141827b028e02c402d8ec90c723aec76c9555092e3b3c784c3ad1cfd051e756807313aa1de4141827b1d76025c22c80670d6e19e433d82dd05aa185405a84630c72392c76c8485092e0a9c250814703324932756c63913aa0a0c765842b092a1de413d8ebb05ba3b647568e3d1d9e17d41d8922108c6399c2594e3d80b619e433d8e3c9d5b0a0c13d8ebb1db22754765842b092a1de404d84590cee0b7416a82db1d920eac73f8ecf1d5a01c40708eb90b765c647c14ead89464f3273fc4652dde17d4733c7d11d5e11324eac2831da51de614180fd1da5116616a82db08b203e40788e91270a37ba22cc6790cee185422c8779084218e42f58e6705063b24769977f13a9399e3e28deb9da610d476b47c588421adc13082772ef63d842478f091ece10ac1538f5b2e6a173caaa870b1dd63d7c3ae81e52d7d1de622c824b0cf219ec16a82db04c21de47698f611d5a4e1413b80611cce38247dc94c927f51de622c824b05b609843bc94070f8a3a9473f8e008f8b09dc7dc86b70cf219dc33d82db0c2a0984030840108c6122c6f58def0f8a4fea6f5c67900c2086c013867b04ee3ee4200846304960b6c1308e67206a4fec6f2803d00fa1c243ec84b32f1a032c6f592510a264c7abc6c4b32f0712440d78290a80f37cca03884eaa1f017c0a0477988b219e433d82831d92016c3bc8e3d876a5e323bcc45905063b2402d82db1d22501c125867b1d9e1de403e803d0282386a3bcc4930e121f647e08ed688b30b5416d8261008238f422c82831da610c4a03807d26e21c243e9877920eb5bbc767477985b60a0ca03807d0dfe1124769827b1d76092c33d87d90946543c7028463016212e425981410e3215ac24b8e1b1cda3b643bc9075063a3b12a87c5130a4a543c73654078cee501aa87c19b0cf64c7c70d8f5d80ae050222cc26105b60b5471e8041078e092c35b867b0c2a123c7ae8e091be610c413b8e671f7201f438487d92a1e12acb778e0708b2144c2928deb03364c7c81a8de4addf11949fa550f9c1e125cb2584b308ca381a7aec24b0cf219dc16d82611eba108421884270bd618e47698f851eda16e413b8f13054e0dfeaaa837f1eed3d7602086771cfe3b4c7ae870f26e201f4a03c14f2a4139fe4278e678cf6053c0ae93bb1c4d38f602086771d223ab49c284311bde3d74387937100fa1f160a783171d3d0dfe1d6846f0f890a4633c86b905ba185495c8e970136501a125c6790cee0b6c8a5829106fe047cbd0831702d2053c1258ed71c8239b47488db70e6249843ec87051da603e433c867b086a15bcb7797830971092e1bf867705b65e8418b816905225e9433d86791cce092c00f803307fe0dfc33b82db2f420c5c0b4842108c6053c14881132a1e441437f870926121f640a48e3d1cbe15bc25c4e6785220b6c33b97a106fe0c5c0a78169023e5e94a878e671cfe39646db92610e0a5e4c88257a581fa03e47564e6785b619dcbd08317029e0dfc0b482910226543c21991050dfe1c2498487d9029238f431c8e5f1cce125c7e0550f85b619dcbd08317029e0dfc08f82911d12543c7318e1122095e861bf867b027a) (ReplayFast.packedGroup 6 0x51c425a850929a51cb6116872d1b95358e829849d0936412c82690510832555493a94eb0a9215742ee8cb50c42541c68e8d8309f6358a131c29b04c60b327add2f727713d4e6f38de5092a2ed48254f4980e6129c0d89395066249ba78dc053207a08dc8219045021a023c0b6903b00d6015482480231e22414c155904f206e0674047814f20a2040478d842f0ade125c82694d320723c7c2588f3d88c6520278fc7d30f9e4ce4b644f1b89260264080843b1ed6022c82493c500463c448298f0d207e01ac1559051206e15bc217819d246d3c3621d85cf26e6107a781c01d01420344826808b209e10ec713904a9dfb01bc08680ec9d5b067c14f87be9d57025c152934c9d130edc9bf4e279c4e04047ec87d3028e4142737c63920a539a614c829b053a0a84820903f2e92414a714c23703be0a74252904d1c4e38a4b924e61a08608f408182a127e20b3413190409c6b042c9e08f8b1c4e08f401f8e509b5b125c82944619b5a40fc14e810b1ed64144824904508c240f40ef8237209e5ca4714c7bb25c608926d6c68f20a60afc2e68235004238a2347c68f208638d4730468f9c6a3dbc824849d20a2526c3dd92e302161a3c0479321207a00846d682b12ef136b681f82ab0b7636b2730c10b2642042c4c29049093a008c04790510842526c827934b02061f4c25984632c96092a72fc3952089394607e807e9c7b023c71ac16d208938a692390449c4f10a48284e23a08e38660d290369c2b0a9ca3c43c189460f02707c3032089382e21c952c9b8f025c6e34def8b7612740818e091f16411423090512076051c2148def0fa5382608182ab0476005e21580169c0f067481b4e03a07604440cf8ee9208d380681b8dfda7864be26fbc6cd2a3537ce1bb90469bdf4d2c2084dcfa0a210a48274853893a16ec6e788529bd3372c78f93b29a2310dc7884a21984e4d74b124a1994324094215920e9433108c2139030881b1a4c2064a1594322854688850d0a0e28826ead13f0ade45ea6dec9c1138a13f44e64d8993d2287e3068a1e97a7182c3048bd29a9b18244f04cc98a0a142c6a64c9d99a613f46644bb589ee07ca5d6d1571f9a056c86c49f582b605840b1908e93df3b4c76484731be5279e1a0966084d3279c134826320b1279e82a826521c5275627e8ab091d72eb45d784fd1769213e4f389ee8f9333e418347c5936a29ac0978a60881b1a5434b8c9c8497092c864846f209d092e2398465209907d607e8e612ddd065e15f85d30952159c31940bf806a07d43e48400814b0b6c05280bf032e5e246d8979f014a37140cbc197017e19dc16d824b062e05b470c81e71d61092e7a28dd5032f02fc125867b05ba39bc6c481671d3d05162af9234817f092c16d80bf028a103433d8d89032d11666ea8f44881b06cc05f8145049619ec0b9829180a205020a2c1b3014a0b6c0bb9788817f02fc0d9824b0d7219dc32d82db0c2a0c5c0a2817105225e541bfc5cf09f10a4633d8f5c828b3c3416d8677028a384c0ce8e33062e053c717814b26721d0c75141459e1a19dc16d8317029e02fc181807104c2079c73184591eaa067408a814504f60a0c3948f171dae4d540f0885b1d123e04080978313a902fe05280bf1b723be47718f0d0819065e33b831706fd02fe05f8a04828f12542b78429096d02fe05f80a50cee0b6c0a38317029e065c6d48da1012603cc6ec86391bc20aac1484197817e051c78681968677008c20f419784c2116419d819703ce384a0cbc06b04c206740f38de50c723dbc1338e351c5600e41558473032d11667068e63242238ca19dce091c5e484472f422b9dae079c70d40bf817e051e32e8308817f051c13d8639017e029433b82db062e0cec1158a048677053c6d48dbd1bb2025c0808291892e4cda115c04f11d5051e31c827b014a196c6f0804f13e902fe15182ab1e35029605f82db0cee0a4418b80a500ea092c33d8f5d02e102fe16d867705220c5c0a780a504f6026c0a3824b0cba0b7416a826102d211640e287c504560cec427830d26ce12440f38e63017e3d547c0811501fa3c5c4eac097257d213e2b58303261a213c44285570e75213e01f82391df218e477a8efd105f125c78a47c59c46384c3e28e15045706442a594bd04551f160f08db70e521cbc9aa92e310b620ba22cc2910cee0b6c18b8169014a09ec0a382dd04c211647198e231c2607843e2482f9c520c0c7a98e1e8f8b3aac8ac8199035238549ec8e290e524d5442d4459852219dc16d8317029e029413d814705ba09840f38f171cc6078408a80bf26da1ca49aa8eab22b206a4744885b1ea90a46052809b028e092c33d82d505b60a447ae84591c4e39440ea87c50ad6054c01f8f411e8a3c549e6849500e63ce23e2c56b02a600fc2488f411e2a3d1222cc67b049602947ae807502e90a46052824b0cf60b6c148965b06ff389c0f38f4485233a7c07c8147014a09ec78181e100ce053c1bf82391dc618e40388f411e92125c14886ff220a3dfc210842b0f8a3cda148c2a7012e09843ae87bf049a06642fa829109463cf21bfc14f1d3e03e40a380a5007e0b7403d87090fb20dfc23184591e6e38f479e8f41092612cc210842b0f8b5dfc79c44598c723d047a484311c150dfe91080b51e6e008c7a084312c965bbc79e40a5828e00fc16d837f08b2)))) (q (q (ReplayFast.packedGroup 6 0x2ac8294def9bde3aaa5dace671bb5049e00984a7024e0ac47bb946a824f129c6f38de520862ed481b93c3024e1bfc9848235057a052c0d2904686a70c641a94f77821e40ec7b4d04f1ecf4114418c303206e20c48234dd3853a4dc49bd8dd29e7b41240208435047607d482687090fb21bfc9848435047601dc2508f21209240dc9e18f3d26da1c649c54f3d819606840a490389c0340dc0d28e009db741442168303208e40dc9e181a52ce539ee158946a9cbf0afc2e6946a9b5b0ecc688474f9cbe40ea0a6c301208901de03b97308293010411181f509663cf482640c18662410203bc4a7209e00cc03b841f0b7240dc3a7822320a207047c5814d02924f0c21a90430e5e498406092e30e0a40fc03e800704590706230819902b240ea0a6d0510e9e0524397926127864b8c21a8705024e374c81f4077829a498438281c11f1601dc81f80c12086413c9e181279ea63dfcb959048818300c409382b11cf501de0e08f8b029a4984382872f25c610843a78dd300ee410c0608126838305343988461087240ec82790510382410c09384111b5901de21b93c300ee413a6e9c23b1b9e001c112414da06e05340ce903b08c23e2c0a4d03702264f0c0a4414da06e044c0a64127a06e01a43a78113024e0acc15790472082069404b8dd31db64d32093d0370e9e044c01980250056004c6f38de501da3bf4077810f1f1640ec0ab819d26da4e1c930809500061c1481c807d024a049c7b34e7b9cf6414c2e982349ecf10846e14f498946413276dc223209d17462e8866a8e9f3b6c3a78f6720a51d3e76d829900621d3a78dd49d1b460cf276dc299004a00ac0188013207e0a74151904320823b6c95c82589db740fc1558eab8956414a733cde71bca2ed224ec497209a092c24e85f5075a399a73dc497209d20c60d2815710623d6c1118e6f828a01f2418c1a500d2088c0018009000a00fc9b6903d0e624ce49f793af0b7220c482585d320a6380e24b82ad269937ce0359041012e1bfc71187be9b9f08ecb90482fa092412c1d5849500da028421082230026128c31c9053105e40ec21f806f021a3bf49b38e97056640fc82090470b76067c73d8eaa905f118421f41c1a75e41240e0972920950706824856f087607047c590530082058c41741c1884215bc0d98223095201cc161843b0b963c847c581112092058c7bf87050e121d143ec849d0142380c7748df303811276111904d0496124c25844118952004c15a8efd003a099a055d03f03be412c0558755275e12742dd8dcf0821381e07c816300f9375e9f88235208207746e3c2a72d7d254e244840a8333066438dc02304ce410c7348461207603fc1dd904d01320ecc824904f090e092c24990510ade10bc25889530f9e381c3df4199909a06642e7903e8d1f004c14c82a10e35066681b84f7109a118481d806f1bce379482781990446171c2e590530556534c34790391e360274a55471b9dfa410a347c84d0b7240dc0ce868f208e088c6e394d320823d2481c4199a09e125c0cc468f9fda5d620cccf1120a5004e0cc8f8b0026108482780d520a254b421790488333004c8278145886a414203bcf7f2091004e828904f002606c48239037035640ec0d7938b0d1e412c249904d044615bc0ac8f690e621f6425c84630289004e6eb904f0446066481b8077207e413c11182a900251bb67379042844703f4080871a833316e4347904b03323e2c21d846120761a3c8258077207e03a406a841f267e008c82680890132053c81b94dd1bad06660cc8077207e0aa411190471eee3e0c37641998b721a3c82580e903323c848244199a786413c03b903f00d606647bf86ff26121efc006936d206d1c2e2118eda8d1f40dc828904f092a01dc81f868f207611840d381a91f1640e482380fd10a91a3e82781010d1e05643854f85829e023a7c1d2f701013dde0d4903b02ae40da7a9c0ff01f61c6e81d84611f151bb60d481ad20761bb481b407780ee1c6c81b4ddb8b9e08d203bd03700ee06640738f8b2786376c07c905127b24984382808100f610b401f904b291a40f26edc1ab207501de81b871b1f164f0c03b471b8e36118481d85cd0b9e414c8258ddb02b241426edc4612076413c0808ddb1baf06c4823471b81aa039c11a8021006a4c840a7846120763dac78690512092412c827870b24c65ca203bc19901ce3e2c03b93e5046a4fc438d904120a6025c1539037208a0c0c6eb904f20763d4c07e81a727164e1a03bd0370b9a414c2e7904b093a3e2c82590530b7206640a58731275e10442098077002200549c38f67855a383c823471ba07a08f438d4dd79f1603e482380e71bce37946eb903d047a410c31c90531bb6412c2e78e3d976a08d26edc199055a12742449337012e004482084130b724fc26ebcf8b01f2039c0f4948d27ca412c2dc85cd20a612747c1938320911bb66eb90388d1f051c3ec873088c31bb4825868f20a6118438d4dcb892a413a376c43b0dd9358e1de841e8e3718e482146ed821638f225ad053092e040c2dc8299206e01a40d28013207e0adc820871b0ff618942fa904d096a49d2009c1a500d21cb49a686ed26f6004c116472d801a003c6ed44b58836358c81b964b0b72149481c872d2086414404b829908c612d4827472d85320ac481f81e50e5912d60d080690206) (q (ReplayFast.packedGroup 6 0x6647c58017023640fc11d8f5320a24f0c21a80811e423cf20bece19209e05f400b811b207e0a740cc8f8b04763d4c1119049008210c40ee93050dfe003c99182248447092c820809f209e05f4055904b00e6005c08d903f053a06647c58f5300ce004c1d98223269a026482684a1272a03b482382bb096a02ac8258099209a128479042238496410404f904f0156412c03980170026088c157841f272a03b482382bb09690abe05584a72095092e0be8017023640fc0cc8f8b04763d4c785422383323e2c00b811b207e10846e941dd808210c4728417da09e005c08d903f053a3d4c0cc8f8b0476380482380ab209601cc24b849320a641340508ee88157413c2028017023640fc14e81991f1608ec7a980131c1202ac215849520a605f4820809f057603b481b822310ce0772111c1a5208e0b0403b80131bce37940d09039013a03b431b8635064e1b040fac51f032107760338e7c82fb046c81f81e5092a06647c5842b002e046c81f829d047608943aa93230dfe373c0048f4c823706647c580171ea6046c14c82bf20a60adc820904f02fa412c24b80971db641120bec17d209e046c15b9041057e414c07580171ea606647c5972b0b9e412499f824b209905f608d82bf20a6005c82782b72082025c15e9047053203747a981991f1610840fa903d03ba108424b8f5303323e2c0be81e900e206647c580770072010401b904907c2086a0eec017209e0abc82581dd04450abe0cc8f8b0b9e049a111c199080a10fa0fac03f047a01fc383877b04c507760cc8f8b047a40f40f4938282fb3864982411ba09e005c0cc8f8b0026379c6f28bb5209605f42dc85cd0b92414c15090450606411c18090370cd6069408d904d094614849ea417d976a412c00b82c303323e2c00993e5207a00fc11e81dd0e0e1dec7308eab28d5005e821801702fa0d4c81f417da09e410c00b807300260abc0be84970926414c82682b5014203b20bed04302fa07d482082a3209e088c0cc8f8b00ce0d5404b934d26f641a21aac2af03ea41040f290452086005c039817d0026032c71182b3070a03b431c82e10142414c130904d0bea3852157d043094e005a0fad043002e01cc0098460829b010421881f4802f0534825817d03323e2c009904f044610ac24a82af209a4ff49a587d306aa410404f9367207e18e42599053278a0aac00b8905047240f21aad04b02fa06647c5904f055e41349fe87bb25c60d54834903e86ab0d54123904b02fa06647c5904f055e41349fe87b51d5e05340098e5f26ce4d64829809d054e17d42279039023605fc49e4355855e413482581991f16413c215814d00260d5481f82b128d6397c9b385df12be414a1aac17d03323e2c9fe87b526aa0794151811b0c72414c7118dc705663d1a157c14d002602849b3903f209e412c0cc8f8b0c72414c1558017047240f415782db06aa4a1a157c1991f1618e4829904f0556005c11c903d0c7618f46f38de5055e1b04140821717f216cc247964a855f06647c582ab002e08e481e82af208210ac28e90490756214a157c2af28dd0536825817d1bce379424883950dde18e4829904f093a40fc32c871b209a0f040a6866a8e3706647c5842b0446004c9fe934b0fa612dc2b5905103ae051c81d449d84c212440cc8f8b0556005c11c903d04ee41040f2849c802f06647c58223002d1bbe16d83948d1f3d9c81d439582fa18e482981991f16413c922868f207e41141ca883120751a3e0cc8f8b055641141ca83852076411c0cf811b1e91127670a85f51e9107762158e5082fb413c31c905302fa40fc2dd904b00e6004c0ee8461894e3a5a0eec2230c72414c0be903f0b76412c2dc81dd267e41340cc8f8b2082092c824841187662132125c49b08623c220eec42102fa40fc0ee863920a60aac21b9049094e004c0398e97208206647c58041209e088c828817d207e125c12580a101da0acc9e18df300f9092e8278497044606647c58013209a092c24e83ad0bea15ac2b7844d20761f0c0ec9371029e3dfa0eec17d207e16e40cc8f8b002618e416b9053209e0aac2dd904b00e60774210843720a2412402084a71d2e03b48208411014212741c4856f2075077600984a703b910460cc8f8b0842413c8288223092e37cc703874e83bb01cc076802f083d05f682785b927e24104009863920a60a9c04b82b128d60d4c82581991f164fbc81e803f046a0774248806700ee088c251863b209a0ec4208924504c25e546eb83410ec21d949aa818f0dd61bbc9d4903902fa113a208c1991f164fbc81e803f056208d40ee93f100ce379c6f29359206e2664ba9852320710d4e1588bb483830d4c0c741998382414c0cc904b08761c6c78841998332410c734904f0446118481d903720a212540ce8159085210440089672838306648218e69209e088c230903b206e067403484970382412c82881591e3e051a208c159085238a20e0c43b206e0704828419988c240ec78184110332414a208d04f08c240ec00984111ca6412c713904c83333dbc824810d08c240ec781882f1f0a1a3c0cc904a8d1f413c828842f092e088c230903b206e067471383ab0d1e254a417cf6f209e118481d843b2096389c417904c8d1f4134251868e9ca7129415a8efc9c5306744a94def892a108c72940aba09640fc6f7903d1c52) (ReplayFast.packedGroup 6 0x2bc22841998332485271ad5c91cc907061a186e1038138a633482eb05da063cb784e2787f20ffc02d924a9c470bac0928f629c3308dc9384e158c06182c5d94e0f8b12187c2e04e09833e2162700c6710ce633ea6fec59504bd37ee14b828d06825d5a5bbc09726bd09a65bb826920ad37ce81790349bcf0c1c18482bd2ea5379626092f509da017c1fe83b309f1378e1ab82eb060d375e5fc84b319f25b7a6e9c2070b411c4602383d90e22029a2d0c6750f9a1a8c40787890b41372e305820910161e042d0ce950b41371e1a688588adb0b9434886bf09de04ac7ed856d252d218e1a6867d253a2164431856d0f4a5aca6c3d42d25b935e629986752a0935de28392dc9aeb085c10d8615276120de24a88369adf06740df4d6b825e2ab26b4cdab05fa04bc54c4d4f864e165c94194829a970b94a8949b5936a180c4e549b59366081c2ee89c90db219dc33a93491026203c3d2875b0f1236ac17b89b90c9a0b8c3e6852b2c0e26d4163823f184e08849ee4d118c065a42686c507095a56d2626c56725452ed633f9362975b1b5c1d0839f06ca4a4a1cac4a307292dde051826921c209ac87a4a2f81ae3d424ccc05f1da1262608380b892bf123c29f8c87090d254e3719466859703fc1bb831d059511b6232846d1bc524160af8ea325e639da474c1e51dfe216a324c6f50c92167a433c72b2a360cd242ac3430c2a5d8a429c14327fd20c608f81a7032120be08387c380ae02d23ddd73d03aa455a3dac20709220bf23b2c4fd24b91d3e02992c88e4759a42d0471b83621b3a381c5452cdd1bc630986df24491bbe36f93448ddb18243018d2a8d1f313c5988b9522a6314232cd35906ae18d69f8830c8ba70fcc47444618c9248aa1a9c49d08c219fc6b583530d9d149e34c84b589824bd4a6184ed027204dc20d8cf91f290d4e24e8b6d093a19fc6b58527096a180424e846106e2262445c83530c162f7c36985652a29149e24e8c4d093a19fc6b5976b096b175c6b4449d8aa6118633f867d0c8e190c6b78d77093a35d462a8b77040e0bdc3c2880f0b4a11842ef8d0c892350cc2d2446187aa124423044b380ba014c0ba449d8cfa19fc2eb8d76892313046a5435386a619f433f8d771af2175c33e8c551aea19f45bb86030c8e081ca144461878e0f549a18d4a889f186c14682970d7e0d04a85848a87c3123c2458395876a321a1aac6412be90d4e33f862915e10c9e0198ea6856f04bc54342af95be04bc542424b945e353a112c6af0d7a0e7a111c33f07410776b8181dd212605847da41dd82b605547d041c185b60e7a0ccca19086240aa0bec6d50aae5ddc0764157a1d22eb20a4c4c12a7d0516137876d05ed049e30c85b682371c8c09a40cb8d621abc24240c18cce0c12055c2c1279d01de23f9614802f047c0c84013942a42ea006c00d002640fc14e82ab0dd9004e009903b001a06647c58e0f208e0a7c7b490428027003400b810f1cd2410a006c00d1b96412c0659037002e03bc0cc8f8b209e125c2499053209a0eec009810f2076055c68890491eb63dfa009c00d002640fc0659037002e03bc0cc8f8b208608ec6fe4013a09e372c82581991f16125c82985d3024d0036009903f1c1e0032009c0ab002640f40ef8f29002640f40cc8f8b007e02ac00b80ef278601ea009c1991f164f0c055801701de046c821801306ea1c0c055801701de06647c5807b03ba000c0e040138236410c055800d206e005c06b81991f16004c0be81c10342067481c903b2782077437f870926461f6403b904b1c12414c36683731b76030203bc017206e067481d93c1034240e405580d301a206647c580771bce379427b814504460524824422380c20ecc9524145802e40dc0ce903b278206640a28f8a83bb005c81b819d20764f0407781991f16051404041c18236410c81b81991b0e3e2a0bed037002e03bc0cc8f8b01864be208dc0ab206e005c07781991f16043c81d819d25f102ae81b801701de06647c58067047608e4821903d021e413c81d8157033a046c3df86ff015600149c3411ba06e005c087903b033a06647c58157023502ae00b80ef033239bc7c5400da08e02ac81f81dd038241248278077012e41040f88099209a005c069972f207a003481b819902fa410c08882230dfe4c24a3e4223802e036411241c183ba00340019037034a005c07781991f160704821810f209e40ec21881571bf601f20e0c1dd012a40e404c904d012e41040069037034a005c0cc8f8b00ee004c11193c12076055c9b6872f0de20702111c223262e07c400b80d727e2376c125422383323e2c218801701b2379c6f287cf27e241142e483010cd659e429384632d75077681b81a5002e03bc06b81991f16019c3df934d0dfe4d2c827817d0446410c82481dd047a40f4a4693e50497412c2dc8dee844740dc0d281991f16019c00b80ef0f7e1bfc06c80d301a201dc6f38de502fa410c08890450602088c81e82259c6a5cac825422383d23a220bec01703323e2c087868e8237005c827903701de06647c58097001a41049b6890524c241243828f7e8157005c81b8221208e03bc03b801310aa0c3481c82eb031d005e055904b094e413c055904b00e606647c58017023640fc11d8f53002605f482393952082088c2dc935326461bfc82893c31d01088e82780ab2096))) (q (ReplayFast.packedGroup 6 0x13249ff8cdd068224e435c86ab154a0d34bb084ed076a214442586c9227e1a047b18b0c90a31afc9ff84c90e421aac35c834119ba2a9427683b5265204ac1a695d51dc22bfc54782e52cc6482c4e6484b8d222bfcaed94488e4333741a18ab919ba2ba41a18341099224e466e85130e422bfc55293b718d20d343648681161a1df49974721a76e1a44634884b26d22a9455c92bf069a593436486450c8e0c7c1538aff012a1fe43ff94492e7206dc0dd88cf15d21b9c96f873d0e41061e35f84c9127219bc1a1855d0d22061c4288b370ff22174a6f861d0abe156cb7c86b30d7a4a32428c18706860d0454995d110a2061c1a188630a0e29f41728a012b9e3b845544a018d2224e494b4863830e0d0cb168a7c90a3061c1a18ab0830f0d0c1a0855d030e21449e38c0890a3061c3488341127229eca6d834d10ba214496295cb15063b8453f86218a0e371a26dc1f30619061e35f817b19ba0d0c1a085130d721aac50084db0a6a14cc4318a991122225454b8c911dc22a8c54a85071aee21bc42c8577055a18841a886e724161cf40ea89b9030e06e418b911289b728048b794db05ca371c42e878105f204ac26d932915c145be1a08a9c940324e4734417b868224e40bd814322de4b44734834306824b4c5438a9d1562536c50096dca5a74b4c9948b36a5a7218c9948db2a5a30d040a1855d25a22c04299932915d54b461a0855d154e1574548869712720d042ae916f0cde212c9b4817b06420d1c2af8b4f0286132427c932916022bac27e8ce72aad45be66e855d162a0d040a1817b19ba0d0c49c916ea57f0d34348884b0d924da432396d8a2df4ca434893b718d21fe4425885d26d22a9455c834d22de5b62907d2d70519304617b8c10a1271ae4355920e99bb15242ae834119ba24e41a192bf14f60d0c1a0893919ba4afc35986bf21262a9c54e8a990d2235e4b3589b8a57f1acc35f869721264b4454192c50f3e59ac95f52d1a1264b428a2caa909f62ac2849cf3525ea424c8a252d18bd259ac33a869725a22b3c5568ae1157e1c9c4e052d185ca19d434b9569252e4b44b1e812f29ce1a044dd834d0d914b46172867324a61a8c94b87a5025e539c2ec89bb28e65acc1039592a57f26dc5488a87257e29f2962c6732b121fe295fc34d25414a9659b834d1b6549ce90e93d299bb0d0466e52718cce379a66ec5dd19b940de1728207206d45661a68b4699bb17a42ad8c910992107c27c4b37955a14cc5584939a2b217a449c424d8be2093249cd1590bbe45642f292710d7e0d042af855b0a92157426496f906861acc35e92730c062cdc66e8b132b86543430e834d0c7e24e495c52738bca1acc35e92730c3a4a3631f88dd257149ceae18b08a4e3456492ac5e524a945662a483410aba132435f86b30d7a237427c927127fe4cfc2e591590c7d49c62af855b09921ae43558b4f077a370a937d55509f148260ea920924e2180c93789c6a4e304f45468f0927224272937c13d28e642740dc8ab2a4ab2c443018b06a48f1a0c2f54cdd8c0633746728c712eea2d42673c6b90d5617441864b45968a180c5a34cdd99ba180c673522b86862ae290ac1b91539484654c812f1371483e2e88308a417132497a913f2986214c7b1933ea4132be43018afca2b31324b7c855b0abe4ae28a2c8532bc210dca5d42a585520a948ca513f89925be487ad2f521d3531482b50d99e122bf2864c9bd155206e45615093a7a2132479a83e7211f1764b7b4c5d8c0a2c4260dc605151930266048c1b29b6317283ec605160941a635997069d7b197433186691d794166ba18528a0af04dc09c8036837f066c0df4e0f8d02383a32cc2ef0cb141560ce93b8828f04040a350538a6656aa648c455192141463039474a09f1a74bb3504d8932535242ac6e110a91c2e24a870a893b15ac24e504b8a8a5a02223d31b088d3cfe3098f3ea09303c4ba2475f85b61d7a823c2b3261941160389726a0870c3cb994f7f8c2a3dfa820c0932e8140fe260975c86db0db4b1944778ce611da81ec6152d851b16a6f86c4a0770d0cb8050398c2a5b8281bc603285140a634a907ca04b125c96950238ce65562810c6112add07c60f891449fdb0d0cb7f4fb98c0e599a7dac60b25dd05460aa81509f171a749de4f858a7e5aba7c1c69b2d9d3dfe1a196c69eef150c2bf4f698c0654d27b3c33f251934862978d209ec70bb4b004f5b8c2651927a9c10724413d46337867518a53d3608380b49e93017495241bf81e606fa7a3c2b127993cf609d813d00be4d02794c2652e993c7e02d83b508fe0ff20fac1af023e07d21c5c38107161b02785c52524a1286615d92728333066450c842d08521094811419983323c2c219842f20513c2e9048435204106660cc920a8b47168c8fa4f09939606e455b4f038a6a0f5c27e92d09dff19bc27e84bd104e56843fb846d0a29162e2c1858b2af137be31487ee98d7185416d8d752d8d31969d78dee98431874ae14c0f82720fbc2784b9da2a656a46514b37966e31946358c2119ae543441d8347069a202c607915305d62e7476dc3411da318d419a4eab846207ea753c67327f13a0640585810b3d39f62a187969cef0bac1b583069cdf16349734e698cde4daa733c61b256121ee33c887a9cc319c42c1860924aa517272fc05b290d1bbe33d86ee9ca7) (q (ReplayFast.packedGroup 6 0x1afc359857f0aa615541a0834301c60d0c02782b503960c5a15ec66729450ad64c0817b0aaa0d0c0e888510aa203b408c93b70682154c15a84b30cd20b8c17684f90d8a33e415e88cf0c3a3c44ae185e512811b1630e93b702f60d041a186bf0d7a008c1d9841b090a233c05a86c51bf621740fe95c30f0230424c0c5550aa203b416a906889673ba425948cf9942325c65893ab1919164e35986bd257218ac31f42bd8d7e1af4058848a809f013c1a083430d721aac2a9940d057a130481f942f2a060c9c48b8cf929ea424c6f342bd809e020c1a089b915321414552404f86820d0c35c86ab0aaa233c2c98939057a19a417784f90522154c2a8898101da013c0ba49398036009403789389283325464f8caf191638dc654429182e60a440bb48cf8d7e1accbbb42bd860e0c2415e855306e5164e260903f285e540ca628137122e164c938417f8d560d0c0bf8941119e2804344942f0256154c55c82f90f12211466b8aba94030b8c73849179ce2245c67c48cf919e05fa4f9c84d29e925061a18a7c919f540ca7a8551119d245e1d994c28d13540c26084f9086e0ecc2ee884c82ff020c0bd83430aa605fc55689bb1576140c34485e9155108be2808aa882ff1afc359857f0682154c2aa83430d7a27cc35f86b30afe15542a98551039626041a1834101c605ec96d86b90d561af444e80ed02fe11440588851090a245c27b83b319f2339c186866b025208bc9658596922f1ae435594f509f232e433484cb061a08bc01b4851878249d427c417f8d6659ac9db817b068605fa259c2bf061905fe5568aaf156e4eac555411981ba40fca179503298605a41d9885081071af41a1834102fe155435986bf0afe154c2a881cb2cd6038c041811915762ae4437861d08eb0b5431f4119913a03b2071c07100e6038c27c837329b1020e0bf85550d661afc2bf85530aa2072c1a1834102f64b6c08c8917130206cc0a7808302da12cc1b980ed11b20d3423a90bc89671acc35e84b304f24492259c17f0aaa1afc2a986b30aa215fc0e5811906860d040bd89171302020c25982d50532037435f86b30afe05b42aa92db0396053c8348ee914020d2c5588b1d063a42cc87d8ffd239e25048cc4b1da1ae3f24891956528612ac689a831d238d280689c9207217a441c8ed901f2366250607e803d0476385a259c6b30d7a0afca05408382fe155435986bf0afe154c2a881cb06860d0448b898102ea250402784f92de60af4846404f809e008c20a808a809f0d041a18a010966020c027884d04660c2c823920e9283072c1b980ed2de60c2c0178f0d09f1245e81f942f2a065314a618169076628041b9972b061504660bf86b32cd61afc2bf81cb0aa2154c2aa8341068604640958169281a260481f950329860ecc500837301da0c1c48b893f2c5e2502500c0dd10a333e4428498186860d040b4940d1302411c1b992d7057a0c241778f5d206a0a324c0c1690d721aacb76830b197241140a08f5d206a00747a3828c823305fc359966b02f60d0435f85530afe155496d814f06861af44c08aa713e6280430e8119221e38b489d4a01954e21bc5524119868241a413c82852082280424b8ab1022e046488390fb20b603dc4488f42956344e486b906506a20d3c08a80f7270d28068888e2d227927ce823954506e526060a79097212a432c04a81a11b6e4ce49308981208e0dcc85a82990582040ca6984972199260684a8069029e42f44c08fa902da42ea4c0c70501fa3dccbc28e03218e430c6d690cc88eb0d34b599139240e441c80f879f0f3a025408b847501fa1e3490e86cb253a125c3239387054e0c7a49cc14102e9218e93d950e90a34c9c3e4484b81e2505a23ac1a30342441a157d21113e505fe0bd8341068605fc157855315210abe35986bf0d721aac35e82af027a13044319342855f29ec53e834d0d862a1434a888b285e2a0c339852f0afe15542a881b3145e49341b996b31c424224903879f08ea1f7454092af11c905fe0bd834106861afc35c86ab0d662144361855502fe5a540e8857e82ff1acc35f857f068205ec2aa92db0d661aac35c86bf0686214442586bd04c206cc4c0810b021e2ac409e893914020b94b59834d163a3f6c3ce8783240e407c8ed8095055e487411e806702fe40943654ab18aa213049a1903f285e04ec09094c309821ae435588cf0cd528065578aad1ad61b2249cd211212a37a484b4851927221442a98aa69273154c57b48518aa615444288aeb09824d0c81f942f0276048433594c3119f171c7904851abb21b22425c9c31372212c2a989ce909726ec425885109823cd497a886389f240fc19384370276129c0908dc290a30d3417286950cea2704297857f03665acc71087830f3e1f74472859d0bc6271a425c9bb1b8e2732364d4b128491a265578aad157229f434489ba8adb5df44e6417b8a9205ea0c3c4fd150505ee66e83410aba24e40c3817b162a15745808aa715d61a5c299956282f7061c66e8343068215b40bd86c88e43211490c46c98aba1324994812b1e7a048427c8abb16022a4455389cf05ca142cb31943d068e19fc6738b0e82f70d0435f817b10964ffa2b6c55d1629061e0bd8cdd06860d0449c81870e422ae43648aff09922a942b68a8e9097132435f84ed076a1ae4355920b1dc249ba364c7210d7e) (ReplayFast.packedGroup 6 0x81c2f28ae283c705ec027959d0bb62b8c6e981b78c062b9a071c17b009e1afc095804925ea567404180e315da29540db84dd03c620ec34386430cfe2bec2ed8af9040e12446d541e3809e1e046d582070bca2be20dbd501097a0b9434b866f0f021f743fc8dab058a23920bfc1b90b2504c63ff81b90ae5038e1a0817b01c605fc2b392db09fa020c341804f02620d1c1a181d5062e475489b8279063a4722098c04901c614cc27e812f02fe06dc25e8347026204b4210808305ca1a5c33781e31106221c3678a590cfe5694342883b10861f749f0880311ca0ebc2b884710b15078e02480e30a6613f4097817f036e04c40968083025612f41a5834909fa14cc172868b29a2164c41d8841108615dc0ff81b306ee1e343ee87f10eb2200c0b880b711ca14542b88075075a124c121806b262106de0bd86b3068e159c949812b116a22c44e18593036605c404292a282ff04c40248421010605ec0db8a53097a13f429982e50d2e19bc34594d12bea20ec421878d0fba1fc4401831f11ca16740bf41b789fa012404182e502f606dca6882070bca2bba0dbc4fd01060b940db94d082ff14542b885f308da05fa0dbc1310092108404182e5040e12f427e85330d2e1a2cafa883b10861e343ee87f110060c7c47285150ae211c42f9817f89260f6a071c12b009e1afc07192f502fe2c0427e8aea82ff3dd404140e38d16020c0bd80e31b8e0b94095883b0f0236ac35f92f515d6078c2f640e39b8e2bda024c08305ca05ec0bf82f50092038c6e38acd15ee12f40db8b0903c712f434594d1107607f43ee88e5078e049c2c68b1320022c3a0dbc6fb20a5038e024817f02f6013c35f812b25ea567404182e50d2e038c560868b29a257d441d81fd101606dc0f1824d95de081c52941e382f62bcc0bd8af1116a227c1a086b90d56400430284bb15a215940f183e507ea33e42b3866b25b60af496541e382f61afc35e81272a3212120dbcaf31cea175c57740e38092227c098812d02fe05ec02786bf02564bd4ace808305ca1a5c25e868b29a257d441d81fd0f1a1f743f880b711ca0f1c2ce80e307960f440f181b7049a1634093424d960a1b3c1a3831f0be614520f1c68b03fa20ec33782610cfe40049f0858103c6049c45f86eb0c1d06de0bd83410d7e1af44638b0315ae049c2c78591091e159c05892db057a00da071cac5024e2b242c69001158d01260bf86bf02564bd40418dc715d60bd40bf868b108a1e94421880310761e3404182e529a201240fe883902f6013c35f812b01c64bd4ace86972bea22b455f88a915be255c0a782610b2606dc0dd8761068e0c8418f837b022e078414d81350e3e1d7437287bf049a11142568407093d1d86457817b009e5674359856725261594af792b925462b3c374c0af089d164e34584d5908612ce401857285eb1afc09592f5009e2b8402786bf02564bd40bf817b2b3a020c172869715da12f434595f510761f7447294d1058b0f1c0fe859d15f2049c57e858d20022bea0bfc6bf02564bd4027817f15861404570417f8d7e04ac97a84fd0a0e2afa071c12b0d06013c35f80e325ea2852071c17f01c606e4341804f0686075413fc31722ad05fe44f80e301060b9434b812b02f61afc35589c3137a14b40bf89c704fe2704162963d0b1a486441d94d10fba07f447283c7024d0b1625e9001139509fe43684c109e6538ca7083f7137e33e46aa89c904fe272a0bfd7a329a1038e027933302562b8435f92f481071afc09592f5068229ec1a080e302f62a6c0278a9d010605fc54a427f8c0a56920bfc3410bca2a7c81486031545020e1a080e3149205ec54d84bd112222540278a9d026204b4908814f0d7e0d0c549808318561af490c883b0fba137c82983c707a20f2c54f85d7152e2a84551900105ce0bd437586e90ec21ca4114848f04c209fc144828521c643841628d9481c70d0454c40838d7e0d04027812b25ea2a6427e8a9c809f020c26a85dd06820d0c35986bd0aa615544a0804f02fe12cc02786bf0d6615fc2a984d506860d042aa88d90aa2038c0e5859301d905fe260903f298a530c20d8ce711b233e2027c04f02fe0d3435f86b30afe06cc2a885550aa613542ee834106861af4b59879d243a1b2ca6d861d0c7e038c46a92b889ab15542a884d52a063c84a6144d58d660d0c50084d5145e154c35e81d10aa2043c4c0c6330c7d233e2f189c7136a26da362c1591f2d135626a85550d7e1acc35e857f0aa2072c4c08e7b18ae233a26ac6b32cd61554027817f0ad605ec1a083430d7a28040d9855312820c3417184d5163a1b1458a8aeb161e12f45584b1d8d8a2c5462a835327e513560d986b32cd6013c0bf84d5069a5acc3ce921d29b64a743408b0c89ab1accb358083162a2bac58784d5156340045894981930213e2500c6bf0d6615fa4c0c5530aa219a41a083430d7e1acc35e857f12820c344c082b105ba51aa4c0c0710d661af431f82bf27ca49349f8828c92830dcc159954491bf0a7408197850476237a467c6ab0d7238f2428c37d2736335a362c34d1fb60df43ce921d25562a3a259c553139e2bac2828b14856b5764575404f81060d0435c86ab0d66013cb3582b5096626e454c85030bd22a52259d66b098240fca179503298a13e419384370aa233e46e142b58682225a027c341112e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac024849102f62bd446888d50682013c57f86bf0d7a179499788e5078e049c24780b104f112d623687e302f612440248af5097a013c57f9053096a2b2a236c7a310c21e1c3c9834b09220d040248aa505ca0bdc0fe846d08e3317456d446d892201241a5847102f6234446a8341154a1acc2368b150aca136c1a3836f06e23ad407692b9048e02bc14644db8aca159c94992b90dd24a8a26ac49100920d04552834b09aa1e1c9ba44d5809e01240bd84912bf62bd43f18aff284a4cbc1a58341154a0b9434b9297096b1244024925489671a0494e449f937a3a0c54a44918d6659ac24f849102f6013c35f8341030e0f6cace847106960d0c0ea813d096a12cc26a8a9913821424098878126ea35a410385e328e513561a0834b08e21afc0c383db0922127c25a804f0686075409e84b3119e13ec0dc80792c8e04bc39a44b5949226cc7418a50896712cc0dc84b509fe04bc84e44b58bd22afa259c5e91379127e238849102f6013c35986bf030e0f6c1a583432cd6127c2f48ac0895b178c577449f95be075409e89c3037204bc24f449182f6013c1a0818706962bb435f83db09222a7224fc503213912463598ae1092259ac4e286c90a0617a45614491acd64cca238c17b06862abc35f83430092061c2388ab907b62ab2238c04f068611c424885e922891246024922a88e301241a18ab906860d041a586b3152659aca5386c8888b1a5434b8c0686970d2c027817b2be6061c35f85e907b629fc54186730bc62a246888a8c87b717a42f183da87c3178c54443db89823cd427c8de507c621321d7c6712b590d2e0248a8e86931afc35e83e0830f05ec0c380490bba2bd20c3c049009e0d2c2ef85dd068201241a18349075e227c55288d5139a2b2c1ed8ae9097a11143cf885d08da061c58a446d8d661af41a68a432b021b2a222c7dd20a6175c58343db8d7e1ae435584b4875f0ebc28485dd15950ebe0dc83af06fa0d1c36785dd154a5acc58a43af8a5a12cc3d1434b8bba2bfa1a4c5dd157105fe260817e858b0ecc2b2841e82ff13b420894c2809305fc02482c526ea1e24422827f009e0d2490c8ae10a021a2a1a4c17f00920b149ba8789108a09fc03282e5009e1afc35c8349117a54449f9868b160219fc2868afb0a4e27121a4c17f00920b149ba8789108a486413fc17f058a0124027817b06861afc35c86ab06920d2c1ed827f075e3cd2203c9bf0c12271a1d7c437298509fe26093750f021e7c44f88a3158214b413f92a1075e26f213fc8a3113e4dd43c38803068e0d34566827f287615cc33f90c90a4e2b1a13fc8a30982142c97a84ed04fe26f21edc04902fe0d240bd804f2b3a50841628abf26ea1e2442295830bbe2b921a5c34902fe0124027817b068657941a5942115522ab40bf8049058a013c0bd83432bca0b9434b92971dc22acc304860319810ebea6182f509da0ecc7b1884c852305cc1488031099a04843be96b68697013c0bd83432bca0d240bf80490d7e0d2c9e88aa886975084556434982fe0b14024804f26ea1e24422958315f6013c190c5df15850c7e33791ba858b013c1a08a9d02f60d040278c2b02fe0124162831f09fa2a6218fc341222e2a62162c34106860b1454942f589824bd4a619057076613b2162c4c102f60d04027817f00921afc35c86ab112e224c162850b0a0e4bd427689b9152a0f1c77093d107be2a5c54f905712923d8c55042c59126225c2608c2b058a48544dc92f5026e04e417a883b0f020be41718f4f27d90bd644988970d0a4b7433f8aa70a4e2a82162c2c505f212cc3c342c58c8e135434242b7889e18fa13fc1390982530c48b83b30cce136c82b41ff8cfe31420bfc04f0d7e1ae43558a87111e222c0bf850b0a0e13f44db8a7f15064bd479a93d107be2a2482b8ee115020f1c26089491ec62a2a0bfc17b009e2a1c1a18a7d2be607fc0bf89b683ff540435c86bf068601241a08a7b02f62a1453e8dc71522222c44787dd284a2a0c29393ec830f1acc35e86290d9e159431f856706de31f2099c10b0e4901260ff804f00921a0c1a1813314660adc0ea81870d060d0c53e89b7037209fa15bc17b0266013c34181ff009228cc09586bf0d7a0adc0d98171150a11ec5418a7f150e486441d87dd11ca0f1c1e8848f15010ade024804f0d0607fc519817b2be6164c5434133856e013c02481ff0266061c0bd95f30686305c4fb81b90a16164a15bc049026626dc0248683009e07fc0998187140605ecaf9834302fe29f20c3cc41056e27ea099c1ff009e01240998187150d04ce0278049150e07fc02482c502662a0a162c17b00922a12099c12b029e013c0bd80492be61a2c16285931076045c0d987dd02e2239402581330e3e4c5c9848db70876443c385910c858b12f4345883b0fe2145a0f1c66f2b59020e00e974e809304ac0bd834106861afc355804903c6020c26084f327a2538c1fb889d128a33e47388279a5960af4121c1af25b5020e1a18049155a0d0c0bd8049155e12f402789d503c6020c172824303fa1a2c41d87dd11ca0f1c093858d156e400455a42438686012402789d5196e020a0f1c0490106013c1a181e313aa2acc5258207196d078e0f181ff8d7e58220f1c34300922ab2071c34d10a1012635f812b00924bd4041869701c629440f18ae50cfe1a1c41d87811b56) (ReplayFast.packedGroup 6 0x29fc5618d791379227e3058bb68623157418848998c12180c67848778a6e2af23b7c5331585127e9fb864524b90eae29b83d710ee190c322944312e90c461d5876f093e006c369831106c21fbcab9862f0c720e7c1ce96970691127e55f876f11322b043698a7f158659ac24f48998ede19dc1d586130a861e5c2ab83451117006ca1f86130da6156495c863f1ca64a8a3b7cabf0aa62b14560876f110b563c565476f8ede22063018ac890eb097cbab82b925251dbe297876e90d3150c309857f08a2041ca43847100464942413c60b0c062f02403c52f15811dbe06995f515950eae55e8abf100e38043b783ab2aee34221d5c3d70c1214dc71b83ab0bba34623b7c76f1a0d201e55e8e01100e341c67b96850a6e56b468448079c02034c29888070c1221a467f8d010886209c3fb85150c8a4e3a434c6091c6e14c40698d1d1dfe154c68748079c0233ec3b7c4bd245e34521d5c0d32f0d055e1a183a681cb19fc9c740e19a025a1c68b40d38d262b22038c613248501961f195fe8037006c038876f00ca0c4400d4071900e006a014c3ab07b1006e00d8884804f184c2f64025825e50ea00dc89f004a006c1878064804b531401380288037009c07080d3004a006c038814f298a52ca038d4c5127221a2037c2371b7100a645c88d1121622ac29994211115009e03280e50dc6055c013834305b6185437780291102535c485806e805301942f2834301a6006c2a180b518d5009e01385430a8200a2037c07100de21d444c8f9d046e3e7a44cc239047a42aa013c8990036055c012813b004e085403280e50bca18ec47e88c11216386c78e90a491830194072867b07365d2a44cc01b02ae009409d8027042a179447e887525ea242a440c0650686039400d80271f0e4d5a43ac07100de427c7cd823b214515f68558f9f0472428a0ecc42722bd055e03281cd1101055629e931480e7440c85a406580ca15f40398881113d01ce0ab80651132038406988b903b206e403994d702a901ce44c8157117206e4070806501a60764039806f1fae437c8a788750472451a43ac065004a53149dd415782ae01942f4887484ff4c8c37f8dce84db09b4710415780ca0c5c0ab407380e609fc47b415580de27d47d681551f3109fe2f488e080e7055c341831700cb01940ab831311ee2ccc47889ab11da19fc44f807300de10fc1e3922911e901960ab831311a2019433f88c080cb26ac599815706260194072899f123e269cbb594bd0c1618244bd890f12d620ec13f87810de2533446e94af1265230644f807300de10fc1e389ab2b0620ec460891b24522a32460c80b0c1e2302440d74b110126ae2f2889e92f701cc3458cd71356530c2a98b2112f52cee302938e9667177c44f4b2189fa22e258ec6952e1528be2c187b491031b7c7bb802890ff186c14b487d9c22412243bc6091e0500a62f2802890e318242c1957482af055c438887d298a21da43ec073298624e2438c87d02ae21c4269893890fb01bc43e812b02ea134c485487d963a055c269887d127221fa43ec07329ea134cb8f88b90aa624e40398071004a006c09f8881216e42b4517887d0b76570a0abc06f02ae03840698e6a963b01c484697152b8237fca064ab18dbe18fa549c23d1fe128be039807118421752501c4c31b35280615c8ebc93f75ba42f549f7a0460be432686532661275635092fe936b042ca9684f492af0b1427c4949989a0d8cb3b4945a8be4cf42fc494180a2022a48bce211571233e6248af8917f2c8459948bd80920a3a458c5f523a122be04e93b49147228c843810320f5228e07a80f723a5227627786a90ba12176029885d0116035c9f281e92805224e049809920c5148629084a32d75189e24b82a10c4d0cd61a083349123150427a486dacaa5bd2430d05709e1217602981e90bca086a268c69b0cd6133e26884ce90831df42659508899f133c01b47ff812e02648e644b7892e12da3efc05304351e8e2ee83da8f3b06ac2bf4793a06a543c2db4761890648823aec05904351cd629a8a548e3f072c08846fb8d221a5c65946eb8dd606840ce81a522291bae375819b0346436a375d0d3219d1ba60c8833c865f027c82e41ad835a0cbc5a746e599de348c1ea8d368d9310ac84d4655a2da41bc132917a8c1f160c10385a48be750b434245ed8cf63bca2cec33f0669164e28084fd1779162eaca8577967608141038ba08ae71b4c31f45718a6e2afa293c0550801148e574853715b5145e95b800c89b7498c6db44d5a09a3bb4b9244b58c160b1c10287228923148c0a1961b09dd11c62458df9090911b62368d3b0c1a2fd2236c60b0c122f421a5cbfd17ea181c6c64279840e5814a66421d864e08720c3c58328b905ee1b79708825354fc33292e6809f0bbc09440498092061c248804f15d21afc9f6404f89220d040248aa50d2e013c0bd95fb069611b413c8b071ba6297213cc46d09220d040248aa50d2e013c0bd95fb069609e40fe925284f31244024827915b605ec57a84bd069619d49178b1084f30d2c33a84910092013c1a08aa50d2e05ecafd846d0dea1f7c13c446d892201240bd8af5097a0d2c1a08aa505ca1a5c0c38b0d0cea1afc35c86ab0d6611b40fe828b1b561dfc58885890c0a195456d8681162a15941a4446d8922012425a8b0708da1f8c238827989aa)) (q (ReplayFast.packedGroup 6 0x1d1c106505dab1629fa794c3111a0537ee3028a68974f45e45d34ad395a62b424bdc30f12f5300e2c68dfa9293184c4a4436986d2300a445c6752e210eae27e83aa896f15344454103820612da500c0f11e51118632084608e5b031439640bf83d202fa1c6c101071920de07c883691270254449432d865a2802825c4c52095060635586a7052e060414a505b8cea54aa82bc6752b6d414e19897729c330a7470c503d8d2649fa324c6710c9139fe2498e7e933f1a744cf4edd8cde5d82127c06b049d2ef61778bbc8e47182c39147fd8a5a1ff23b2c5330ec925ee370897a86db039c1b6447787a211da756c3432079118634f84608e5b030c39640ff81fe3ab205fc021017d2c86a3b8b20871b125476e416182c20e324bac69724a5164e2c992b48b0f58ec4ba43cd879a161c2cf504d834e2382691cab3138e06e457c4bd7a57a2a1a5dcc6df2c0d164e5dc85930a0e2f5a22dc8531a46116a50ec3d507a62872515c5010a1a28aa822d5af2be941062968aeea0532bcc2988ad88d5f1abc359828e85070a0c9b0502582560552811cae50a662bea569c52d15a5375e6eb8ae49ffb2a0c29b8a809f932b9c29b8ad897171a445c54529853a5cda0c5c18b0cd25da20c5c18b0a5138a61a186151c521d7a5a3c6970d262d1a6c2c6932d1613f46c24f9f9ac213f46c04c5998b23112664ca4f0c0a296a511ccc914453e5e575853715b93e56556853715551cd639a8a4e9f0f2b8c29b8ad49e9f3854acb8cda9e93181c6c74f47abae580a7a1d61715f93bfe3498b129cf739ec5284b619dfe56ec5b0436386c6546a79ec10705253c3642993289e07186c2f64c798cf631e273ecaef0a622b52325c6790c2e39f224fc49f0c96137a77fc53314a92c062998b00888f111cbaf4ef39c520a3a776c6e1073e0e840e188d09dd30dac3744edbae0a0c32729d3f11ca53b46ac48a829d2f00dc4d596549d131334b7b462f86de18bcb3b4b3387ce2cca741c61924d139ee29b8a4e9cd716bc4364b8b8d262e2a729c23505620a3a6c3c2031b0d2cce2c683f7166538f60d885689c6f0c3c71ac35f06152fae5f584fd178d38b6533860d157938a6ab382929c4f247c7384e0389823452700d015217605748ab4dfb8b1e27ca6fcc6672d6d37a606c80e903ad375e29b8ad69b9f1814221957c9b8f1874b3b4a2da50632e2511ca2d09fa288a6c6c2eb1da135e629d86c0843300d401182189aef4fc49f2828e9ad307349804ca98d2e32a269bd6a516dd348e25188538a7a214a68cd5ed1661345e06a80d90ad131ae1a18c6a9a2b19ec33586a909dd343e33d869b098619aa683c457088d2cce33d88b916650d9e1b3836901d93406024829499ff151467f84ef09da0f8c8744cff8a8a131445c90e907e613d23aec28f0eba0a4a67dc0a525d133e67138f3e99ef2c7456f48018cfa14b44004cf1a07e0ff4a814cc189863302677c4ab0fdd088e1ab822299db14bc5774ce785de0c2266ecdab26ba290a5d6c3611759330633d869b1c6932de34886931b1d32a63498ca699430d7c0764c578832530a3b7c76f157d21de62b8ac08ae321dc2b88ce8992b14bc25e941d26e931ce995834703665a0a5dfc3c72a052cf636f8f76804b141401248998dc65112403c807157d087610e964a87b70a4c0f7875c86232264188867b167a0dac17582730d9e2efc26083db0d7e58c2601c2eb035e3c6c1864bbf85d63b6a59ec31111322b142ee8553177e313459e8c4d01a629fc55e8a4d0c12081c9294b3d81a6300c6398b3d0c12374a5dfc54507b5227e1ad833f113e1fba4a4c2df0c7d227ebb993589133209c1b08948904f2b2c44f8ca911320d04413889f195222641a08bbf0c0e345244cc6010da60c4434c85ed11321b4c18886010d3217b467686051a29227e36983110d322b146548601192a328444f4c958d321b4c3048601192a2af2658c3c702564c2a654cca91589222e2ab888a995329fcbb58a4c99430d142f64c95809217b2646c2492b6131f61248a8c975b0c3c5d6481590122054ad84c7989822eda62ec8b909dd315e2988abc98ab58c49494c4d958614d455e4c4181ae48fa615c0d901d2074260bc56501d930466088c1708d211948404c17a3de11cc8424c11a10e47e423791f09813159c95d4c0583de51fa4a4c6cf0bd522ae2b28948910b042405c431186222afa197d4330c1d0c461888553158a2204369966b11550c462a988850621006e00d832e915f006c45744d180361342267c01b099d21b600d886c90c3006c43048418036210217ac01b05e9046600d811897fb006c7a44bc18036375a5dec01b1c512eb600d8bac976f006c7a7417d803605f24a4c01b12912e8600d8e88969f006cb9740ab803602aa3e4c01b0f912cce00d94aa9643006c60249ab80364b2a4d3c01b2a91267e00d94ca92f7006cbb249758036590a169c01b05a50d8e00d836292d7006c951436580360d9249cc01b18f124ce00d9078923f006c67c491b803658da487c01b2c31242e00d8f9491fb006ca2d48f780363a5a47ac01b279923c600d93948e77006c39d48ed80364ae2470c01b2499237600d8ee891a3006c94340ed803603b201bc01b006d22e600d921686232b2c18885531c022b143b78881117123061a396769173034c37a883d255a5a3456348ab81a6) (q (ReplayFast.packedGroup 6 0x319e6c09216939f18442a9915d24423dfc472c5530a9234c443183c718ce23947cb89cf1ac307340b94c678aa6152469883c7061e23947cb89cf98ce19fc342883b0fba273a633d63d1ac2445c63348e58cfa4b7441d87dd11c948f650a8863061e05d2915c2eb1f0548661a182971ea60e9a5a5ce7b23ee2d2a90bc2eb06ae0c3290ac60d1cd1383e29d857e8f37335c3cd8e0e9bf737ec53a5211821a0a5a907c66f0d1620ecb248a8ca4174e3c3498a8c9efb39a45484d438c320a5a5a5ce692bea1a5c5a549538c3219e44a983431ea6071c0e78387024e3df4333833693ff19bc3fc90dd0d26350a4e7c9cf152221e4575484b93fe212a8fdc6bf052d47e60698c4d2be9127eab5849f21ba2baa809ce7b093e404a8fbca4f0c1a29128f8c69515ed47bea96810b02e541065a087c301ae097a6bcc6df1af136069f896529a573dbcb71952c9793491431f40b9817247ac82048e59b0234ac5e388e5179218145f244df8d42137c5e34d03ac5657d2515ca2b1a06141450d519b9c5a14045e34727ab9a1c9a8bcc6e31af145c628088e4974f18243058b1a974719f43488cd7271e20ec59182d90c122c6a5adcba722f22e8a591cb230c1a2d6a5cbcb97152d3ffe8cd917104723ffa8f2d1e52be9171e2e394f4a3db36bc24351e581ca092a8f0c53f23ad475631c91d4a3bf492c4708f76a3bb41c45498a44a3af1a6494a51d5822225aa8e9c2712cf6309a83dd70f1ed1205640a94f683eb07d4a4e4f5783de3d5a141c059050536f683d8dbc8757295c52a8a510756293a23ac61508e9474657a853115b54606102919890e30f5c43845b1876a16c2820c8850c7d34ae5e3860d0c0e23946954d53a0822be2699cd5307ae34ca803d6ad2302401a070c97101c138fe3388e3ea0d3133483451cf905e15fa8e6c6970d2632ba8adce87076e165a850c739043e4a4a816ca1521bd3f2624780570166121406c95189b0319bc92e868519ef3f24816883d19ed338e28b90a0947f02cc084915c8e4f19bc86e925d0cfe34fc51f8ce31a361c9c6c04bd397a6456a8e4c0a101a211c28e3c643233147062c185c096032c0457551bb94d614bc5364bcb8c12182c5e551b7abc23c328dacab903722bfa8aed1eb1561456e69e860d17ed2eae304860b1755444e338978683b354948ad843103b1342e07382592a9d33ce68e8cf30886342a759d15d22c610c47eb4d5bae7a3aca69dc60d15a90f1633483c49a4f1a44b284b4196820a3a4b8cd271a76356a481d11315d11d9e4b88767120534ee1e883d51a75349e1e983d51a4d245648a8249127d287e3058a1ea34314cc4e04a3d849628f26bcc69b1af1466633895469b0b1a446c24c91992214fc9e480369d4f1a5475351398c2216da89ac0512479402e1de84f892ab028404d8c1112a94026354869b0d4e021cbaf913485a30b44a284ff5884e463a7f5cfeb1fe940168059005086610d48ef5005a01210bc802500ba272402a8b7c19d0f81201e280880722dd43162aa855111a140568629015084e10c490150c5a3fe406421591fca17f42fc860842721894606218842b23b93e9ea5b8fa6a09f5b048274f9d9f3608dc7ce516f9cd228aa8b6c03307fd38760d58e1ca29f13b435d85b6a21f300c093510982e652527dfd10f22123efa8a2d00b23d210ac8f2513fa6ee207a80dc6110b2216da80ad01b08464072807d00f202942468d6815b21d53fae7f58fef086646d27f5c435085e3faa80ad1f723f640522cec2d7070a09642ce4a93952642447f2823b22f92a4e8d08a9322d144f67f2919308564642879d4f1047210c48c650af80be0ffa039d0af047601ca857d0af02a643ca89dc5b3033144e68f091e89feb3fd47f85137a30210ac8c14ff5a36e10c48df48b181e64c0a168c2d104763fd2168d1c11162475a03dc2d127ae01ea89ac48f1c09448e06b80e703a5404e86e8b6a84ef09dcb104fe39fc23f8c2118fdea01b00f401d800ca00f401421190068b47168c80694e92025403e89190130852403a891c42d2a2d445630b85ec878b199c1e251138a5e2bd2806d1ed08464032688c6711a214446b5a8308a21b1d5c1224807938214344034e279356389a883c79b0d0d440ea6788b4a1f714d42988aec99ef33dc567417d8a861564a1f862f02f9438e54b853115354386542852f1505436e529852f14a117e640592e128be507c2fc4ced99da2b8a86bc67f0cfa3e7a869c5e508f5433e1729446a19b2b9c2998afca1974c7453a46498d0e20ec41e880b0c91432623d8296a18f193c27250b787a2034a855c09f01360a52434c6df0a9221a2852c6072be933de3028cf6a1371854a1c4cbd8c0a32f280bc6df10d1404699285f9249e0a9cb22432daeae0cb49494ba38c0a2e8a4b2d41b12c93fd680890170bea3fd284ac0fd00f9424e23d8f6f052d4226540853115090bc61a082f0a10f1a4c337955085e30bc412b926d13ce005a842c4c32d5542061e383aea0f714142858ae0a0f318144df4bbf977e48a25b9cb5d163a2dca7c2c61707ca3e12837cca302ba09126b5c58d1ce1282ea538d6b14152306161863911820dea294c23b0a512e3e30a80d705ba3af41474b1996322cb41028b8ea0d34a0caa147658c0e1d92832c6d32c0d418eae587f8982f159c60b47478c1a14dc1e8849e841b) (ReplayFast.packedGroup 6 0x1c9a24fc5490bca127c8cd855307a1127e24f866f0d1633dc26f41958bca03d42c996e5032a18bc12c86990cf2159c2ae8c030a8e44e465c83c90eea0d143348ee88e8f157426f45b197d6127a2c9c5530329137eafa86950d262bca24fcbc71c5a1a2c41d8dfb0fba181c3a38ad8832b17940ca43d19a62577418dc66f0d0e33dc9c74195863655ac24f83d10329127e86b8beb09bd0f4607a956b068e47e424f83d12bea19042c943d18d1621143d28bc707a233245558c271bf50c6e0ca86df0c22300c2db88631a5605c479985510635137e6c2938e86ab0d5426f45938d0a20ec92e89ff216e5a2a26fd25d21ba3bfa0cacd950c2216c493d8ff928aa19e426f952d00aa035406c8d2b20123cec49c86b105d61c545de819489bf16c47fc886301ea164a24fc68b10761e043ee889f093e30ec26f86532c4a37ea2c9c171188237a411a8f210b2516c636f861110c603d469585b1010e201c3a4489fa3ee404a3a4c4f902e20c943a448079e4239745e447498dbe13e42bd866908060c3478d83448b275c3418642918cca197c93840f58bca03d210fc30f039a0a4207ac20f0fde18e434180f5043e164c2eb83a08b27175c50a830f0e91087e2a9820f841e0b6c10f43978a0e201a112c4c107ce5bda10fc21f0982175c11280e9180613e47909138844b087c1128593072d201e2868a348e730fdc1f38e2688b73c349949341076a116a1d0c4c12986213460183e7229d0e2e9d2930e86bf036c1af8eec844b087c2eb91dc843f03d4341919b043e0e8450a421f81ea083c341821f1806184416f8806843f0e2c107c225041e175c39c420f844a083c10f8593098218442eb86e120c2260446c8f0d0d7e0e8c1af965c8b271a74175833f2b0e35ac44f421f841e08942c9942f207e540c4ab813b0056087a2c9c5410dc60cfc1ab8d390746071c50190272eb654ca107c22520864d441078397a986490caaa8f0c841f0c3c1074225844a18641a1828f01ea1a0c1cb8a150b265b94bab95b88b271b8c30c8343052e0d5c1cf895307450e5e30c8343052e3de490b923d221d089634180f51bce19bc1cb956b1aa22854519859318ea0c3c1728c0327d60d1c1ce82250392201e2db8f6b24790e5e07a919b072e0e862a48a2b1cd2201c2b843978dc6485c0e686bf0afd0e3e1ab89cf26b10e2e187817881eb175c07a4179839a358489a817681eb03d416d80f51b0e05e407a82df011e18441cb8679071e561c5ad852b019e0e2c1cd83a096b72d6c82243a182f203d41cb86e1071e49341d0438f8dc2184433c8385071e5d8c9d28d31010e1b042958da31bf219f46814df996b649726d1c38f113d2d6e9548b5a82f303d46c3817883870c3c6f1417981ea0e5c8ee830f0c2205e42db901b1bf105e618782df02f2070c91f4179aa5a05fc275817891cb368c185439781ea0b6c47283970c225b946fc85b69b2b18445a5cc030b6d23961cb913901ea0e1432f86790cca393c333830c872f239407a8d87072e3ab45a54d878c721fba1cbc3971ff2218c07a82df05ae54b411a816f07120c2a1cbc8e51d5a03d418796fd14120e3c1cb830f0806151c2ae8b4a96b736546fd4b4bab5e55ac8f28b4b187637ec5ad8d872c553ab607a935927963aae7fc901a81eb175c07a421fadfa0fdc1f3858d123e343cb0a8f8b1666087c1d3c2ed1d55087e10f8da304ba07dc18640f581ea0e9c30c8343051e0a5c39c86d706c21fbc67783a30576319e0d588e08e73445c39c8c670c320d0c14786e10382486480d96c098cf0c3c30c8343052e1b844c08ead00425b1405a47398686485c4ab43a781ea1ce463383a706c20e9446c43a781ea1ce43708c67249618444c0924d074d492e07a895718cf1ce407a8c67208603d48ee923f82fe14f492151dd8a8205fa633c361074a05fa44fc2eb18cd1ce618780f5247e492c92683610c5e1a643088679061e227c39c86e10746262491984c102165d4c8ee524b861e03d4926924a8e731ce4796524d8d7e23628fcce2d23f1236626088d925e9492e18786110dc248fc4c083a3247e03d41af86e10c225d8c921c4c12cb9227e370833f06ae34e41d1889f1303448c9338980a47f0c3c4ab80f4a0c31844aae96cc9b2b30ec5ad86070c1a5a945ae4957a85e130446cc3272ded0a6e1ab96c0841f0cfc1ab906081eb236491f80f50c320d0c147829b0e92083a14dc30f041f5b94756912304bd03d646c923f05360dd4b72825d0e92083c1b0839d131203d2107d6e504ba18441074749adca1b8430886792d6e199c17785b70f261d242a38957073a05bc1b08d2a92af5adc331838306163384796477592ae59723a4c6e10aba34ac0ba429b8c220c3c1ba96e504ba083c07a862f0fde3a4ca2a80bb046a008c5498f1103322932107c3750dc202e407ac13d0b3241c43e2800d215242cc85a804503c20a6c07a82cf0eee1dd43a49355041e51046ca523f9bce445e9ac82570c320cfc1ab82eb1ca60c326f3d35906ae0bac4e7cda30619236630889cf0dc616dc3338591222e23641a1828f2eae18fa46cc679139e16dc333865f0cca379c2a489cf0b6e199c88b830f027a236415e855525b523664e786e30aa604f42db858f0b2202e48ae808f00c600dca30876721ba236288bc6e3067e0d5c88b839ea42f0c3c44c5117867e)))) (q (q (ReplayFast.packedGroup 6 0x5dac32483d716d5110e304882714d22aac58d853115a6110c22d90fa8887153424e90290d0e48a42c2844296372aac4138b178c1228d2555ca6915562c2e29885372ad6153456f4aab904e2a5e304976b0c920f5c52846458c8a19bc2b5854d245e0d4a534c82701ca29a454b85350a622c2c5558b17245219f41a985492b992c5e7a1854920512c2e22d90e294d329a454b85371f2e3dd454c4a698c123e547348aba904f03941e88a8d20ce2c2c58b88272b96153484448278c121a0c1d7938f07a6209c62b8a68962f3ff41d783d715052c2e30489551efa116c8444ad3a1c615345cb4aab878e540cae690fb204a544254bc6092ed6192418f83c702564c2c304864907ae39a45b54a698cfe2a2a51ac64919620c7a4aac6091ffa39a44aa86498cde19243218641281d15de86e857717b928ae60d8c3691330f4c67e421fa1ba56545ee4179843e05e46b486bf1131288e73e831f863e190432693f2913f166444f4a1fa1f62b4a196c1f70659282629e9084929300cc74446c984761b221d3c595074d1316370894880cb1314032478b8d3649d498780870d32129c3c58e3c936b134c90449818d26373a10ec4a30439227633d889c92df0eb473f47a185b638a2364c4950d910b6693289b481cb039416c87759efe0d84677862f18ce5a0a32cc67b2c71152e1ad82552d0606ac470862d2b71039616c83d10eea152c6f78bcf0cb21e8439a8b4701ca4c7482b8b2481cb039459a47a1979e37bcbb595cb20ce1e840728b9a8cb337bc69c83690cb215740c847a1840a21823bac2d907a2152c3ba8def14ae574c5e787a1195219bc9c786a30c8e19fc3c4962517e11e86905867f18bd1dd63f7833f1f224d6469c8bad20a619ec511813d28e638ca3a4c60d12e9152e2a982d8888720ec41c83c720b50b6616c84430e922b7452f86092ed5110e16c8774880f14dc2a543ab9bba3cbc11e8ed685b3110c3a482d907a21d7c7bf82471302287c20383ab10aa28ac3d043ab94120eaa203ccd71086200c41d878d2ba625bc42a8e6915f2101c54f8aef0a1631cc75a4a1f84aa0d5c69c968324ce41324c0c2d908861d2450f898113fe21543d0ce690f421cd24c0ca1f13021d24515c6030c12293cbba8c8887570eacbba8a96943f110c1e895d3104639a24c0c2d912af0c3c1ab81c090475584582454b8c1256f2221c74905b21d7c7bf89570a9626042218a1f1046293a50fc67d137e287c282812f004a55041038b3e943f3204bba8b588887260416c87490ebe3dfc2a58f7905b618543718cd7107a0d0c337860914121bbc42a88232d522dcc49b844314a5282630489ffaed639ec734498185b21d243af8f7f12ae152c1e8896f1046295a4b7d4732a222a7a2a5c25506ae34e4b418f4d034e238400f854b0321255e16d86150dc60734b4183472afe21224aac3d718951d263a48a9090470d0c30a82db0ebe3dfc37792811ef244fc41a4223861e088a3a4c2d90e922554ae5882292ab0d0c30a82db0ebe3dfc7bc89550dde4e8c41a8817103e08dc52349559ffa208eb068a808e930f4454442d987a2208c16c874917a64c74bb58b2a90c311848e3938e8e932a4416cc82307a20b64b09886116362f3c3a44861ac26291430496130e910b6641182d912aa335c41d880b0d22291ca2583c710c125565c886090e922c5a16cc82307a20b6249ccc3907ae311216cc93905b2584c3a4860914d10b664038cd710761a4416c8a6090470f4458483d114e2208c66b883b0f0219f43488d3b271e295c5448e7d040625ba411c3d11045254e98e8a90927339ec5d1489f87ae0f4c7944861a682422416c485187ae16a2411cf871a7639a2403cc611ff91e86734976b18691dd61e88b088e935dac530471f810a1c7a3a3cba716451b2e6c48a1f1a9916c67348b088b27168c4aa44df8cf21a6ca0d84c326823d8c59943d18bae03d21bec4cd2cb90d561868d811ced0a46b5c9342845f015c82040f581ea17941d041958bca0892093c4c110c103d60ca8049045e1d1c117819506aa03d434190d70d0e21143d281270bca2852093d6e50d960d1c2f280490c3228a4601837d024e06cc431909302e108be2a996e5032a012430c8e5306aa03d4341822f062e0a4495383470bca5434515422f8cf2065402486191af25b941aa80f50d9617946018347024e218c849817103660f44117837d10a21e8441e86870cfe34fc3028d90845f08bc65e8cca86ab065402484df0e8e03d41aa84df03aa5b940ca80490c32394c3418317027a0a4495383470f7642ec8ab88232c7a187c86c44df8aa619e40ca80490c3235e4b7283551ca61a0c07a831707a2137c14885e50e910a4602486792072026c7bc80cf0522049c2c985b08e9319e402486190dbe0bac7c78bb9061a0d1c3b982c3052e457431f8f790ec20d9c30e84a9199a168c4248b56893f0dac6c64355832a012424f83550e8f0f24259c55d0a8d0d5624f956b06aa0654b7286cb068e12ca365c0490c32394c1868d8d0cce2e3c81c9221024d12ce3458839243a12cc3028add15ae187c36544b3962612cc5854727abf22a322d8c679024e016c4364593971e488226fcaab0c0a2ada24fc5e50dbe065402486191806049c8498863141205c42bd887a832b127c0ca80f50d0636f42f2956b0b6239a43a381d51ab6) (q (ReplayFast.packedGroup 6 0x1254b3a445d88ba21745204da38d5216cc2428da3273e18fa3e3d16f0f8d368e34d82c12d1d27de9cf957e881f186435485b30d3603a42078033190e1212207c6190d5216ccb7d8ccb0b661aa424283bb081d19ce33989f69b235b9c3604d898fc6431a196c6e125020cb41864c73869a31ca6c3c6752801361633c85b70d4e19aa4eac12f13aa4cea6b4c4210b6e06642c78f1099fb19bc2f285d719fa38b49c64d61a37e47a411d90309ab7297469f820314ed354601e8f1499c7149422f4add8ce22b7228bc51719c52fd60109750973f2e7c5fa8fd508523f5a5fac42b085a458a5cfd15f1fa210d48b04b83aeaa2e0ca5c95fd173d2e0e5c194b917e932de65b950d2bea3d245fb4d4d8cf23a5a6a4c6a32b3e4e3a270c1fd2d3104c6299812f09fe04c43c087dd09c11ede30387b689c30be432984e08edb0b1c10190510eda5a92664c42b199130b63388675185934fe89e8d3baeda10d42148fe09a5745dc216917c9a331814abd4d0b82163daa67ec68719ae33f2681c199159533f633f8d1a99ef333452e4ccb8426084401b4cc9a01a01f219ec91b067932f63408d26997717943088ca90b6e3dbc31f4ca99b2e18fa60ec55d2cad2f4eb41834317a52ec62eb85e5267d2cb623296ef075a4b52113c29d046e547a0efc1df1c3208dc1134b1996322cb460e82031761310e21e96fc97b3476c8d9823b203d2d8e5ec8b63188518de31b928496471a747c88b22991319f49c749818a622602197c32f2999209e36f85430c26209c31f4c8184123bea5c6c679171931d633a951c92030824172890093eb13dc0f748578d8a5a2422546c58926119442b415f808201f4bc280f92299054686f89f50d8a05440af8fac8d8b27d43628f9898e70b1c8e94c558c2a3152633c08f0216352262fc01f22d931566d79211011d312e68581912bed22e645c84f0971b185c9124b8785de4a2a07ace3901e92d4e03582a2922b24544d64b2996d22d4c5c68b49170e2ca49618b88854707941518b7698735ad4670827298371194a5f4c0f8c324fc411a973b01ae3bca5fec67907ca0fd42d5891f006e21b4066839a97e30d0c1c48bd297d718640108213016240ea5eec6190b2208442db4327864e524a5e9cf3d1de52f2623d8486977f2c9c9f64bbd85d621b2501ca03002e409a05fc6112e7602fc11a439b85de525a1c5c6110cf20e6c34d838a952f2a5c1a24225a682137c1124ba789862e9a5d6cb2702fd2e9e34d867b2b92588a5d1c3e507ea247a56ec6730cea310a2d4c1e915b90bee17d85a882f34d440bc4b9ba9f2037c06d80a1013a59ac6ff86a50d621c525c8c31119752dce103965e94df02bc08845778aee29ba4e9ca8d040e274a593c4c11ec60bd24eecd192bda08145ca49d3951a08245934517801a145c13590b093a3274c4e8820713b92d6e85f8fa696b30c9c82548718ce214dc4384b579d520ff42784b3f8c162cfa5a3c8e105252cfe1049198913346248c5842b1fc51b962cc86e507ae226259ac61301da3d6c2384b33a7d22d02595c5450909274e10489d2964b19c497648418fde0d84959830b2de659b427c45778a6629aa118c77d108208c4846421f843e15da591c2eb176d2c662cc8b1880535e3c0144b1b82ee25040b94b17a3de05d2585cee10a8a05fa56ecce127de18fa56ad14b2069251622083c712892b4e07380e90c652aaeb2f8a8c952f0dac9534a81848e3da2534cbfd146b00d4a3440e5842e0392511c60b230127fe1e385a492ab19c43058209244d24e6280850715c122de2cc8eb68a971d7c2a58f7e904f18742fc48078f4e391a2a7d0cb151913162a7943f0a86184c2628f2d08e2114c46846d5abd62952324ca6d0a5a29ba322c3d522e111ae019819088b74d2493988088887303c732431f863607f41cc431b87a20c7c56a831f07a20c6c221845b0c8a574c7348b09063e0f44ae9855d08d5191618f83d1285e15240958a2288d72be457786952bea4e3c283867f158a315c581444387a20c7c544431b8636110c18f83d110450c6e18f83d11f0e116c73485492cca0c6c18f83d1160a1914584445b863e0f4483e4443863e0f447c38e6915f22b8c58484fd2bea1a542ae8aee879f01241a2422f845e5b8218fc31f08b60f3c324846a879f0f3c2214649aed61cd451a446b879e2a0222dc46b063e0f3c33e8bbf15b10c7e1e7845b2ad62a0456c86930c060ebcafa976b063e13745ac445b88b611ae1e7855315b9116e1e7845b0d4227fc7fe445b9cd2110e3018ad8879f110c1e7836b0c12116c29a846b2b965dac52a446b8a6214d430486d50a9a1274949902912aa1a1c30e858508d6497a22dc3cf0c1219241e3845b088607d61b582eb1e6a201c0fa930a900f19ec1b582eb09823cd435886bf18a9116e1e78b0b152e3ff422183cf06d618243248a8d0d264e3c33f86cf12710f3e22182eb0c12116c29a8531100e209c1e78955116e1524914867d2b9925568148353245122de5898cd710763a0468743cf8c12583c105931d0a6214d418c83c7079e11ac4aa8a692b9a43ec7a188b70cfa335c0aa883b02564b849f982e9202129a633d852b1771255653691b914dd209e3048a912b96422466b84c31076202c413859f0b02343a413c3c72685201e4038e7a88b7116c58b86091ef9116e4aa86091cd2) (ReplayFast.packedGroup 6 0x15dc1888cb5142a04ac06a8ee31dca3b9c58d8ce72b1a0c2c0d9908d208e28cc7ed826509d233345a245bd808e46948d684991fd210cc2bb8311005250540208a15034a035458d8ce71bc60c241858e231eba40d482390eb223a228c6668e168aef00a4a0a91ad146604ac0148ee509d218040238b4b0052339c81a44e9854e4a5c1718308882325047f44047808e00a4a8743b1a38a44720a1d0491eba41ca023c047234e00a40d2811f24f643ac88e84631b6e1cc493087d9235a050c7f4926522920e348d54143834a3dcc8d5404780be00a47718ee71c62543c09084110b1a52a2014d1ab235a00a422e8ac30762469c02383b309d613a48d585771fd203f48d6802921d611740d280d51dc63b9c2b79149035621340a1911d1b6e49843829049220a41cc8b2809b13ea43d40e9414380be027408f890f0285011e2bb8fe9235646b401490eb08ba134c0d291a526825e1437f93090b7a15bc02345bd834a5d1cbc245778052126606a894088bb03542178435234a3fa402f808a8763130420284f8854306947b9883724c2011e8a48db710624472014c3b1234e3b8421091ad2356134c0d280d50f8641cc01491a507be10f47f48f73054249848d48ce3223a36dc87540298e16011c239802887633b8421091ab09a6069406a843b086e3fa48d2934100825e1491a87c30e0246a460887ab0761112ebc28465075a530438043c9905e41ca1d8c3ad07b10e766db911c854310b414fc3b10932529482441a5a35606940a78daf0be90a1e234923884cb501453441a581aa053c0d291a5130a17d20f6c0f72732029a0d2c5f5034a41ca0d6c45d0f5106960a780d5011e10ec8d68d9f234d056624b8365235d0416239871081ab0c248d580d5234a05640828fe92f0a1bfc38493090f4e1f648d690eb035a36dc8d1911d050e049485681a5229206f641885130a4a112c8d441a58ade1b1438c91a8820b056406a91a5054246ac0778105021641cc8a491ad21d615bc0ce81bd215a01442bb870f26721fa46db850f223a134c8e241598bea042c8a48159235903568d580d5092e125413291ae81ab46b40d28fe9212203520d2c3090cd2034402a84f90766247a06ac1a51fd243ac8d580d5229206b439887d91f8106b606a90552291035618482a101b2035406b88e120e6412437f930921d636dc0d6911c834b036406b80d123460f24839839d2292042c47a919d053e07b40d290ea83db3fa401d809306120a840779305199a07b49c1439da34606cc2de8fe9021a0e748d685bd1fd204348ce8377053e067c1e49073054246ac2b78159012622c44a689430e3e21ca2dec19f079241cc150803b235a381c37f930927b243aa1e4c2a1235603bc0828109020e3fa48ce914906ee067c8d683c9000603fa1e4c56f02c616f470340ff80ce03fc1e445fb892646a22fad0911fd115de48991aa899f46a42898493100e112a0acc15921d5129688e94892351117698b870a881f01a487542a1a35646b421a8fe9021a467421491a7085e46946d691af0542125c08591490ade0414839809301de43ac0348159033a39e21f5c433085a4694132cdad234d02a678980a904c209948b28a1923290f263e78fc086f756a48a94321840641b213ac2c704061a8441d88450ed21e041bd8274863b514c8a942cb8c5e03b2153d56b2b3a0c74467869b0a560a9cb378c6905963b4218ed0cd063a175c811431dab3a1a6cab5852b054e59bc63483c91602335c41d92e108061b8435085890c3e21242fd834726de4a92165cc6116c10a9e76882cb06420a9c811956b08c62d841638203063a233c2c191530e46204c3c4837bac4a0bf4174837a863b0a9c81183eb10760c721f5c2a720462d84190956b04060b1c23186a10ed21e0413a962505fa0ba41bd8845063b560c18e437b858e1e943ad8c27194609140ae819f1d8e14cc3a04321854e2cdc1a1833f1da236cc5b082e50aee408cb1287850f12203c42291532b06233c18ec5e318d10a9e1538b3706860cfc768831d1bde2c0218ecdb30aee0c7446785d918d25a641018b60863b36cc17285771f724332153c2a7059701242bb42a796c209841ba83450596233c15385331da21a84bb58c6904060b1c6e587570f3e091411f837b04420d1c9538313138a01e419042a784c20dd41538344859709841ba834505d61ae4ace858d1f050a9e768820305d609845708ed106ea1ae4359959d0d423e0c2c688cf042e5dac574966b0bc207548d0876f0a1206e48a34295a0ba2afa0f2d22d293e133a0f0c1531095076e85e90972152427485a82cb216504760438d070606033a055c6a90c3202ac08e85b32a6d047634e80ab25021aac331865f0cc218646c283eb07ca424c08e82970313206422b411d813e1a6c03b80af04f6021cabf88dd148102ae32f93df0d561a6c30c826101560a549bc875300ee3dbc9878087105224dc40b81890f8e0d1c31c81e1023a3d643e085f5054e01a45bb40ab8d5218642d9848f081e02bc9cf86190d5216ccb7d8261090a27dc22e90d30d3649d49a384410f6620a441a89911b324cb440f8a41092a079425280ab0f320c740d181da93ef18644fb440f881e434c3e3440fa73e186420780af04c2368c34d86a90b66121493a844113ee11749a390d3106a1ecc4148799132206246cc881f063a))) (q (ReplayFast.packedGroup 6 0x46b402191a3008e02a608091aa808f01a48d48099033e0ab40448fe9075a000485684dd00964d343d6804707b10226033843301f24b3c054408188c63de2021d1ad000242b40d291ab0ade010c6a88fe88087005483991ad235615bc08081b300d246a400090ad014602248d38081234a119402180f0810310f404040f188ca5c8a040c0150101022606a809b11ba46bc0d880692352129c04480ed11e20a641599195233a040c3eb896f0ff6469431283b308723b52051c00108424422044c06901aa3a340d888f128a1020623d907280d300048568069223a045c00a9073235a022423f91ab234a02047f480fd02c10206044801520e611fc8d291ab08c646b400090ad014602048d340a3811200548398001215a46b423f91a509ba46ac217952708762afa044c0890046592a044c01520e6035405a4081835a5c8a034c71900663c2a021c7ad0fa60e3201dc0d51c1500568d580f7000242b402181a5235a00ec8d2842f09ba244c082870f002a046a01dd1ad23560004856804301aa028c1d9803b235211a424981ed084210d47f480550dfa213201dc0a3010246b48d5800101aa01a48a4856f00763fa402a843902e60222034c0a301020ecc06a83c9014200048568043034a412407f8463246a338c28980692239028e8d691ab01ee00048568043014606948d38429092a07b42318469235202841da80f12292147467185212c2a4474277851302263fa40348cc882270ed402a956d0a4d03c624a8001215a010c21481ed08d246a423181a50ade051c3ea8745037e338c88e408188420354a96829e80d3000485681170dfe1c04224870d030a03540d191a3094623f439d82a0802f06940d590eb1ade4522004c0990926119491b4001a1d646ac0008fe9002e047c88e8009234a069470897848003005c06a8001001237b40b39149235604048d2847300d2047c88e856b097101a600491a5235a10bc8d54017801246948d680d5002e10842198410802f00240008017223a01a40408fe900a2540c0a04081a29200248d291ad000215ac0d28075015205dc3828745037e1c5c8394069802e44748d680010ad6069406a8db70e6249843f687050a1e134c0348df11fd101a60d28142802f02740348081234e00248d2800101aa129c0d78719064a005c07691a92686144c14c8099027a03c48a4819d2356124c080967081e300248d280010ad6059c8d588571fd102a60208e06810343ac00491a5000206942a48555002e447424c91aa801346ac00491a7235a069406a8495085202043e987cf26e202a48d480f120e641247f48ded02ce43ac8a4819d081503c623f87c2810300248d3808101e246b4214849500be00042b581a502263fa407e84db096241cc231904908021c143f585b306361442089c009234e46b406a8ded02ce051c8a440f1a35a10a424a80d5076a54bc8d480a90fa603c47f4952d02ce0f748a49221094a0e32078c0010ad603f426d84a5096102a68d684291fb102068d391ad08521254000856b01aa02041da80652352488483980f7050d020626991a7235a10a424a80010ad6069428787e70fd24c5c3e9972523521524251845f2916118c83980f7096100268d680010ad6069408980091fd210e4a8784d321d646ac22e850f0fce15542a49309002e0e72004d1ab001241cc08980010102118c23491a90a9248d2040c1a5235a10d482487090fb21c143a287010e1a03c4000856b0962125c24991af23521c6405080a9223a46740df8159229100268d681a501aa4b343e1847f08c646ac8d4849303423fa407e843509b61f4c3e893711d5e441403e808122ca00249cf827d089a36b416841a180be035421c808a8227069406a8113023e43ac88e81a109aa41cc21b936d0e621f6426d952d1fd1136e8d580d50f8646b4000856b01fa10d41d844d5a1d6047c88e81a509aa108421c887d1fd11356875811f223a068408991ad000215ac0d2936d267249843a18705037e45249328fe92092133e21a91aa8793382c7f443b188c611fc2fd84b085434654500919c853f46ac7f48435235906f60ce8d6f08161cfa07fd04901e23c62023c46308de3de48394001a1d646ac8d680010ade45240de91a5008e10840d280ff234e10f47f482a11ee6144c9308db7223a14948d484d5053e118c1e44029895603b2000c1bd234a46ac02390eb0002125421b91a6800306f48d2805f005203fc8d3800103420ec2252c46920e503fe0de91a5086e011a000d1ad2356011c21081a50002102c37f80ff212a3fa207fcdf5037a46948d691ab008e10840d2914901fe10e48d390eb092a067420587cf028d102e98b9309081600549b640ffa35645240de91a5235a011c2108fe901fe00ec83940ff8202069406a809b259a1f0c231847f2352026424984b10fa61f449b88eaf1c0e44140049165089a4e7c13e9451233a237407f91a2807704040d2803b20921c04382870d0e8a029c9df81bf08c612920dec4cf229237d4267914921d646ac0d28fe92f0a1bfc98487a7037a0e72267d0eb235646b42b78101008e108423984db223a047c0d78719099e064226dd1ab08e6011c8d6856f0202108425cc1a51b6e1cc43ec84b88933136c385447381aa118c23987c320e50c2e4ac896109fa2572023c029282a46b42de8a29008e469424c8fe90866) (q (ReplayFast.packedGroup 6 0x175c2a992ea81bf037406f86328347184455841a18dbe184431f85d70aa618448ae8ad303a106365508a8b2d322c3a0c5c60d0de9058600f8033205e4082065c1fd0635013e02781610d66032c01082eb2bee149429f818b0c261212065c18b02c2032c0b086df0da61acc356804f0341062e0b0804f0d66184c29f818b0042008c02d848b1e160bacafb418b82c2013c36f86d30c26068c0b086d30dbe14fc359804f0d5a06840c5869b0c2611c406c8715031a132436c8f8507ba2c8c2f541a38a7e1acc35681a103161a6c23880d90e2a063426493c912362edc29f847101b23c84a5d41a18a7e4f2426484551e16246c9f3416182c2013c10b86790b5a48aa0cdc6130b66175cb3e8059147d06161b395b282c305840c282eb0cf216ac7c1418582c23e14309853f28561a6c20185d7009e48ec2db901b2cfa114c7858369030a035c0b982591d3506161b380ed1d9a5024ad94179852a004a0b4c58b170a2fdc1018c6282c314fc0c281792cfa0f040b0843709f1058634d816102f2114c22a8f0b078205a41758dc309f106160bc861302c21154785816908a6013c0c282eb2b660dac1b38173015a04241d384d10b8a18fa0bcc04f02f20616309853f239102264e8808882f31574309853f0916121402d8161009e11c4084863f02ea17340f2818d0b7236b4749869b064a05e43608eb71da636d475f8ecb0d923ae20bcc6b90652242a0bac613091611c40b9c1092dc505a635c865d24d9058630981690d7205841e0804f2ae21a6c9f4825882d3157434d80270a7e184c0b0804f0a4a1b04229966f078211042a4865d2bee0084bb4833711e2184c0b4863f021259f472584f882d3187439585df054e197419b834702d2212465a8cb7043e41dc3058bfe82d3593c1a58b8300da2c1a0b0c6130a7e1a6c0b086c106564ffa0b0c04f0c2614fc32d867b245a06340b0848d2a1e3adc115416783ce3b5a0b0c04f0a7e184c238848501ae036408480ad0c2618fc33d8259006a0ffc2ef855d0e55013e309853f0d360d04027818b02c21b040528167052e0a3c057801b0c7d059e02786130a7e0d0434d81610d82100c0b3827d1f25059e052865d0682426c3098293066a02bc46e863e82c314fc1a086df0da605840278167015e062c2ad954b134d0586027853f0da61b7c9e481670682062c05782550ab603b2027c3410c2614fc34d852508a6013c0b081690d8105861a0865d014a5da4a4e926d11e202bc0b0416988a602840b4855f11d905a602784550a4a028429f83410c2605a493c8037169e02c4b3e416986820a5c35780b104ae00da027c3c108aa114c29280a10d3614fc1a0966f0c2600c400f82f316425da493688f111da02bc14b967d02e61b84027839b02225b5c42e958c809f1b7c0b4804e82e714fc34d8403229505a6179801f0d361ab437081d52a7224cc0b485af1eae08c44cc41678c263e4a0b0c3410c260a4c14b967d04ae2d3a0acc1fd1029051e0dd971b0af1050e33c8e82826b0c3c0bc411f93022a3208dc36b05d61ba2089c6d3020b184c31f41038cca16bc27940ff8cfe441c2e040f98a86548a07bd29b05ca4a644168cdd069a187c311878303360b2415140f3869a2122078c2db0c2a0d0c1b08cef0c5e5a0c0d5832d168d03562c18a2281534d24409878905ee19342d040a3886a45ea044c9e913fa080c4ec40818a860c6a036c5a1155501a65bf8cd91b062fb4652876d18b5011e0248d42807b2c34b1e824b217500ee15782fc8017036c0d782bd006d000600591490002118c04091a5235601a402391a88003069401d8fe900da108400090ad007a46ac07e807d0e121f6403493f5235102068d6806d08420004856803b1fd200f403491a9034a137422591aa80db00ec7f4806d234a020421991ac81030694000806d261642b48d291ad09ba284c01d817480db00ec036800b2292000406a81ab02ea074a036c56b00763fa48d58069235200546d691af09360004856803d034a3c548d6403b802a00ec00a843b000242b48d28069235246ac23291ad09ba10bc0368bc919d101b6000930a808f11a47a99072802f12ac6fb4015a34e01a48d490eb002e5c9400a91aa80870cc4b604017800242b40d287b924c208a200ac4292359002e03491a90016124c8d5400ba35a06cc00591af002e0fac7f48015014641ca00bc00b235e010c8d1819f235a01a48d48099000242b406a80471fd200f407c8e0700da1c1415287450036005c2b791aa808f0004856800b235e035402191a30152103c04082a5003606bc88e811721d6067c8d681b3034a46ac00a856f120a41cc0de91a5008e469a040c043234646b40cf8069235202643df873f034a3a8c8d5400b80160054839406d80ce01b2005d1ad0366002c26780a31fd1002e02191a3055a067c8d680692352026400090ad00163fa4033803d01f201b69678e068017002c8d2804323460ab48d681b30002011c8d3806d235601a48d4809901aa04042b7871d0fb20ec4910404788724422005c04323460ab40cf91ad00d246a404c8001215a069426e80891fd2011c00580f320e603c4040806923520eb400090ad009606941ec87af0bee04d2079c46f1d8d011e03491a9013246b402191a3033e0ab40448fe9000242b402380f120e603cc2378251275103c6210847a808f) (ReplayFast.packedGroup 6 0xc046c042898c261142143c6b10d4a2eb2141c66f1a910a0600a8ac481571a94055427f807e09fc1134277a2960642128c61f2535092e2d987611efd08c63a78c5484572a343499550843f0dc4476420fa26e3f720f6c68307a217940948a3283cb182433941d98cf249aa0e8c3250665072e646944d2d95071ea4a96fd091d0716065960e837f016c81c41bd840e0b1c6e5910c83770c5c88841afa5b2138a0d6ca0b14f9068e97383d08343013c928419b9b9626da0c9c6952be906262a08de4830b150c733401b81e2085a00ac01500361b7c707411f805a0074a1b8214817f5b0477940b98bae1d8cb728ce0816716cc1e28cca802b02fc00a90c50bae02cc00d86110dbe1afc1d180170c7d02ce00d9300802b00542aa85510aa602fc0c286df0bae178c05c8f050336047c00d934f0bca4edc2bf80b30b662fe420f8d0281671afc05985e32c5247445868f0503765b949e5818912923bba0c4cb291ffe32f4600411f8bca1b7c6018cba817318442eb85530bca457405c87252a5a2d2a05cc6df00364d3c2f180bf030a154c05985d701720f4458685e5276e047c56580b307a21b7c308863f0bc617940c48e5d1ab506263088d688173154c2a880b3017e06142eb86df0c2218fca8d85e301721794698801b0b66540c5fc81a1083e076480a900703460ddc55c41858aa615442aa861111da06142eb915c830b15442aa88ed009202cc30886df01da449477940bf802a02ccb2b8611005a0074015802f013603442f185530bca022c05f8049023a1bbc1fd85d711aa4964ae1819912c502fe05985e30aa6179405f9103003a34c4016809d0bae08541e889a9136225cc4d6892312a219d40c940bf81a2027c3d0801d005a085410788d4802b005430e80b32cae184436f863f0bae178c30e85e50aa6034400e808b01ba00bc01680b30c2208d40c480bf07a24e74b6a8049030a1bbc0d78316830b026c017801d23ba0fec60888a6817f26a44d8861f135900560c2819b0bc617942a8855511da06b430885d7161a02ccb2b80bf002a21347908c032c81005600a85bb23ea06f48f940bf8bae02cc15891dd017d06f6442908308d22b6a0d6c61d0dbe06b42f1801b062e4d3c0d741bb856202fa0d7c5d70bca006c30886df1292300c3c98cbb02e106b68628184834b365c89d419b8bca02ccb2b83d103360a0c6cb811c8337066c2aa855111d9066e05983d11b2e0a0c0cd85d70b662fe44268553034702cc1e886832cae006ca8181bb1be605c418b419b8bae02cc1e88bf9109a066c6cb9657003616cc0d1852b0a8237cc0cc8e2d02a205c47348a1a834702cc1e885b30cf218446cb82831e3a06ea0cdc5570ab223420c2c61d034505d630f8b108167154c059413387864942059c5430c2219e436f81330bae02cc6bc86c10cc2197c33180ab1b0a0e540ba40b38036175c36f8543009205d4308818502e6128c05980231c1e321a0c2c01b0dbe18447078450826704cc2d98070826704cc2a18289033504ce2a186110cf21b7c0c286c08037184433c86df003616cc099854300e2390c360864b030b02ac0cd41338af604ca0a1c24918e504ce2a986df0c2206142f2838b003604cc0e79567035a050c5fc955f08060e442d985d7034a06bc20f8549037730442d18e2d10ee39a467a41af830a1b7c308838b18f506b634d93a50239069600d85e5030a2fe42f185d7161a0e2c33c861129de04cc2d986df0c7e213430e819918fe34745e18c2f16aa16243db41858036175c30886790dbe061431f81a52c0e0844bab81ad22ba012477941ad834a19e430880490f2d069600d86df0c22061431f87630bca04cc2d985e30cf206943cb8bf91e2206b418b8a96835b06cc0e581c5033225ac06988e31c5a251c47f854d12c2440c1639422834b1b7c30881850c7e006c2f281330b66178c5fc8f110332034c56581a119fa4d0443b41a18bca069456541858a92006c36f82770342100c140810f068a100c140924525d25b548178191030906962b88cfc83431a6cb2b930e82c32634490896d126a14c44ba401b8bc6006a060c3450805006e2a980c1039a07140e585d70c221b7c2bd81a501be12ac00b801b06ca17940dd8b0d035e06b44c4900908060d142a481a1276e047c0b081911d9a16dc5658f211a16356a0d6c5d701be0d9400d81ac835f175c06081c50aa606940e5801b01be0d940d741bb87a206be43481ad8c2222f20d2c6df0c2218fc06081c50aa20694a1f88ed10d1069636f86110c7e03040e281cb0aa223dc2a485e50af60734b2b930f080601241e78f332daa06840d2819102c3300c0b041a58c2218fcb6a81848343280c14883f707ce0cf208fcc3d18da047c62941938c3e1624340860513024b0481e8347069a091cad98c9e818306849d381a1021e064c2f280c10342043c4c283930c2219e436f80cf0d822e34377808110c615b456590bb217210d47d040c183420e2430885d70b6e5cec06041a18c2219e436f85e50342071c0e781ad011e06941e88081287e18fc0dd81c1035e2cd42db82bf018106ee0678382835f06840d686df034a0f44040943f039e071c1cf81c1166a397c0758549069106b630886790dbe0e1c1c88d790af6100c32f80870b6e585423f955d243d069630886df0c7e06842f281cf011e069415f8cf6834b))))) (q (q (q (ReplayFast.packedGroup 6 0x100c1d6848102820f1448f41418c5e03442eb86d30c22159c01e80ff021218fc33c8115079e0eb40a08017061905069f2901b19c10456175836b061a07c4670411196ea2da45a48c95167103fe2f180ff14ba03442eb8567022203fc33c8565022a2e8c2d595430976296c5248a59230a291a08ac611061503fe06885670c22159418585e301a2159c08880ff239a06942b285e50d3219e41e383f507e216cc2d58ba3054e32e4aa1814109760cc453b811511a201a45748b1109f6596208ac6d3214200f428b856d029e25ec1348069022a08a439492f102c2042c7928d3e82c341c455c8a33058e080c6ea41118aca1a6433c82eb009e53f41a484872c3e58742d581d081ff0694068862f0ace159436986990cf203fc77e88ed0c725b44949855d0266121c1fa85b30b562e8c43696350606403a07fc1a501a2118c01e80ef0bae18442b286d30d3219e431f81610c3a0fd41f885b30b562e8c153804719723e0ca7e886d21420504206963504420e8408880750652053c07f851704d208a439887d903da080c12086551bbe1d6c39092488743088402382a7021603fc69f820303db2a340f690a481ff29d407f8a72834b178c2f281a515950cc64768046834b03442b386110aca0694185c95f090e058447683c2834b19e42f280d10bae06942d58ba32a8612ec53f8ac7152a461456441a58aca0dac02783491b190586308862f0d3219e44af848f090e1afca4283c305d63af414940d182c21574068809b0c22159436986990cf206941b087ef0c7250ac1a483a507460c3c21941a5919a157445a8161034a175c4b3830b1296253c20090cf12310c2e74e8161034a175c4b386110bca223c44b809b005a0c2c570897d11ce256433f876d0a0e17cc48381fd00925b82185c2e5097a400446341a58bc623520b0ce9d0dba15742f282c1034a178c2eb833108aa0584491899b132625cc4b08d2112ea260c0fe83a0834b178c3b38049286e0b0c068801d0bca022c04d8e9d0c2200b4b709411005e00ac36985ad0bae16cc31c925925260d1c2c982ff034a25844a387730cb20c2a198ca8d127a26b4198897482c30b0449783d103fa4e3c33f816088ab0b0474e8935127e24f4494867f1675114e35192970f120b9417e8b4904062ea20f4c6990cf232e448f803703d20c32228c08928e61f14102836487d3549c1f496fc889b13d402a8c5c805306ac01442958f8a3ea2039c9bd052a01cc7d4444ba86653ca224c5331a21048e5fa841d098204ec015812102460af64cf82bd0f16413cb5e443d87f20ffc02d887e887346448c68423232510ce1c892328677023c96480d9067510466d78e57052d103e8a593ba881714ac27682a6867b4d0415341dd862e077419e44019d3a249a07fc58901fd0fee175859d2b0d0fae350960e87bb4dd454e43d992d603b494982b30c7d0f262be8f9d047a08ec84f43bb8aca358a1d8cb9f1e423aca1d6c48323ad0e7e621946326150e561ea89d487271a8c71f87891d290dee0978672866f36ac54e432fa9ee2a32165c583167d066e29b87f8807b15942b382ca80770cbc302839500760c6c1bd8a0680770cbc30189c7072a00ec1c989b880770e549ad878103360cbc30183370d0615ac01d831719ae20e490e813d0bae568c01e403b936602ac4db868306861b8488a839f03fa5a6401d439f868602ac370911505b617943af8c55142a4a045494337936e27a44ef8dab2a2207f409583370f890e762f787f2872b0e54027832f0c0618049ad819b0fba1a0c2b5839d13d2270c1cf89e3109e1f14a12439f96b20fc40d08b2a873b0cbc30189c70bae335c41c921d13660e541ce89b726b61e041cf81fd05fa58f430f94de873f0d04341856b0bca315450a839f062e0a4416d8a92873f1a0c09e856b198e00f4110879a873b15145ac83f103421cda1cad079065d0dee27089b6865f0e5466b883926b6202ca7b81fd0b0a167c1e38693063619f42b589b706f60cba1cad35b0cde1a4c1ca971d137d0e569ad856b0d2626dc1978d87054e271c1c9c9b72c225382197c66f0ff214b419789b886f7361c82d82a68337335c41c921d2b4627242eb819b138d0cbe02789c2863b0b1c102831c85a30dec6134187937a0cbc0c386770b3217744f5821713a2154c4f88c670d221a0440b8d3f13d6166499f84a70a923c8420f89e51e7e540c1de86cb13c60b8c25e8b24830f150c2a0853b143a27843e289e313ca0b443f0880f030e17744f5432f8d1226cc4de82070b320e4c1fc8a1d027a0cbc853874f21863e8c21a90c0865f17744de820707262874b1e860f065e202440989b9243a1e241a082f70c8e505414894ad068e0dac94e82b4872726cc33b85430db6399c4dc89c1040e36ac3c387e30f0a203c1ea8d4b0c1e1694350864f09ca1774b1e438d840e0bf43da8d890f0d050e30381428717180c644412982520f421c4c343015644521c1c6090a6a374a1b8c80b040e211a1b3c5090a062b821b2ca51025e291a19ecccd13650cde71c83d0865b56441964333a53e044a198c1fd07a106860d0964a82a7054c379432d8c163202195c31317350ca662191ec85e714bc79842d18a5e5baa160c965054d0af61dd84a1195624aa157c22121e50a960a7902c854719c4abb42a1858211d214fc43d21250a66265900a8523) (q (ReplayFast.packedGroup 6 0xa5a114c39b00860c32112c1bf043706542f541f38cf6456c73841f18c2a06fc0ca818d0092130433d81f10042008c02b8d012dc20604af1859729861744b89830d05360c5a0f8c1f3031a07c473881bf098219eca61821b24b6165a10dc18d03e239c40f9859513e507ce0c681f10cf60a620f8c1ed09821aa427641ed809242ac0df818d098213e41d984a7109a0ff40f686a50d321a6c3c596bd10320a3c15c8e3d0362477a0f6c4c10cf604545db405f80be07220d2c1a5045d07a644c8fe308623fd20dfc5e5031a06fc6018e70837f1aa49e8865f01561a6c34c86a5031a130470184ed07ce585404381bf09f210743c581db9c7a473c98d41d1819e4b1c04541bf89825bda0cac4c1032a06fc1f383ed211d06fe0c684c10cf606fc0e8966b06560c4c18486a503e60bd20e8c1bf25ea1304bad81950393045409d41bf832a063402484c10cf61aec35485451ce20edc2e381bb8b2e3d5c0d2c021166506560c684c11e6a4c2c35886a92cd639c419381950b8e353a0cacd550bce27ca0c6c66705de06940dd8b4d031a3cd4358930b2cd604ea0c6c1bb034a199c5a6818d05de06fa0c6c1c90cce06940dd86190b6e07f40ca950305da0bac1718049098209849859341081604ac20685d70172303c91f8d171c6e1c940e8818d0cfe4fcc393938e83a32b2c5868feb14ba01ac58a8ab9154a2a3c34080f6839317940dd41bf82764c2a0cac1a505de0bb417581948377069417782ed05d6198c02484c10cf6531c98584ed04ca1aec11741958a8a186cb7d819519fe04eca9341a5834a0bb417781bb013600dc3318739146a0f8c1758049171e02d20ddc049034a0bb417593812071069617682eb009201840df41958092130430d80b10ba60174b70418f80b64c2a0bcc3df261505865eb8a7c82bf15b484c413385de00c40dd978a822b052c0684111a36a2732068c1111292007c0189731094e5e0409980d1027a0bbc08a829b06c2452c81785b507e208946b58bf11c7a1a949a74133899a0bbc01996bd1aaa486a08ac0d102225cc44a4801f2f0204cca4a81152296176418b41338222034409e8133003e00ccb98894905de55541fe8d6b0e9e0472099c01f00620fc410d41238a125122088c0d10066007c01892c9022242bc3d89731094e048c34e86a70d561e2cb5e8cab2d821d747c5412385de19ecb9884cd0a8a496c46c4115899a0bbc67380cf0ba1044633c80d1003e4b24019813d09d65cc446c8c0302450346019802b006243a4088814b24f6317c068811502d604ca08ac4cd05de00c4761811481a3007c015803101a202ac817414b886e5cc2088c031005600cc87481fd022205acb98843702675cc425384cd05de00cc00f802b0062317c4a4978118060af46aa41159aaa5ada088cce72e62129cb9540d18cf22e8c73540c1866e2a1a05cc55d000e03fc2eb86d30d3202e4024887b032a151a05cc0ff01a2001c2d983d1078e18442b3862f0da61a6433c81150c7e178c2d58cb90e725b9405c8259023603044bd8c432d3e15b408840c18ace1a6433c80070b5632e407f862f01a216cc39c96e504b2046c06041118792044208ac0ff01a2001c2b285670da61a6433c88d10c7216ac9498cb906d61ce4060c6d30d32151c0604007800e03fc0a58c1d02661574b3b85e501a218bc2f18115007a18442b386d30d3219e42d68cb903d20644665805900a60174a1391d52b664c2c2a38403068a0e440e485a302f1052e34c86d306c20dac1e7840301fe001c0a541338b1e5a7208ac0ff000e18bc2eb80470c2216dc08a813306c21b4c34c83cf0806052e2ae8141a986151a099c6110b6e199c31785d7008e0c3208ac66706d60c32023c23527ca406a004d4270d32011c5ee821310ea0bac4a48d4c800f1b4c06885d70bca159420f803500461844162858f0b6e0854024869910f614ac33c83bd05d6159c476826103fa178c3178235006603fc5d8803d01de166431f9757292211ec470818f0aba151c08a840d09a6157420f83a9004600d436688b9064e04ac0a780070ffe323c6b08bd9092600247f58fbf29ba0ec2004ccf32bea53942338c24800f1bac09980070012052c9308705028201f4020919f2262476447491c28283400c7f38fc311d23fca004d1011f6643f460d90fe800f1bac003814100d608ec14e8fb71f5a3eec7de856f0011050687690f11f6243bc0208b2c800f052c394873124c24d543ec87ed0e0a143c0a0816100fa057c003911f2362216c8cb41619fde15bc7e54141847605042b78fd32dde3f3a099c6eb1fd6401411d829d0266052c397877b059e0504217901906ee3f3a0a0cffb203a23a47e341339f6e10bc7de4115858a293436683271fd64014375814f053a0b343bb933926f6052c6dd8fbf21f210bc87b40ff81a200f42eb86110aca179407f82c5083e4cfc01a80230b1e121c2db80af042903fe0a081610c5e034401e80ff02121b4c05786790ace175c2f1856511c2184431f811521422c2c2f283610aba25ec1d18243026626cc09e8a1524760d942d981da82c3159c06885d70bc600f407f81090aca18bc47086d3161602bc2f2847b02820d842ae897b074604cc09e8a15247616cc15289bd136e451469f823d04060a520a0c6790ace03442eb803d01fe042436986110c7e04540568699079e) (ReplayFast.packedGroup 6 0xd04027898b0a3624244bb86ef1329004604c8097289e235a001c003001f005405c4003801e2314001883b25c21e3404c8097134202dc2c4836b1b8e17fa007d68d000620ec3c685d7016d000e04686870cfe23142ae968d011a02441ba86870cfe231434180bd0022031c06180c5012a025c0bd8003074e039c0078ddb0066449c8958317082643440a78488801f0234343867f0066003c06280950132024c04b905f225a446c03b9275045a44a4895912f18ca1d52073c08d0d0e19fc46280950132025c07380eb06de18c41198edb048644b2001d28100060834073836f1db50836940825f1d7a00c48de830c80074a040bd808d0d0e19fc462822f04b637f400192752a161752001c261001e000c06280950132224c88c912104f608b4899874d046e0832117c08d0d0e19fc4628095013203ac318824322421cb486a417b811a1a1c33f88c502f608bc0f5928123ce4c64bab96c104fa039c0758edb1126090e93a95190ba908be3698699012a026404980970aca00cc739905f225a0a2c5fc8c8680670234343867f118a159434c8099012e302409297310066133493a84191e1e370a0bdc08d0d0e19fc46286b102f64c6412180950132024c04b905f225a1204b2b409184aa023413480911136051466b822f135d09a6048889b011a335c12a8269045e249212ac08d0122335c12a889b134a08be6f7822e84d307f41038209011a024466b889b11f61dd446d42558122095404642658bae231212ac5d7045f560c4624091913620ec04892e111864c9446540b7923a02dc49841f5804e0c6a048c09103e9089e2eb817284370f0c0d0409186ae4d641758091139e002600a8d3906ae1844370935905d60cfc16d82552d06255c0d392670bca23847968f7f0bae16cc004886683eb225441d878d043507c654680b712750516a7b933d2649023604688d30126025c4448227115a22340f88887040609bc0a2876b0c9a4a2417e812f10d653e4153895503e907c60f8889b011a22241638886844f2234113808d1112234c0498097002a177446188c50c163ed4104858324261daa113c227116614f43d188d2844f22ec469808d111214b434a85dd118a178c16588c2843702dc446408d843622ec04687f5103a232c99280151185023604688b3012a026428d80431159086e465808d1166026429688d3012e442c0fac5e31185023610d822711a619dc46b88950aa61b441a088bb03ea0a9c04692b10453147cb0f41f5819a5d8c78181f50119086e11388d311ae1b44446821b045222b4097886b2cd6234a114c88d2ba2086a113c22711a6026404b88cb04521e4440e9325289e230c2ec88c4845307c404a8097112a0c8c44d4227844e232c1a0822911a60334722853b117508a646986d9068208a430288a48453234c0fa8099012e08a4992944f118a178404697630bb225a4562847712ed08a60fa88d30132024c41287cb0bd2229445084af08f1089e1a088d3019a14fcb374225903a4c1a066c0cd11dd086e3c780b683eb14d445241f18d1a234a0f6c3190ad6064c5398ab501e22c3a0c9c1ed0326254a0f6ccd71076202cb0982610b323adc1974193a63a07c40f6860b0326483c130852b054e572c33d804f068a475a0c9d5f303262a120f8c1b10d3209842cc84fd0a0e142c18889b7150619ec77084c108860c6a0f6c1b1263a1fbc30e8a8d03b61a2c41d92e12b623234123935914f5076e28589b703770c3c42041b1a63a2a1a0d2c359224651b20cac35d1941063e1ee8a86831b0eccaef417987b60a3a0a5c58708d60ce209cc67b0a8a475a08cd3b1052d033e30a82db17a5020e01b891b2edd010e260818d037e010c04180cf0cbe20fc68a40cf808619ec0c681bf0106018406784c11809033e79a930b0d5239c462b8d4e80c306fc10d8043019e0176030805d2615033e260867b019e06fc7508042819f530c35484c10836107427696bd0d361a6471e84c100861aa4ae38083039250ba041c043037e0634a6184a70106033c20d81390d4e1a9434c869b2d7a38f465581b119e2477c08c8f768273530c20d84c10cf607bca02914b1742049a067d4c3094e19ec0bf841f0d520ef2041d4c3094e010c0df818d098219ec770877d082a3d5c35286990cbe1a6c354878b2d7a076c68a4043a986010c21b80828087033c021818d0092130433d930b09da04e435d86a921562d0414c93e921d1020e06780432986129c0df818d0092130474387b101060ecc17a90e9006e213435d889d00b6015418682970e7605c2067c4c11dc2186ca638ea907e607b2021c043019e13040a584ed2eb607220a5c043019e3b840df818d0092130433d86bb0d52150429e84eb1ce206940fa82f118ae165c01183bf1a2e53ea067cee1037e063402484c10cf64bd40bc930b1c061aec35483ef029642ac63c81ba808707c40df81950092130402186a70d5213cc067818f052e3dbc6b3418f819e52546b340cf8d4e09841ba82db051e0a5c9d194951e3e207c40b80cf106a021c113829d070e4ddc9b292fc8087185402481f1008634041478109031e012431e8f02831f48849854043809242ac112818d1ce21724260867b1ec64df40df819503e254c4a17822918f2063c2e9827b2dc20c341a3829b00860dac5048d310636287c6a08111122d063e02481f1031e))) (q (ReplayFast.packedGroup 6 0x4634586870c82335c33780c50362010c0c98149025207f41068507150e2fbc69a95cd0022062a106c0c503261a1c33f8cd703ea03140d88193025207f40a480430d0e190466b866f0bb6137c67a8c312bd200440c58bc483eb179468d41938362010c34586870cfe335c0fa8507041a177c5fd81931b1508365628193178907d66be819317dd07b64ce850712c506c634586870cfe335c3418cb50bbe3e7a062c68b0d0e19fc05c80c5054e06c45438ae10a020c442ef8d7b1afe2dcc5bd41b1854e02e434586870cfe335c34184fd0a0e3ca42ef8d5718b22d945b98d5e818b02e434c868b0982010c10680c50a0e07b418840c5808602e434c868709820834062867f0c8e2a1c0d88be71af61b3c1a38a2116f106c6369869903262fa4367836b068a07d2062c0b90d321a2c66b80c50982010c106822f19a606c45d7422f8a0e2e440f6cee10635031605c868b0d0e19fc66b8683145232740c988eb018a177c63781ed19a908b61878bc10251083633d81ef2cfe4a4427841ff8c2e5b4a0f9d5c91c4d0046944883d002107c614186410c9a4d8a00fc6d7067e3d9c1ad855d06da159c0c89599003d000e0018f0083d3000c12741c980064c420e2c0030771006600180188337000c373417b800636fa0afd42f028b40fc0e440e7a82608d2051c4cb09f1014e2cc8053042e17744ee80e716e2014c0738b1f0c161a3405186c32daa4ba492280b7028a0b0c21086990b3219dc9a488130c5e1dc43c48efd04e20bdc6d5824705c62d0c0a5811b03d2317c2638b8681cf028c361868d00a65b549749245016e039c368863b07b2043469f40e78146014c34692450d8602dc0738421058a107c01a80231872099c8b482af1fc9051605182c300a61b0c05b86d118a22e54305934910261d6c598824500f259ac4db40e781461a3402986c3016e108436885991bfe177431c863b042e5b5492292e904e60f640868d3b05fe052a051c68d00a61b0c05b85990bba039c60c8b95042e27743478b3110260b1c3ad80a30489039e0bd8dff06261b0c05b84210bba014c4ee814502be182c9a488130f120bdc171814b05fa04ac2cc82170d1a154c073819b058e34ac0de419b93ae14245b6417b8bba014c4ee814502be182c9a488130f120bdc17182fd0256166410b868d22fa37fc18980e7058e294a073c6c3016e108434c859901ce331498594eb03e5057e361805302be2c7c4ee8599042e02dc2108dff0626279403c83951fca0e7c5ea415f8d8602dc6ff831313ca14242a98bde82971a6433b83ba828b1774628868d00a61b0c05b859919a22f8c104821716e206f416380a3814645f2029c145096e177434c8a8515e22bcc02986030e060d0454d827914a5014e36180b715da2bcc2248ade804f12dc368802700a6185436880d707b1014e476861501da29bc31f80af089e0d240298d74804f23b430a8699188223841a48027052e28d4ad3895e828b154c02186990092151c72240e7941a140c1ca40b795ee02dc065cac10bd22bd205bc0b71581031e00480f0816f02dc2f2855315de0d843178def018e0d0c16d80f1295a18546bb40c7832619245ca8b1f16e62f9205bc0c7016e032c614831118ee33ac1e8801503fa341429a89750c0a3422065c0e70196179462740cb81ce032c2f28c988197032c6d58789108a05141a98686828b36ac3c4884501ce0b9434394d10cfe13f42f28d4718ae35c2073c0e7180e0c7c64140e78d2e039c089c6ed0389039e619860901ce1274844938e81cf30cc3048c35271e177c0ff40b7818e039c1888613016e306462784450bbe314433f9583107621143d28a8d0c064e3c29585f90c3a230408940b7828a32642ef8c9b0cfe02dc05e414585ca2bbc52985df040e2ed457840c781ce031c0628310818f031c23180e706d61b3c0a289dd0aa6064c5ca83eb263a597c5f24145989e2f846678d711ae659945b7867f0c0e560c13a938e81cf179456040c7818e039c0698c2906222eec675801507a2183468281fd0a6a0a0a073c5e5019b085c18d40c7818603161a0961d05d60dac2ef86348187003c18840bd8d0e20ec3c08dab153502de1038b42813309dc69c4097889e0c6a04ac1190fbd024e29f8794812306e4570408d9c6636940ad8e12803f4b6c0c8801f029501de2f28015142900ce18b813d03aa04440af4011ab0a0bda001c8cb0022000c04680cb02890046001808d012a026400893251042209441e88050fee335c343945f078e531c0198553130e146c2a4849c8067026404b82a722150046001808d0066064c4888011011a000c01981931222265c03b868b10761fc43c680950132146c4c7804f03e101de04684fd002100ce04680331076335c2a989ae80671fc43c685430006023404a8099151a07c498e804f1222263c5dc851b0cf625fa008c04312fd000e4658003011a0044410883d19ae1a1c4d2867f04c9004604680910006004446286930cde025404c80970066175c4d2896919ae181441d85fd0f1a1fc42c0864f0646488c498898b05d6343c0cd8976806702340018011118a00cc2c086430ca21a1c41d878d0fe2175c04880950132025c4d296a11262013c4c5851b2bc625da019c08d000600444628099012e17f430385d7134a24349ad80cd0c26024404a8099012e1e343f883231262) (q (ReplayFast.packedGroup 6 0x4642cc801110761e0408382a70cde1fe43018f47151a296c10394cd05ee2a8c171836b06820d5208cc00f002220e441d81070aa60a9c3378ae3160a2c0c34985890cfe1fe4aeb855d15122bbc25e888b153e0d0424f4107801e154c15380730cde004441d88450f4a041c5598b050d261fe4ab086cf0c520cca083c0111076154c153866f0456041c2a982a715ce2dcc5284107802220ec3ee880b0bbe0c443228e750aba2bca07fc01110760a9c07bc66f0ff203d634f869303e22a32073c565012503768dd90e1263a33b2068d0e1088a1fe2063c5432855007e2a980c70086007a063c1ab003e15742a381d90132152a05fc365136501ce00780728167181cb128a8c812f185c73781a30a8a03d41f88fc880e7154c04b855d0d8601cc21080b70d2a19bc00880f110761e04055852d1e8e1fe2055c8bf0181025e00f856506b639542b382d3067e1b5c1d1855d06da305c0838ef70132025a03bd5a7087901ce6f7924680b72a8c3038a62808f2a343038a6080770a9c3e290a5272500ae3c086971b56418a009c007002a01dc00940078076005400485e3000e004c2d68211042607f42eb802b008e11040398b0d151e5754ad7867501561e143c4881d0d4602cc02d8d450c0a364a02dcb111a32016c66140b3995e32cc68c8c8a815719d46d58caf1966322c68c8605044901ce22081fd0cf2062c41d87810fe2030403982f70ca60b8c3238f8328ae02f2039c66f2b5e572c5468a7b017e1fe2015c02b005e036c06e82c101ce0dcc039866f018e0b8c1864073961a24fc4d889ad1246016c4a840478076005400485e3000e004c0fe85d704c2010c15393b7008e0b8c17780b3080a031c58a8b0d276e0a9cad78a8f05ee1e143c4881b0d4601cc0ba80aa818f56bc0c5883b0f021fe417b8a8d14f602fe3028ad7187e305405cc61f01e502ae34085bf0b8616240358a8d19ca03dc65740478bae001c00985b304220124607803b0b5a084c2f280090c3219e4436830d0d4a32b40238ca908ad011eb4a80be8077004c34e80b8800f004c2d98015000e00ec00a8009002607f406380ab0b6616b410882130bae19e40218cb9054e3244062804701a20b8c436809b0142121a068c01110761e343c082f7151a570c60f861f0be25a8460640c78156004c05cc5ad0422084c33c80b8807702ac00985ad0422084c33c803b01733e3c5de403b8bc600ec54740778b66001a01dc5e300762a9202dc68104a100ee2f1801303fa36ac3bf921d0bae2c3400a80ff162a568c5884013802644e430c80c7068242ac02d858f0342175c24380b1135600ce2f289488027186402d85e50b560fc405c801301a21e4a009c0c70c320d04855805b07ea0f9448d829f07e2178c00480d90bca005408c816f062e00cc03b87bb00264e4c8ab8e011382058401d933282df0054004805b018e18641a080d921560fd41f2891b02320a7c2d585d702de2ff412b829103f504661a08c411bd222bc83f81d681b30b74bc840c780b6036430c85d70172031c08c80491a0207dcbca80092d460c3208cc297051a1acc35f82530c7e554c24540d9818e012481c40c7818e016c058809b227226ac2f285d71291031e024805b07e2120c2d5809b174600242f2847b0bc602e405585d70c32100c31e86af27e20c34b6092d7035200c43c9817103b902e602d801501fd024e3699293043e18fa02dc5e500b63652039cb5f0c0a2e2202dc0432dca005405c804900b6175c30c86790b5601cc0c090390d820bac049405b8bca365430c863d0d660a5c02196e525ca1a9433c85ab00b6488443682eb171d024e0218f830a8d01ce0b99220808f004441d8781152236ac5534009802a186433c941106861b8404980470012031c0ca80731b21031e30c82db1e5a031c2eb91ea80e7010c2a340098c320b6c79694110012024c039874b015e542c7bf85b3090d01ce30c9411008e0b6c79680c7012600540ca8e1d2d05011e30c82db1e5a1874a0885e50012031c2eb85e30dc20d0c00a867901d6036425480b501560e245f586c10116092c0238119061e28540cc8072823307042d183471596212456640b59de65d5c01080b50231078e23d8f7e819f0aecaae86328127179437086190cf20d0c34d86c10126031c16d80cf2922089c3d040cf8dc219e41a1869b019e0a840498855282200240f140cf8c320b6c37083430d3619e40498f2d019e175c063855b0e5501ce09e8072818f504406341e3ad824c6475541db85b61b841a186190cf21d7c18d8f7f01561b042418bdd2eae3cb20d8cf8d0481064e34a8f06831b14ac15395230a45009e2b2867700924784013407380e62932066c04f01990316008883b0cde1fe473491f08023004436f8193018a150c309854905122cf43ce855111c218ac119863f04860b5472f8484818b06c40c680c519ae004400a868b0a92076c69781e319ea347c1518f2883c714046948d65113e078a0edc0150086540c745831a831b031400880150d16335c56285011aba010ca179503298621a40c641b18bbe064e062818babba1a1a062c55300231a2c343867f002203146f780b915f6142c0ed81bb0d0e19fc323868b0d0628f451d8a3700863ee44f540c580221a2c66b81b10326010c06281ed045a0e5c4de850b1a2503160c986870cfe335c21085df03e9) (ReplayFast.packedGroup 6 0x197418640058116108400086ad0d6a18fc2cd85df086e10540028f651e5e3e04020802d1dae01ac026814d0e0e3dec3bd826324a23c5c2ae80ce805b0004797808b0bbe108433c86ad0d6a085c2d482610a523be2002c08b086e19e433d81e7000a01040168ad51c5500160f3808b000210dc2ef859b0d5a1ad433c867b008a1bfc9848005042e452c2d48261007240d4000808d1c4a38bc46f8e1e800b0014045841500021ab435a863f0c3a177c33c86b90cee019c928855d019e0a3c5c1807bab8605a2033c00503ce386c720815b1b6e5dc473640458116108400086790cf601f40a7815b011a3934207804d0089001600086ad0d6a18fc30e808b086e177c2cd84a708421adc33c86b90cee19ec24280a5000a1d8c9f882bf011200b414787d30c664dc40838b83008900160f380010116166c21086790cf601ec3e99371000a01f403f814f011a103c0334005800a00b2052c6770cf60a9c2a485531a5902260458001086e177c35686b50c7e129c21086790d7219dc33d876327e20afc0cb828f28d647ac0838b831da641d4764407b8002022c2cd84210cf201ec10b8261000a00e4044808b0842000479596ef1e4d00e6045842100020292002c6b50d6e12140f380010cf21ae401c8005008235d47918f611dd63d7c72c8e2b105e124c14e815b038a3a92052cf230a523baa044c5291de25bbc77a407b805a019c03d8089014a022c2108ecf04fe3bc203dc08b084200042cd802d00ce01fc37f93230cda3c8c6ce8f611dd63b247af8e5909260a742948fc502b605ec136807a814b022c21080010b36019c03f87090fb20224b778ef504fe3b4a045c0a70116030c052842d086a3db2053c08b0186029400086ad0d6a18fc6d69792814b022c06180010d5a1ad431f8dd9085210bc6e88dad1b99022e6ee80010cf219ec05384a7018e3cbc7b283f92efe0ecc72d84631c1a42bcad38e631c6602940458ed6818f032406140a79ee2030c2158f80814b173c033407b81f601ea045c26b03c102260008f2b1b820534793406f8b9617aa035c0010755019e033806b1b6a08ec75c406b847a01ba033c0011b823afc11c8ede809b08f4b90404580023afc07d807d02b6390201fc6770d6a031c18d88d4805b00b46e6804d1b6900b6020803f1d910006000802d0cba043418440018002196c1bf402d99f6197401682b305620c32016c0010cf2196c05292452742085c94782e12daa3bf4077802d029e5e743be80c300ce36846da8db11b52376402288bf033a12bc7c480a680cf029432d80010efa030c33c821713f237aa016c679042e19dc18b97890ef23a7c03380888003000433c86770cb63d2c2f540039706386a000c02d0116000433b80a50cf2085c3bc9789062e0224001810f1d3e019e0b18f44800719749d683048003029433c865d0cee0b7c10b800100e622ac5c1809f22d6245475d40018cee022c33c80a5042e0b5c33d8001139a2e0c6da8ec127c63a440ae87e48003029401686770cf2085c16b80e508c600046da8eb91da63b0403386390bd603f49f183851db210847488ec50556034a000c0a50cf219ec0b4813100021c4c5974001814a19e40458089005a1414001813f000238d4035413f805a1974086406b814a19e407295c3047200fc155951f0eaa4c8c9d786ff0d6e19e433b86b50bd650ac21088d1125a394420b8f6c800719e405280e508c60b5c33b8db91b8a01ac9f183850c7217ac6d88dc91bb2378421081011c120aa40014131814a19e404580890cf62d8c282802d0cba3d14086c3850619034e0cf8002811700b405286b70cf2197432d8309061a085c18782b32742491427c8f212cfa19e433b831b170627bc56d402d814a034c158865b1c760434010802d011649dc17092b30ea20652069d3ef0562029433c867b0cb608d40108031006a034c9f184f9109a1084098813f02a25e6c0448e911c82054c70d41318cf60ac406993e32e2d034e32e867b08b204fc0bb8f33060d030e09885dd158e058406186811592187c0b98ac5185a180c69340c3826205bc0618c310cea347c0b080d30c061f34407955b149905ce2f1813082c3058453f41718d424f4c22d94b510be08dc40691c082c3058454a81310bc62b141728a4d0d42556c103895a82c3058429581310cee1b64b038a6682c329fc09885e3158a29348a988130f125a9454a81310bc62b148a988130f125894171820505fa14ac0b08c2315520b440de8b9d063a0d1c0ae82212d3626f20b7c5e31589058653f86bd0d761a9c098816102de1aec35381310d7a59bc55e416f82de293430080d31ba505be2cc8463189a06242b84161ac4e2b12098cacb02620584140866f01a6004441d88810ff1058653f8acb02de0584562416f802a04c60b882a7008605bc5628171054e2b2c008883b0f0229fc6268a6729c204ac09882fc82e32b2c0b8866f01a6004441d87f91592181c533417182de004c562416f959619bc0698011107a05bc44086f482df2b2c53f816198c22932098c2031499046608c8ae70b3205841888131054e0f545468a5b062a0e320b0c1070bd22c4208cc11915cd04c60838b108233041c58886d1151a0464b35939082331b445468599054e17a418883d5071a2df45a881312cd6276a083c55302320a9c083869301ea582c54641078aa6)))) (q (q (ReplayFast.packedGroup 6 0x3ca068c16101a204e408340d181a2004441d880b151a180ca2f83c702ba013c19e815282bb004441e815d001903460b08a8d0c06056c30d85430192029406841618092056a038c071050a209a068c011107619bc02180d082bb19bc0c98a8682b7153c008883b101622dca7b41538cde1fe47348c12829f3ff43fc414d8c1221420a2c1450aa637fc1b383131389051627d855306ce1b44b3585e315c6177456e89e3144a15748a9860b001a20140c9413f800604c61a280bc823f013c006407d8c36150c03e411b8a920032089d08b23c609ac8c7410f8a5e56fa086c439021a462c212918e821b10a42179188821705aca3140fd9f563e9207dc199087e030a077c6bb23f50396104832c800300040bc40e380020a1a06ec0010c6d034e0008bbe819f00045c340cb80022c9a064c0011af1031e0009178817b00048eb40b780020a62056c00124b5029e0009064814b00045dc4099800228b204bc0011ccd023600086f081170004ba9408980025cb2042c0012c0d01fe00092b080fb0004934407b80020ef2035c001076d014e00081ee809b00043604045800219aa018ca99025e29ea005c001006232e4005837c808314fc006403f8cde30dc5158b1c804b0f9c1fb891e802f1424061400d804a2bd400694f9002d00b61ea80c2804b00040168045002220ec012803f020e2bdc348800d15de2b7cb09840714da2b442a18bb91eea2a6a012c00d004a00fc87080411832041c57b800d0022031441c860b0c1248745ca8c330dbe019ca6d8c06807f003401f80111076013418d81fd00a64224619860910c1014e3c0880b29da0bdc095865113fe224200bc01713850136029800d0a820132029c06b007e004441d80531b96010c5d2406b801a014c008883b0f025b6a029c00d0a82010400b8c19136e2cf40be804d03662bdc0718c06809b00045dc9016802f005c01fc04d0019009600a8c4e802f2a1401f8017018600947708112804b000401f8017016e584c536800d0ad60d4c56f959b004a14ac5dc8c46807f005c065402d802a003200bc017001a15ac5428af506a61434342883b0fba00fc0168adf287a194c27183d5009b0054577403f801a053ca1781452a05005e2f18aef001a1774542842114a6477456f8503002d0036542803f00a600fc2f18aef14a6081c0068af70d2201ac0268c7480d72bb4022806b138606e401f8a530bc62bbc0068af70d2201040ea812b005a17a4061850900f20e0c7eb83e915a10036006803e80d700fc36c966a80a714ac3d182a6808b0104557403f80822abc5768af5008a3d44008883b007e184454d80130436003c69880530ff22bcc3038a6c80ab004c10d927c80a70a9c50f83f1165500fe0228a9b150a000c02986a1007d014e698801110763d443fc8aef009b180c5794045950a01140fe804c808b0114026cdab0f1221140088af4808b2bd412681290bca041c061862115ed01060208aed002a01ac0298a85008a1a3457a807315ee19f402680c501ba540c1e3922900aa2f82035c00100d61a7419f86f080d72a14022868d15ea004441d878100e62bdc33e831b03fa0bdc05e82e3067e4d640f5902f1895014e54280450d1a2bd40398af7002a014a02ac01110761e04b098d371931014e5f296131ae5011602986e3008a0154033c0010309015602280530dc634e43468af506363fb40d38015013101163468af500e62bdc02280530d1a2bd4008883b00120b6c6278055104e2a3202ac68d15ea01cc8448c330c120312029c04115d9011633e80bd03fa076c1264041950a15ac3468af500e62bdc02080c5054e287c02195f10c920114b098d52809b1a84348838b2bcd01163468af500e62bdc33e80bd03fa025c18d40418d421a3457a807315ee1a44579838b0c0e2bbc0048a6c807f2bbcbb586d4805b04bc56f4017840e0e52006c0530959001610292fa8007000408386d306d60bacb3b86cf06d2000c18d800520d2578c0218da702350016000853d2c0e3302001c00106d60da474e967712d618b436782eb0da61a74309804f0bda0d24a7f80ad24760f8c0008e9d05d641a4af1811b03f200da000c02d008a001400086b90d6a00348648002801b285c0024003800a11ec0028041000605ac00b803f001a059c00b86790cee2e0a006c0011c363894135800c807f19dc53b4003802e010400280010cf21ae433b867b0d6a1d3ca4a82970ada013400140178082001400b816d0216000435b86790d7219dc35a84111b5e261418b848f01c9005e33d81070c3a0154ae182b5095619ec08380010d72019c08f803f002d019e02a806700820c3c00280850c3a570c33d810711ba2aec0f380011eaa3cbc1bb8eb080cf01540f38005000219e433b8f2f0bd611ec50b85b90b9a383476b81df1df1015602080050d6e1ab433d8045018601540b58e330afe24e202ac0050d6e1ad43a781c706350136002867b02d604f2020c041008b001421d8a0480833d040228f3900823d12022cf41018601142118f36808b001435b86790cf61ad402a83f907fe0ed423d848a808300146d6843b1e6e00e621780c2800b0014502402d80021ab435a863e802f1adc32b9334800b022c00086790d721ab433b867b0d6a00142ef863f0c3a005c3b193f11b6a0a3c5c1810700f5005e00086ad0d6a022c31f85df002e) (q (ReplayFast.packedGroup 6 0xc699415380064742070c00301c1053e00191cc829b000c4814147800625c209fc0030df504e600185228263000c236412d800615b2094c0031345047e0018c00822f000cb274107800658a2081c0031ad9040600195fa81ff000caea40f7800625ca07ac003124503ce00188d481a3000c4cd40cd80062f42062c003187903060018cc28173000c52e40b780062b6a059c00315fd02c60018a768157000c47c40a78006322a04ac003127d02360018ab88103000c552407380062c52038c00316bd016e0018a8e80ab000c59c404b80062da2023c00315d100fe1b583690d9e0bac34c8341293a004c05383250452033c0c8403b80062c42015c003001e0d2a008c69d05d60112005cd3d190a2f3461b8321197d001e23d8d970129000e00585d70056002c0df802b0006002c094802b28361a6c005902f17f207ca001c00d002220e490e8081000601c401d8055000e004441d8781107a19bc0398607032603041018a86800f379c003403b800e0024005402b800e002c008883b0f02020415380710056011cb52820301ea0bf4004801110760a9c2f280c3127200fc01d935906ae0c3c47240478016000c0038009002220e490e85d700a900fe337805b0ff100ae003800b0012004441d8081054e000c3378ff7008e1fe2003c003001600ac01f8007008d00fe001800b005600fc0388007002220ec3c0805b2d4a29d42eb8a6514f202e4539403f80560204005800300e2004c01f804b1bf6181c3068ad88097004c3508011108a1e9442188031072487441d87dd0f02179402780c3001a14048b8942500960f2c2eb8047025a015430380b3156e23245898afd05ce051c6138d0d069e0d440e4405594ea29e4ad18a72807f002c009802b007e0154535860715cd00fe175800b00261a74015801110761e041e88c3b178e07f417e812b1ce240bc2c88103174e1afc625402b802220ec0018081001619bc003803f07a207f4a0c902f01fe00ac0468b97143e1a7439c9340811b004407b883a807f000c008883b0cde00fc06287f9009e56ba01fc00b0102004441d8781107a19bc15394e100aa04ac0c78193007e0032040c015001501ce53a8a8d2d4a2a8a01fd53d0017002c01f800316123d1c7348073010239f44348d528103002c660831b009e2a7c5448eb72d3101ce001800b00e616c400180730102002c2a48cec81030a9c00585b080e700fc0058a710c0e2c1201fc003007e002c584403f807e002c582403f8c2a01cc01f82db18422ac201fc61500e600fc0058a9f0dbe002c0798ab2807f01cc36f861519ae20f40058341014a019c064852b010200340fe803f2ac207c2039c00b15f2335c41c921d107a002c0399561011a2a7c1a082eb009e00341ce94de811b335c41c921d00160234a6d8ab2811b335c41d878d0f02002c544969926ea07f43af82471d6a0d1c0e0830f008651ca039c00b19ae20e490e8073153e39a40058c491aa6536c42a8ab280e7002c73495d3009e354a001c553001e000c039801110761e040838043015501ce083804300e5020e2b180ec80e7004441e866f010600340c9800f020e01cc5e78545027d020e08380730a7a2e9c18d800f019a04c2038c083001e297c0418013011a02c408f80b100e202dc068850701863b8452840d1816e01c429680b10106023418c92dd10022164437883b1086125c15687f110064cac080819f01a2110428a8519097e060c39e88830335034693e8a50816f01c433e869114b61d9452240b180e215ac39a8a45242a293a046c00b14ae291c046801110761e045248dab03fa04a2046c08d00e215ac08382a70162437452d8607000e2912058c10714bd023603885070bca030a038c0710107002c52b4071802a295200cc5470099002e0388083002220ec405801903fa53dc0058d2508c2004441d800b0cde18241cc814e81070064008883b101607f40a694f700162b6200cc31b0017056c337801110761f7400580c300321a741a0808300e2041c046804f1272003432281b728b25a2c3fc408382b6010c0ad80190a560294153401982b6010c00c80b7002220ec405800b018639d454c4019816e004441d80b10d42056c068960f1016517c1e3800b018639d4100820b079a020c34d85130f1a1e0423193750256055408382a700fa2ab4454801926ea045cb6e8aea80330a9c2b58539003102c605880b781a2004441d87811546582c6d540b18022421c41d408380e2004441d878101a2020c6d582070fba002c061800d0c8a041c5b58011107603440418781016236ac103840d0716296a058c0d1002220ec3c080831b56081c03890da8107056c021801110761f7400580c3001a191420681071926325c3018c47191101c6021815a806f186c14b86b3056d002e008883b01a2002c095807129d9002e038815b027202c404d8ee1020e0344008883b0f02202ca7b8dab15461a741a082eb009e023405b800b006e020c0c8825713cd01c6770810701a2004441d880b107a056c30d866f040e2e2c52d860328be1bd41e382a721b601c4064413982723b84068801110761fc43c0852b0a8614fc006815312f20f1c243844105e62b8417b865328ad054e34a866f002220ec06887f90c06582a09cc01110760344b3e83c706e2202ca2f8a5a806300c44dc40f3802221143d28a432b02) (ReplayFast.packedGroup 6 0x3fc153803b09864c4c095800f0d42013c2eb808110a6059c220957b10424a249ba805a803303fc080804f0006020405c805b206e00ea007c00700e500261e980c2800f006c007802b000e1a342f5400780321a6400380dd00560024007801b068a17ac36982eb00560024007801b0296009a003c02b01860064004800f0036154c369869925261fbc1b58345017a2f3c014802f006e2c1408c89d3000e59ac03a840d00d900de2a9801b0012003c01586d325260dac00c87ef068a02f40618029005e2f3c1a380371d6e1a4c10b80c32cd607546918e8f1c42334c34980771a46048a01bc5530012003c01586d325260dac00c87ef068a02f40178eb72cbd00be15391b7143d00a60b3803b0006053c07f802880570024007801b0da617a40b3800300564a4c3f783470162023416880b88057002400785e902c6000c01d801900361a6430e80dd102a091c015834506d656cc1b4855d009900ae2f4803b0012003c00181630c3a205400c869901ba006c0b3802b2692204c3c4833f005e057200cc009001e14ac00c85e900b100be6d58080804f030c10b85eb24820c4c0138c4300c1009e10b80268033003c00d86d30d32159400c841f00f600bc94982ff1bfe17aa017c0190c72006c2b2841f09960024007821900463c8434c8099018618bc2a986d30bd6022cb35868d0276075419392c902a200bc4d94019801e00f400d8019018600dc2f5403d8aba154c0a040299cc200a201bc6d30012003cb3582170652009e75b8d3e8033157400d933f0aca003c3699657190e11f401185eb2cd64b2407d40098026006c2a9803f01061a4c01381670006180c00c8561001203fc01b934100e2444c0aa815b07ae0e0c02540098026000c01f80090a7e18540378093015e1874b3e8945091500de1e391128033004c00c8553004e000c04181012cbe07f40448639006e02bc01e4089804e004c01f86150012039a00cc5530c2a1b4c34c804300920062038c0a700e209e406240278bd200fc07880130aa61a6402180490ace391484d80270965020e0098553160a010c08c407d9e9e2d445d98cdf18e2556ca1996a480ef26dc4dc89b313d21db45074029819a029c01480c4807b012484d803c80eb14f4261821d20b101be2b0862f0105002604a803b0006002407a4069950e2a7445f8974809b06446cd81250099018675b810c809b4a0c022402f828a2a4a014c2091b561e143bf881d26d20b940e5401b8d9e0d8436986290036175c01486150c7d00a60148553005e0b04026402f8bbe00bc2ee82170036058c8b98629230e000c01485b90aa61b4c36180c300c201d423d906b0c7e460c01d86bb092e058431394f71056204c3ad82411d0a01a468582d9028e45fa034d141033a4392030c5dd02c600a410b801b0aa6030c2ee9183041e05842e78ccc805f085c36786990bba177c0b1831701860bfc017816d1a7e13dc056402f842e177436986cf06d6006c85083a70c5218fc35d855300d200a40b185df01860c0c18b802f0216113405b804707f25a4a017c6d30c52006c31f86bb0bba177c014869901a6030c1fc814721ce45d48b38fdf1066450a00dc5df0aba159401785d70bba54c400180290aa6040c367800d0d2a030c16183470e3623b4468813102c6495c1e9801a805f030c0148553003a00bc050855d001a17742eb80d1007603dc00183fd095e4832026c5dd0076000c094965e80531b3c02682b30052184c38d85530da61a642ee806105ba01242f682a70bae000c84d80ed0946121c840803a80c31b3c026802900c20e04922855d069101862ee85530d321b4c30985ed054e175c02cc00302c6597c01d404d8c2618a42b940298c2618a4369863f01361b3c1598109182d007e25780c2803748c40604009a06e02aa003c4c7019d000637082db28220004003807d020a002498d80af11b90026000800700fa18541a180c7003e0b6c37096830382021c0e6955d2d6204b409e86f70f79001e004801b003e0fe407080010c2a0d0c06182db0dc218fc01481cf02ae001c3af82930bd63de48a585cb206a2d6c187812c800f0b6c37086150c7e18740048007000500a616d86e10c2a18fc30e80090036007c070800306863bcc003c2471ed200ea000c01b000e007c004800306860b6c3708615005203841fc88f3009a151c31f861d099200ec54080008053006c00382db00121b8430a8029003e006c1a182db00121b8430a8077006a008c51a875d18d603643b0863f011227ea003c3430012185400381e2805318fc03780fa803f018400dc03b0012000c1a182db0dc2185400f863f0c3a006c3a580e901b1006e00d82db0dc2185463d401b85b61b8430a863f0bbe50441b1968300360aec014401b8012177c00f834305b61b8430a863f28220d8c0e096830ebe0a4c02c8a350b0e5af403e830f03a6006c569401fab72177c1a182db0c2a007c1b091eb06ae02d2074c24702b1007e2ef968301d247ac00f80f081d30704b4186e10c2a0b6c2ef861d0012000c1a1817501d603a4254955d0df201342bd8ef303a6091c0b6907a82eb5a0c16d8615068602d4779801f0e5505ce00a800380062c1a0b7c003031905ae00189cc82d3000c229411180060442034c00300d1059e0018b0c82c7000c5c1416180065a9a0aec0032a99056e001837882ab))) (q (ReplayFast.packedGroup 6 0xda004c10b001100fe01f800880c70c0c00440618602002202ec2ff001100d6030805d04c204f400e800f006a294402782171d6e42a201ac261003a085c0078061006a017409e82c700b23adc85195291f35018600789c1136626dc02e801d04060bf43c2880f138e00b4a254035805e00dc02e802500c20a9c01a820305fa1e1c399800f00b2005c0b292ff005a00740284061806a01740128203001e0bf43c387e3006e013ca12811a80bb017400a963d003a018405f82c704c251cc228915310261e943ad906e80c302fc003801d056a51cc34882d1173a03542c189c106a2468425a88710e81017e0168082809b002c01b4039a67e396c242401380264814903806f2401004e0099203009a47fa009c03900ca47f2006c0130019017600981ac80b7004c0454057802601f202ac0132e7d00060c3800080a703e400040518026348a025c0131855012600989b4808f004c784404580263852021c0132d2900fe1898000807b1b64000403b8026336a01bc013155900d60098a4a8067004c559402f802626ea015c013142100a60098b50804f004c5d94025802629f200bc04f002e2b82011c01303a9007e027901e803b178c00040158bba0002009c68d000100461f08000801f17a4000400d955a02444e04009a82a0002001c60900050006005800080070024889400180b602e400980010006080c05840038006004c000800d054e00444ba8080800702e400a8075008e016c00880150006004c01782fd0f0a203caad81670bbe003c01682fa80370ba40f44013811a004c02d80b1000e01cc006801c8027001c00d40118022000c301803a8023004c008401d81020c8405c401b8026045c00780030076180c02d8dd30171006601e80a4801b0bac1c7800c802300ec30380b0801b0bac02d80b1011a02e40038073001a0d1c1868221058e19d4007803b0c0e4c1c3ac823e801b1a4433a800f2b8a181c01d400b8016178c00c94c3094e004418781350376006c79a86bf001a0d7c025401b803200440dd800b026a530c25381c309220c3c0a483ed07ee0f9c58b964b09d6006c06d802880330044005804302d600641f683f107ce5bf400e9455003e008c01b803f0239007e003809d013e175c06880f70156037c69c8167003e016402440238016130401285ab008900760af80198016184426080430016006400e85b70b1a4c2c00c800b006604ea00ed02f042a04ec02986a909e5006600585e5207e002c1fb80210022010c00386e1022e022402e801900ae4c2a00cc3f70042097400e85d702ce1844003800f004605ac01581070032018c01a8639009204ac02c8026809300ec8198ffb0c3e047a013c02700a900d600c825d00763cb4a4780b101023924089824900c2472a00cc007003100760158048803354a4b62808e8023002c0088021003a008c1fb903f024e05ac01a805100ae0754088801900be00ac18b816100b23f3202fc11103aa0c5c8aa40358022002c1fb930a8023002c00894e1285e00d40b580190086003c0888007009202c405b80b300e6183400b8edd2a75012605b801f016500460058043098200440908115009216348178d84809300440998035806a04dc00840358032002c601930b1c0603cc0124011800e130400c800b18060044a6184a70086052405d80350d5200dc3c5804909da021c22396952a5900d600c800b1806130402282e3022e04ac0078149008600d439c914f03fa041c03c40358ece4a5c07a40198bca002e02180190d6214ac2a0800d0a8a1a5403b868d2cd6075400585e9073e01a401a805f150e22fc5e585a0806b2eac58c803480d326dc4e886cb0b41017e3388695002e06e47eb80590e8e512201ac69500d9002e01a807700321ac4b35868d0a8a00342a0852b0d52010c26080070bba17a400595c105d6017c2cb400b979e348c0ea869504ba295c034800b003e15d433a8e99173231f4605405f80d60c9a01ac0190d6201dcb3584c1004200d45fa805e8113070c9ac83fb034a096203bc0190a8a010c098800300b602c4104800d0d2a14ac63a8cb100ed017e2f48b5680334bd400c8f350112017a049d2730efd022e6c78bf3194e336c1908b8081130cacb3594c3086e038a00dcf3529860ecc3e481d100350066044804309820064058408980b6010c26080110b024bd409580b10006182ca1a4019801e016c003813f0031020e09780e4805f2194346812d0dc6073411188650d1a02e4371812d039a3ddc01780b1001e016c05b808104061d22024c4a3009101e663a805a80ef19c41c940758006081c02d40718812030a037c4230185019621480c280c3109c061405980f2030a027c5030185013621280c28097144c2b440498a26381201fc51308bd003629e800c807b14ec00640378d360032017c68d000100ae2a281fe80534ffc2b440278cea05a200dc0cb02fd00662d38002801f006c00c800f207e009c03280f300521a7448d85c71ce100a600c800f0052000ca8183c7010200ec02180b11202016a013c027001d00a600c800f2a060fc4013401b801e006c013c54902a5006e00c8ee123ba003a00cc0b9001e05cc01d8019040a02c409c814d001e186c02480c88033006409c814d001e161430980c9009e020402480b102860234262861d0f6e016a00cc00f0aa601ca007c0190202) (q (ReplayFast.packedGroup 5 0x81c0018691159e18246e98013021e046a006c00b00122942001c00b001229440058009006e00440008681000a081c94d8003007a002c54c803f1382025c033804115c200343fe800f002d000e004803f0005004600480108027002c15380a88023001c0094009800a006c003803f29ce002c00086810d2200fc002801b025e0044103802f00124a6c4388031137e1a741a0861b00a60a9cb2f939080370014008800f0b0600b43da4011800a00fc4d9812f003e006c350800f005a53cc40887e30022194c271401f801e013a00dc005007e26cc0038a5f001e04bc00086810b0600b402788790fc21f6c407881b243a16942df85c1041601c4273801b0d8d004601684e300d2139a002ca47002200140038a90800b002c0078015004a00fc4db8059003e00845c98c45000a454a010c01f001e00fc4db8059004a00b4530944b000b4544002401f802a2a2c005800f003e2a0c01683af1519007e0008681004a007c1a68170803f00f4295808514f5004e0058aea8013002c01a87c48007002c01a8a6a8003003c30f8a5b003a000c30f8a8d000200242c18013008a009ca1a812f0099002610b8a8d00160022009c059151a06f453a40038c3e00fc4e540018c3e00fc4e5861f14b6000c000861f0025000e2dc80010042187c546803d000601640158043044201849f88405066a007402c861f003e0d340d882070075007e30f8ca7001613e4103801f192612ec016806a80071a44014800322b1008601f803d2592023c6d7874f2a52008406b828d01de021412f402b808616ec0158ff08087187c01f85b9005640ac426800b2a5e4e4c7d4402b8016007e027861f15cd004e2dc800b0026007c5734013807e5bf419d80128003187c30e834700c6017452d80010016003c00e8a8d007e010c10b802b0012011c013805f006d002602c8d5917e6013c0978203215200247f240478b060b440248bda805700ac0238a3880870074546803f008628e4513802d272628ba021c01d151a010c6538c930b060126016812f0f69010e02c803f0d3a0d041188a8d007e16e409e939101fa054403d804b083d000636183190086187c52d8347151a00fc2dc801d001e023c000805b00ae0124023c2d113d90006007801d0c3e296c5468623000200ec2c182071b561e1440780650b490006130803f003a2a340368a390002081c51880472c7d01b6130801d00b251ec66e92992c7e06c416481b516a50126546821713a63ebcb1f4003803a2e04546803f1366185403f852b0016000c5b38b5d005a013c1bd8067009101ae09781ae803f016400f40698d42136426b844b05f10196005800f005a) (ReplayFast.packedGroup 3 0x1e007401f800b000e000c0028001002a2b946eb86e515ae58f40f240078002001a001c0010006001e00a8b0280070054001803f00160a9c0008ae5005a0014b1e813d004601541c6909d009e26ca001c0150c26150c2a880390016184c27c80a3078233e2000c001000600740194001807e002c000800d003a000ca39813d00462be4571805109fe4272000c00b001a007400380050012000ca398ae31612000400f8011153e0d340499374802300f4005861515c61a741a0801900ce05bc4118ea6801b007400189c68013000c00e8a71001600fc01a4003801600240088005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40113 : (runProg 6 (evenMask 217) (s40113,get4 s40113 0) p40113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h108 h111 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z6829 u28 28),(R u1 Z3 1)⟩,⟨Z873,(R (R Z4795 u90 90) u117 117),(R Z7772 u108 108),Z873⟩,⟨Z1763,Z5312,Z1763,Z1763⟩,⟨Z2772,Z6070,Z2772,Z2772⟩⟩,⟨⟨Z166,Z4046,(R Z6993 u28 28),Z166⟩,⟨Z1113,(R (R (R Z4941 u14 14) u78 78) u90 90),Z1113,Z1113⟩,⟨Z1959,Z5532,Z1959,Z1959⟩,⟨(R u57 Z3029 57),Z6264,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4211,(R (R Z7243 u75 75) u104 104),(R u7 Z343 7)⟩,⟨(R u91 Z1369 91),(R (R Z5041 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2256,Z5670,Z2256,Z2256⟩,⟨Z3352,Z6452,Z3352,Z3352⟩⟩,⟨⟨Z618,Z4582,(R Z7524 u28 28),Z618⟩,⟨Z1634,(R (R Z5179 u84 84) u117 117),Z1634,Z1634⟩,⟨Z2507,Z5846,Z2507,Z2507⟩,⟨Z3564,(R (R Z6674 u104 104) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3805,Z6856,(R u65 Z22 65)⟩,⟨Z917,Z4861,Z917,Z917⟩,⟨Z1818,(R (R Z5348 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2839,Z6120,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4075 u14 14) u78 78),Z7083,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4974 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5565,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3191 62),(R Z6312 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4296 u90 90),Z7326,(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R Z5066 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2332 111),Z5707,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3413,Z6500,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4679 u117 117),(R Z7584 u108 108),(R u7 Z716 7)⟩,⟨Z1655,(R Z5207 u90 90),Z1655,Z1655⟩,⟨(R Z2582 u52 52),Z5954,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3616,(R Z6738 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,Z6889,(R u1 Z39 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4899 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1871,(R Z5375 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z6178 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4098 u14 14) u78 78),(R Z7147 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R Z4994 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5604 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3210 126),(R Z6362 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4420,(R Z7401 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5105 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z5748 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R (R Z6550 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z783,(R (R Z4741 u14 14) u78 78),(R Z7633 u28 28),Z783⟩,⟨(R u65 Z1703 65),(R Z5254 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z5986,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,Z6767,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z6925,(R u65 Z71 65)⟩,⟨Z1076,(R (R (R Z4921 u14 14) u78 78) u90 90),Z1076,Z1076⟩,⟨(R Z1923 u117 117),(R Z5406 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z6216 u75 75) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4142 u84 84),(R Z7203 u75 75),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R Z5014 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,Z5645,Z2159,Z2159⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6408,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z561,Z4508,(R Z7470 u108 108),Z561⟩,⟨(R u91 Z1586 91),(R Z5150 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u111 Z2441 111),Z5782,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3521,(R Z6610 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4773,(R Z7708 u108 108),(R u1 Z817 1)⟩,⟨Z1741,Z5286,Z1741,Z1741⟩,⟨(R u116 Z2700 116),Z6026,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3712,Z6799,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R Z6834 u104 104),(R u1 Z7 1)⟩,⟨Z882,(R Z4822 u117 117),(R Z7798 u104 104),Z882⟩,⟨Z1768,(R Z5333 u90 90),Z1768,Z1768⟩,⟨(R u62 Z2789 62),(R Z6082 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z189,(R (R Z4055 u14 14) u78 78),(R Z7005 u108 108),Z189⟩,⟨Z1119,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1119,Z1119⟩,⟨(R Z1973 u104 104),(R Z5538 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6278 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4223,(R (R Z7268 u75 75) u108 108),(R u71 Z363 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z5046 u14 14) u78 78),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2260,(R Z5683 u117 117),Z2260,Z2260⟩,⟨Z3359,Z6462,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4624,Z7539,Z625⟩,⟨Z1640,(R (R Z5188 u84 84) u117 117),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z5855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z6700 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,(R Z6864 u104 104),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),Z4866,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1823,(R Z5355 u90 90),Z1823,Z1823⟩,⟨(R u120 Z2856 120),Z6134,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z270,(R (R Z4081 u14 14) u78 78),(R Z7091 u108 108),Z270⟩,⟨(R u7 Z1146 7),(R (R Z4979 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5575,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3198 126),Z6324,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4380,Z7335,(R Z436 u75 75)⟩,⟨Z1479,(R Z5071 u84 84),Z1479,Z1479⟩,⟨Z2346,Z5716,Z2346,Z2346⟩,⟨Z3424,Z6512,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4704,(R Z7591 u28 28),(R u71 Z739 71)⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨(R Z2586 u52 52),(R Z5962 u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3632,(R Z6744 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,Z6893,(R u1 Z43 1)⟩,⟨Z1032,(R (R (R Z4907 u14 14) u78 78) u84 84),Z1032,Z1032⟩,⟨Z1888,(R Z5380 u90 90),Z1888,Z1888⟩,⟨(R u57 Z2942 57),(R Z6186 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7158 u104 104),(R u7 Z314 7)⟩,⟨Z1199,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1199,Z1199⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5611,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6370,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4430,(R Z7413 u28 28),(R (R Z517 u27 27) u43 43)⟩,⟨Z1555,(R Z5113 u84 84),Z1555,Z1555⟩,⟨(R u111 (R u107 Z2428 107) 111),Z5766,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,⟨Z3491,(R Z6566 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z801,(R (R Z4746 u14 14) u78 78),(R (R Z7648 u28 28) u108 108),Z801⟩,⟨Z1713,Z5260,Z1713,Z1713⟩,⟨(R u116 Z2643 116),Z5994,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3675,(R Z6775 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3974 u14 14) u78 78),Z6939,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z4926 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1928,(R (R Z5413 u90 90) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z6232 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4158 u84 84),(R (R Z7211 u75 75) u108 108),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R Z5019 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2171,Z5653,Z2171,Z2171⟩,⟨Z3319,Z6416,Z3319,Z3319⟩⟩,⟨⟨Z584,Z4531,(R Z7497 u108 108),Z584⟩,⟨(R u91 Z1591 91),(R Z5155 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u111 Z2451 111),Z5817,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3528,Z6628,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),Z4778,(R (R Z7723 u104 104) u108 108),(R u65 Z840 65)⟩,⟨Z1749,Z5293,Z1749,Z1749⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6034 u75 75),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3727,(R Z6808 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R Z6842 u28 28),(R u1 Z14 1)⟩,⟨Z897,(R Z4834 u117 117),(R Z7818 u104 104),Z897⟩,⟨(R Z1790 u43 43),(R Z5338 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6100,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z194,(R (R Z4065 u14 14) u78 78),(R Z7040 u75 75),Z194⟩,⟨Z1125,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1125,Z1125⟩,⟨Z1977,Z5545,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6294,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4239 u117 117),(R (R Z7289 u75 75) u108 108),(R Z386 u104 104)⟩,⟨(R u91 Z1427 91),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2267 u43 43),Z5691,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3380,Z6472,Z3380,Z3380⟩⟩,⟨⟨(R Z647 u78 78),(R Z4636 u117 117),(R Z7548 u108 108),(R Z647 u78 78)⟩,⟨Z1644,(R Z5197 u90 90),Z1644,Z1644⟩,⟨(R u121 Z2542 121),(R Z5865 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z6720,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z6874 u104 104) u108 108),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z4885 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1831,(R Z5362 u90 90),Z1831,Z1831⟩,⟨Z2869,(R Z6152 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z292,(R (R Z4090 u14 14) u78 78),Z7107,Z292⟩,⟨(R u71 Z1161 71),(R (R Z4984 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5583 u117 117),Z2052,Z2052⟩,⟨(R u126 Z3202 126),(R Z6334 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z460,Z4399,Z7345,Z460⟩,⟨Z1487,(R (R Z5080 u84 84) u90 90),Z1487,Z1487⟩,⟨(R u62 Z2356 62),(R Z5734 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z6520 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4732,Z7597,(R u111 (R u71 Z751 71) 111)⟩,⟨(R u1 Z1672 1),Z5241,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),Z5970,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3641,(R Z6751 u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z6897 u108 108),(R u65 Z63 65)⟩,⟨Z1049,(R (R (R Z4911 u14 14) u78 78) u84 84),Z1049,Z1049⟩,⟨Z1898,(R Z5392 u90 90),Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4114 u14 14) u78 78),(R Z7176 u75 75),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R (R Z5004 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2128 121),Z5627,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),Z6380,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z547,Z4464,Z7437,Z547⟩,⟨Z1563,(R (R Z5123 u84 84) u117 117),Z1563,Z1563⟩,⟨(R u111 (R u107 Z2432 107) 111),(R Z5770 u117 117),(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,⟨Z3503,Z6580,Z3503,Z3503⟩⟩,⟨⟨(R Z805 u78 78),(R Z4751 u84 84),(R Z7691 u28 28),(R Z805 u78 78)⟩,⟨Z1723,Z5266,Z1723,Z1723⟩,⟨Z2655,Z6002,Z2655,Z2655⟩,⟨Z3690,Z6786,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3986 u90 90),(R Z6955 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z4931 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1936,(R Z5517 u117 117),Z1936,Z1936⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6244,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4170 u84 84),(R (R Z7222 u75 75) u104 104),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5031 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),(R Z5659 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3325,Z6426,Z3325,Z3325⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4540 u117 117),Z7511,(R (R Z594 u75 75) u108 108)⟩,⟨(R u91 Z1598 91),(R Z5167 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5823,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3534,(R Z6638 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),Z4783,(R (R Z7743 u28 28) u104 104),(R u65 Z849 65)⟩,⟨Z1755,Z5298,Z1755,Z1755⟩,⟨Z2723,Z6044,Z2723,Z2723⟩,⟨Z3735,(R Z6814 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z6848,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),Z4847,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1799 107),(R Z5344 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2816 126),Z6110,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4070 u14 14) u78 78),(R Z7072 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z4969 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5560,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6301,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4264 u90 90),Z7314,(R u1 Z398 1)⟩,⟨Z1447,(R Z5060 u84 84),Z1447,Z1447⟩,⟨(R Z2319 u47 47),(R Z5698 u117 117),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3386,(R Z6480 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z705,Z4666,(R Z7574 u108 108),Z705⟩,⟨Z1651,(R Z5202 u90 90),Z1651,Z1651⟩,⟨Z2560,Z5910,Z2560,Z2560⟩,⟨Z3611,Z6733,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z6885,Z35⟩,⟨Z973,(R Z4890 u117 117),Z973,Z973⟩,⟨Z1848,(R Z5368 u90 90),Z1848,Z1848⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6170 u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4094 u14 14) u78 78),(R (R Z7132 u28 28) u104 104),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z4989 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u56 56),Z5596,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3206 126),Z6350,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z481,(R Z4406 u117 117),(R Z7366 u108 108),Z481⟩,⟨Z1497,(R (R Z5086 u84 84) u90 90),Z1497,Z1497⟩,⟨(R Z2370 u14 14),(R Z5739 u117 117),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3443,(R Z6542 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z777,(R (R Z4737 u14 14) u78 78),(R Z7613 u104 104),Z777⟩,⟨(R u65 Z1695 65),Z5248,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3647,(R Z6757 u75 75),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z6906 u75 75),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z4916 u14 14) u78 78) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1919,(R Z5398 u90 90),Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z6202 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4120 u14 14) u78 78),(R (R Z7192 u28 28) u75 75),(R u71 Z322 71)⟩,⟨Z1222,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1222,Z1222⟩,⟨Z2143,Z5636,Z2143,Z2143⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6398,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z553,Z4476,Z7461,Z553⟩,⟨Z1581,(R Z5138 u84 84),Z1581,Z1581⟩,⟨(R u111 Z2437 111),(R Z5775 u117 117),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3512,Z6600,Z3512,Z3512⟩⟩,⟨⟨Z809,(R Z4762 u84 84),Z7697,Z809⟩,⟨Z1734,Z5271,Z1734,Z1734⟩,⟨(R u116 Z2694 116),(R Z6010 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3696,Z6794,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z161,Z4022,(R Z6978 u108 108),Z161⟩,⟨Z1104,(R (R Z4936 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1948,Z5525,Z1948,Z1948⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R (R Z7233 u75 75) u104 104),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5036 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z5665,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3333,(R Z6434 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z598 u108 108),Z4568,Z7516,(R Z598 u108 108)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2480 u64 64),(R Z5834 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3548,(R Z6656 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z856 65),(R Z4791 u90 90),(R (R Z7754 u28 28) u104 104),(R u65 Z856 65)⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨Z2740,Z6052,Z2740,Z2740⟩,⟨Z3749,Z6823,Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z6830,(R u1 Z4 1)⟩,⟨Z875,(R Z4797 u90 90),(R Z7777 u104 104),Z875⟩,⟨Z1764,(R Z5328 u90 90),Z1764,Z1764⟩,⟨(R u62 Z2777 62),Z6074,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z182,(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z6994 u28 28),Z182⟩,⟨Z1114,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1114,Z1114⟩,⟨Z1968,Z5534,Z1968,Z1968⟩,⟨Z3071,Z6268,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),Z4212,(R (R Z7244 u75 75) u108 108),(R u7 Z344 7)⟩,⟨(R u91 Z1372 91),(R (R Z5042 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2257,Z5671,Z2257,Z2257⟩,⟨Z3353,(R Z6454 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u14 14),Z4584,(R (R Z7526 u28 28) u104 104),(R Z620 u14 14)⟩,⟨Z1635,(R Z5181 u84 84),Z1635,Z1635⟩,⟨(R u57 Z2509 57),(R Z5848 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R (R Z6676 u104 104) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,(R Z6858 u104 104),(R u65 Z23 65)⟩,⟨Z924,Z4862,Z924,Z924⟩,⟨Z1819,(R Z5351 u90 90),Z1819,Z1819⟩,⟨Z2842,Z6122,Z2842,Z2842⟩⟩,⟨⟨Z247,(R (R Z4076 u14 14) u78 78),Z7084,Z247⟩,⟨(R u7 Z1141 7),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5568 u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6316,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u90 90),(R Z7328 u108 108),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R Z5067 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 Z2334 111),Z5712,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3415,Z6502,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),Z4688,(R Z7588 u28 28),(R u7 Z719 7)⟩,⟨Z1656,Z5224,Z1656,Z1656⟩,⟨(R Z2583 u52 52),Z5956,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3618,Z6740,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z6890,(R u1 Z40 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4900 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1879,(R Z5376 u90 90),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z6180 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4099 u14 14) u78 78),(R Z7148 u108 108),(R u7 Z308 7)⟩,⟨Z1182,(R (R Z4995 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,(R Z6364 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4421,Z7403,(R (R Z492 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5107 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),(R Z5749 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R (R Z6552 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z790,(R (R Z4743 u14 14) u78 78),Z7635,Z790⟩,⟨(R u65 Z1704 65),Z5256,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z5988,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3665,Z6768,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z6926,Z87⟩,⟨Z1077,(R (R Z4923 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1924,(R Z5407 u90 90),Z1924,Z1924⟩,⟨(R u121 Z2960 121),(R (R Z6218 u75 75) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4144 u84 84),(R Z7204 u75 75),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5015 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2160,Z5646,Z2160,Z2160⟩,⟨(R u126 Z3306 126),(R Z6410 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z564,Z4512,(R (R Z7479 u104 104) u108 108),Z564⟩,⟨Z1588,(R Z5151 u84 84),Z1588,Z1588⟩,⟨(R u111 Z2443 111),(R Z5784 u117 117),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3524,(R Z6612 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z821 1),Z4774,(R Z7713 u104 104),(R u1 Z821 1)⟩,⟨Z1743,Z5287,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6028,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3713,(R Z6801 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R Z6835 u108 108),(R u1 Z9 1)⟩,⟨Z884,Z4828,(R Z7799 u108 108),Z884⟩,⟨(R Z1787 u43 43),(R Z5334 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2790 62),(R Z6084 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7017 u104 104),(R Z190 u84 84)⟩,⟨Z1121,(R (R (R Z4947 u14 14) u78 78) u90 90),Z1121,Z1121⟩,⟨(R Z1974 u104 104),Z5540,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6280 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4230,(R (R Z7273 u75 75) u104 104),(R u71 Z365 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2261,Z5685,Z2261,Z2261⟩,⟨Z3372,Z6464,Z3372,Z3372⟩⟩,⟨⟨Z641,Z4627,(R Z7541 u104 104),Z641⟩,⟨Z1641,(R (R Z5189 u84 84) u117 117),Z1641,Z1641⟩,⟨(R u57 Z2522 57),Z5856,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,Z6713,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z6865 u108 108),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),Z4867,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1825,(R Z5356 u90 90),Z1825,Z1825⟩,⟨(R u120 Z2858 120),Z6138,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4082 u14 14) u78 78),Z7096,(R Z272 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z4980 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5577 u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3199 126),Z6328,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,Z4384,Z7336,Z440⟩,⟨Z1481,(R Z5072 u84 84),Z1481,Z1481⟩,⟨Z2348,(R Z5728 u117 117),Z2348,Z2348⟩,⟨Z3425,(R Z6514 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4706,(R (R Z7592 u28 28) u104 104),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u1 Z1663 1),Z5236,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),(R Z5964 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3633,Z6747,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,Z6894,(R u1 Z44 1)⟩,⟨Z1044,(R (R (R Z4908 u14 14) u78 78) u84 84),Z1044,Z1044⟩,⟨Z1893,(R Z5381 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R Z6188 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4107 u14 14) u78 78) u117 117),(R (R Z7163 u104 104) u108 108),(R u7 Z315 7)⟩,⟨Z1203,(R (R Z5000 u14 14) u78 78),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5613 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6374,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4432,Z7416,(R (R Z518 u27 27) u43 43)⟩,⟨Z1556,(R Z5114 u84 84),Z1556,Z1556⟩,⟨(R u111 Z2429 111),Z5767,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3498,(R Z6568 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z802,(R (R (R Z4747 u14 14) u78 78) u117 117),(R Z7662 u104 104),Z802⟩,⟨Z1714,Z5261,Z1714,Z1714⟩,⟨(R u116 Z2645 116),Z5996,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3677,Z6780,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3975 u14 14) u78 78),(R Z6949 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4927 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1929,(R (R Z5414 u90 90) u117 117),Z1929,Z1929⟩,⟨(R (R u121 Z2964 121) u123 123),Z6236,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R (R Z7217 u28 28) u75 75),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5020 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2180,Z5655,Z2180,Z2180⟩,⟨Z3321,Z6418,Z3321,Z3321⟩⟩,⟨⟨Z586,Z4534,Z7506,Z586⟩,⟨(R u91 Z1592 91),(R Z5156 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2454,Z5818,Z2454,Z2454⟩,⟨Z3530,Z6632,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),Z4779,(R (R Z7737 u28 28) u108 108),(R u65 Z843 65)⟩,⟨Z1750,(R Z5294 u117 117),Z1750,Z1750⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6038,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3729,Z6810,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R (R Z6843 u28 28) u104 104),(R u1 Z15 1)⟩,⟨Z909,Z4839,(R Z7819 u108 108),Z909⟩,⟨(R Z1791 u43 43),(R Z5339 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6102 u75 75),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4066 u14 14) u78 78),(R (R Z7043 u28 28) u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z4966 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u7 Z1981 7),(R Z5547 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6296,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,(R Z4240 u117 117),(R Z7297 u28 28),Z387⟩,⟨(R u91 Z1430 91),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2295,Z5692,Z2295,Z2295⟩,⟨Z3382,(R Z6474 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u78 78),Z4644,(R (R Z7557 u104 104) u108 108),(R Z649 u78 78)⟩,⟨Z1646,(R Z5198 u90 90),Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R Z5871 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z6724,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z6877 u104 104),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),Z4887,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1833,(R Z5365 u90 90),Z1833,Z1833⟩,⟨(R Z2877 u117 117),(R Z6154 u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4091 u14 14) u78 78),(R Z7114 u108 108),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z4985 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z5586,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),(R Z6335 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4402,Z7347,(R Z461 u14 14)⟩,⟨Z1490,(R (R Z5081 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u62 Z2360 62),Z5736,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3437,Z6532,Z3437,Z3437⟩⟩,⟨⟨Z758,(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z7601 u108 108),Z758⟩,⟨(R u65 Z1689 65),(R Z5243 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),Z5972,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,(R Z6753 u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z6900,(R u65 Z64 65)⟩,⟨Z1050,(R (R (R Z4913 u14 14) u78 78) u84 84),Z1050,Z1050⟩,⟨Z1899,(R Z5395 u90 90),Z1899,Z1899⟩,⟨(R u57 Z2947 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4115 u14 14) u78 78),(R Z7179 u75 75),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5005 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6382 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z548,Z4469,(R Z7446 u28 28),Z548⟩,⟨(R Z1574 u27 27),(R Z5125 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u111 (R u107 Z2433 107) 111),Z5772,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,⟨Z3505,(R Z6584 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4752 u84 84) u90 90),(R (R Z7692 u28 28) u104 104),(R Z806 u78 78)⟩,⟨Z1724,Z5267,Z1724,Z1724⟩,⟨Z2658,Z6004,Z2658,Z2658⟩,⟨Z3691,Z6787,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R Z6961 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4932 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5521,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6246,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),(R (R Z7223 u75 75) u108 108),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z5661,Z2187,Z2187⟩,⟨Z3326,Z6428,Z3326,Z3326⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4548,(R Z7512 u28 28),(R (R Z595 u75 75) u108 108)⟩,⟨Z1603,(R (R Z5168 u84 84) u117 117),Z1603,Z1603⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z5824 u117 117),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3545,(R Z6640 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R Z4785 u90 90),(R Z7748 u28 28),(R u65 Z851 65)⟩,⟨Z1756,(R Z5299 u117 117),Z1756,Z1756⟩,⟨Z2729,Z6046,Z2729,Z2729⟩,⟨Z3737,Z6818,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,Z6849,(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4848,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z5345 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),Z6114,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4071 u14 14) u78 78),Z7075,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4971 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5561,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6304,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4290 u90 90),Z7320,(R u1 Z404 1)⟩,⟨Z1459,(R Z5062 u84 84),Z1459,Z1459⟩,⟨Z2320,Z5701,Z2320,Z2320⟩,⟨Z3388,Z6490,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4668,Z7577,(R u7 Z707 7)⟩,⟨Z1652,(R Z5203 u90 90),Z1652,Z1652⟩,⟨Z2567,Z5922,Z2567,Z2567⟩,⟨Z3613,Z6734,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,Z6886,(R u1 Z36 1)⟩,⟨Z976,(R Z4894 u117 117),Z976,Z976⟩,⟨(R u116 Z1854 116),(R (R Z5369 u90 90) u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6172 u75 75),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4095 u14 14) u78 78),(R (R Z7133 u28 28) u108 108),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z4990 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z6354,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4407 u117 117),(R (R Z7388 u104 104) u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,(R (R Z5087 u84 84) u90 90),Z1498,Z1498⟩,⟨(R u126 Z2377 126),Z5741,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R Z6544 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z778,(R (R Z4738 u14 14) u78 78),(R Z7614 u108 108),Z778⟩,⟨(R u65 Z1698 65),Z5250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5980,Z2632,Z2632⟩,⟨Z3649,(R Z6758 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R (R Z6913 u75 75) u108 108),(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5401 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6208 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4123 u84 84),(R Z7193 u75 75),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R (R Z5010 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2149,(R Z5639 u117 117),Z2149,Z2149⟩,⟨(R u126 Z3302 126),Z6400,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z555,Z4486,(R Z7463 u104 104),Z555⟩,⟨Z1583,(R Z5142 u84 84),Z1583,Z1583⟩,⟨(R u111 (R u107 Z2438 107) 111),Z5777,(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,⟨Z3515,Z6602,Z3515,Z3515⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4764 u84 84) u117 117),(R Z7701 u108 108),(R Z810 u78 78)⟩,⟨Z1735,(R Z5273 u117 117),Z1735,Z1735⟩,⟨(R u116 Z2695 116),(R Z6012 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3707,Z6795,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z162,Z4026,(R Z6982 u28 28),Z162⟩,⟨Z1105,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1105,Z1105⟩,⟨Z1949,Z5527,Z1949,Z1949⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6258,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4187 u84 84),(R (R Z7234 u75 75) u108 108),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),(R (R Z5037 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,Z5666,Z2253,Z2253⟩,⟨Z3337,(R Z6436 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4570,(R Z7517 u104 104),Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5173 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2484 111),Z5838,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3550,(R Z6658 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z859,(R Z4792 u90 90),(R (R (R Z7759 u28 28) u104 104) u108 108),Z859⟩,⟨Z1760,Z5306,Z1760,Z1760⟩,⟨Z2741,Z6056,Z2741,Z2741⟩,⟨Z3756,(R Z6824 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z6831,(R u1 Z5 1)⟩,⟨Z877,(R Z4798 u90 90),(R Z7778 u108 108),Z877⟩,⟨Z1765,(R Z5330 u90 90),Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z6076,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z185,(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z6995 u28 28),Z185⟩,⟨Z1116,(R (R (R Z4944 u14 14) u78 78) u90 90),Z1116,Z1116⟩,⟨(R Z1971 u104 104),Z5536,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6272,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4215,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u71 Z361 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2258,Z5680,Z2258,Z2258⟩,⟨Z3355,(R Z6456 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z621 u14 14),Z4586,(R (R Z7527 u28 28) u108 108),(R Z621 u14 14)⟩,⟨Z1637,(R Z5182 u84 84),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z5849 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6686 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,(R Z6859 u108 108),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),Z4863,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1820,(R Z5352 u90 90),Z1820,Z1820⟩,⟨(R Z2848 u56 56),Z6126,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4079 u14 14) u78 78),(R Z7085 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),(R (R Z4977 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5570,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z6318,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4311 u90 90),Z7332,(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5068 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2336 111),(R Z5713 u117 117),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3417,Z6508,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),Z4691,(R Z7589 u28 28),(R u7 Z722 7)⟩,⟨Z1657,Z5227,Z1657,Z1657⟩,⟨(R Z2584 u52 52),Z5958,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3619,Z6741,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z6891 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1882,(R Z5377 u90 90),Z1882,Z1882⟩,⟨(R u57 Z2940 57),(R Z6182 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4103 u14 14) u78 78),(R Z7153 u104 104),(R u7 Z309 7)⟩,⟨Z1187,(R (R Z4996 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u121 Z2117 121),Z5609,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6366,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4422,Z7404,(R Z514 u27 27)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5109 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2391 126),Z5752,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R (R Z6554 u28 28) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z791,(R (R Z4744 u14 14) u78 78),Z7637,Z791⟩,⟨Z1706,Z5257,Z1706,Z1706⟩,⟨(R u116 Z2640 116),(R Z5990 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3668,Z6772,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z3895,(R Z6928 u108 108),Z88⟩,⟨Z1079,(R (R Z4924 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1925,(R (R Z5408 u90 90) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R (R Z6220 u75 75) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4146 u84 84),(R (R Z7205 u28 28) u75 75),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5016 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,(R Z5648 u117 117),Z2161,Z2161⟩,⟨Z3317,(R Z6411 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z572 u28 28),Z4524,(R Z7491 u28 28),(R Z572 u28 28)⟩,⟨Z1589,(R Z5152 u84 84),Z1589,Z1589⟩,⟨(R u111 (R u107 Z2444 107) 111),(R Z5785 u117 117),(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩,⟨Z3525,(R Z6614 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),Z4776,(R Z7714 u108 108),(R u1 Z823 1)⟩,⟨Z1744,(R Z5288 u117 117),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6030,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3715,(R Z6802 u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R Z6840 u28 28),(R u1 Z12 1)⟩,⟨Z887,Z4830,(R Z7803 u104 104),Z887⟩,⟨Z1788,(R Z5335 u90 90),Z1788,Z1788⟩,⟨(R u62 Z2792 62),(R Z6086 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7018 u108 108),(R Z191 u84 84)⟩,⟨Z1123,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z1123,Z1123⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨(R (R Z3120 u108 108) u123 123),Z6292,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z4231,(R (R Z7274 u75 75) u108 108),(R u71 Z366 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5049 u14 14) u78 78),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2262,Z5686,Z2262,Z2262⟩,⟨Z3373,Z6468,Z3373,Z3373⟩⟩,⟨⟨Z644,Z4632,(R Z7542 u108 108),Z644⟩,⟨Z1642,(R Z5192 u84 84),Z1642,Z1642⟩,⟨(R u121 Z2535 121),(R Z5858 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z6717,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z6868,(R u65 Z29 65)⟩,⟨(R Z943 u27 27),Z4883,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1827,(R Z5357 u90 90),Z1827,Z1827⟩,⟨(R u120 Z2859 120),Z6148,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z286,(R (R Z4083 u14 14) u78 78),(R Z7097 u28 28),Z286⟩,⟨(R u7 Z1149 7),(R (R Z4981 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,Z5579,Z2035,Z2035⟩,⟨(R u126 Z3200 126),(R Z6330 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z450,Z4390,Z7337,Z450⟩,⟨Z1484,(R (R Z5075 u84 84) u90 90),Z1484,Z1484⟩,⟨(R u62 Z2351 62),Z5730,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R Z6516 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4716 u117 117),(R (R Z7593 u28 28) u108 108),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5237,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z5966,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3635,(R Z6749 u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z6895,(R u1 Z45 1)⟩,⟨Z1046,(R (R (R Z4909 u14 14) u78 78) u84 84),Z1046,Z1046⟩,⟨Z1894,(R Z5390 u90 90),Z1894,Z1894⟩,⟨(R u57 Z2944 57),(R Z6190 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7169 u108 108),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R (R Z5001 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5615,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u111 Z3257 111),Z6376,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4441,(R Z7418 u104 104),(R (R Z519 u27 27) u43 43)⟩,⟨Z1557,(R Z5117 u84 84),Z1557,Z1557⟩,⟨(R u111 Z2430 111),Z5768,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3500,Z6572,Z3500,Z3500⟩⟩,⟨⟨Z803,(R (R Z4749 u14 14) u78 78),(R Z7674 u108 108),Z803⟩,⟨Z1715,Z5262,Z1715,Z1715⟩,⟨(R u116 Z2646 116),Z5998,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3680,(R Z6783 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3976 u14 14) u78 78),Z6953,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,(R (R Z4929 u14 14) u78 78),Z1089,Z1089⟩,⟨Z1930,(R Z5417 u90 90),Z1930,Z1930⟩,⟨Z2965,Z6238,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z333 71),(R Z4166 u84 84),(R Z7219 u75 75),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5029 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2183 u108 108),Z5657,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3322,Z6420,Z3322,Z3322⟩⟩,⟨⟨Z589,Z4536,(R Z7507 u104 104),Z589⟩,⟨Z1594,(R Z5165 u84 84),Z1594,Z1594⟩,⟨Z2467,Z5821,Z2467,Z2467⟩,⟨Z3531,(R Z6634 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4780 u117 117),(R Z7741 u28 28),(R u65 Z845 65)⟩,⟨Z1752,Z5296,Z1752,Z1752⟩,⟨Z2720,Z6040,Z2720,Z2720⟩,⟨Z3732,Z6811,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R (R Z6844 u28 28) u108 108),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4842,(R (R Z7823 u104 104) u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),(R Z5341 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6106,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4067 u14 14) u78 78),(R (R Z7049 u75 75) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R Z4967 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,Z7298,(R u1 Z389 1)⟩,⟨Z1439,(R (R Z5056 u14 14) u78 78),Z1439,Z1439⟩,⟨(R Z2316 u47 47),(R Z5694 u117 117),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3384,(R Z6476 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z650 u78 78),Z4651,(R Z7568 u28 28),(R Z650 u78 78)⟩,⟨Z1649,(R Z5200 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z5890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R Z6727 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z6880 u108 108),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z4888,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1836,(R Z5366 u90 90),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6166,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4092 u14 14) u78 78),(R Z7124 u108 108),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z4986 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5588,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3204 126),(R Z6336 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4404,(R Z7349 u108 108),(R Z462 u14 14)⟩,⟨Z1495,(R (R Z5083 u84 84) u90 90),Z1495,Z1495⟩,⟨(R u62 Z2362 62),Z5737,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,(R Z6536 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z764,(R (R Z4734 u14 14) u78 78),(R Z7607 u104 104),Z764⟩,⟨(R u65 Z1692 65),Z5245,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z5974,Z2605,Z2605⟩,⟨Z3644,(R (R Z6754 u28 28) u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z6903 u75 75),(R u65 Z65 65)⟩,⟨Z1051,(R (R (R Z4914 u14 14) u78 78) u84 84),Z1051,Z1051⟩,⟨Z1902,(R Z5396 u90 90),Z1902,Z1902⟩,⟨(R u57 Z2948 57),(R Z6198 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4116 u14 14) u78 78),(R Z7182 u75 75),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R (R Z5006 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2140,Z5633,Z2140,Z2140⟩,⟨(R u126 Z3293 126),(R Z6384 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z550,Z4472,(R (R Z7448 u28 28) u104 104),Z550⟩,⟨(R Z1579 u27 27),(R Z5136 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u111 (R u107 Z2434 107) 111),Z5773,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,⟨Z3506,(R Z6586 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z807 u78 78),(R Z4758 u84 84),(R (R Z7693 u28 28) u108 108),(R Z807 u78 78)⟩,⟨Z1726,Z5269,Z1726,Z1726⟩,⟨(R Z2665 u123 123),Z6006,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3692,(R Z6788 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,Z4002,Z6965,Z141⟩,⟨(R Z1102 u30 30),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1940,Z5522,Z1940,Z1940⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6248,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4174 u84 84) u117 117),(R Z7227 u75 75),(R u7 Z337 7)⟩,⟨Z1296,(R (R Z5034 u14 14) u78 78),Z1296,Z1296⟩,⟨(R Z2188 u108 108),Z5662,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3327,(R Z6430 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4562,Z7514,(R (R Z596 u75 75) u108 108)⟩,⟨Z1606,(R Z5170 u84 84),Z1606,Z1606⟩,⟨(R (R Z2478 u47 47) u64 64),Z5827,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3546,Z6652,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z853 65),(R Z4787 u90 90),(R (R Z7749 u28 28) u104 104),(R u65 Z853 65)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨Z2735,Z6048,Z2735,Z2735⟩,⟨Z3738,(R Z6819 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z6851 u104 104),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z4849,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1808 107),(R Z5346 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,Z6116,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4072 u14 14) u78 78),(R Z7078 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4972 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5562 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6306,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4291 u90 90),(R Z7322 u28 28),(R u1 Z405 1)⟩,⟨Z1461,(R Z5063 u84 84),Z1461,Z1461⟩,⟨(R u111 Z2323 111),(R Z5703 u117 117),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3390,Z6492,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),Z4672,(R Z7578 u28 28),(R u7 Z710 7)⟩,⟨Z1653,(R (R Z5204 u90 90) u117 117),Z1653,Z1653⟩,⟨Z2579,Z5923,Z2579,Z2579⟩,⟨Z3614,Z6735,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z6887,(R u1 Z37 1)⟩,⟨Z982,Z4896,Z982,Z982⟩,⟨(R u116 Z1860 116),(R Z5371 u90 90),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6174 u75 75),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4096 u14 14) u78 78),(R Z7141 u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R (R Z4991 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5598,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),Z6356,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4408 u117 117),(R Z7394 u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨Z1499,(R Z5103 u84 84),Z1499,Z1499⟩,⟨(R u126 Z2380 126),Z5742,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R Z6546 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4739 u14 14) u78 78),(R Z7619 u108 108),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z5251,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z5982,Z2633,Z2633⟩,⟨Z3651,(R (R Z6759 u75 75) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z6919,(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z4919 u14 14) u78 78) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5402 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6212 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4126 u84 84) u90 90),(R Z7195 u75 75),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R Z5011 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,Z5642,Z2151,Z2151⟩,⟨(R u126 Z3303 126),Z6404,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z557,Z4488,(R Z7464 u108 108),Z557⟩,⟨(R u91 Z1584 91),(R (R Z5144 u84 84) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u111 (R u107 Z2439 107) 111),Z5778,(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩,⟨Z3517,Z6604,Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z4768 u90 90),Z7705,Z811⟩,⟨Z1739,Z5275,Z1739,Z1739⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6014 u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3708,(R Z6796 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z163,Z4030,Z6986,Z163⟩,⟨Z1108,(R (R (R Z4939 u14 14) u78 78) u90 90),Z1108,Z1108⟩,⟨Z1955,(R Z5528 u117 117),Z1955,Z1955⟩,⟨(R u57 Z3019 57),Z6260,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4190 u90 90),(R Z7240 u75 75),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5038 u14 14) u78 78) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,Z5667,Z2254,Z2254⟩,⟨Z3341,Z6446,Z3341,Z3341⟩⟩,⟨⟨Z612,Z4572,(R Z7518 u108 108),Z612⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5174 u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2490 111),Z5842,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3551,(R Z6660 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z864,(R Z4793 u90 90),Z7769,Z864⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨Z2744,(R Z6062 u28 28),Z2744,Z2744⟩,⟨Z3758,(R Z6825 u108 108),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,Z6832,(R u1 Z6 1)⟩,⟨Z879,Z4815,(R (R Z7787 u104 104) u108 108),Z879⟩,⟨Z1766,(R Z5332 u90 90),Z1766,Z1766⟩,⟨(R u62 Z2781 62),Z6078,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R Z6996 u28 28) u104 104),(R Z188 u84 84)⟩,⟨Z1118,(R (R (R Z4945 u14 14) u78 78) u90 90),Z1118,Z1118⟩,⟨(R Z1972 u104 104),Z5537,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6276 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4216,(R (R Z7261 u75 75) u108 108),(R u71 Z362 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5045 u14 14) u78 78),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2259,Z5681,Z2259,Z2259⟩,⟨Z3357,Z6460,Z3357,Z3357⟩⟩,⟨⟨(R Z623 u14 14),Z4587,(R Z7530 u28 28),(R Z623 u14 14)⟩,⟨Z1638,(R Z5185 u84 84),Z1638,Z1638⟩,⟨(R u57 Z2515 57),Z5852,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,(R Z6688 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3813,Z6863,(R u65 Z26 65)⟩,⟨Z940,(R Z4864 u117 117),Z940,Z940⟩,⟨Z1822,(R Z5353 u90 90),Z1822,Z1822⟩,⟨(R Z2850 u56 56),(R Z6130 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4080 u14 14) u78 78),Z7087,(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z4978 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5573 u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3197 126),Z6322,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4372,(R Z7333 u28 28),(R u65 Z431 65)⟩,⟨Z1476,(R (R Z5069 u84 84) u117 117),Z1476,Z1476⟩,⟨Z2339,Z5715,Z2339,Z2339⟩,⟨Z3422,Z6510,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4702,(R Z7590 u28 28),(R u71 Z733 71)⟩,⟨Z1658,(R Z5231 u117 117),Z1658,Z1658⟩,⟨Z2585,Z5960,Z2585,Z2585⟩,⟨Z3620,(R Z6743 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z6892,(R u1 Z42 1)⟩,⟨Z1023,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z1023,Z1023⟩,⟨Z1885,(R (R Z5378 u90 90) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z6184 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4104 u14 14) u78 78),(R Z7154 u108 108),(R u7 Z310 7)⟩,⟨Z1193,(R (R Z4997 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z5610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),Z6368,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4424,(R Z7407 u108 108),(R Z515 u43 43)⟩,⟨Z1553,(R (R Z5111 u84 84) u117 117),Z1553,Z1553⟩,⟨(R Z2396 u78 78),Z5762,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3489,(R (R Z6556 u28 28) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z794,(R (R Z4745 u14 14) u78 78),(R Z7639 u108 108),Z794⟩,⟨Z1712,Z5258,Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z5992 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3670,(R Z6774 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3903 u84 84),Z6931,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,(R (R Z4925 u14 14) u78 78),Z1080,Z1080⟩,⟨Z1927,(R Z5411 u90 90),Z1927,Z1927⟩,⟨(R u121 Z2962 121),(R Z6230 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4152 u84 84),(R Z7207 u75 75),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2162,(R Z5649 u117 117),Z2162,Z2162⟩,⟨Z3318,(R Z6412 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z583,Z4528,Z7493,Z583⟩,⟨(R u91 Z1590 91),(R (R Z5153 u84 84) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 (R u107 Z2446 107) 111),Z5788,(R u111 (R u107 Z2446 107) 111),(R u111 (R u107 Z2446 107) 111)⟩,⟨Z3527,Z6626,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z825 1),Z4777,(R Z7719 u108 108),(R u1 Z825 1)⟩,⟨Z1746,Z5292,Z1746,Z1746⟩,⟨(R u116 Z2706 116),Z6032,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3725,Z6807,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z6841 u28 28),(R u1 Z13 1)⟩,⟨Z889,Z4832,(R (R Z7808 u104 104) u108 108),Z889⟩,⟨(R Z1789 u43 43),(R (R Z5336 u90 90) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2795 u56 56),Z6098,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7038 u75 75),(R Z192 u84 84)⟩,⟨Z1124,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1124,Z1124⟩,⟨(R Z1976 u104 104),Z5544,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3124,Z6293,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z368 71),Z4234,(R (R (R Z7283 u75 75) u104 104) u108 108),(R u71 Z368 71)⟩,⟨(R u91 Z1426 91),(R (R Z5050 u14 14) u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2264 u43 43),(R Z5689 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3375,Z6470,Z3375,Z3375⟩⟩,⟨⟨(R Z646 u78 78),(R Z4635 u117 117),(R Z7547 u104 104),(R Z646 u78 78)⟩,⟨Z1643,(R Z5195 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z5859 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z6719,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z6870 u108 108),(R u65 Z30 65)⟩,⟨(R u91 Z954 91),Z4884,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1829,(R Z5361 u90 90),Z1829,Z1829⟩,⟨(R u120 Z2860 120),(R Z6150 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z289,(R (R Z4084 u14 14) u78 78),(R Z7103 u108 108),Z289⟩,⟨(R u71 Z1158 71),(R (R Z4983 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z5582 u117 117),Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z6332 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,Z4392,(R Z7338 u104 104),Z456⟩,⟨Z1485,(R (R Z5078 u84 84) u90 90),Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z5731,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,(R Z6518 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4719 u117 117),(R Z7596 u28 28),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u1 Z1669 1),Z5240,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2596,Z5968,Z2596,Z2596⟩,⟨Z3637,(R Z6750 u75 75),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R Z6896 u104 104),(R u65 Z62 65)⟩,⟨Z1047,(R (R (R Z4910 u14 14) u78 78) u84 84),Z1047,Z1047⟩,⟨Z1897,(R Z5391 u90 90),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z6192 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4113 u14 14) u78 78),(R Z7173 u75 75),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R Z5002 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),Z5626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u123 123),Z6378,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z546,Z4452,(R Z7419 u108 108),Z546⟩,⟨Z1562,(R Z5121 u84 84),Z1562,Z1562⟩,⟨(R u111 Z2431 111),Z5769,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3501,Z6576,Z3501,Z3501⟩⟩,⟨⟨Z804,(R (R Z4750 u14 14) u78 78),(R (R Z7678 u104 104) u108 108),Z804⟩,⟨Z1718,(R Z5264 u117 117),Z1718,Z1718⟩,⟨(R u116 Z2649 116),Z6000,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3689,Z6785,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3978 u84 84),(R Z6954 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4930 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,Z5516,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6240,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4167 u84 84),(R Z7221 u75 75),Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5030 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2185 u108 108),Z5658,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3324,Z6424,Z3324,Z3324⟩⟩,⟨⟨(R Z593 u75 75),(R Z4539 u117 117),(R Z7508 u108 108),(R Z593 u75 75)⟩,⟨(R u91 Z1597 91),(R Z5166 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2472,Z5822,Z2472,Z2472⟩,⟨Z3533,(R Z6636 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z847 65),Z4782,(R Z7742 u28 28),(R u65 Z847 65)⟩,⟨Z1753,Z5297,Z1753,Z1753⟩,⟨Z2722,Z6042,Z2722,Z2722⟩,⟨Z3733,(R Z6813 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R Z6847 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4845 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),(R Z5342 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2815 126),Z6108,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4068 u14 14) u78 78),(R Z7064 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R Z4968 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u7 Z1987 7),Z5550,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6300,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4260 u90 90),Z7308,(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2318 u47 47),Z5696,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3385,(R Z6478 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z4659 u117 117),Z7570,Z651⟩,⟨Z1650,(R Z5201 u90 90),Z1650,Z1650⟩,⟨(R Z2556 u117 117),Z5898,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,(R Z6731 u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z6884 u75 75),(R u65 Z34 65)⟩,⟨Z971,Z4889,Z971,Z971⟩,⟨(R u116 Z1847 116),(R Z5367 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6168,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z296,(R (R Z4093 u14 14) u78 78),(R Z7130 u28 28),Z296⟩,⟨(R u71 Z1167 71),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),Z5591,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3205 126),Z6348,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z470,(R Z4405 u117 117),(R (R Z7358 u28 28) u108 108),Z470⟩,⟨Z1496,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1496,Z1496⟩,⟨(R u62 Z2365 62),Z5738,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,(R Z6538 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z768,(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z7608 u108 108),Z768⟩,⟨(R u65 Z1694 65),Z5247,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z5976,Z2611,Z2611⟩,⟨Z3645,(R Z6756 u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z6905 u75 75),(R u65 Z66 65)⟩,⟨Z1054,(R (R (R Z4915 u14 14) u78 78) u84 84),Z1054,Z1054⟩,⟨(R Z1918 u117 117),(R Z5397 u90 90),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6200 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4119 u14 14) u78 78),(R (R Z7184 u75 75) u108 108),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R (R Z5007 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2141,(R Z5634 u117 117),Z2141,Z2141⟩,⟨(R u126 Z3294 126),(R Z6386 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z551,Z4474,(R (R Z7449 u28 28) u108 108),Z551⟩,⟨(R u91 Z1580 91),(R Z5137 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u111 Z2435 111),Z5774,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3509,(R Z6588 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R Z808 u78 78),(R Z4760 u84 84),(R Z7696 u28 28),(R Z808 u78 78)⟩,⟨Z1729,Z5270,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6008,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3694,(R Z6789 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z160,Z4010,Z6976,Z160⟩,⟨Z1103,(R (R Z4935 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1945,Z5524,Z1945,Z1945⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6252,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R Z7230 u75 75),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5035 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u111 (R u107 Z2226 107) 111),Z5664,(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3328,(R Z6432 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4567,Z7515,(R (R Z597 u75 75) u108 108)⟩,⟨Z1614,(R Z5171 u84 84),Z1614,Z1614⟩,⟨(R (R Z2479 u47 47) u64 64),Z5831,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3547,(R Z6654 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),(R Z4789 u90 90),(R (R Z7750 u28 28) u108 108),(R u65 Z854 65)⟩,⟨Z1758,Z5302,Z1758,Z1758⟩,⟨Z2738,Z6050,Z2738,Z2738⟩,⟨Z3739,Z6822,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R Z6852 u108 108),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4853,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1814,(R Z5347 u90 90),Z1814,Z1814⟩,⟨Z2836,Z6118,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4074 u14 14) u78 78),Z7082,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4973 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1998 u47 47),Z5564,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u62 Z3181 62),(R Z6310 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4294 u90 90),Z7324,(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z5065 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2325 111),(R Z5704 u117 117),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3412,(R Z6496 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),Z4674,Z7580,(R u7 Z713 7)⟩,⟨Z1654,(R Z5206 u90 90),Z1654,Z1654⟩,⟨(R Z2581 u52 52),Z5950,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3615,Z6737,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z6888,(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4897,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5372 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6176 u75 75),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4097 u14 14) u78 78),Z7145,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z4992 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),Z5602,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3209 126),Z6358,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4416,Z7400,(R Z490 u90 90)⟩,⟨(R u126 Z1530 126),(R Z5104 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z5746,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R Z6548 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4740 u14 14) u78 78),(R (R Z7623 u104 104) u108 108),(R Z780 u14 14)⟩,⟨(R u65 Z1701 65),Z5252,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z5984,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3661,(R (R Z6760 u75 75) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,Z6920,(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1922 u117 117),(R Z5403 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z6214 u75 75) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4138 u84 84),(R (R Z7198 u75 75) u108 108),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R (R Z5013 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2157,(R Z5643 u117 117),Z2157,Z2157⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6406,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z559,(R Z4500 u117 117),(R Z7469 u104 104),Z559⟩,⟨(R u91 Z1585 91),(R Z5146 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u111 (R u107 Z2440 107) 111),(R Z5779 u117 117),(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩,⟨Z3519,Z6606,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4770,(R Z7707 u104 104),(R u1 Z814 1)⟩,⟨Z1740,Z5285,Z1740,Z1740⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6016 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3710,Z6798,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z164,Z4042,(R Z6988 u108 108),Z164⟩,⟨Z1110,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1110,Z1110⟩,⟨Z1957,Z5530,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6262,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4208,(R Z7242 u75 75),(R u7 Z342 7)⟩,⟨(R u91 Z1368 91),(R (R Z5040 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2255,(R Z5668 u117 117),Z2255,Z2255⟩,⟨Z3351,Z6448,Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4575 u117 117),(R Z7523 u28 28),Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z5843 u117 117),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3563,Z6672,Z3563,Z3563⟩⟩,⟨⟨Z866,(R Z4794 u90 90),(R Z7771 u104 104),Z866⟩,⟨Z1762,(R Z5309 u117 117),Z1762,Z1762⟩,⟨Z2745,Z6068,Z2745,Z2745⟩,⟨Z3759,Z6828,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40113 ok40113)
