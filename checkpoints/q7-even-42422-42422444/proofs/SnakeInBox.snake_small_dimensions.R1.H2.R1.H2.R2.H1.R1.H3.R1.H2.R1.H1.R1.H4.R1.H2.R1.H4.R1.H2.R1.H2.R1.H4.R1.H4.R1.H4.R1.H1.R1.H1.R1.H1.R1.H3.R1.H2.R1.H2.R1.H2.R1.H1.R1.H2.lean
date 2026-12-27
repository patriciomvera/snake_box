import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 119854821228584) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638143175) (lf 1103478677137915946) (lf 15638143175) (lf 15638143175)) (lf 62129454243881)) (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (lf 2007267)) (node (node (lf 1204243) (lf 14227767320) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 8412580088802280210486) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272277) (lf 828759098391920660) (lf 15101272277) (lf 15101272277)) (lf 3326223)) (node (node (lf 120407194837147) (lf 8486322014807327686684) (lf 120407194837147) (lf 120407194837147)) (node (lf 532509) (lf 1103473177297993736) (lf 532509) (lf 532509)) (node (lf 123710025179297) (lf 909815091028377632) (lf 123710025179297) (lf 123710025179297)) (lf 3490125))) (node (node (node (lf 1335429) (lf 9060024344) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 134706147819630) (lf 120410282221763) (lf 120410282221763)) (lf 1630361895557480490)) (node (node (lf 6346382602072256233604) (lf 1138808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 117661435084876) (lf 3020251173) (lf 3020251173)) (node (lf 186922681647124) (lf 8559964867118130970636) (lf 186922681647124) (lf 186922681647124)) (lf 7986798647)) (node (node (lf 10182728842672787832836) (lf 963886874261880856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8855301943827497320592) (lf 8412580091001303466042) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 120410684874907) (lf 8559982887014198624278) (lf 120410684874907) (lf 120410684874907)) (lf 3326235)) (node (node (lf 1946378253) (lf 837764092583575592) (lf 1946378253) (lf 1946378253)) (node (lf 864793395251757214) (lf 134702523580428) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1035953273856082082) (lf 828755801064947750) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178841))) (node (node (node (lf 1409392645) (lf 327691) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 8855301941074556616748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738445) (lf 5534689829625983565832) (lf 14832738445) (lf 14832738445)) (lf 16175194343)) (node (node (lf 1187975) (lf 1026943867054456843) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 119861129461846) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881943) (lf 8560081960708442816524) (lf 122610110881943) (lf 122610110881943)) (lf 16577847519)) (node (node (lf 84023517438318590189256710) (lf 1080987063388209176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396180759362191382) (lf 8486529200181396406336) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 8265136760400524181660) (lf 8560181045397803286550) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195179)) (node (node (lf 990879889489035404) (lf 15435874344) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1859779) (lf 1103512760522489876) (lf 1859779) (lf 1859779)) (node (lf 56631493189671) (lf 1044928579018293290) (lf 56631493189671) (lf 56631493189671)) (lf 3408225))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 112162400469046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 828752500516749320) (lf 16040714443) (lf 16040714443)) (lf 1657386792259289136)) (node (node (lf 2214731789) (lf 1008892084880637976) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 693635711844433940) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 48930482233367) (lf 102265050841116) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515702) (lf 1080980466855444564) (lf 1515702) (lf 1515702)) (node (lf 14967070935) (lf 6494019610548032061466) (lf 14967070935) (lf 14967070935)) (lf 3522881)) (node (node (lf 14966579351) (lf 105561169854504) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964814980) (lf 134702523777060) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 127008828350631) (lf 999917876880851032) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)))) (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 125351439925288) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1777801) (lf 1103490772168654896) (lf 1777801) (lf 1777801)) (lf 66527500738601)) (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 12483231802) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 10134659219) (lf 15301640216) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 8043744286519220420662) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232909840411) (lf 972878684514615316) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 120409073901723) (lf 8855301932278463594524) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953542815) (lf 1103490769484300296) (lf 12953542815) (lf 12953542815)) (node (lf 123709958095008) (lf 828753601907441700) (lf 123709958095008) (lf 123709958095008)) (lf 3260753))) (node (node (node (lf 1597575) (lf 100064618266648) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 125355869110316) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 1103512763877933126) (lf 981896882577490058) (lf 981896882577490058)) (lf 15906676941)) (node (node (lf 7527046286980775231620) (lf 100064887128118) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702989) (lf 126457528238156) (lf 3288702989) (lf 3288702989)) (node (lf 14564368533) (lf 7453178237092054122508) (lf 14564368533) (lf 14564368533)) (lf 2023607)) (node (node (lf 85771907383428) (lf 1035944469373550616) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959873587) (lf 8043744288718243676218) (lf 3959873587) (lf 3959873587)) (node (lf 990912328639266970) (lf 8560009908611962896406) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277089)) (node (node (lf 88521223397525) (lf 1035922479140667432) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526449) (lf 1103509461450686476) (lf 12953526449) (lf 12953526449)) (node (lf 195719848542244) (lf 909828290939273254) (lf 195719848542244) (lf 195719848542244)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 126453166161960) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 8855355984270085161004) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 7969660047360073564168) (lf 5436465227) (lf 5436465227)) (lf 16175194287)) (node (node (lf 1302667) (lf 126453166194790) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 14362165334) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976631495) (lf 7453376395475658784780) (lf 122609976631495) (lf 122609976631495)) (lf 16510730462)) (node (node (lf 100615985488019) (lf 125352379449368) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 8043744303011894837332) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756520526) (lf 1044917583902015510) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522861)) (node (node (lf 6375612447) (lf 100063611633704) (lf 6375612447) (lf 6375612447)) (node (lf 1745091) (lf 1103500666028621846) (lf 1745091) (lf 1745091)) (node (lf 108203214782563847118798886) (lf 1044936280431722544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412365) (lf 828753600028393480) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367919587504)) (node (node (lf 3288473609) (lf 112155286634520) (lf 3288473609) (lf 3288473609)) (node (lf 1433767) (lf 131956697071716) (lf 1433767) (lf 1433767)) (node (lf 66526963769431) (lf 7453205263087864905748) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 48929945329673) (lf 117658213859356) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959840795) (lf 8855446079352376918102) (lf 3959840795) (lf 3959840795)) (node (lf 14967038159) (lf 999900282681540634) (lf 14967038159) (lf 14967038159)) (lf 3227975)) (node (node (lf 35736342732825) (lf 963886874261880872) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736550504854511622) (lf 1103503965503078436) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805189808295) (lf 1071984267011932264) (lf 135805189808295) (lf 135805189808295)) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 1008911880453079184) (lf 1080990361923141672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1103503966308384816) (lf 1663051) (lf 1663051)) (lf 15638257893)) (node (node (lf 81000834017446539126980612) (lf 15436177510) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 119859653066816) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134419) (lf 7453151215494289850380) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 10403111059) (lf 983064) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 8855401025763917086774) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224209946) (lf 891794095449096212) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 8043618172539944263818) (lf 8855419025868775440412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581215) (lf 1103503963624030216) (lf 1581215) (lf 1581215)) (node (lf 6913040483) (lf 828759099465662500) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 1335443) (lf 125351036649483) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 11543707692) (lf 1351717) (lf 1351717)) (node (lf 182524299550794) (lf 134704670638160) (lf 182524299550794) (lf 182524299550794)) (lf 1957999)) (node (node (lf 253963) (lf 102263910498362) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 7305631306099873546252) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264484952)) (node (node (lf 954848892909928580) (lf 1008923970718318616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 8412634137495366893632) (lf 12550824099) (lf 12550824099)) (node (lf 14832853197) (lf 8560081966206000955414) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 121506572230797) (lf 12482723880) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115221553312) (lf 1103472078591655956) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307766132901) (lf 1044936279760633894) (lf 130307766132901) (lf 130307766132901)) (lf 3490139))) (node (node (node (lf 1155205) (lf 9329115176) (lf 1155205) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 8412697176895033917484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 7969669054559328321544) (lf 5302214727) (lf 5302214727)) (lf 1974385)) (node (node (lf 1433735) (lf 9329115242) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 828744804740546580) (lf 122609976533143) (lf 122609976533143)) (lf 3227907)) (node (node (lf 963857191810515078) (lf 774704900767809564) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100617327796375) (lf 8855401042256591503444) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913148743045081579550) (lf 828750302701420570) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873)) (node (node (lf 10805829787) (lf 981886979388424232) (lf 10805829787) (lf 10805829787)) (node (lf 1745101) (lf 1103473178908606496) (lf 1745101) (lf 1745101)) (node (lf 135805726957799) (lf 8191327243009885143088) (lf 135805726957799) (lf 135805726957799)) (lf 3539301))) (node (node (node (lf 9740061028098951421958) (lf 13691347020) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786663433) (lf 131953610063926) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540220432) (lf 8560081958509419560968) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974947)) (node (node (lf 5436219409) (lf 8053391384) (lf 5436219409) (lf 5436219409)) (node (lf 26941189365801) (lf 15436021862) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287332377) (lf 6493992585651732906004) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 12550824091) (lf 1080987063925211232) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018385) (lf 909828290536620064) (lf 53332690018385) (lf 53332690018385)) (lf 3162443)) (node (node (lf 53330676293657) (lf 116555346772008) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430101703) (lf 1103478676869480486) (lf 14430101703) (lf 14430101703)) (node (lf 9076843046387410583718) (lf 1044946171204337738) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 16443179088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 61030076604459)) (node (node (lf 112711552868493) (lf 16107044875) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 12885770304) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 8559955859918876213260) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 14161240211) (lf 105561169854488) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 8486511180285328752694) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510733373595) (lf 1044916484390387732) (lf 121510733373595) (lf 121510733373595)) (lf 3162395)) (node (node (lf 18143888236557) (lf 1008892086491807772) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532079) (lf 1103466580496564236) (lf 1532079) (lf 1532079)) (node (lf 15369789635) (lf 972878685588357156) (lf 15369789635) (lf 15369789635)) (lf 3539285))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 8855274919476792344620) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738507) (lf 1103509466550960216) (lf 14832738507) (lf 14832738507)) (lf 13503521126143666995246)) (node (node (lf 647199) (lf 963886877550231636) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 126458065109076) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511405016791359471638) (lf 828753600296828940) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007277)) (node (node (lf 47830836387863) (lf 117655797940248) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 8265123235300205346880) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 972878684648833046) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 720662262378037388) (lf 14362001448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 1103490770289606676) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 8560081977201117233194) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 73735) (lf 94567329103916) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 8855464070661142249516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 7969714090555602108424) (lf 7449731143) (lf 7449731143)) (lf 62129454063665)) (node (node (lf 1695919) (lf 918820090991050776) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 14630715482) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 6051225691885624573972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 18143619768341) (lf 85769960357916) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 8486511196778003169364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321431) (lf 7969714100451206758426) (lf 15101321431) (lf 15101321431)) (lf 3424567)) (node (node (lf 10671579287) (lf 102261695397928) (lf 10671579287) (lf 10671579287)) (node (lf 1876101) (lf 1103509462792863776) (lf 1876101) (lf 1876101)) (node (lf 135805324288167) (lf 972888582535184458) (lf 135805324288167) (lf 135805324288167)) (lf 3457383))) (node (node (node (lf 106507) (lf 14362402902) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 116560715481146) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 1044936277747367944) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 10805715081) (lf 12214255640) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 7822284278442500816950) (lf 62126769446959) (lf 62126769446959)) (node (lf 12691900407449987498008) (lf 738671708118220820) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 7527091322972686172188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532539) (lf 1080989262948466788) (lf 532539) (lf 532539)) (node (lf 1585320401457315920) (lf 1044936279357980704) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375437)) (node (node (lf 87046201075363972919787536) (lf 117654858416168) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486466157489704943750) (lf 134701315129382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 8560289168072744091736) (lf 62129454243941) (lf 62129454243941)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3473779) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 123152416636968) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 134702523826218) (lf 14564253833) (lf 14564253833)) (lf 66527500754985)) (node (node (lf 1269899) (lf 15033491552) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 126456320278586) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 5903624713299868942348) (lf 6107586579) (lf 6107586579)) (lf 2007251)) (node (node (lf 1543675923) (lf 14362001432) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 8412634131997808754742) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123159866687700) (lf 891813891221798932) (lf 123159866687700) (lf 123159866687700)) (lf 3195157)) (node (node (lf 102814874558611) (lf 819740901202378780) (lf 102814874558611) (lf 102814874558611)) (node (lf 368669) (lf 1103475376321282056) (lf 368669) (lf 368669)) (node (lf 123709890961569) (lf 972865486348484640) (lf 123709890961569) (lf 123709890961569)) (lf 3178833))) (node (node (node (lf 1597573) (lf 196615) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 117659287601196) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 134703462613062) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175177957)) (node (node (lf 7526974222789667537028) (lf 981884783385329718) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 119860458373196) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922882998292) (lf 6272586616372495335436) (lf 186922882998292) (lf 186922882998292)) (lf 7986667575)) (node (node (lf 83418980732527781374738436) (lf 981901273039798296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880016) (lf 8486367067296275890234) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 999920078253867210) (lf 828750302432985110) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178785)) (node (node (lf 18143888187405) (lf 864785690750451752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1103490769752735756) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 828759099599880230) (lf 1876069) (lf 1876069)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 1138728) (lf 2483134469) (lf 2483134469)) (node (lf 125355399856260) (lf 864785694508711980) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480269) (lf 5903624711100845686792) (lf 15906480269) (lf 15906480269)) (lf 132507192058063)) (node (node (lf 1302673) (lf 123153356161031) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 123159664394326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415303) (lf 101164465651724) (lf 135804250415303) (lf 135804250415303)) (lf 2023663)) (node (node (lf 84023517546404981246148614) (lf 123153356161048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 1026926275271098432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 7969903249436533407766) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 1302559) (lf 868392) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1103469879702585366) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 891813893100847152) (lf 65428391780423) (lf 65428391780423)) (lf 3440993))) (node (node (node (lf 1237127) (lf 12482723851) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 116560447045686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 8560027915313891016712) (lf 14966972615) (lf 14966972615)) (lf 132507192074417)) (node (node (lf 3288473613) (lf 85769960259608) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 15033368672) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 7969687075554907602964) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 48929945346057) (lf 105563585773596) (lf 48929945346057) (lf 48929945346057)) (node (lf 12886417590) (lf 8855419057754612645974) (lf 12886417590) (lf 12886417590)) (node (lf 122610245099679) (lf 828755800259641370) (lf 122610245099679) (lf 122610245099679)) (lf 3547567)) (node (node (lf 1826975) (lf 954875276826345512) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 1103490771363348516) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1044953873154637912) (lf 135805726941383) (lf 135805726941383)) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3408249) (lf 548871) (lf 548871)) (node (lf 1008894837821505680) (lf 1080989262411497512) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1908873) (lf 1103492971191943216) (lf 1908873) (lf 1908873)) (lf 66528037642281)) (node (node (lf 42334217805837) (lf 15301959780) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 112163071557696) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 10403094675) (lf 15435874328) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645356941328) (lf 8265105215404137693238) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 50033349713947) (lf 999900282278887444) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 120409073868947) (lf 864776898415689756) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581243) (lf 1103492968507588616) (lf 1581243) (lf 1581243)) (node (lf 123709958062240) (lf 8560036937906308562980) (lf 123709958062240) (lf 123709958062240)) (lf 3293521))) (node (node (node (lf 1204363) (lf 116557292929048) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 126455380754476) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 134703731048522) (lf 981897982089117834) (lf 981897982089117834)) (lf 15906676909)) (node (node (lf 253969) (lf 1080963975456096310) (lf 253969) (lf 253969)) (node (lf 3020201997) (lf 13691076684) (lf 3020201997) (lf 3020201997)) (node (lf 9003002018649834406036) (lf 693631313797922828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781975)) (node (node (lf 954848892909928580) (lf 1080980466318344216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 8265123232001670463546) (lf 12550856883) (lf 12550856883)) (node (lf 999919527894007962) (lf 828753600967917590) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326241)) (node (node (lf 88521223397517) (lf 1080958476085461032) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526433) (lf 1103512759985618956) (lf 12953526433) (lf 12953526433)) (node (lf 15638241507) (lf 101166210482214) (lf 15638241507) (lf 15638241507)) (lf 3391835))) (node (node (node (lf 1122437) (lf 9329000488) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 918828890037256236) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 8559955857719852957704) (lf 5436465223) (lf 5436465223)) (lf 16040911055)) (node (node (lf 1433739) (lf 1080990363735162982) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 131955757547606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631447) (lf 8560181039900245147660) (lf 122609976631447) (lf 122609976631447)) (lf 3162371)) (node (node (lf 118208171532435) (lf 1080990361923141656) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 8265105231896812109908) (lf 135802102669479) (lf 135802102669479)) (node (lf 105784551419033653416149022) (lf 8560262110191096102934) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801)) (node (node (lf 2080595991) (lf 918836583665713192) (lf 2080595991) (lf 2080595991)) (node (lf 1876163) (lf 1103509462121775126) (lf 1876163) (lf 1876163)) (node (lf 131407277777123) (lf 7969885249331675054128) (lf 131407277777123) (lf 131407277777123)) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 12885426187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 8560036922513145774088) (lf 62128917192783) (lf 62128917192783)) (lf 132507124990128)) (node (node (lf 5435957257) (lf 123151745089560) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 15301804132) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 720657309608706068) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 48930482233353) (lf 119857237147676) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959775259) (lf 1008923972329013334) (lf 3959775259) (lf 3959775259)) (node (lf 14967038111) (lf 1044936278955327514) (lf 14967038111) (lf 14967038111)) (lf 3260743)) (node (node (lf 53328528777241) (lf 981901273039798312) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 1103509463061299236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 7969903275824812474438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 1008911880453062800) (lf 126451891093544) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 1103509463866605616) (lf 58829979623499) (lf 58829979623499)) (lf 16175145191)) (node (node (lf 81000834017453136398098442) (lf 1106026) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837765199746654346) (lf 123158187999296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698569923) (lf 666609716033650700) (lf 14698569923) (lf 14698569923)) (lf 1108019663920054450)) (node (node (lf 12013723795) (lf 954865381221548056) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 8560181044298291658772) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 8043618172539877081226) (lf 981870488727535644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550856879) (lf 1103509461182251016) (lf 12550856879) (lf 12550856879)) (node (lf 7181475939) (lf 8560081973902582349860) (lf 7181475939) (lf 7181475939)) (lf 3424597))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 8412535047308448284716) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 134705073340496) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856929895)) (node (node (lf 385035) (lf 981890280943468608) (lf 385035) (lf 385035)) (node (lf 130304007577771) (lf 119860995244116) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106488855) (lf 7453205258689818394636) (lf 48934106488855) (lf 48934106488855)) (lf 206716307161192)) (node (node (lf 116558702747780) (lf 1026938369496236056) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 14832853149) (lf 891813891356016662) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 88521223348365) (lf 12885426216) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1103473178103300116) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1071957877524906022) (lf 15638241445) (lf 15638241445)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 11543830572) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1008900882584829996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 8559964864919107715080) (lf 6375989323) (lf 6375989323)) (lf 62129856913489)) (node (node (lf 1695879) (lf 131950724448368) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 675621313334919188) (lf 135804653068439) (lf 135804653068439)) (lf 3252619)) (node (node (lf 963870385950048390) (lf 10469310492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282290327) (lf 963886876543598676) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195735) (lf 7305631313796454940698) (lf 123710025195735) (lf 123710025195735)) (lf 3326257)) (node (node (lf 10805829783) (lf 1008908577555300392) (lf 10805829783) (lf 10805829783)) (node (lf 1876173) (lf 134702523744288) (lf 1876173) (lf 1876173)) (node (lf 131407277777095) (lf 972886383511928902) (lf 131407277777095) (lf 131407277777095)) (lf 3359079))) (node (node (node (lf 9731907717) (lf 14228185172) (lf 9731907717) (lf 9731907717)) (node (lf 57727649128487) (lf 12214796342) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553901350691461298487312) (lf 891813890416492552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 974931)) (node (node (lf 9731940489) (lf 11543085080) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 16107044970) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865689) (lf 828752501322055700) (lf 66526426865689) (lf 66526426865689)) (lf 3260685)) (node (node (lf 50031738724379) (lf 10469851164) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 8855473108646722584676) (lf 12550758555) (lf 12550758555)) (node (lf 53332690018337) (lf 101165807829024) (lf 53332690018337) (lf 53332690018337)) (lf 3195211)) (node (node (lf 87045020344130017658339344) (lf 116556286296104) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503843527) (lf 134702523793446) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 8560262138778398425162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 102266124582956) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 134704671424600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630363545429098570)) (node (node (lf 95118293049477) (lf 16107266160) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 131954281152576) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922882998354) (lf 8781316788803793485836) (lf 186922882998354) (lf 186922882998354)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 1026932871938015256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 8486529194683838267446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 8560262109091584475156) (lf 122610245066955) (lf 122610245066955)) (lf 3195163)) (node (node (lf 2214830107) (lf 1026906485001322524) (lf 2214830107) (lf 2214830107)) (node (lf 1532063) (lf 1103469879031496716) (lf 1532063) (lf 1532063)) (node (lf 15369789603) (lf 1044936279626416164) (lf 15369789603) (lf 15369789603)) (lf 3359063))) (node (node (node (lf 872488965) (lf 10470121500) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 837764096744439852) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980237) (lf 1103512765085892696) (lf 13758980237) (lf 13758980237)) (lf 110620845065368920025317422)) (node (node (lf 647215) (lf 981901276328181844) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 14227947604) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748167) (lf 7453250294686092181516) (lf 119311441748167) (lf 119311441748167)) (lf 2007261)) (node (node (lf 47832447000599) (lf 119854821228568) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396146124410372118) (lf 8412697187890150195264) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14832804045) (lf 999900282413105174) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 990879889489084564) (lf 14630469672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 134700107169812) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 972878685991010346) (lf 61029942616135) (lf 61029942616135)) (lf 3318163))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 1080958476622889004) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 8560009900915381501960) (lf 7449862223) (lf 7449862223)) (lf 1657386792662138960)) (node (node (lf 7600842271574581133446) (lf 954848888546885656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (node (lf 9076770979996205891734) (lf 828747003763834900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 13745439023113) (lf 94568469331996) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886417590) (lf 8855446078252865290324) (lf 12886417590) (lf 12886417590)) (node (lf 15101321423) (lf 8191075029336124031002) (lf 15101321423) (lf 15101321423)) (lf 3522871)) (node (node (lf 1302683) (lf 1080966172666970152) (lf 1302683) (lf 1302683)) (node (lf 15369674957) (lf 1103473179177041956) (lf 15369674957) (lf 15369674957)) (node (lf 128108608413863) (lf 1044946176573243466) (lf 128108608413863) (lf 128108608413863)) (lf 3309929))) (node (node (node (lf 221195) (lf 14362001419) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 117660227125306) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 8560262102494514708488) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 11879456905) (lf 12482723864) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 7896071254737473241142) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509781) (lf 7969732111551181389844) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 7822239228152575868956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 483373) (lf 1080990362460094566) (lf 483373) (lf 483373)) (node (lf 1585320401457315872) (lf 7453376406470775062560) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391821)) (node (node (lf 106113677910173) (lf 117655797940264) (lf 106113677910173) (lf 106113677910173)) (node (lf 1777863) (lf 1103503965637296166) (lf 1777863) (lf 1777863)) (lf 66527500755045) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 123153356161064) (lf 123708011454621) (lf 123708011454621)) (node (lf 15637995657) (lf 1103509463463952426) (lf 15637995657) (lf 15637995657)) (lf 66528037642341)) (node (node (lf 1400971) (lf 15033171979) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 12483117114) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 1812111379) (lf 14630469656) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 7896161326730020814902) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1794139) (lf 909828289731313684) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 120407060603027) (lf 8043618171436002656284) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953542839) (lf 1103478674856214536) (lf 12953542839) (lf 12953542839)) (node (lf 123709958095064) (lf 8560262115688654241824) (lf 123709958095064) (lf 123709958095064)) (lf 3211601))) (node (node (node (lf 1204359) (lf 1105944) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 1103503967784779846) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175177933)) (node (node (lf 7527046280383705464964) (lf 981884783653765174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 123158993305676) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530389) (lf 828747003226963980) (lf 119311307530389) (lf 119311307530389)) (lf 2023655)) (node (node (lf 117108525670547) (lf 1008922871206674456) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564863632) (lf 864793391090106426) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999920078253867162) (lf 7969714098252183502870) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211553)) (node (node (lf 2214830101) (lf 918828887084204072) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 134699570298892) (lf 4362477601) (lf 4362477601)) (node (lf 195720049893474) (lf 8560081975002093977638) (lf 195720049893474) (lf 195720049893474)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 119856096297000) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 6051198663690790535176) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192058031)) (node (node (lf 1433745) (lf 123153356161035) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 125358687682646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441649815) (lf 972878683977744396) (lf 119311441649815) (lf 119311441649815)) (lf 2023647)) (node (node (lf 84023517546408279848181766) (lf 1035953265466703896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639143) (lf 1080969471739166784) (lf 12416639143) (lf 12416639143)) (node (lf 53332690034775) (lf 8560199059796312801302) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 2214846491) (lf 16107044904) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1103472078725873686) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 101166881570864) (lf 61029808136231) (lf 61029808136231)) (lf 3490145))) (node (node (node (lf 1368199) (lf 12483387450) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 117659958689846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 8781388844198808289288) (lf 16040714439) (lf 16040714439)) (lf 132507057856689)) (node (node (lf 5435957261) (lf 327704) (lf 5435957261) (lf 5435957261)) (node (lf 1433771) (lf 126459138850916) (lf 1433771) (lf 1433771)) (node (lf 66526426882133) (lf 828750302298767380) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 18143619751945) (lf 112160655638556) (lf 18143619751945) (lf 18143619751945)) (node (lf 1573049) (lf 981902374564741206) (lf 1573049) (lf 1573049)) (node (lf 14967070927) (lf 8560054946807259938842) (lf 14967070927) (lf 14967070927)) (lf 3162439)) (node (node (lf 1318945) (lf 112157300195368) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 134701180911652) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941351) (lf 1071975470918910040) (lf 135805726941351) (lf 135805726941351)) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1008911880453079196) (lf 125352379449384) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638143113) (lf 134701986218032) (lf 15638143113) (lf 15638143113)) (lf 13282196226605860044840)) (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 116561118134336) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698602707) (lf 828743704692031500) (lf 14698602707) (lf 14698602707)) (lf 1859795)) (node (node (lf 12013707411) (lf 868376) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 8412679167994082541622) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275530) (lf 1044936278552674324) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 6862900449933387776138) (lf 954848890963263516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581239) (lf 134699301863432) (lf 1581239) (lf 1581239)) (node (lf 123709823844512) (lf 8781397866791225835556) (lf 123709823844512) (lf 123709823844512)) (lf 3342673))) (node (node (node (lf 1335435) (lf 117656804573208) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 11543593004) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1103509465611436106) (lf 1679437) (lf 1679437)) (lf 15906480301)) (node (node (lf 385041) (lf 100064618807350) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 131955086458956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1761367) (lf 7969687071156861091852) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 116558702747794) (lf 116556286296088) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282388643) (lf 8486484160886587736122) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 8560036930209727168534) (lf 15101305051) (lf 15101305051)) (lf 3195173)) (node (node (lf 121506840682651) (lf 94566053412904) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953460897) (lf 1103464382010146836) (lf 12953460897) (lf 12953460897)) (node (lf 128108474425509) (lf 972878685722574886) (lf 128108474425509) (lf 128108474425509)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 131950724382760) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 7896161321232462676012) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 5903633718300100444168) (lf 6376005711) (lf 6376005711)) (lf 16040911023)) (node (node (lf 1695883) (lf 126453166309478) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 14362280022) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1044912086343876620) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 118209782145171) (lf 8053932056) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388647) (lf 8412679184486756958292) (lf 12282388647) (lf 12282388647)) (node (lf 12913153249393756454942) (lf 8560289131788860375062) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569)) (node (node (lf 6375596059) (lf 954865381221548072) (lf 6375596059) (lf 6375596059)) (node (lf 14295867587) (lf 134702523695130) (lf 14295867587) (lf 14295867587)) (node (lf 128108608643271) (lf 7969903263730184568880) (lf 128108608643271) (lf 128108608643271)) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 12886040640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 8781397851398063046664) (lf 62128917192781) (lf 62128917192781)) (lf 132507124957360)) (node (node (lf 3288604689) (lf 125351036780568) (lf 3288604689) (lf 3288604689)) (node (lf 1958063) (lf 15435907174) (lf 1958063) (lf 1958063)) (node (lf 66526426882073) (lf 7969714097152671875092) (lf 66526426882073) (lf 66526426882073)) (lf 3178765)) (node (node (lf 10330573015638421454868) (lf 123155772080156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1414162721943142426) (lf 1080981566367072342) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265145767599913156766) (lf 828753601639006240) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293511)) (node (node (lf 53330676293661) (lf 1008922871206674472) (lf 53330676293661) (lf 53330676293661)) (node (lf 14430036163) (lf 1103512761596231716) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394278) (lf 1044943972181082182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8053932072) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 134703463465030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175145189)) (node (node (lf 95118293082253) (lf 868363) (lf 95118293082253) (lf 95118293082253)) (node (lf 837764100167843978) (lf 125357211287616) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569875) (lf 7969660049559096819724) (lf 14698569875) (lf 14698569875)) (lf 2007269)) (node (node (lf 14161207443) (lf 963872580610506776) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 8486484158687564480566) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765570287405265141786) (lf 909808493958610964) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490073)) (node (node (lf 1286173) (lf 8486511165991677591580) (lf 1286173) (lf 1286173)) (node (lf 12550856863) (lf 1103512759717183496) (lf 12550856863) (lf 12550856863)) (node (lf 7181492323) (lf 891813892295540772) (lf 7181492323) (lf 7181492323)) (lf 3473749))) (node (node (node (lf 1597603) (lf 131950455947288) (lf 1597603) (lf 1597603)) (node (lf 10773096719422698307588) (lf 8412553061706957799468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 182524098199564) (lf 134705744511056) (lf 182524098199564) (lf 182524098199564)) (lf 62129856897071)) (node (node (lf 385031) (lf 981890281211904064) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 7969714092754625363980) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161176)) (node (node (lf 1237015) (lf 1035945568885194776) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 8043744292016778559552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101305045) (lf 909828289865531414) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 121506840682637) (lf 13690830888) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1103478675661520916) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 8781695105466144456742) (lf 15906676901) (lf 15906676901)) (lf 3211615))) (node (node (node (lf 1220741) (lf 11543085067) (lf 1220741) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 8486529189186280128556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 6272586614173472079880) (lf 7449731147) (lf 7449731147)) (lf 62129856913457)) (node (node (lf 1433759) (lf 85764591550488) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 14630600794) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 7969669061156398088212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675)) (node (node (lf 963870386419851398) (lf 864776894657396764) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16577388711) (lf 981901275053113428) (lf 16577388711) (lf 16577388711)) (node (lf 123710025195727) (lf 7453205266386399789082) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 1319071) (lf 1026922976333217832) (lf 1319071) (lf 1319071)) (node (lf 1876181) (lf 134700912476192) (lf 1876181) (lf 1876181)) (node (lf 131407277777063) (lf 1044943977549987910) (lf 131407277777063) (lf 131407277777063)) (lf 3408231))) (node (node (node (lf 79174032212100) (lf 14227767307) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241161) (lf 105565599039546) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 972878683709308936) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974899)) (node (node (lf 10805715085) (lf 1026915279751708696) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 983146) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769369) (lf 7305649324896429572116) (lf 66526963769369) (lf 66526963769369)) (lf 3326221)) (node (node (lf 50031738740763) (lf 131951865233436) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1035953266674679908) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 972878685319921696) (lf 53332689952801) (lf 53332689952801)) (lf 3244363)) (node (node (lf 87046200935750735069642768) (lf 981902372551442472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503909063) (lf 1103490771497566246) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 1044953867785797712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 134705074077790) (lf 113813212455107) (lf 113813212455107)) (lf 1630363545429098538)) (node (node (lf 112711552835717) (lf 1106040) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703019) (lf 12885884992) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522515988) (lf 828744804203675660) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147479)) (node (node (lf 1220629) (lf 1035940071326973976) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880044) (lf 8855464076158700388406) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610245066907) (lf 6272586621870053474326) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 15944730714125) (lf 85769960898588) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499311) (lf 1103473177566429196) (lf 1499311) (lf 1499311)) (node (lf 15504007363) (lf 1071957877390688292) (lf 15504007363) (lf 15504007363)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 963856091224653852) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 8412580083304722071596) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 1103512766159634536) (lf 121509793849485) (lf 121509793849485)) (lf 13503521126143666798638)) (node (node (lf 81605370723245044590002182) (lf 117656804851798) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 131955623329876) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441748119) (lf 8560054939110678544396) (lf 119311441748119) (lf 119311441748119)) (lf 1941725)) (node (node (lf 47830836371475) (lf 1026943867054456856) (lf 47830836371475) (lf 47830836371475)) (node (lf 1396180759362289702) (lf 8486484164185122619456) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832803997) (lf 1044936278686892054) (lf 14832803997) (lf 14832803997)) (lf 3522857)) (node (node (lf 990879889489084556) (lf 15033172008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 1103500665894404116) (lf 1663171) (lf 1663171)) (node (lf 61029942616103) (lf 1044936280029069354) (lf 61029942616103) (lf 61029942616103)) (lf 3342687))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (lf 1657386792662138928)) (node (node (lf 1187857) (lf 963856087935844376) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061472918) (lf 7305604288900155785236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 48929945346069) (lf 8855211860285916020764) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886417590) (lf 1008922872817385556) (lf 12886417590) (lf 12886417590)) (node (lf 15101321375) (lf 6272640667264605274138) (lf 15101321375) (lf 15101321375)) (lf 3391803)) (node (node (lf 14966579355) (lf 1008911876090232872) (lf 14966579355) (lf 14966579355)) (node (lf 14295867525) (lf 1103475378200330276) (lf 14295867525) (lf 14295867525)) (node (lf 131407143526599) (lf 118759604551760) (lf 131407143526599) (lf 131407143526599)) (lf 3359083))) (node (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 119859250413626) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 8781695088973470040072) (lf 6107603027) (lf 6107603027)) (lf 1666396739890462770)) (node (node (lf 11879587985) (lf 12885426200) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 8043645207327418089526) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 8191093040436098662420) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 7896026204447548293148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483357) (lf 1103463281693196296) (lf 483357) (lf 483357)) (node (lf 1585320401054597152) (lf 891800692518862880) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440973)) (node (node (lf 123705863954589) (lf 1008926169741606952) (lf 123705863954589) (lf 123705863954589)) (node (lf 1908935) (lf 1103509463195516966) (lf 1908935) (lf 1908935)) (lf 57731273498665) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 1035953265466703912) (lf 123708011454609) (lf 123708011454609)) (node (lf 1908953) (lf 134702523875376) (lf 1908953) (lf 1908953)) (lf 62129454227497)) (node (node (lf 1663115) (lf 15301927012) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 131953878499386) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 6124985642184786214924) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 1812127763) (lf 15033171992) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 8265096208204882935862) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909905995) (lf 101165002522644) (lf 52232909905995) (lf 52232909905995)) (lf 3326229)) (node (node (lf 120409073885339) (lf 8043645193033766928412) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953542831) (lf 134702523547656) (lf 12953542831) (lf 12953542831)) (node (lf 1013431976714764448) (lf 6494001601647080685604) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244369))) (node (node (node (lf 1335431) (lf 1138712) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 123156845821996) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300426) (lf 1103509465343000646) (lf 981897982156300426) (lf 981897982156300426)) (lf 16175177901)) (node (node (lf 7527046286980976582794) (lf 1035927979182309430) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 7305604284502109274124) (lf 14295916693) (lf 14295916693)) (lf 2023639)) (node (node (lf 117108525670533) (lf 1026937269984591896) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 7896161328929044070458) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 8191075027137100775446) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244321)) (node (node (lf 1946329101) (lf 1026915279751708712) (lf 1946329101) (lf 1946329101)) (node (lf 175926222913568) (lf 1103503963892465676) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603338648727339044) (lf 891813892429758502) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 126452897726504) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 828743704423596040) (lf 1695823) (lf 1695823)) (lf 16175194319)) (node (node (lf 1695889) (lf 123154631426144) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 126458199326806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415255) (lf 1044936278015803404) (lf 135804250415255) (lf 135804250415255)) (lf 1958111)) (node (node (lf 84023517546408279781031942) (lf 1080989262411497496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639127) (lf 981896877006602316) (lf 12416639127) (lf 12416639127)) (node (lf 53332690001951) (lf 972859988790345750) (lf 53332690001951) (lf 53332690001951)) (lf 3326251)) (node (node (lf 2214846487) (lf 983080) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 134702523662358) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 972878686393663536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 119858981978166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 6494001586253917896712) (lf 16040845519) (lf 16040845519)) (lf 132507124990184)) (node (node (lf 2214731785) (lf 105557411561496) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 15301689444) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 7305631310497920057364) (lf 48934106603545) (lf 48934106603545)) (lf 3260681)) (node (node (lf 48930482233365) (lf 116558702215196) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 8412724221582542372950) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 972878684917268506) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 53328528793625) (lf 112158239719464) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106338197510) (lf 1103500666968145956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 1044957171689521246) (lf 131407143297191) (lf 131407143297191)) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 8265006124671624773776) (lf 126450951569448) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127557845958792) (lf 1103500667773452336) (lf 127557845958792) (lf 127557845958792)) (lf 132506789404901)) (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 117660629778496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 7305577262904345001996) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 14161191059) (lf 16107044888) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 8486466144289054965814) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 7453376399873705295892) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 8855401011470265925660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581231) (lf 1103500665089097736) (lf 1581231) (lf 1581231)) (node (lf 1859683) (lf 8560054952304818077732) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 1597579) (lf 119856096296984) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 131952938975276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 1103512764146368586) (lf 44535388921869) (lf 44535388921869)) (lf 1080994217999302828)) (node (node (lf 647185) (lf 100064887242806) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 13691191372) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 828750301761896460) (lf 52232775721031) (lf 52232775721031)) (lf 16577650871)) (node (node (lf 116558232961156) (lf 981902372551442456) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388627) (lf 8486529196882861523002) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 8560054944608236683286) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 86322065875085) (lf 12214255656) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 1103469879568367636) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789605) (lf 999900283486847014) (lf 15369789605) (lf 15369789605)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 9060679720) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 8412679162496524402732) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (lf 1080995317645164718)) (node (node (lf 1302663) (lf 131950724382826) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 123159932829786) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068487) (lf 5903633724897170210836) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 819742003734659206) (lf 131949449314328) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388631) (lf 8486466160781729382484) (lf 12282388631) (lf 12282388631)) (node (lf 12913153249393488019486) (lf 6272613645666841002010) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244337)) (node (node (lf 6375596055) (lf 963872580610506792) (lf 6375596055) (lf 6375596055)) (node (lf 15369674947) (lf 1103472079396962336) (lf 15369674947) (lf 15369674947)) (node (lf 128108608643239) (lf 1044931877553176624) (lf 128108608643239) (lf 128108608643239)) (lf 3506533))) (node (node (node (lf 9740061023700435124228) (lf 13690830859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 12214681654) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396644407632502292496) (lf 828759097586614280) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132506990739632)) (node (node (lf 5436088337) (lf 131948911853592) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 8560009907512451268628) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 10330573015638421438472) (lf 125354795368476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12550824107) (lf 1026943868396666976) (lf 12550824107) (lf 12550824107)) (node (lf 1843297) (lf 891813892027105312) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 53328528744465) (lf 1035944469373550632) (lf 53328528744465) (lf 53328528744465)) (node (lf 15503777987) (lf 1103475378334548006) (lf 15503777987) (lf 15503777987)) (node (lf 8781695141208057757862) (lf 8560262136579375169606) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 131949449314344) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 134703731900490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131957033582820)) (node (node (lf 112710479126669) (lf 1138794) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199679471754) (lf 126456722931776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043744303020015894674) (lf 8191020978444014092300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007253)) (node (node (lf 12013756563) (lf 1026926274868150296) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 8412724203990356328502) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350219) (lf 972858889278717972) (lf 122610379350219) (lf 122610379350219)) (lf 3522841)) (node (node (lf 18143888236565) (lf 8855446047466539712540) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532087) (lf 1103463281961631756) (lf 1532087) (lf 1532087)) (node (lf 15504023779) (lf 909828290805055524) (lf 15504023779) (lf 15504023779)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 9060679704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 8486340038001930223660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 182524299550732) (lf 134706147213392) (lf 182524299550732) (lf 182524299550732)) (lf 61030076833839)) (node (node (lf 385055) (lf 112159515148364) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 125358553464916) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151126) (lf 8560027917512914272268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 206716307046488)) (node (node (lf 30238650343447) (lf 1080981565829988376) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 8412679173491640680512) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 101165136740374) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 121506572181645) (lf 14227767336) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570617411) (lf 134702523645972) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 828759099868315690) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244383))) (node (node (node (lf 1351813) (lf 11543863340) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 1026915280154820652) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 828750301493461000) (lf 6375989319) (lf 6375989319)) (lf 62129856716849)) (node (node (lf 1695903) (lf 10469212184) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (node (lf 8191327264458147414166) (lf 8559964871516177481748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 1008892084880736284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16577388695) (lf 8412724220483030745172) (lf 16577388695) (lf 16577388695)) (node (lf 15101321435) (lf 720660608143589402) (lf 15101321435) (lf 15101321435)) (lf 3408183)) (node (node (lf 14966595743) (lf 1035930175722176552) (lf 14966595743) (lf 14966595743)) (node (lf 1745029) (lf 1103500666699710496) (lf 1745029) (lf 1745029)) (node (lf 135805324288199) (lf 1071965575314260038) (lf 135805324288199) (lf 135805324288199)) (lf 3424615))) (node (node (node (lf 1138699) (lf 14228217940) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 112162668904506) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078755344) (lf 999900281473581064) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 811091)) (node (node (lf 11879456909) (lf 94566053412888) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688745) (lf 16107110512) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691792317210438565912) (lf 7453223277486374420500) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162383)) (node (node (lf 85231410240267290920763402) (lf 10469965852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 125352379498596) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 999900283084193824) (lf 53332287299617) (lf 53332287299617)) (lf 3342667)) (node (node (lf 87046201075363972919820304) (lf 1008923970718318632) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 1103492970520854566) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 1071984262045827152) (lf 1908841) (lf 1908841)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 112161729380396) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 134705745166440) (lf 120410416455883) (lf 120410416455883)) (lf 1630363545428901930)) (node (node (lf 112711552966797) (lf 983051) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 116561923440716) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 7969669056758351577100) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147447)) (node (node (lf 46731190542357) (lf 112158239719448) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 8043645209526441345082) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245001371) (lf 828747003898052630) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 1946378261) (lf 11543085096) (lf 1946378261) (lf 1946378261)) (node (lf 1499295) (lf 1103475376589717516) (lf 1499295) (lf 1499295)) (node (lf 15504007331) (lf 8781695104366632828964) (lf 15504007331) (lf 15504007331)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 1105960) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 8486367059599694495788) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871693) (lf 5460866824533992112136) (lf 130305886871693) (lf 130305886871693)) (lf 13503521126143398363182)) (node (node (lf 1187979) (lf 119856096542810) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 14228062292) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881991) (lf 828759097855049740) (lf 122610110881991) (lf 122610110881991)) (lf 16376496348)) (node (node (lf 84022336846697872777953286) (lf 1035951066443415576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396180759362289686) (lf 1008911877701107776) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832738461) (lf 1071957876451164182) (lf 14832738461) (lf 14832738461)) (lf 3162411)) (node (node (lf 990878240020267148) (lf 15301640232) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 1103509461987557396) (lf 1728707) (lf 1728707)) (node (lf 57731273252903) (lf 8560199070791429079082) (lf 57731273252903) (lf 57731273252903)) (lf 3375457))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (lf 1657386792661942320)) (node (node (lf 1140957193) (lf 981870486713761816) (lf 1140957193) (lf 1140957193)) (node (lf 1450159) (lf 15033253984) (lf 1450159) (lf 1450159)) (node (lf 9076798001593970114710) (lf 7453178241490100633620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 18143619768329) (lf 100066027552796) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886417590) (lf 1026937271326900308) (lf 12886417590) (lf 12886417590)) (node (lf 122610245099727) (lf 828753601236353050) (lf 122610245099727) (lf 122610245099727)) (lf 3350935)) (node (node (lf 1302679) (lf 1026926274868150312) (lf 1302679) (lf 1302679)) (node (lf 15369674885) (lf 1103478676735262756) (lf 15369674885) (lf 15369674885)) (node (lf 131407143526567) (lf 127555697705040) (lf 131407143526567) (lf 131407143526567)) (lf 3391851))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 123157785346106) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5704933443) (lf 5534689831825006821388) (lf 5704933443) (lf 5704933443)) (lf 2023669)) (node (node (lf 792721505079361672) (lf 13690830872) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446957) (lf 8265006136212335362102) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272279) (lf 828753600833699860) (lf 15101272279) (lf 15101272279)) (lf 3293455)) (node (node (lf 102815008792731) (lf 8264961085922410414108) (lf 102815008792731) (lf 102815008792731)) (node (lf 532525) (lf 1103472077786349576) (lf 532525) (lf 532525)) (node (lf 123710025212065) (lf 8560181050895361425440) (lf 123710025212065) (lf 123710025212065)) (lf 3457357)) (node (node (lf 123708011454623) (lf 119853881704488) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630345) (lf 1103512761730449446) (lf 1630345) (lf 1630345)) (lf 66528037642343) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p33981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82a1fcc06707f11c7e0be82890e861c7a3bbc75f0eed3d3e3768719902e1c624c2c37913093d3603c80e3054e010c0464f4b8206056409f4f498c260c8a7a3c03307c13d160e980da9e8700d41f04f41843a090a70cc3f509b51bf60428e18817b1bf405e4ea3808a01847514f3f809238aa79ec0491ca53cee0228e5280eb009c01080749e73018c0a8801f1d013cde32b84709e6b0e8c1084f338eca1b8236bc05900fe1b5c78f4f2180b23c82761cec301793a4e16a8e929e631d9c3b9c8190ee53cbe04282db01b5109e04384268def016405e86f7102e1b8403780071d293cb618b80da9d8b02f476281409e5703dc794442b810e10aa711ce2308e93ca603282dd01b53c9e76b81f89e4b031c1914f199e3210aa791c03b01213c8613883091c923a4a78fc44900b20ed41f34f1d80b20f9a78dc0bd0dee205c3c184708ed31da40464f198052036a78bc3530be101b602c800900d91c0638080bc9e2b01640af81408837186420d4e218aea3882789c6e50f0d1b4e02c86d29e231bdc05e4f0f817a1bdc40b86e100dd3a5674a82528fff206c3ff867c9e1b1e0c2374f0b81ce01c602c80709e130164136803f00d53c1e372874e9d1b3a340384ec982be039c13882d100253a8602c806c8e6f15d423a401380b23b243dd873704a2004c0038ea09d93016437487111d913b0e76182569e0b0a6418d47458f761d12755c0851d553c0e03181e109820542780c3ab06c93bfe10f82c68edf1d7c3b747698ed202f277ec04f056a3bee10f823c8df31be405e4ef9875e0d92710c0bd08ea388437b4ef785c2199a381c70302413ade10e8eb69deb016406f808d00da3bce37286f09de312042a2850e9d0f01947434eef88fa126a142c07d05093bae7758a849ddb0dec5424eeb86f22a623aec81b0eb93ba638687268e871fb43a14ee780c2011c7404ee58f1a1d7c37a4ee381ee0aec18d4ed3810203dc15d8ed29dc3243455d811f12e51cee3fd873a9dbf030c0678ec69cfb11f42798e7c8dbb1b743cb4e8785ba3a1a76ece5d0af51eae40d87aa901b203c40646ff8dfe02f23c8c81b0f213a2e07a8e8a8e071c0c40c86e28e6303cc3984edb843a08f274bc06303be3a5a39fc8170e7d3b6610d85c504b11cce40387329daf1c9c372c8070dc93b560af81f28e9b016c05e8ec5028d1d063a0874d06091bbe40c86ee9d1f3a3c1824ed3809e0282768c8190e813b0e76187329d9b08141d84ebd80ba3b323b4c6f7102e1bb2398c081008a028236cc045008e06fa36bc76f017a1b6438046cd8e621cdc36686d70dc21db475e46fb8df602f2369c0bd0dee1bec36686d30dc21da475ecebd00dd3b3e40387689d9b086c1294ecb876a12d41f54ec980d6001409f4ebf9d7e02f23a6c8190e993b1e02380749d833b0405e470d900e1c32762c70d1d87201c37d4ec18dfa390409f4ebf8dfe0c1c3a8c6d70ea13af600483e69d1702040d98e8a8e13205c3844ebb80b600fc073815f1d7301ac746c0bd1d1a1b8275bc2e900ca0d141304eb58fda1c7a74ece9d0e613ace0e5813e9d630ba41ac4eaf902e1cc238dc8190e353ab604282e51d57087c14b4765902e1d92754c72303e93a9e07681f3017a3a34391419181060642752c0c306353a8e07980748e6b04240a7470f8e1e1fb439a4ea1827e01ac74fc7091d3b205c3704e9b90321c0a123c085048d38ee0438e3a9d331b5c39b47df90361f7a74bc347029d3a5639b80bd0dae1bfa123c2e5052508fe11f8021048d064e04181929d27086c12841938222064a748c3031d1f02f43a58e8d902e1bda745c04d01413a2603282e91d0f087413047f980ca0ba410e82628db71b6c3fc4e85804600d411e4e8381f60c7a740c0f900e91d6e04181928dbf1b7c3ad4e7f844e08a43494e638a7e398a73ec49d1cf71e5c35a86dd8dba204a73cce3d006d1d5640e87549cef11f424e4e758a621afa739c13b067d2006400867c8f27203c3c947158dba1c52738c78f0f5320743d44e6f8f5220744044e6d81fa0c6a735c2050b191e6e40e879a9cd3399c349431186320c4406d4e67806200cc2d04e658a7e025c10181bc9cc7080404b81bc9cc31a8c275813b096d397e17182909cbb203440787c29cb711ec24d4e598442087c1bb4e5786ee021410f82e50521395626884c90235394e03080fb00e939460ea820a89bb0f0c26e4e4f810e11741e1842a9c9b04240944e4b860a392639888170e95391e06380d70415391600480050002112c25983e50282390e3b58e418fda1c3a2ebc5cd0bae1a4a71fc0cd01a600da71ec22104461a4a71dc45f085538e6333866f05c238de23380da9c6b043c24b4e338a6e1112718c6870d1a1362717c1d70ad938b607c81d3041538ae07c8e2980c201d23d9c8170f65084e084812a841b084c061820c9c4f18b435f4e2588de388e3b28e21902e1e0a26ec08708ba108a26bc4dd0d12135a70fc69f09ea1ad270ec62d0d06386e29f86be9c330b9c1494e178826187a70ac6b30b4e384e40587cb90361f2a708c6831c1f18b4706c5370d7d382e20985129c13179c6fe4e078d3a13b435a4e058232063a701ce0316b613945b44e0389d213bc5a84e018d3e1ad2520c381070629024aec98906fe25726ffc489091600da6fec22505c609a26fdc5450902143213fc24d04fd) (ReplayFast.packedGroup 6 0x16cc121505f80ae00da82ec6ad0d25416e189862d20b30264163505788b216ec1f350558cae0c22829c4c520a307640888156a09f076c1b982e5074141361b98294a0970afc192c0f701490c7619280c50639412629f809f0381411e8239049138e181c57550498c1618144df504795ee41164e2860915d1410e2c885a682671234292412d8266007c09650418b4a40fe3e687e0a07b188c337503ba05a10d281cc52f090e12aa33bc7910f96169433b849aa06f1a5435f50358d5e137a71cc0fd0b0a075c71c5033890a12aa818c6850d7d40be2999028a05b1f743bc502b8f8215e2814c1870a49409e2cd8599006d4096277849aa047121c2914f2d861e3cb2810c6c9203f19fc35f501d8c92191c80c8588a037192406d5019840607f406d50179fe6162280ac2ed0c9d404e2808584a0230c54335500f85ce403610f8290a01701fc03c9002a01301fc03e8ffca00f18843589005901a1f82801c46d086540067788fff8f5a203435a4ffd8b2618827fdc4610c9d3fe623e85129fef01743b68ecf1d321bec00782529feb01fc22a87c69fe7020407a80da9fe3007c11e4fef810206f27f6c05101453fae1de842a9fd31bbc3b34fe7876a3f961f38fe39e6601ba702c46303a21324702851d040615b240bc05b096a205c72181469fc3010402d80e11fbe201c38486ec9fbf068c0464fdd8d2a090a7edc53903813f667998ea09faf01140514f5582223d522afc55f091a148a7eac1d902220632702c51d1c093f4e16f8f8d063d3e0e0468f8303e93f4625e85229f9f07640a74fcd891a14b42a985229f97042c0e881a903193f260c681910232148a3a0c29b04321d027e3c6e100dd3f1601f806e8bc700cc086810f07f217762ee85e30d253f0e2d086929f8303f474581b3009a0afc05181331f7f14ec7dec6970d7d3eee04081be9f7314f435f4fb79d4606e27dac6a90d913ece2ac85849f633a741294faf8fd21eb42864fad8c8e1b227d5c2df01fa0eb418d4fa988fa14327d3ce5904853e962a281f49f4711343e34fa180c6077c06d4f9f9de6023a7cec6eb1f371e3423a4f9983c2053a7cbc01f1c513e560ef82df07520d1c1d04f9385c20c6a7a2c0631e893e46282817c9f1f113c3e34f8d8c4a1afa7c5c32b06ed3e2631382c887130e2406d4e3783c638da7c3c57708dd3e1625681509f071bbc3924f8184a63dfe00b83e69c6f0bb471b4f7d9dae07d2090c70502413dee2bb81f49ef3174c1fc40198282390400c4f778f8e1c04370876f00de3dd600483e49ee715cc25881f51dd20502725c2d10b7a195472582529ee312d40a34ea98f8e3aa27b7c19502613db61dd83f89ed7009c11e4f6986ce0e82160c2c10d7d3d9e1b381769ecb38f41224f639d3a3a4a7b0c6e500dd3d7e0248e289e970cdc1ad4f2387560d6a790c6a70d913c761768f1588ca036a3a0c2cf0e820a1a788c7a90a193bd61b383a307410f060da86be877f0f041df86929db3013c160844301493b2e0e687c69d3f01ac74f8eb29d931a9c2ac86c89d8f011c7144ec3825e3aee29e81bc9d2b017474a4a4180ba3b0a4aec0f11e6d1b5e22886d6903b0b4479046cd80be1b3240dc1c71d751cde2268736883701fc20d481980be3b6240bc4531d95203e03c8ef4900f071c7a54805838e3c52401c1c71d9120062258f1c8ff701e4791406f80b201ba035c05900d505de03d817684a30174128409180f20242143c07d050d05e603d817882fb01ec0be43e780be0f9a046c0790119105e03f841687cb017c1f243eb80be0faa1f4c05f07d105ee03d817a84ab017412a425980ba0962129c05d04a5095e02e8256828f016c0a3414180b605020a1c05b0285051602d8144827f016c09f441580fe105220cc07f0831023e03c808e812701e404947f188da10c2144c07d05111fbe520895c8fdb018c76347e9901e20023ebc80f0fad1e7e407879e8eb3203c3ac47cd901e1f323bdc81b0ef51b4640386d08f47201c3d14705900e1c123e3c8171e211b2e40b86ca8ee3205c3f44763902e1dc23b0c7630ec11d263b187488e7b1d8c39e47178ec61c5a3e2c7c70f891ec63e387b08f2f1f1c3cb47818f8e1e023f1c7fb0fc51f663fd87d88eff1fec3bf46d5903a1b523eec81d0fb91f4e40e87d28ebf1d7c3f847bd8ebe1ef23d3c75f0f4d1e363af878c8f771eec3f747db8f761f6a397c7bb0e5d1ee63f687b88f4b1fb43d247298fda1ca2367c8190d9d1cb640c872c8cfb201433e47fd900619f236ac7fd0cf9006636a80188da31b4400c46cf8d9e0062365c6cb00313d76172838b052d3a4e02e8e929d67041c02d8eb29cbf021472f4423810e108a054c0810151029604080a48b6f1a542db4e0980ca3822130c06504c1109604384248853021c214426980ca09a2132c06504c9098e032826284cf01941334297810a0a5a147c085051d0a460428290852702141494295810a0a52255c6970955053e031814e82ab018c0aa415780c6055a051c0810145028604080a0814f0204053415380c6054a0a8c06302a138160418e04831f020c0c7418d810606326fec0651bf93a0603180451d013d6e0b581f49eb3074c39ac0630e693d5e31486be9eab018c0e9814e9ea718b41624cb3996606640cb8c90996732cc0ce8ce89ea30a64745471f80f61c7a3a1c1d70b02)) (q (ReplayFast.packedGroup 6 0x3cc7eb5199855e16cc8cbc21f048146562438524a327167c01b4e5f844a397a837c0df20de01aa7dacfb5074146460888e96a31f0c6c3138322a1bb06b486e818ea31b03f4104821106360c8c8c5c53922c9462627384eb09da2d728c3c69b0b22351c359512b8b8a44aa8c2c53f0381460e0d580a2a30318a434a8e0ca2c7085c8b1517f8a3e063a855c2850e8a42aa8bec337209d45ee24b8692995b068c0cb8caca2f310e435f5177839e45d625a8140a2e70dfc1824f6b80363daa8b8c1a301c2023a8b7c53d20653e3629b8f8ca2db0a9c0484cb1888232c28b5c6dd0d6d45a634e86b4a2cf086c74a4ebd85aa3af28b2c6270d7d458e1359132a2c303440608322a2bf1ac48aec6d51011456e3b58ecf1c821bec006814098e3165c2db4c6b8d1a1a1c26d45f398e231aa2f7c5f30d0e17ba6a9c1c718fd32c622186be994f329c6a9819d1961329e0d18197194d45661da8414a14b072c85251578d4e20a28aac52f0d7d454e06780c1042245127f2c017000e3f928a8c53f1f19453e21683e0a29b0c541d8514580c601848a24fe99fd2023a8a5c243106718ac35f424f9e121b8412787c69053019c031848509b5208641088331051452663a8161189d45168a19145188e018c030914782b2313a8a2c0632286018462b5143a286057c0b28cd0a28733940ad8d228e1f09643878146a283057c6bb4c7184d631c289fc7bf1cc120ce1268832a27b0abc18d4887910e214a6b7c5330d7d34ce033806300c234cc639815f1add44ee138826d1b2144e62cb85f09b87019c0308c7304e2370a89bc01b226b009c12147bf8f361efa73ac62d1ce901b6373876b00da0f92899c2d11d291b363668252a26307642628150a25f14cc0e0512d842e44ae16c82529ec311bc7b08786a253035c0638210a24f10ec21351258a3a1d6a891ce7f04c14486284817ca23f072c0838146a23b016c0e786fea2370f1c349511985aa096288bc05507c212a4207455f8a62107c2af5115a21a1a4a889c55909fe1612888c2070b11443e0de8fdb02161d6a886c461078e1092885c55909f61612884d0191195441e7f58e32a20b24244b7811f156d221e4438233107d440e0328263005a036a6a3c80b1a871f2c2d24c9f89da04ec64f8d47085e350a880c64121f71a9436450418d361ac27a3c485119f1abc34948cd8b261692465c5390b1123260ea906a915f06f40dd804d014922ae35784d49153164c820861a914f18cc2ca861a912318b404f82c690bf0f2c1ec8036909b007c7a3473ba1f6032c016826110ae43941b080cd010e020404288a90c2e18ac32782c705920bbc118873b1156213446588cf049a21466d08da90c3236ca39dc0cb005a098439d88cd115e2144468824d0c6636ca39dc8a70d66204439d885f112209fc42148a9a1f6032c016826110ae43941b088a91156213487e88ca915343ec42b90e506c222a442480cd0196212c32786331bd122a687d885721ca0d8406680cb010e02144548dbd1bb6193c46486191bd122a687d80cb10ae43941b080cd0c9e032c016826121fa22a46f450ff8f9a1fda454c633115143f61268db0a1f7215c872889b9136228430588429f633ec4037485790ae219287cc11d093943de04380830a66149a87ac2d50f8d43ce19a869290af0dec42b50e98a6e43a233ec67d21e31e5c24d50ef810200ac00e808321db04bc0df50eb8a7e111266dcce519b6066464650d78a5a435a874c62521b5439e0408085058e0b0c31590c0a1cb020404283152189438e35e82c6a1a7020404190d29c331aac70c50e18a6a13ec81950df88aa18fc3dd86fe914f1a7c34d88a6a1bb14b410550db810e020422250d98b26169a86bc0870106155c29350d58c161aca869c539040a06f2868c4130a19433604380830a5e4332867c83b104e047c43b4e738d4639ca761c081005600740418ec3037143362438528a1971af40de50c9803a00b411e45cb8b961a4a863cfdd0591431631382c69fcf11447f350c38592430600e802d04851b7e19f86df0d6542fe0438083217b12342b0852a8dbf1b7c40a50bb80763a8477987faa1731b7424e4cab8346065c65550b7819602fc18f4cb5833a32d285ac2e3044a098a859c2dd215142c602880a4a15f08ac1168692a15b1a4c1168376a15701f416786fea153087413146cb80ba085c36550a78b8a0fa2852c1071d89428e212842b214314c4099509f80fe114c3e3509d84fa36c211ac26d042e08d284dc0f70562029284cc1db06e6063284bc0fd212b075406d509381fa42460eb80daa11f0b6c157908d843e0a3a845c1d505be0eb41d05089998e010468650878b263852842ce130d6541e60319078a107123481445a98b2616a2840d0050c3941fe32e907d8db620427eccfd907c941ee64a816318fd41e603384d69fc71194364467581ea324a1a0c44b1fc60fa219dc33b0cea0d027a5c3ab1e951d0630c8740a0ef00ec83ac42f011d41ce28484148e8f1d7c3a34ff580a604ba20cc5e704d10a260e5810702ed05d616f831a8017115430c82d701ca10bc04786ed0e7e1d8c20b84190016005c7fa8175051141c67898470a0df3bcc046506d81d61124762506b810a0b9406d506985d20982833c11706e215843ad50658206041c6405063822e1d6a762c05b1d893d3e7a7808ca0c3) (ReplayFast.packedGroup 6 0x2a44277819f114e187c3108a970c6248362c7920c833f11f43f087e50f261ec40cf520d8d4a17d41cb8260a00f486c2909006a07f25dc1c08a9c90ab21543f0419f9ff2067c24e5007a00e14dc35f867f246a1b22803d23307160a04208920d240e48d487d86c90d4e47bc803838112ea25dc4b789710c0a40fc453523588c23faa919c38b240948c63ef87f50cb548be1c08a90a437486c21c9228a45b00dc199922b89221a4a738c47d1ff239c424d5229a03e3eb281ac491029a40d2913c6771015488e02b8242a4371484043842b0052486c1cd8f2ca437148421583c7078a486c34a866b0d86488a90dc28d0a4210ac01182432435488e1b78692a437148421580290596021c14580990736036a73ec11f1cf948660118242a3eb118433545218a4247d2775cead059538761728296894713bc2514521810e1084298809f243614840df8525092a3874165821f00a6486270ec2db052e00840974521a446387490d809f0502104429082e5209e0a5c354821f215e0b2c34a86c905de411c3188eeb0c3e1f843ef87cd0fea233432e8ae8a447486c04f8531083e021c91282e52446076c0fd81bca44b009c0688296a4470a5c06d821f243b0c4c1654e1da43a3872910ca7906f22a3270ec5311c3948760438421083e486c04f81850302487414b921905b6015c165521f8afa397435b521d804e087c79682caa43714c40c38e1d9c3a149290bc5950da91fa63f487e10c4147d68fa9216a4330a5c0688036a42f14c490ac5250d061afa909c97507022a6a8f0d1e11c01401e54a8a9d15362a3c2c986050d3a401a908c1d10411483e0e880daa41b25b41c08a92a07f401482045a7a07e169a905c80b0d61482654a838112dd481e4b38381151948164b98381153147d61b991fd23e9480e0f888d6a40308941718296a3ff2a1c1be8974a3fb03140618297006206328fdc10b026147d620f91f4924313a449051f983a2083a8fac08723e947de53f837d12d947d6172909903b6009406d51f392ce0df453c51f195020df44b751dfa3da477a8f7c4ef09c62b328f6c38106f225828f5c379136147a630489b2a3cf0d7460d51e5950a0df44b951e392ee0df454451e1a00a18828efc96306fa29d28eec4ef09e2244241cc839070221a27b0c0eb1ec1443e29c910e9f0703847c14f7383923dca8edc0eb2335428e23090a2a30f17ec8c350c78d72431a036c0eb00d943f630190fca0ab03c482a4f5b81ce3d6a1a0c0eb068147660f19066902f073c40b45e388ca178a725c2731c951b5e07586d6903b03a440e50dd83a243728b6c04322d944860e691209e8f1a5c7a34235807e08d2853c459214d425e16f90969fbf01047ef51d78c4a19ba39bc0ef0e6d106e22a841a90330b5c40c480f8076203a8e2c53323891f9e29787e6a333015c8cc51d583ba45fa8b8c04122e1474e0e98150a263044489851d18bf2410a20cc2eb0831420e29990829f9f04447e7480780b6201a3fdc0df0ff544960ee9124a0530ef42124295884e109401a83c520520a528e7c0d90849473635e86c90d120dcc29251cb8b2a18828e3c5c50d9947160c385269fff1af444cc187112b14943488376910b1af4809487f88ce0b9c06d487b88da15e2437c6dd1c0d2176280858c90ab20343594841840a232a3f3c1872329145610e8260855b145444c82ad0fce21bc31688408fcf1f9c43f888900fe01e421987790fba21723f3c87f1112145444c807f00f22154437846d110a1f9c3bf843490ab0ab428a88990cb218b442a88952012164c3f082a50f9a169a3f3c811055a145444c86590fce1af443d487f8a2a2264156862b1083215417e884090f7155c2c284e109fe227c43d88758d3a1ac23f3c51511320ab403f807900fa21fc8e3886f0fce1ebc3bf84330cae1f8c8e247e790fe1f9c4428fff10ea140435e807b00fe14442a18584a39322ac7ac51c790fe3ffc1e888749fff01ec03f8ff90f5e1f8c7ff807b00fe3fe43d787e30efe145444c82ad00f201f42198657238b385c44a47e790fe01ec03f91c50f5e1f9c7fc88748fcf21fc03d807f238a1ebc6fd887b0d4e14442a1851308f2145444c87e707a221bc26a846d07fa0fd426e888f113e17fc6f851c58a2a22643bf87e320163ffe43786291112217680488948fcf01fc27084fd113e21ec34e87499ffe37ea28ac07f00f21894311889510de222481d9008855b01e403e85151132189c3118855112a222480487e70e920ab411988408a2b227c420807b00fe01f428a91c5071a217434f90d510161d7444a86210cf2218e1c5836d10c547163f0880d071a43548e1c69f10b91456420860b00f601fc435889523861f843f287df101a1ec43fa90d50cba19cc34c869d0c6221ec36485610a86145443f51c3a0122224315837f10a947062fe8233208546fe16e8266a37b00c400f8242a377087413251b9a00a1ad28dbc66120fa1ada8dac0e90d9946ce3708ea0a3630ebc8c64edb80923b6a7f2c46105ce193a366cfe50d99446610d9118a35f1a9c246856109a946b62b08132a3570de447e51a980a604c26accddb1bd218646de4cb5870628c2656ccad196a35628d3c5350955469607e858aa3471ab42cb85eaa34303ec191519f86ee0abc72b519d8d5e13441ac506f807641ba892c1192249466e2bb84749faf))) (q (q (ReplayFast.packedGroup 6 0x49ec516419fa202067c573925515e9067e1c582ab23c2067a92cc3bd0851067e155819f0c4a062493f5229919a43c687887ce833f0aac0cf84270852036401a9259052248a25b2c47b16c948a67d6868b2202104492d92290d7a16141bb84e102e20dfc7388a90a453416429c9228a4b30aac213910108523eb433f868b033e00cc06b84110c4e1afc29c818f06ee0a0492c523b8c4649fa0cfc19f07160aac8f0c62323c248ec93f51e1855640949325059a0b249ca0cfc38b05563fac94e81890c4a47820c4c625055640940438189033e0e6c9148f2ca53b440415584271f5a1a2c33f86990d4e0e2c2148023006a109c934929d06fe496a94ec4610822189c35f86670a8217dc121929d0b264a7c3f08ffd05020b240d88376a53f1f342d2529d95b62bac5688ac509de39be73786b0a5372a5c94cc37f14554a5e13085f4a52b2bb4949c6031385062629f818894ab0dfc52a528da51a2a4a91dd23b03114996214803500664992948c2331c294a3e1bf8a30a51b0dfc513528b95224a0e1bf8a24833f06240cf8890a4ff0ef48f0842aa4df03d4050526b8cfe1a042f551cd8a6e16124b3c4b5192d1466510838312cd0aae28c86250c46189c20891011ffe0aac93789728557146494182aa9fff1af47ff829508c24732155c38b0c4a440431186270822496c155837f15390aae944926b06fe0aac4b18ffd05023ffa935c96524d63ffc405828124fd4a261bf8a94a4b7496c5185287829e137a942c2811ff94a0e28c83830c4e28c431386232202496a3edc7db0ed949c61c1895e92df0dfc5454899870625ba28cc8990a6240dc28c50218fa6202228cc8990a6240c41c5851924e2481429890210c6240c4880841112de256c4b885930c361f843e691c112a54a062778adca4ff1f7c7fe4ef79dee19ba455c48d115549f606a8208a4f70dfc54c527986fe28a2876c09721d949de35583f509a949d63098666913314649388899071649ce4ad837f12c52266299889924520a52938c51907164162937caab145a2b9c576808b0b2210d43be87cd0b4a17ec57a526d8d9218c430d526b95522a9c92ec69b24b9496e5149187145522662998898a2370f1488d51e181b2031c8f05237811610d282cc38120b10aae3f087e50f9a1e042d482ab086947d63448524a3c30c6c8fa50598706287280bc6150b6d20e602780a28a33146482c838b240d146641c91e120b2496c1cd901724d6440428c923712ed405e043852d245210940148f2d202e0b1a935d1e10716440441c838124d2146634a86bf0a320ddc345833106663eb4212802924c949a654e8a93152a2a5c27785fb244e4102933c5fb2081496e06280d9061e10941638023014548de4b7918712e1478682c925b0d2a49841c59207240a40fc88083970502104491b895f12da47844b85237872e44041408411070248dc5498a5f23c3165427791e0a4cb021c42f52638b2e183c2db52618a5a1afa92fc4950316149292dc38b24b549762fd86b2a4b70a0482c84112202496681f9205241248dc7fe85fb24af1f843e688cca4ab461c57652538d5617aa928c60912a5493e5738609138548561e1845d084944d6025840ea0b314cc818c187242920e6298819f1132062621c839b033e06248188376831306240c78033245210aa0c4c531206e021c0cf841f0a62225489a818910723cb482c82ed0cd544d6298841f010e1afc18a905b0d060b141638525013a06241c3913501b54166796905901b5492e30a8666a393472426b50078d4e1a4a737c80b0f5637ea72ec6ab0be9187e2bd8e5d0d61144e73785128a433f2c2c3419f8a42067c29f809f0c3e401c925875b037e3fd409782cb0042493616d8296a49700c4019829701b210aa924c205221d401e06a80d7200d40ae3d5902aa48f13bc91f86b6a48b0de4541524394fe0de4549524194fa0de4548461f833e148430f52358fc2203486a50258052490a42ac68d0bd51ff624780368f630d945f0461fa476491c14084110ffa48d41cb92450c3e1ec455b8abd157e215453147b18f6211f48128a6b24822b6a812c5930c421f844068793204a2b8453486050d3e1aca3d8c47d013e14fc57585930c421f843f287930f623fe40b881bf023a1282922cad115b22b5c53388558b26181434f88550c4148d604f853f08c249123fed24715ce2b5455d8af315ea11f43029235072e29bc34f86b3247e1ff2923c09f0a7e48a4922c373085606fc0198023025d490e069842aa48313bc700923f90161e44812523b8a7e40da91cc4070b091ff656f861f9c1a19fc364419f8a42187c91d923f23ca48e4140841123e647c423e85930c421f943f187b11ff2067c4b083690ffa1a64364419f882248fc14091e523e2164c310837d033e48e48f186c909ca1a9c53d523f94fa48f61be896aa4771a548bc47978f2e1f3a91cc46105ce401a90dc6a50be908b6116821f0b6d401e14b80350855187e290921b0c3e401a8dcc69b2372229a91bc97107022a5a906c5ff2081187e919838b207e481c34a8e0d07160a341458e4f05021044909923712d625b4277861f0d4e1aa44b4895f1bf639bc700461f9c9e0a04208861f072e257c700880b0fbe229c310920d12e1187e34a8281082218c42308fe50c3e10ac2cb87e1078a20343498e010656257a91bc3811526) (ReplayFast.packedGroup 6 0x204c3ef87c51ffa15ec1508a1d03e223ca960c6591d1d4a363558693232716748c952758d3e42b20bfc38b02fe4a32936c5430a0e49b20bfc38b02fd42b62c9927482ff3fe40bf84f511e63fe40bf84f506fe23f2718c4e9258105fe92a8ff925ee034c7188397143a23cc0f884850d2e4acc50c8e0110261f142bd85430d4e401c0bf90ac9c634bdc069931b1ff20e5c242869725661a9c80390ad02e205fc2a1837f0a2323f452f8e1f10161eac288841307a22a2a0bfc17f029e13f471852f7872e4c6c7fc80d3055639865118a190a8a120470088090f363982155d2ed0d2e4b0c1bf8a8f0a8a1204155841312de454454d86050d6220243cd92f6a6370e2c069931b25154c760f8813b1a454c6e0c38697090e1f9c36290aca00313a480053138d3a1a7c584503389fa40ca948c0571ec94a263099312a4eb182494851e98c4a49d2069c38b23d2034c51480d3251247a61c591e92519494e772846ea3d347a4969931d1ff2494c1cb84ef144a4b6450c52698f223bba929c37f263a47a49698ff909de0e2c1cb932301a64c9c95e931b153249a4545864107ea184c3f1868f24a54c6e1cb838b14be1a7c54c84ef264a4c6a993ca5f0d3e2a64277860516764c9611989b2a6470dfc54853218c82199a98fc5690d914c761c592cc854b0a943fa87cb0fbe4364150861c8fa31f4435b50ab859e42aa947c0f10cae0b4c74751e9871647a4946515da2ba38028f4d2cd23d24a3c277839706fe28645118e01052b11ec14a880aa51f4a3c8f4531b8c4a2cec2fd929b2633190493a51e9a59a2a742778a99151e11ec8f49228a62f11ec9144b3b8d621f4670990d88f3f13cc27289308e7b1a8c39e45a9967616a239ec13b0f3e143a13fc7d10e7a09fa876c7970b51108629e8187090e43b429483dd08413c4678887c8a62b02f43dc854aa6270fd42f752b380624aca78cc0871e314c460b881ba8b4f23944d7813b13710a962c9865d053a0a942d3861d8b261872856d0ad24f5108621092aea61f08cc472530d8b2a1a8431985c9849a1722876c53f26164b2493d83770042009c01882e5215e0e6c06d848721d94c2e2b2841f0a4d1e7e3cf84b6a613117c2b64f1580ce3c52983c035092d4c161f8864ea60712843cb88cca603034c94252ff882610c2942d27915291f8e2098eef1ce21e540b887e3250a0dda59dc7a90f912946528837f16754bf60dd81bd25f7013409752f985d6448a730ce6111e54bde73088fca0031a7480052358d3648d445352f58c160c048db52f388ce15b289fd13f0af14bc62479006a5d3117c213516b891e1a4a44ac46d0c160bf48db47f38902151473047d3884a008c09792d685531f4c3f940d39ff20f54154818725424bc429992c7235a0e2c96684ef01a6150c95e896f08da15e496087c108f60a563c8849a81a7061c2998525112a43dc2938479052a3ffc06992cf25d204742fb916aa5e314cc95252ef88be1092967d2d700a206fa154c2a907164a2a90bc8110fb21722154c2a91ff34a3c72bc38b15390aa6950838b258e0f5492a92cd09de25bc90b84131cae13bc23e8ff91bf614340b88543259e0e5c15492bd23724a6c35292c107ea17c472f83770d220ccc1cd9286a5db0dfc52f42a98bee184495e82a923721a7c5364e5789de185472b92178f5a1e4c7774e578c4611f47fc850d02e2150c72b9101064e3bbc94d878f0d36485a96fc59725bd4bae31886c8a5d3395c198833310bd4b9e3238666a5bb1aac96e52e5a4a64b8e1758260a5c30fd420752df87ea494a931c62324c54b761fa85f0a5b71dfc3ca52d98d3e39ec77752d7837606fc07a80a4a5ab11f47054e57a59e395c2db505d8d2a165c82e52d38ac2420a840d0810d654b4634d859522ba48328b5d16b093d4b3e347859b24f54b36510837f15194b2e301929aa593020c016927a90a7214c1bf886888670dfc50c42a98d62202c408881324aa1dec36d87c512de11b420986610afa10cc1d282a9143925be4b78a1ea58f0e2c94652c58b2a18cc30e52c38d3e1a7453252c194460dfc54752bf93660dfc4cf52bba576241c2768ac2a57b28bc1bf8a9aa57713d42748902a573182c3018aeea56f121480352b5817e03241088ec2a567060c93d52b1818e15b2957c331066600da7ddc0831f7541b603f906ca55b0364063831ea55706ec0df80f504214aa623692a7882640ae2a2902b1bf54a963119036a54738f411e524788fa491a950c6950c52386a3cfc79f0f59028602680a0a53f0b74334529da51e2a7294bc6ad210b167c3494189a10a062492c527fa4f61a2c2fa82e9252d49ee1bb927385ca0a420c4c189247718947df4cb5996a25da842c38b2109478670986b0a2ab1aac3495085a10a06243f39058a10b06240cfc6970c4e45520c4c19f15760e2c0c44a4d89022932808c62720214096333918f0cd9215642a84d48e93421446642ab89d21d220c4c19f05562afc54690250312478455b4189833e440455c859505562acc208925d10161f7c7fe861b050218c43648ec90d162ac4240923b153e0624932523ba4ba202c3d58e0b02e20dda812c19f157e0aac559902508222ad48808ab924e648ec55b52738b2a497440587ab0fbe37ec30d8ab10c623c82932c37f1441067e15590250716067c91dd23b0312499292dc38b24ab)) (q (ReplayFast.packedGroup 6 0x22f409d838d11594dc619b8360a6df1aa41b0536d8d4e019c031936b891a4daa414c4fd10514dae2b084dea0fb41f43594fc780ce01946d384b51b5d316e0ad815918b51b2e01f86cb1f8d42e685c86b0a0871f2c3ef90430c3a08c414082c4a6d3179c963406d889601b282ac2d320a93f660ac8fd893eb14cc4fa516d81c645b27efc0e11fbd04ce2968132a1db14cc876533f8c564cfa9b3c10923a5442e29a910a849f017412750df80fe437a760c05b1d81456e02d915a9fb3071c995480582be01b47208805002a00147ec50a580f642929b2c0491cf14d8e49780d2a6c30c4c18680daa6a714b49a9535f8d3a13b4358535d8aba162280dc64720354d6e1039354a6b3107c291535785c2424a9aac391071e036a9a9c5570b114d466848c7502b634e29a7c2cb05920c3414b521d812a48729a6c083010e14a29a5c14d06b14b3696492cca69303cc05253478e361b8a9a2c5e50d254d0e1028fdaa6831ab42f8533f8b3608e42db422d845a0a5a99ec1d10eb54cee0e081bd02163fd299cc59b202d45ae357916aa66f0de450d41338aa604ca8a3cd9b198e0a8c6de5143a286315c8a38c46a4571aac9155335810602141bb50178c46405a628c08718a1233e96488cea66702fc065831aa1db061487648cf891a233a997c0d9265d4cc60ec81509d4b0354752532f818e0c6a7f8c1db0eb533560188ff098a30ef401b4c4998a233b4624815f19a94cb60a0800d0f8d4cae08181409a4b0c541654c5198b231440b28d2498b305640ad8c58a29b0d848a65329862a387416253278c320a1a992c3c508451ff603181df022a1ff40ab532386b2077c0a8531b98ea371c1388daca4531a546b74e3f896a42925aac533092a06145aa8b65a5de14a25aac5332452149421281851c7d0aae1558b6516a94c2e0c08524a6031ab49648692a4db00f4750513ba4da318489d8d88a5ef0d64976c1150d254b36357922a9477290c1bc8a3aa5930cb496444c7898e12f434952b3891a48a2936d2b324d94b261978036a58f0bac13152b384ee09ac634529b98f237241388db0a5071abc248832f0d2549fe29e8dff006e049425550eb813e43aa936cda3227631ba933c055025d499654e83791511496e086810f0d253ffe7ff8da304ea31ba914c5330a45457e430837910d1457608581bca2a3044c26d510f812a06f287cd01901b6025488750ed892a1492818c2e106453ffe139827d18d10e2654e8af70602271a1c3c387071124be29c86be9247248c27284f3125d3ff600d802907c13fe624984248f3b034c29c81e709c239ac3ce4fbb85b60c7a78cc463081d2d26276892a9247248c2768b48883b10747194b6396c2253c2738b6c883b3fac20e8e3a8f3b4a743ce81e68fc718244d5479d87a2138406985390b4e156483c839921de1f8a2d3c79d0b4e2ac23cec4e509e6240a2d3c4ed1201079e1c581e70b4e034c29c869116c612ac195835f0662049c1e88333032a0d9c1e48e3f084a37643ce86510b1a37740d481b31eb211246b38cc51a720a24072842f0e421e34238479d8d2e14e43ce4e6589b63e6426a4a4d881e44d471445a783ce4a7406992b30a72442c1cd839702ae29342d3853922164b0c3a492548b4f18241af85a71a712d8e0f38a4d8a02034a4fac1870a5125be153906e8b5316a4705485386ca0d623f1c5390fa716142c6855b203114462c9861a8a17118478c432788fa11ec5b141e78716079a0f7c47b13e9079e92a92cd03ce0cac1938ff903de142c2c987e31522144452f450b8d0a45443e941efa59a079c19583271ff207bc28585930fc70dfc5128a190a2311f434f915c8a17079c3488a4d01a50a9609d8d3883df4b340f3832b064e1a447fc80d3149a2a4423e85931536297c302869f22bd079e0f792cd24aa0e6c0f392c90a160a94941450b8736079c9648a91054b1f8c069896f10a64544312867f0732142a0f7d2bd03ce3fe40f7926524aa0dfc3028a2508fa48a20f7cff903ce2a3454c8605143a034c9648539054a18c454881ef10d23b2487d8a8f0a86156c1cb83992032297c28888fc9cc31ab42f64e3188fa11ec59a4e1f8ab244023e9c3330d22034c29c8187205e14a42aa87d2967700740978fba949b155c81748678a72444a3cec62f0d7d1cf68768eee8a2311ec351813b0e7a12dc0b8879d03761e4487c450b8906156c06d8097220d120e29c901d0d91108623e8a4c83df2a640f78a96855711f42408b5283df17e431982a483cf034c9648539030e155c93d839b238a40c41cc80271ffe399498580da82ff14f425540d387164c04963925b0716034a0bbc3110761034e1558ff902fe4b4c06992b506660cc4345869103ce164c195868b064e05dc50e8a25143223cc700869f03e2202c40987df0ffe1f14936857a82ef05dc94541e78a7a138441484ab024e0f2401b417786564bb42c9832b064e06541b3869f06fe219c43588fd1c3e202c40987df0ffe1f1424184210af614442bc81ef03ce142c0bb861b1ffa3ad422782d7017910862c9868b24d90aae1c584211ff205fc19582ab144a288c2748e608557034c2108ff902fe0cac9918e31055510860bf832b1ff24b0c95d817f01a61a440c3902f0a6614a42088543219a3fe419583310d1e1a2c342885308424854363927f253617ec9338b3b1016) (q (ReplayFast.packedGroup 6 0x235646a88e703e207ac4aa48e793ba07a44ab48d591d6239c0f688d49137045c0c645f38be63174653889b0be631746538c5e98bb17cc13c827b04de319a44dc27318b910e621c851725d121de084812e90db0de443648438d1a1a24522457d88da15f224ec47b09ca127241dc89b1d86226c45088431076433443b882728564334040808309e62dec86b90bf0a05210e421889b005600740948881107621c444b84131951210e42183d31115210e450860910852dee6568b7a9953021c04080831966337c6aa81a319513aee04080831d75337e0438081010632cc66f489b9136032405f942f0422082c872885721ca034a7c4c081010a3e22a17d42f1142210c304888aa85f17dc311942f075a19baa17c0c9017e0824a16c6230a7240da59dc5330056433459d542ba19a00ac00e812ea853189433354278c5a386a862c68b0d1e17aa6c3c081010a4312653c27504fa09ec6c34b75994e2dd2a12c52d0a513e2e04280831f15508e0cc81f4a8431234295541f806a00cc19a52258a7a4a92842c6a52109478616482cb244a3cba2aad1e11199107e20f85550a45507616480f70145506e34a8832a833158479051dd8d2a4772a0bc3fd181150564a1846d123d474620284da9c27384c8e85413832a3fa2a08c685005a021400e8081266a431c42b51ef8d2e47bc558540f8a3e38baa06c0eb01d23032a05cf290bd95026081814284ab085c1368254a80f0e044b451efa3de2b0a9fec9bd15b608cc51351dd857608fa5e1d1dd02ba059c9fe8bd3178650161a38360a7fb4ffc9fe540384662882a00c69715694ffe07c93f6a7fb47740b48b8727f71a8c1b253f7809638a28eec4e10d2e24048ee890327ee241a9fccf3326e54fde35d8fb2a7eb08142c353f3842e4fc61688252a7df02641654e25889638949b953ed88760f827f4c0e526e610bc7f453eb87fa307a9f4c21f27094f9e80d8ec8a7cb15a47d649478bfe251a5accb5909ea24a29f1c4ef09e625029f0c14f006209a271cc6bb0d7238e29efcda50ccd38e63378e390b194f7627989329cbb0fd472e45c98d421722840c5950c6617fc84053db812a0b2a7dcc6971f71482e1749122878b0f1428d842a8cef19dc90553d9869e053a2fac6930bea39fc174834d04c14f5e31582caa7ab18ac2db52cda59a00da9e9c6410c1e4d5e31186669b4b119c9ab4d8b891a4c9219ec24d0679318e34a83c1088618ac85845f39b1617cc6314d8b9b1609c41368d929b17362c13b8da4a7a314041f04d4d839607346a64d27839607140e68d26a75b03a413e8659275907de2ba81f6a79f016407482cf01794ee69dc82771e0d4d260229348a5b3015472651c789de4b62788c47d0b2616942098f109acb12048684a138d3e4352506cd65141a284a83ec10b021e14920ddc6bb037535960d18a1299db01f403d8d6499cf11648e34ce381be01ba66ec2e7052d32966528d9b1b9209ac6d84ca5994a09e41378da2994b36441398d8896eb2dd46474b7b992a338c0cc8cec96eb339c0cc8cdc942732bc0cb8ca4941b06746a84a0b94162dd45068a170bf2284a5b9c23315d5284683e866094172dcc5088a0b0bfe281a5bcca6b04662862508c5fb0c0a28425b9c6030c12182c5b94b7596f62de43008b7496f717f43038b7aa77300fc9dc53cd84fa01c29e5c03f1d4145268a4816b02be34e29e4c03b01194f1e0838140a78b496c0944fbd8a6a3ef29e1c10702f14f06857828ea77f117c28f8426a77b14149744f079e0e0c0a9ddc6c72435173e2e78692a77309dc03553b7876a11441f353b580763a8247bc08b11ed4ece0f08154994701f403d8ca2a763056464653af80fa0b3c14d8e90a75b0b3c18453ab81f2074c1084f7b81de3dea171c22505c609829d4c51500924e9e0628e28a5574aac0e981baa66304449984047808e04ba9d2c45d07860fe29d1cff707ce4e8600880171d294e7e1de92eea73b116c2278578a737189c16253998a5a155c29253978212054a9cac2eb04cd29260ef8154948f15142bd46dd9cb61b748b44a458c8217aa122c0571e8609124d2ca4b0bee269430186090c16291c5228a490c464c82809c53520254e4e2ce83f70be14e467e784dea71f1a342928529078e4bba9c6c45f08454e2e2a581790e361ed287fc65b21fe16929c4c49109b54e1e078844d1d2148c6918861aa70b015c62853838ac24aca96dc4e30fe24b6c72d53818b8a16f46ea51b585a246d29bfc1af031d3c3e02c8f0ea6fb00f4082819701ce4dee0bc93471d414de60e784b126554dce22883b507c9465608281c502f1457e2b981c91eb53dc608891d4911b073c7b848618a5e465219fc33f10f11a8e1c68360867f20948af86a30276223444e8e0710121d541c5886106520cfa9b7c0e900dd1b2e13686ca911b0cdc44180cf01820844446515fa2be0e3442d515f90b60e5c8af531d8dce3a828a0c6890d8a40ba63bc37910c122b669d914118ed213e42786a710f1213e3548883109e03040678211104a22361af806310d24c7442d484f8d4e21e4441884f0d321a9444686a910b622b427486b510121d541c58861067b0ca419e48ad849a20fa427c6a700ca018c45e936f109e34ac35488ad027620da427d36f109e20dc35388bd1106018c03084eb26e6313c69c937784ea4dd62038d3ca6e7) (ReplayFast.packedGroup 6 0x323c7278c931dc6323c1e180670b7a02e40e1883b05a22e5c8cd8c810396073463f8c9709a2146c28b93a502a2055400f83372602095c39c938f0f1a10b44ae519b8a3e325c0e78c7f2323464464650c3889e113464d90bb8d8e325a7d8c003001e3ec282ac07f08921bda7ecc11526013e6e21692149e3707940e381c518fe32048c28f709d7f2e5c35f463d889618f43f587711d9e1e0c1f3895d076610b4977463d85a6195c225863e87733b54646429d80220b4c32b80f10896017c3808f1b0ebe18f41da83b9002e0044078844b00be10d43bc87dd0c420a7475f837921553b8e7718f9b1f8e41527cdcf9b1f8f09cc13c8c8d190e3f0675b8c849f373b8c169865701e245ca771c5bb05a6195c225874b0ee218fa76acfcf190207147918c829c7738a4202801f191e20640a74cdf8ca6324a66dce370b09172e2e885ca999f02540e04cb3a03619aa470c8db11c213bc4714b5789e613d45ab4ca986f60dfc53a44c3941a336a25dc4c309761a4a632c4c9099e39fa62bcd7518ae058c6914c1d82c605a40b58cce97ab039c76a4ba991e6256c08f8a20974f14cc9854445a35623ea0ddc315088a319c18a83650376102460d41bb97522edc5d38bd300c206ec5e184ad23a62e9c5e98bc7096612c40ea8c15183a118c66f4ba983762ea25d3cba7088a0c542048c6697172e645c54ba783ca06ec18a8ba70d2e011c5ea4c2188ca3082630c6951e8130869b485e7006a0fe25eac6bb06ca431c60d858d19652f360e384b302892ea634b8046974f111418a8c66973b112c8cd4445862a0d9422244778ab63eb2222cb9d0562020422281bb0d2e0c5c187831508ee2e9c8638c03179a2f1c5d481d504212ea63288bd50ade056c01f86bb183203ac5d485851e26424c225806718292f562b7815b007e19442238f1318312f3604080631e8a074c89493e702a12ea602c8581183a11345d486e127952ea660e81cf020601f438487c7265645dc16a82d71f8e30546108465212d2e9e0d98b9a88ef2e9c35d858d0d2e06ec5ce92fb062a2f4c8638445174e15bc35d8317183216247818bc7038e0594073865127961b9c37587290f1a07d423b8195085a3fb25d3cb9d088a06ec34b83150ca22f4c07392fb218e05946598c1b18324f2c5d386eb0e121e345d4873718392ea634b85031e0612b47ec8bc6974f039c01f86e1174e306c0b593ca974f1e0c37080e70d2e140c750873702be30742608bc6973b0c545cf8b9d062e0c5414c880f032a1a5c1b2812d174e431a5cecb9d01d6189c222803f062e0c5414c8365173e2ea404686f10dca01bc13d826d183e2fcc5d5c61319512ea61b28697032a318409690c70346056c5e981d3178d2e9e0d1819d17a648445e64445a1860c542228b9e9747015c1f04445973a430c8f782af18ca1a54860844503760c5c18783150532194407586950d2e015c1f0842d21761fec37a836524ce431c3c6815b08e22f1c2238f449743037c85d4b9f86ca2e825cec31506ca30625cdc04d02612e6602886950d2e4a6a222c30f062a111407380df179e3b8c5cd444583761a5434b830f062a0a642228be517aa3b8c15780571f822e94632914f2175111618a90c30f620abc63286bb0d2a1a5c18a862700ae0f842228f9b0d2a015c121821d004e1a5c1578c6507c210b40dd8315053219447e08b9d235242ec5cb803d1d421bac3c6873708e24fb45d380b9173238ec282937c973b1a5434b8c6507c210b435d8315053206540de880f173e2e749f687870dca1ccc038827517522e8433183fd06ba2eac5d18819866e20629f6c6510e6e11c45d3844703ba337a94dc3bd27d947be18a87b0a1870c5415d87b09f831a5c0b28ff5218d3e6e1b28bd29aab0b6413a86f699bf1a5418b86271e5a3cbc04090c283770c541b28cdf037603ac60c41bb804a00ac6aa8f2d088e06ec0848bc702162f340e5807b19be1a548de8be1007e040435d86850d2e0c5c187831505323e6c5e9815f025a06f4158837718060e84323833718420b5c7604f9b888e1a5c328812d1f8208440ca8ba10ade023460c8f9b0de9355606b81bb021600cc00f802500561a5c84b8d5502593e960e58e411d6a1ca40a08fa502f1355635d86950d2e06f404f83e08377009401586850d060c5c18781bb023635540ed80da9aab500466f831506ca1a548de8be1183203ac8f741bba8020c541b290c7022206ec0e98d5483772f345e981bb032e235a6aac02500560c541b28d55183619fc18b929b0421500666f831506ca431c6aa8c1b004a00ac33f8317061e056c0b28bc717a63d140e99129253708242c08482a3df337c01f84470066007c34a86970ca23a84375878d229e11c26aac3151aaa12b45e190c786ca2eda6aac317061e0c5431384e10066007c012802b0d7635542c685852126075c22f90c69e2703ac23a8f131d411b2e1da86caa18f1a5434b820921d60f82659ccb31785355665991ee99bf007c18b831519bd32ce34b8cb309c613a455f4cb39966500266fce2918cd32ce2728ae2995b3b942384ca9a16a42cc1644ca788b6206a633c365170d319601a8023218d318634b812d04120d945e98165176d317e762915b18bb00541f2426f84de366c6d8826d18f109be62e827504de318262ecd8904f631a24eecfff2535239e137827518c9))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0464282d305ae322c1ca8c88a8df51a40a280e700ea3a7c0ed8c80828b4bec0a2546d8e261dbc1f44145818603541308021028a38a4a348c3e828b03541308021018638a406a814525f6099a0a2d08528da32642ea8c9b0bb6323c22c946f028a51c60f18c96a8df0354130821d190a32341ae8c3f191a09dc1d48c8a828b323c25a85b903860cdc0a2546d987e035413d8c85191a0d1428a536981aa098c9b48c8f04c20cdc2dc81c303c6325c22b854718fe12d40a2c1450e261dbc113546b8a9e1ee43b554699e3a057c842c1df18fd3c760ea8c82844f12d41f44075866e030c06a826105c608746448c8500fa0b5c1138075187d329e19b8260872b3a1c1ca908e8c73019c41d80db20d60ba416f8c89190e322c03e821b1e3a03a431c913292cf0b64223863e8d9f03ac787422783aa078c6418ca7192d04f61128c8900fa08746428c7f28ce0ba425a8c9703c608542dc8b970d9e089c648813d1925089e0638227078a4212367cc8518fe12d464b8215005a009c01080db08be324c648813d1c5230fa09ec3b500be00fc78f86d70ece04f43674753844a322410e8c85005a009ca3485e70ea6259c6475469895a00d4a32945b191d519e1128c89043a32142568035005a009c16b8c9b045238dc64b84b5191e179ca32c46507f108a616b8c9b059e322c3a98228a8c70b8c644546188be325aa2fc2dd2166099ca258c849e8b03f47a24dff80ca0d4434983bf022a37fc24b545d880a3262a23c3b507cd1f6e2258c928c1b1f6c30651db8806325278ec83b0b7e16f46478f1d19351c3e3af863e801b0034007870e9c93195c07882cd05d20b946438c891e3648446428ebd1c921d1a632c1c728911d4e03e85e7191e017c2ea8c9901ba031c06180c5017e319461f80f9289e324c6418c8b08961964167829b04f23a3c18281c90ea6325c3c69447173a3252632c5d51932037401f827b00de1b843748c650ea2322c167829b060a19646494c6599263194225844f191e179c64d4c6581fa320c64980dd018600fc2dc807d172e31946478341095a476c16b8c9b0bbe1794a2c8c7f28b712d485d545986a6055c976c11325d9476e02c881b0f8e31fc0e28c8106a64142632c0fd1906324c01f942b0b721b843758eaf0f1a319464385e70bb6326c64c865323b63a761fd8c9498cb086416a826d04a512ee74e806e845303ec61f80fd1906324c0629459190e08a4a2d8262845303ec61f8c9301fa320ca2c8c87018a12ec647822904c512ee07e8c8301f630fc0af81c700fa016464980dd100a12d49e58c970dc21f1c16b94428453037407d8c3f192603f46419459190e089c114803502be071c0638b9707f212ec2568c65192a4f2c64b85770dc21ecc2a7545b972e1124225844d1922323c64b8c652749516603e82d504da430c40d53b9829e31fa77ac2cf05364ee477a8284a86b12b425a94349eab073c0e681c918fe32047aa8c829bfb1d9497d8e091bfa323c2dc83e89c4311347105457889e324aa2ac373224a0b945cb86c528a742bc14b4fc786e64802477c0fb191610144778fc719313f067e08c8c91df03e46418c9301f6322c20284031932325432c81610aee23bc475866f0d7a1632996c7870f061c34996545190765102a27c06101f6036a7b8cfdb1ee15136328831ca89709b46468349190d417e1df905ea89332341a48c7ea88f070c0e381c518fe3204260811102a13c0e7818c94a88b195ca21c6c7193507860f08150a85f09ac10b82d1089603c42338461192e324403f942f1906072489985bf2883102c64c542f80fe112c02f942f0eda3b3c74c86fb04a2073c0e6833718fe3d54640542f876a50bca1ec3e70b7e32629f0c05f191603c413b803f00de1b843b28eaf27c2321c16882172356094464d833708ce118464b8c91213e4dcc0e781cd095a31fc8288c80a7c3322c0788277007e01bc375878d0dd21d443708765287a16e4a1f8c9b08ce118464b8c9126e612d463f835327c150fe645827701e20b4c32b90b5060a0a6c644543d888e03c478f8c9108c2326c32b829d853a11d2a1dc0f90cea30fc13b9439807e50aaa1bc3a9191950d60ab8c7e92cf38dc4b3543383aa4632a18c38d042150be9b984ad285e31fc79cc1d31e7150be259840d192950ae075806e9df33be4646540181e2196423a53ed881a32629f3c40919291d1e14d826b060918f678d8c8701e21dc43c187eb1d9e116423a829d0b721fe22a3c34919190a7622c88011e3e0fa414e8c910a8e18f464b428785ae0a1c3a3863aa617117c1e252fb868a323294dc3b5251f0ffc647516780fa459a939cc89209e3202908c26b23df32146498f1b8b8a116407886571dc632648d58c3f081a3cfc64a8c83173a1e1c76783e707d20ecc1da829d095e324464b845f1e3610928d5c0f105b209c4673495d8a3e393a31cc5bd04e63af439c875f0c7218644ae8c90a35319542de827305a2017410a800f002e001c10d8c8905ca0a4414b829906e60c14640874f1d9e1b9482b806f191e30fc8d48c9708b607348cd51a980ce118c0f1906b192603e4227928f038a320a31cc6550b7a0b4431c4e4b8caa16f4139919b00fa01ec0078c891902392c1b982e505320a4a8cdc2d100ba3a54747821504360a649398c889aab16f47d88d5492bb09cc28bcc931dc6) (ReplayFast.packedGroup 6 0x321c0888c8100f61b5c8cd471f8612326ca2b81111902071436b845519220a44015802500d6106c06d80dd028e321c02e807b015a04040198031017a3ad48b3947319111b5e3688c8f0612326c0a38c870b7a51aa368c30919360a44015802500d6106c06d80dd028e321c0888c81015a171422c86d688ab0c2464d829100560094035841b01b603740a38c870222320405684550da2323c2e286d78dae320c0e293a28daf0374369d3ff19ce30fa368c30919361154148802b004a01ac20d80db01ba051c643805d0222320408a8113015a00cc5cb86d107f216e435286930b9a326466f90df0c7e07143f58c830e663d1412991a919151b461848c9b08aa00ac012806b0836036c06e8147190e01740888c8100f6044c05684ad1caa325c0e6850928ee02f2184c29100560094035841b01b603740a38c8700ba0444640807b022a02b4080803300621b1c64b81cd0fb63244229909f017a1bfc3a58eb51d3244841b382971912459c74985b9066e193c1d0865107460c441848c8a852300ac20d8147190e390c64c908500560094035841b01b603740a38c8700ba0444640807b015a040401982911936171490884591916513c84b8c3f1906324c0e28c8d017a1b5c7ca8eb51f223242148c02b028e321c20d8e431932009403580db172e1b446448113022a172c01980310d861a4c148864f0b420c5c31385ad05951b4601981110226045420d802b004a01ac06d8b97028e321c7218c990b961b4c06e805d190201ec05681010d8e325c0e680bd1d6a4d1c3ed8c908837051c643805d0222320403d8113015a040422385470da232244ff841b191e50f49088c8b191a0ddc7ca441b93fe051c64385470da2322410d844700ba0444640807b015a0404231845d08ca325c6488c9b039a142430c87010e3e1ddc1b3841b253630fc1388c8d1f2a322a4ffc5470da232240888c81022a4d14647846308ba119464b852b1922326c284861913fd4d160a38c870a8e1b44644844700ba0444640807b015a04049a2943d9936119c2308c971922073405e8eb5268f0dac89053458436111c0888c81015a44ac2e2873922ce1dbc0e69345192e0ed48bcc45f19211b463688ed519191b462238147190e01740888c8100f602b45cb80bd1d6a1b44080803300620a5c148836702fa1414214862d22f14d1622383e68da30444640807b015a111c0a38c8700ba02f475a86d119361bec76781010062324414b83672242325c2318c8f0b8a511a368c1010062119c2308c970da23242784c42b1921390e035827304ea322ca278c3e8fb710ac21285310a491b4e3698c9708ae114c6478c9121465192369c6d30fb6323a369c4d128c9151e78e8c92828f151c0a345e98bc217a434946d1a2420d9c14b43b9972e02cc64d84590b7201ec1dc86d2828f00c413040ad815a0b34018826125f602b205ac1471c864dca059c5df268902b605682cd020200cc00f8025005600c40358c8705b20b4416a8c9b1916322464980b3212e513c6418c3f016a0d9c957837319020a448cf8f2d190a1b1c327803f04da325c36185750da2045424a8c7f0856057c6488f09268e4482368c5b9017602b45cb86930bba323c7f38f61192210b488640b5990e0b3416a8c8900620a5a059cc8705aa32241668031052e0b6464d84611922119464783b508ce325c01282d519120b4464580bb016a02cc0808033003e00ac1b392af06e63204890871d1d9e467c64282170da200fc61f840b287951de3dc8550a8e30ea41b14ed5868e3b52a35c3fd193146460e781cd18fe4644640546980d60542a2fc15118fd38860e48e2092cf16f416c827504a61ce43af8966a8a31864644544b85c2406c1c68322a64f09c49b751db810e38da8bac2ed00c201ac07d83a928a20c8c32380da9df3039c446c16b1d41206640c81c91df2320a40ccf1d08b2017c16b807d017a1f1c3808e410dc21dbc8ba88190b8a321c85991bf190a0cdc01f806f28be31fc25a8c5d1119206603e82d708b245d402f8f1d0dfe3a64380876f00d61b4c11383e918fe12b4a2f8c87103205528bac05f1e3a1c043b7806b0b721b4c11383e918fe12b40a88155065e0454a25905d237a32128adc2d7264d4196170864e9ee7456c1f241c380d60b34169944f191501ae6498f1d03aa320c0358c3f03be076c0f18c7f1902419464b9175038632540cd8f72838701ac61f81c30806323a8bac1c3191e05848ed4fa582c23252035c1d51906324c78e806b190e45d464c827503c6325c0ef81db28d231fc640906500e21b9c0cd8fa4a2eb070c842c3fd191d3c7607580ef22e9070e0e190848ea715d42a741c3838612d4a3841c38ea6324c0ea8c8303c6325c2ba844b038651ac1f4475399260754641844b01de201461f8753192a01ac64385bf27d91d4e78e8c93038603bc2bb81610ea651d638687271ef60e040fc475382c21d4a6aac27505b23552a39c2971f2310ac1b38f90a8df1af4337536981da03a48bacc8327fe30fa3a9c1c303be076c0f18c7f20ca45d464b406b83be01aa1cace410dce01c2035c0d500d6051697d826080d7030c0108e291e3a01ac63f407588ae089a035cc3f028a039c0af807519364da410e8c85007e01ac37087090386076c3a99065028101d661f815f01ce05140e1945700ea51bc0018005007e)) (q (ReplayFast.packedGroup 6 0xf146458547002e31fc0e78147191e12d405681011d8a057c9d89175187d0f1600b8c7f039e051c64784b5015a04049b483c5187e4ffc641841b19360fac762816127cd0fae018807d19120fac66e441ba6d2005c63f81cf028e323c25a80ad0b8a48441dc43eb82fa0dcc64043c5a6d2005c63f81cf028e323c25a817d190202b4019803104e20ee42e28c9b078a01f403f8c8919220b9c0c5c461052e062c21543c5802e31fc05681cf191a051c64784b502023b143a6815f07890ee67fb93a107d505f60be83b888334fb461f417d82fa326c00b8c7f00f6051c64780ad004a00ac03582e10a8e106406d944f01fa30fc6418c9302be112c71f90ba883305f464d801718fe072c03d8147191e016c056844708c2119c3808c91192e1dbc20d43b982fa326c00b8c7f039601ec0a38c8f00b602b4645936907721c043b7841908c2119c6488c9708370ed425a83e48833051c647801718fe05f464d8c8b0d8e325c25a9369039602b403d805b07721c043de80330aa214142848f08877305f464d8147191e115c85d417d84ae321c00b8c7f039601ec0a38c8f08b20ee416f8547028e323c22c8257190e005c63f81cb00f605f41dcc41b191505f600b8c7f04ae321c6468147191e11640e580ad00f6016c380876f0dfe1eec37c871b07721714080803300d60ea41d083670c7e05f43288505234230fc19180c7192610ac78f8c908773051c647845904ae321c2e2801718fe072c03d805b015a0cdc2a382598dfe1c0474c876f1efe096212bc03105d205120a3c3b9187e095c2dc8147066e005c63f80ad004a00ac20c8c87191a115405581cf038e072c09b8c971906320423183ab209e425c6448c8b043609c41298eaf0dc201c222ac1470832321c64683b9187e0c2412b85b9066e02b4019801f004a00ac0358b9708aa15cc64583a907421a94957845b04ea09b464c8c850b9a1a4c08c919e88b7051c05682570b720c241dc8c3f066e32342b98c8b0752324c78e916708b632222b9c3b9187e0c2412b85b9015a4da41388fb10ded116e8278c8100f61bda22ac2df05ca322c644936904e2459a20cc147066e00c483443b9802e31fc9ff8c83038e0c2412b8025005601ac1f9840511de324c64c80db1e3a0bb416f82e91936322c7258c868613430c6494257992600cc12b83f9002e31fc05680250056106464b84bf07fe30fc83d8309038e072c6418c81212e322ca2a8c8907fa30fc78e8c99279a196413e86e90ea245cc9d643098066095c1fc8419192e12fc00b83ff187e41ec78e84ad18fe02b40808141061241b47208c910dce0ee403885cf190d106678e803304ae0fe4256801718fe016c05681010a86073c2268309187e4ffc202840308aa320c64c8c950b163b1499687370ae6223c2ff88c4861300cc12b83f9095a005c63f80ad020210640a083091d8910660a3801718fe057c64683c59e96320a12bc147066e005c63f80ad020200c406c844708c611742328269192e32446498c9b190e073c03f8f1d04ae3b1463f8455187e41ec6aa84011931095e00b8c7f08c6095c64b4147802e31fc0568101028e111c231845d192e324464981cf00fe3c743a6825789623a720a3c01704ae390437383ff187e175c64381471916116c9b493cd28d50ee600b8031089e113464d8c9708320cbc4ae83c50235051e01883b905ba051a2ebc3ff187e095c72086e70e223a6405685170bae322c05783b88baf02b414885cf84ea51aa148c29100dd145e13893270523001c1284257802e31fc28b80b9039e071c0e583b9192e320c6408c8b27fe045c08c8c3f0522321c13885cf04ae324a2e7c01718fe040425684bf20f6050a12bc3b9191602b40198b9707f216e42ee825719361ce432b870e85230ba41484517802e31fc080813f08aa30fc22dc3fb20f511569ff84031f4a320a1dcc2df002e31fc0568101004a00ac03580db289e037407e8c3f1906057c0e3813f1d820c26720800326390a46015802500d6036c00b8c7f00622e5c0e781c70396325c6418c811c0a045c2f48262828f515c64d85e704c5005e0a3801705da326a00bc147002e0b7c6454017828e036408a8113006600c45cb8017190e0a4464785e907f205341324291802e321c9b48291187e00c40898115061232340888c8102260454056803106920ee41324309972e09f464c8c8d069209942ec85ce8523051c0628f96802f005c138921104e630fca2e8c8e802f4da418481470222320403d80ad0522325c22d8017187e106c64784550b7a517222ad36922ce0b94644441ba6d217148b191ee802f0c2402e8111190201ec05686fb1d9e1bfc74c806b0836323c2e2912b1482005c19b83eb095a055220dc3091aaa51aa148d45700ba4da418481470222320403d8115022602b401986ff1d324da406c80c500d60b947258c891932086c71d912b187e0a446474309828e036406281111902045408980ad0066009401580ab017207340e28c97190638dc9ff909705d2326c61f8c8b190e09c41488ce7191d0a460358b970c72134464c85d707f1051e0888c81022a044c019802b172e051c643841b05220c2464d845519221b44647871f19063d1464586d7039a325c26883f90a2e175c64c46d780560094035841b01b61c7c64186750612326c7a28c8b0cae113c14880dd028e) (q (ReplayFast.packedGroup 6 0x18648bc434b8696321c0688c99286e106464d85c50976323a2a3c5711f3a50aa25dc0d128d510663319030846f09b410b803f285608dc39786e8869716e412c40d181a216e42e680d1107601ac2de85bf1936323c113c2e11e2903460e18c3f044e0194643827501a2211a12ac255068700fc25d40d1991a089c03380650bee17bc06886c70752440419142279076070c61f800d172e089c13a827b190e32146468e87043a0d2c1a1905e844f106464d883b00d6089c2a38c86844f154420c883b0bee01ac79483f3191e4314649883b001a2e5c78e8227190a3a1c10e86ad20bd173e3b786eb285515462a885cd84b2321a2b9ce7f04c5089e0e18c3f007e111c006806b1fce01bc64886e108be1d9464b83e9044e5124a1a45518832326c41d806b0a8f151c16f80da8a8f0b640e18c3f088e151c3668c8f08c611746498c971922194c82a8967039a086c6408c8906e6423c10b8c84883320ec0e18c3f00d60b8464980db1e3a11942308c8f19223c7c3b68e990c9610647f3803f190a42cc6438ebd0a2f322422dd08f06e60dbc8cf4419838630fc13a827b190e42cc64241c3a7ee15440e18c9b08b6321c2f285df0816326407d8c8b1926145c647844b0b7201ac5cb857318fe1064a0087871d9e0fa425694588ae7116c643840b193203ec6458c930a2e323c22580dd0aa216e402f93ff1906018400681c70ae650043c387831d9e0f9c1f48011076a1f1c648804b28ce31422b9c1c31936324c9ff8c830aea42ea22dc517191e102c64c8c93089603ec64580dd018e03142a885b910764ffc6418e4305a215cc22d45518a2e323c2058c9910764ffc6418551190e16fc9fb80c5018e037407d8e431916324c22d82d1089615ce20c8d53274515460e18c9b27fe320c1759395216a4b1c8548c65191200846428e2900fa145c647805f0816326406e80fb1916324c167829b04f2112c96045178a2e0a444778c7e8a2f070c64d84650816326441d806100d60bb406d41c3881632640e185bb251d106e14d83048387324c9f38517111e0ffc647840b1932194c78e845900be20ec9ff8c83173a1e1c3c68ecf07ce0fa41da84ad095e12cc6488c9718fe106c22f81c30e01145e1ff8c8f081632647718c8b01f6194c78e84590c6220ec9ff8c8300d617bc7948409192a2e743c38ecf07ce0fa41da84af28c2324222dc2d1089616fca0087871d9e1ccc7c0424b8896071c0b084b30496004462f424b82c2092a22ac46105c2513a215c00d28d1106e641806b0392071464b8c8108be3dc428f856c88334ffc641800d0aea15dc7818c96852332340068e968497071c2598f72828f323c6438147190a106464d91ab1dc6510461f414785a2017c78e8447001a01ac78d8c9b08c2119c6488c9700fe0ed40a393a30dfe1f1c37d85bf1d321b847678c9907ca50d42578337085632520a3c00d00d607240e78c8318fe4ffc0a38c3f26e61db43b78e990dd6092c148441985de0364035942f27c230fa1f5cc9b08c232442338c97076a01fc02f8f1d088e0034035822519120b3c1f586fb1d9e0f94a1a84b528910fae1428f548773322c32c936908ca117464d8c9104c608741128c85191209e43a04285839e512212cd2fb237d095e13882d126d2003403586e50e6601c428b907b04970cdc0a74185a80251aa0bed0991901051e006806b1f09051616e8144815b072484f40178e4e1b9477c400d8066051c647817d19020034223845708a2106c64b400d802e326c00690ba802f151c0c28147191e005c63f801f04b2322c64980ad190620147298c3e815b0a14125800d192e009412c8c8b030a095c64380ad028e323c2e2802b27fe424c1d680fd187e117c9978323214e09b464886510eda32143dd82af28a218ea142c147191e095c64385c50a8e061400b8c7f015a0ee40e386d3190509660a38c8f04ae321c2e28547030a005c63f80ad24220ee40e38c8327fe30fc8d58c928497095c6438147191e0bb464d85c505be322c7248c92830b151c0a38c8f002e31fc2598c95095a095c643800d192e05f464080250056092c0e38c8327fe16043638c3f1936061464991ab1916424c1d69128830b160406280d91c5e0e3c0c291f88497095c6438147191e092c16f82e505da322c6448c9b00fa086c2e292112265092e1f5801718fe095c6438259191a04ec19b8147191e12cc64a800d192e05f4640805b015a01ac37d87010df21b943af8ed108aa116c125841919161b1c1d48c9b209e0e846448367050a18fc14c944c883309c4139841888b7095c643817d1902005c63f805b015a00c48b38e951912085c1b9904d209e3214847829907463a446454455849a16fc038841884b3003464b8259288510ae148840d187d096612b8c87028e323c00b8c7f00b602b42e2825907d7003464b817d190200cc03f8c9108be0faa20dcc9107d7147c21543c588be503a006c031001a321c1748ca7001a321c00b8c7f039e051c64784b502fa320405681010a8e1d3403e818b9f8e3222006c3c5028e323c0c58c9b0b8a005c63f81cf096a02b40808547001a1d321e2c3c519160cdca388c8c83170f14645801718fe073c0a38c8f096a05f464080ad020201ac170854703161d341f5833719060eb407e83a1030608220c5c17d190200cc018807d00fe32240c58c9087d7) (ReplayFast.packedGroup 6 0x2e5c757800f0f8e09640e582511d26320410a8c89213241340d682b70d7d003e03e807b001e3224640917d04a102c60c2829118fe02e406e81c3187e0d2c64580b107460f1437386e907721ca43a88c830606071c1c18bd4878b061417343b987563232058c34b191606141488c7f0172070c61f80130162073c0e38c97190619d417386e11d5e0ee464791ab28850ee605c829118fe071c64181cf192e072c6408185018e030405f800d172e381402b83bb006e085471e8253099e16e47b642e7817203740e18071187d02c60c282e70171004e1488c7f017203740e18c3f00fa01ec0588c89190245f4009434b830a0a4463f80b901ba070c61f80fd1906071c0098c8d066e0ea4185807d00f649ca185c29118fe02e407e8c83038e0b9e06e81c3187e01647464185852231fc05c80dd018e031405f81c3187e01641388e4304da322c64c8c8501fa324c641815f038e06143e386fb0dc23b3c1738009000a3b04126880121090b9e05c80dd03863a8461f42db843a02e414ec0c504c109a62c083c484af02e406e806e8483087482f418580fa46646444147817203740e18c3f00b2324c7bb8003285502e60a38c8f053a02e42319191192d02e614e8c93028e323c0338241190e02e40e18c3f00d609a463f81cb039e071c6408c97190641ac0418e371912326c32b818504b241ec40e85811e6906160a38c8f038630fc05c8241190e09c414e826918fe01ac0e58c810106019c0e78c971c6e326c649865720d632240c282d126d2095c37086e91d5e1d4475e83050e8e16e414c8c851d0a0fe2134c1850855095e0e18c3f01720904643827126d201c20c2c29d04d2051c6478067038630fc05c8241190e09c4035818518fe072c0e78c81192e020c71b8c9b0c7251aa0c2cc9304d2051c6478241190e02e40e18c3f098a134464a8c970ae2095c3c38184853b0b6c644808504d2051c64780670172090464382d1038630fc138936900b201ac14e86fb00fe324422e80db05ce326c18585b91f610c2e0a38c8f0482321c1fe888f0b7a326216dc2690172090464382d1038630fc9b4805900fa1bec14ec1c3187e02e41208c87028e323c1fd8256850b071c6414269992609a464b8147191e019c22784491936476c6484269889a324a12cc337001a01ac09b93b88273003403584ad0272517a0a3cc9307c602e41208c8705a2070c61f827126d201ac8d581470896326c12c8c89010a0b9c06d806318fe09a440f80590f8e1bec7878f770dc21ccc00380710276094212cc241190e070c61f80b904e246ac64d83e3028e0bb412c826918fe3e840418c81039a42ea134c1cf217509661208c87043601f422581c3187e02e4168827126d20164006806b0f8e1bec7bb86e10e6612b403882510276517a120c2e91926019405c82ef038630fc0358241193220ec13e80db04b20ee46478ee319360fac233846104d2325c6488337050a512425a80b526e600142e74259993209641f98c8e84b316e422381c3187e02e432c827d26d201ac7718c9b08ce118464b8c911e3e1db476787510f0e500439b856f190608441d193ad0616322414c8e5e848302e40e18c3f07fa323c22582590b72175464d82d30cae0a741208277190a18f431f4241a6d2070c61f942b0072002401f8801190a1db42d9821d0ea2090414c8304853b195c22581c3187e4da437086eb0eca1e3414e425987fa323c05c82ef038630fc03590a9190a00fc13b942b0dd21d44a1f826307d6440a068c2cf083502e664580d1193210e405c8c870bb6096205ccc93191610e4033806b097602e4227844919363244170808701b502e605c82db19120b5403e81c3187e32346498f1d19160d2c02c86fb0e664dc488c40b989760b6c644821b191a322c21c80670696034464c806b01720b7c1d480db08320c8c18d80871936194414c8c91050f186414344bb85b6322410d82d5038630fc6468c931e3a322c21c834b00b20364223846308ba119464b8c91193612ec76a81cf18fd12ee30c807d0e021bfc3af87450c76456c3288299063d0b6e0e18c3f097632341368c8519160ea416d44bb99263c74645843900ce0d2c0358c8d0aa23cbc25d844708c611742328c85192e324464d821700fe44b416c8e990b9a3a522a8cc8d19263c74645843900ce0d2c0688c99038630fc02c806b191201f416a8ebd1d320b7c2a880db088e118c37f8c970b9b3b5488e8c7e8aa3322404388491922174c64d8619109512ee64580d12332326221cc4bb191e034464c81c3187e01ac6498439191202147948c87286e15443318c9b05b217648cc826d190910e6a1b84391922323c64984bb01a2326403585cd190e0b747a491028b9b0d2c0e18c3f1e3e1d9c76880d11932086c20c8c9b22b60b7c7824439887250dc16f83228aa301ac8b08f2e887312ec03580871e52321c6498c8f01a232640e18c3f0cc6326c16c85d904da321421c83151ed60c4221cc0d11932198c64d8c930cca2e5c35f81c3187e0b642ec826d190a0b6c64488190872325a16dc2db227912ee647834b01a2326406c85510d7a1734a1b84190646326c649865109762eac64344bb8532111c0e18c3f05b217641368c85055e322440c821b097517660e18c3f1e3a339a2ebc2e31d0e0b222e6d437265d154606c8ebf286e463a25dc287192e)))) (q (q (ReplayFast.packedGroup 6 0x4b9c8848973023e21bc24e47bb95ea0a542c285350a7214b455d897315aa4404576869b1cfa24323a6c30113851d2e29b8588852b1d3414a866b1126225c2ae855b06221faa14ac74b100a138457a85590c822b243dd8aed052a2aea3a5caf50a6a2aec2ac8ac909ca19045768295a5260a543a54805900a15645644805912e224c2c681d715ea1a743dd8abb0aae406c56a8203121a39f44b947eb9e5a49523ddc5350d2e1dde3a686be8edb026420e474d8c4e28b43a6875f87163bb23a6c62724a91d2e2ac887515911d16516837b07062a1406989728e831aac26d45638ac62e9a397c59f052d1c8608983348e3f4f7c33747118b2e4552387c4db02123992174c2e904cd1bfe300930c8df30d6417485728def35b4695815f18d11b5e1808dc88da70ca43ff46d18fee1f5c2e446cd847e090c3138efe8ceb1304998463d88f61a7485c463b8896201231cc1c703e918660b38f7a8bd305949be45dd89824eca2ecc32f065a217a2e7c5d527291736352855b0aa3192c3644517818a49f225dc9711572047c4854017802e457a229c45320e5083e029804f037d032605f80c9041d063e085818e83a3042c0e8818e887303d4215c04d0145106e2309126883319fc71343f986e644921f5c46d0cb50f161e28db51b3e09b463e43c591ce31b413d8d8c8773189c18a866e803b1a7c1dc801d0d3a1a7c7648b09072e0e34594837916690d2e1fa9138803b0d2c00e869f07732c4c1cb8b2b071a0de459c43558c5a0b2a00ec699003a4c4c2ac83f509fe135c26a81df0922053a00ec64d0c9619041aa83c50ab2442c1cb83a307ea13fc81a84d720f20d4c74b83b91f420c8c00e88bb105e211471484f326350ee605f910907710f16326864b06aa1a741cb837916510d5634e869f06aa2c241c68b3486ab1a7c2ac83c5071a22d4459910906a90f162ac83c486ab15641aa83c5914a228c57e84ff26b6162a1aac397071a0d5458f43b9870226121aac37d130d0d2e34d869f162a0e341cb8b3d06f22cb2185c033004604a2184c11f12d90b9e55e811f12e90b6e55982b7823e25aa157ca5b14a611b45254285a3120a1427984f516950a6e9408b588523021c22f909080d701ac6608cb7053632f2142d18916d646242788b5284a309444a1892d09c624e212cc1dd2611095e9a8825719a205a4627425782c605746234251849e1e7c492424f89de2482114c5f90b2243fa112d14918ad070e2728e5a835b0dec53f418b9e7a19ba0c2c62d01a505f631690ea828f0bb484a4145825a450a09ec0f7009e029470d8ed2827310ec92c40d182164dfa05ccd1f03323272058c44d01ca10bc28481790e423ad43bb86f3082a0024047406b80d636e41518d9280d70a9c14f8d8e802703bc7d1400f80a23142006c00d066e04e4643829118fe003c05c80131d0e321411494628027070c0688012801b070c06880b901fe04e4643800f052231fc05c800d191208a4642821d0289003609c8c8701620a4463f81c3187e0344641815f01720374006806b044a04f46408e9f007200fc64282af047904f61b99099209a1d6c2998cce827332341488c7f038630fc0688c8302be02e406e8139190a00fc00782d119160ea416a8c8901620034035835b066e3a7c6408373213244bc3ad4139801e0b4464582d50a2d02c600780b9018e031405f81c3187e02c464382d105b20b54721826d1916326c6448c99190a32341d48663055e0c72058c00f017602c2068c00f017203f464582cf19120b4c64d82d1190e02ec1488c7f01a2323c09c86e128b637f209cc0b901fa322c00782d1190e50ec7e040d1801e0b3c64482d319360b4464392fb1c11004e07f80b8801f0c240078c87002602c697d829118fe02e406e80c5038630fc13082671d12321413b827b1916326407e85db1926320c647813d1009004e0078c87052231fc0e18c3f0026057c6468c83068a3c8a009c29118fe02c414280b105ce1ba43a8829118fe073c64b81cb1902003c64380130616322c05c867502720d341aa8147190a062c05c80dd288a03420a3c0b9018202fc0068b97048104e605c80b105ce1b8439f829118fe072c640800f190e004c1858c8b01ba03140e18c3f001a01ac0a38c8902723f020a3d0990402413a09cc2191de902c60078c8700260a4463f80b901ba070c61f80591d72001401f8ec1190a0cdc16d401380fa01ec6448fc71901003e1488c7f0172037406281c3187e003403581850162321410b81390dc21b9c39f8eaf0e52094419b8c8d001e0d2c6458ef51912004c1d183ab1906071c5ea881b032a01ec0be4013838630fc03580b1190a085c05c80dd018a061409c86e11d5e094419b800f0e7e0d2c6458ef51912094c1488c7f0026413c12781cb1901003e1488c7f0162321410b818502721b847578251191a02e406e81c3187e01640af825919061f1c1d5800e827302c464281c3187e00fc0c282568163061405c80c1001a02c40d686e1028e1ce4399876f027201f403f8c8927d2324209cc1c3187e02e41488c7f02be320c33a907b01ba016437d813907f6323c7ba942a828f061405c829118fe070c61f80b102be320c33a81ad0dc20adc83d825104b204ec0a383fb191d0ade0e18c3f000e50aa0d6c1c3187e0a4463f80b1191a057c64183ab030a02e406e8059001a) (ReplayFast.packedGroup 6 0x32f6024821d00c202fc6534cb7a0ba090a653c85f0485326e64d8c9e994712cc05a4c9f80923d0264dc3ff234532661a493a8864303f41d68320992f16340eb8584992b1a6c8404c93809e090a5b8c37d12ed2db67018b7116da138c5b0439582c60e540a04c91839e4e1a5a4c4e51691323e032803704c6098424a905c816711849638427092a02ca646c461084921fe042887e991701ec7654c898962207a056c44901de02b47864c8783b60dc444d4c85a41a40149624c838312292a640c05b00ba34b263fc04b07c10b9e173890e98fb3704666829f1b9d31b60dc912f0325319603e82cf0df5317e5768f3126e5316630a898898af1a2c34785ec98ab11842134c4188da198261fc4ef1ced2f5627e812c932f184463849958bee182c3018997264226525e6c5950b912eae0b08c40974f02041614b9d8066008c0984b97829a046a4c4d33f10bd25564aa860b1311241606592c90d5e3ac216dc2db12092dae07a820896b324444bb811f157d2d5608d919296a70c8c1614b4b99de316c6944b3d8d1e1be259cc32f10bd200e6b08d4f1aba34744018c54966b2dc42788b60965f2cbc1bc8b40965b1a2c342869128a52cae089815296531a3c345834d0bd925a653d837d12d1224e0e288928bd307142f4424f89ea093a125c0ef04952c7e0b08bcc962b03bc5ce4b1380fa4f3a584c0e92799259e01889668f3b168c3ce41e78b46079a57ec27121392bb62289158883314dc20c4455810e115220fc52d083d2b9e0408f2a95bf037c9da4ad5862a4e6a564c03b19c52aee3559392955705749bc4a85832e4652537c6271a49294e29b9110949714bc8114439836610e20e8c1a903a1290635393e4945b01e4651419383b2064a4ffc06126c9261e3139328930b14e480e4973865e4bda4b3c01f16a924360ae8c5891df0cb494b48b581ea3fb2459c0f52305096628f8258912f014c73c489381c2508a442c0550251207e0e593c6827b0aec09e481b8a6e1632402c29f27911fae01f827b28551dde2a6874d8f661c8a3a2c5910bf613943cb436d89de19da14acaf50e9a2bcc14a836d0c46493a1b6c74d15e60a542fb8af526424a5214ac29515be0db454c8af50e8a2b2427487eb0d3a1ac440987c5148e2b543a68af3240a0de430f8a850a8606248e247458e9a2bcc35393e515ea0a5456f836d1532224c44b8777157613bc3a283790c4e2a141cd8f2d124219bc45a8ae68eef0db490286970e9a2bcc29e87768fd70db454c82950fd62b7a1d2c3a5243d1d3657a829515be201455d84ef06da2a643a6829515be207c57a8805157613bc2368aab07a62b9c40cd2270d6d201657a8819121a2bd414a8adf06da2a640f884f50d6e204c3e2857d07a22aaa3f5c1f112191eee3138fb886db0db457a450fa8a60b0a1b6c90d07160a5456f836d159213a48b488090eaa2a141b68ac9071a143a1b6c29515be0db43dd8af48af31a9c93b84d5071e4c121b6c8b30af22bd44028af50af21fac4b9829506da2b543a2829515be18b47dc924715750db657a87eb12e615e429f88b315e60a54449889725a612342af85610a4a2a149aa838d02e229bc442832910161d741b688ef0e891a8610083b08af32aac2bc8af4867b1a8419e4579852a2b7c4598af308da259c40888130db61f142bc854311662bcc14a8adf0d4e1b24318881b07d5259e459881b0d6d221634f88848fd706543f5495d84c642cc2cd85b6924b0c64490c6230c2a19ba477c28120b5239e76e9168918b087c66e48bb8aca3eb2459c29515be2bd43dd88b28d9b189c18a86cd1a4922ce14a874511662b9c1dc88b595ea17dc3098aed208216446a348b3852a1d14452c6150771066e778819b148d070e34e84ef0385228e7b6840e900b20145794885900a1ac23ddc4f512191d7e0f884f10af519ee12e822e852b0a5457a450f94de0cee1948e72852b1eec19d85430aae2b542ac8ac909021a7414a875f10361acc40587ab0a1e05c44428abb0a6a156c33d842715561574449889711462a641bc8a85072e29bc45281bd037e160439a8c9f1219229604a839901b5228e10281bd012a4d523afca2d0ebe4952442c33b0ab22b2443ac69d09ca070e35a880b0f22070a33dc33b0ab22b2434e829515e619ec34b869515762b9c27286050ced19ee29b86bf0cf618a43168ae7145a1e74776486f8c5a3ee242ad07f0d65212e29c8e6a909311f473b850f108f047498848458d560fd442a482f87ea1aac24284d4903f206457a481d8a724fd2402c60507a62b9a3a6d2f5138519ee4b983830d7e18b4516433b900a138419d85350a7214b455d897315aa243408f8e770f22202c27f8af51c0e2b2219dcaf5100a1d342c4880509c212b4486881d26be19ec40486310eaa1e6c36490fb0d522bb419d8a6e903b0a5440dcaf31033182c4e1467b900a140455d829515e613849af881110261b6c38a865d0cf607941c6820514de25cc09d811f02d91d3627f8ac88cf71d3454c433b95921a7c19b813b14920cec739867b065212e454285c507160d7c69f4805900a1612152c4ed0549201629c87ba8fd70e2c8f247bba466479214ac29515ea44043dd8aed0d7a188c44291130b0a2b9c55d8ac909c217ec2c887979cb61e5c2d247bb8f76101c14a87bb09fe2b24486850115762bd444988971dee)) (q (ReplayFast.packedGroup 6 0x21a40318061023a047c8a1820510790ce62b7886900c60184012801b0672342c64f88ac88ff21a469983ad1b85019e033806500c601846958da718d236bc09b815b0673115c23f4225906e089459688351426202434f833700ce0194031882d193a32844158c5108f634e46d68dd30672208425a86d51bc2163c9dd4ca18a6a163264ec06500c2327462883d5194244dc89d4ca1875a21a264ec86900ca01841d6931a906f20dc112c8690036018c0308257004a32741124ad59eba2b52628cc51105a13944154c9f840a04aa64ec2050251323e2738e5a8053323c014801b23ae40f49e84c9b9d5e1b849934c7788960f9224fc5ff18ed11fe73b854b0f6e3b3c1f2847f093d32663158fb890d30d944344c8f80ce01842074c778d3631da63ec633052931de319885486ab027c1aa4c6b81563a82434c869104921e60e481f490d321a4012801b18d612640979153113a31dc03180610036009424c812f04ae13fc2708e0110161e4472d887898d721cc44e886900c631ac8ab8c77054a21e263bcc77072e216a635c4fd0a020cfa628c4f309da22e25bdc4a924cd2db65b68d9496eb0194030913a96db17146ce4b558b22485a59cc5350b09196e319865a965b156483c485d8a6a217258fc201221d226644c8a2894b71a4c1ba93c093ef1a3c34586910be24be486249e185ca2cb24cac11925ad0aa637f82a90cb9127608f849c9323166c10e85b6931f13bc510495788c6078c57348e1885e1fea40bc1e321f5201e35c86668daf020c907463f8d76161230cccc7034635e2239c1b901a61d6a0c5c18b08e5146e28d845f264902b62ba80ac88b3182c36b42fb88b20fa2128c44f05a6195c31f415d8d5e136c635869102b9093e17d830114b50906224842f08de062e772809082bb45ac9664143850a0942083c69301db125424980368173379432b8dc6816b1a345aa40b38092318410e8061081603b441d93a91c52031485486ad049e090440380b52752012471480c521521ab420580ed10763184030821d049e0ffc12081011d463cfc08389e11d6e3d042d791a3163e02cc3638d231a3e34d464e8d3b0172071405840b5809238a406290a9043a050c20580491c52031485483ff081203b4030821d10764ea412786ad13ee041c630824102020cdc7518f3f0bd61a4c94180b30916046424a8c9f1d6e1b1c0ae86190169057609a81c71a4e073c6ad40b588121b1c2c58ea3037216e479e83ff016a05740c58dcb1b9a205c6e8418b850a238205acb7b016a2dd20aec4090b6a3a8c0dc858b02ba26644ca895682bb10242c58659081616d475181b90316263c4c88b6d0a8a378205ac15d016927de9d480491c52031485486ad1076318410e80610482201e92d81438b2e090a05ac1430966058405a8ce882bb05740a146198892112c6878cc91bd635ec0d186191dd2201a127c32f194d050e666813e8237139427789f6820f0ffc20480ed0286041c0248f3f1d4620ec4f08b39020606e471480dd27521ab419b8c6100c23adc1a6824102361a3424584910bd602cc1278d571b0635f46c081cb1945093e0e3880702b21c343938cab1bba238c12781f496733adc69b49e180924ea43568c61043a01841a88241022a32da083cf3f1d4606e49d48337043a01240308ce119d600340cc810719a632646834107838a344468b8135020e12cc0b080b511ba34543a0849118a1179650b89ad05fe27820a1c3ff0092318410e8061275238a406290a90286177c58f82428287468c64f40ed81da050c6a48c991bbd050e024821d0486050c1758515043a4b1c2ef85b90bca3cf466583ff197a03b463e844b0092318403083cb07a6326c0428b3910be4a0c6478b1f1bfe335c6a28d311a42511c07887670dde338c65082b52691338e020819d20e9326e64d804919bf02fc7144c9b8796050c1758515043a4b1c2ef8f3d19960ffc0768c7d00923184030885f1fb24b1c2ef85b90896017c6a28d311a5e2c7c03f944701e20b3c6908ecf0df61b1c6a64143809208749d48c9b0285332e10e80490166332c13080d9048633061de8cc099970ef410e80491936098c06c824319830f4c21240b3877a0124030821d18a2021c63082eb0a2a4b2405983d3193d31f66a08c991ba91c4e227865708e903b69d48cbd08120ffc0248c61043a018419b80ed1a3237d46f6815d09665024121871307960f4c3b793731be2021c6288b390166468c8e7826281db087402480ed02874e9c13140ed81da102403085b904be31f422581430e261dbc660807507d212cc6c28df901f20a420a1c33701da32f42048f3f19de3614081815d0966050a63ec0ed07fe3cfc6bf4b1f8796020c42f8119260103b665e840907fe01246308061038e03b4744833718fa42d42dc8c9b0bbe2c7c40387130e1a1dbc3938cdf1bde18640ca81a319960ad43984cdf8b7202142258cc100ea0fa41de84b326024c2c6fc4b1f9a36344c2258b1f199b12cca364c7d9e7a3b6c0248c9f0b6a31f47144cc18896330263ec0f3058d03b60e38cbd08120ffc10e8d191bea37b40ac8103096631f41718e8704c237046e782cd05d601f40768ec508b237da63eccbd1a320cdc79e8ea3199a3f8414c8e5f18f932f69d48cbd021e0cbc10e80491c52031465b90a8997b012465e8e2899830fa4a2384b31be5) (q (ReplayFast.packedGroup 6 0x214e1e488bc80170e5c00545e1907617dc31388690cdd002e2f0800b10a627543018b2e90a717ec30489c08bc30e142f0471f803e02922f0c5f7208e002c1dc856c8bbf13f41f88a4c8adb078c304860315c906060fd8533030222ba2b1c48d0ac5146e14d86030bf62d5c4764351a5663f54a1041e393620dec4cf400b871a411c32090470016177c34b883b0bee0d4433681e305be463442e9321072e189c997856d11de146a2efc3650c82121427e927707ea1d042fb83531a89146e8f68aba82bb27a427489ec8017411c2fb871f10a60d340ae85df0a06050c4298351208e17dc2f0825d04be1ab441d83651836377434981e30c820e5ca1488430ada19b46f291250a36255c083887d2402359c6ec8cc5007235d46dd81990015177e1fa86ad208e17dc52283511076214c12f90470bee177c336859d07ea078ca278ae710d24c84a0c839728521af488b884d044a4162429c35102ba1ab482385f7189e078c3209321165250a42b685ed0d7a4e3c998885298af0e7406d4c4f8bee411c1fa86410bdd17862f085df081e44d4729866c8e3f036406386432049123e35c866e86a34404823415da08e190482385f70cce189c336932f1d4a201c8f486ad10760d4412f8ae7231a513c0ae85eb0b3a445c247415da08e17dc33388070c4e19b4752835104be46349978ae702ba1ab41f785e116521c7a55dc9b30c122a5238fc693067238d4247cfdb20b10d4682385f70cce189c1b2866d265e201c0ae86ad1076315c1ac82df019e4cc47d080f7219641620aec83b0bee0fd427f840f189e44d438f8c7f109a00d455d848f02ba0d446594c93858a324c1634d4d8d1a13242f54d4983763a926a3c62523ae03dc20e4d458bde315c8ce4d4180aa12aa69fd1a528de161238fc83b0bee18948e6871f103534de3218d3587e617ba699c3c9006d2da623382e101b525066998b6909da2502699c4f509d224da455c553115534c627684e5124d34be12e934091df1a5c24388ef07ae0f441e48967006d277e326864b01b527564ea837913bd34b608483589a5325cc9914d27891e32ca692c0f71d9902e605c8ddc9a430d846f14d1d89c2212a68cc4811f5d320e1638e3d192509fe13f91c08fd30a0c3f4482b8f76034a3eec4e910551b562ad86d48f93155c641461d8f921f7430e4d17890a32ca290c535090e40e49cc85570a4132de3528cb70d25344e0ea8fb49a23074c0aa4d0f818e035c1044cef8ad2036a675c53d207212ac245822481ff03fc5964ce990ae2cb22a8c6a70ad21542112c225037d339e35183b099c7156c2ae88ad871e22b2670c3611d990e961d2866099b70b141648cd381ee0c8a666ce3d2445332e7e792aa99932904596487f8a721f4a053c0f7014d006e00d887e8daf006c36b415d80360572083c01b020d03b600d80ec816b006c05a48978036225a62cc01b18b1241600d89049313006c4c4471f80361c7a2ecc01b0bb10a4600d8290997b006c8844cb78036464a659c01b2519003e00d800e9957006c9c24ca78036512a0a3c01b028d328e00d8cda9943006c6594c9f80364c0264ec01b204d314600d922c989f006c71c4b7580364d82596c01b26a9261600d935a91cf006c80d48cf80363692464c01b119d0e1e00d8386917b006c93f44838036120a45cc01b259122b600d90f882ef006c0bb489d80364aba42fc01b10bd221e00d88c89107006c797487d8036424a439c01b212d21a600d8f2c90b7006c7f9484f8036406241fc01b130920f600d8e368623006c18840db8036036a01bc01b006d20de31393208fab1f542e448358fbe1f52416c01b0aae4504241482b8a8a239a414c1f10af91f4e00d87d2904b389c3ce48218aae4e647fc85268edb0d1c52446739f92149a338c28105de22421b6c36d0ce219cc87885a48e2b13cc40c46d5803643a4312855d1e5a19ac3b6901a8d433aac1634665882622a22e2c01b07224d549b086a0804b104c78880251151161e00d90fb0b9a0bb4884447f80624c1a19fc52f271d0ce62ab86c885c7155c2c3426b8ac21362112d33d038104de1a282e2819f0eb4a1940c184ba3982033c10902a1019697681508037006c41f40299ba636b42e28de4804f21ec1f580258a864baa00dc01b00ce0d8200dc029109e009c44180cf0182009400d8825067e20a40979145041614cc033889d105221cc42d91c710f9009e0138029109e20a419f406384d62e02030ce4100d9009e434838d0052009c012801b02560304067820b06c24514412402790d2018c1d5886900ca018401383ad2275018e4348029019e009419f92fd26da0e2c3ad40278036009c09b823c805321a40318029062a089409b86a316e9089643483b90c2a030400d85390a6e028c366402980c6006c01382250c2a00a411e861510d2019403083a904dd089611285370a6a3ff2112c06300ca018400d802700ce0d8411e826f16ea1854332888717c21afa09bc01b004e3f748a5406380c6019e1c6886880c7216c9b8806500c6018411284ff0a02209419c8067117a04ec6959377189d019e28084ff09c2019403180611c02019c09b813b1a5609d46274339804a006c2c0812f228904de2708e010a0213fc031806702764dd2033c8130e2a202c3c8856f00c622e403386d5026e0ce423f4137826e34ec0e4816c8dab) (ReplayFast.packedGroup 6 0x184496f434b8c220d2a087c4a7021d03062cf80c086430b7c19049678066259a4f0c36f13c125761a78b2a8a8f03ac2a347db839a4e2a16ec2dd12b9004e0e480128ea707243a9425584da09523a3c2cf0e8d02c60e680b0878f0f1c3ed4b3181ea318a593c44b1f0d07de0e481f6946f04ec4d08aca93474e5c66549a1954220a45614955a50a079c65449518702480c4b64915a10e0a52489c91309ca13cc48a4913922613b459349338286378a494c05507c123d635583f5090a13f473247ef8c962cb22ffc15b1a951086270858d02850c9e2818de282bb10842ff84210bee002c4aa89330c060f543f7883b131224a44a8815d07a60f2c4b389a111ea0c9c55e49a18bee002c49987ef12aa180c41d8989125225441e983cb12ce0f5430589b713720a544de89b51376104c96d49558fde24cc210800b0bee24a44d089550bfd26860f1860b1a2d25560698951960e0d8451b47ef92661a543f789510c5624bc494495188424af430592be8fdf002c4998421107617dc3f789290bfe0f4c1ea860312a2262455e88f512820f2c4b383279cf60c9a4a8c93300160d8c2fb87ef0c1626f41e983d50c06046c28189b508da37723f7c42113421fbc30589a312a20dfc4aa4b1b8ad22cb2588c2050a7245749a149958d7a1a4c92d8994961b28841bd8a78960f14044254a358a0228d41524b0581a6345a580c0d31451295e54d8379150d295640987c509ea07c455b857b0a8634dc91f847d15a1255e4ab8a948303030c0c04a5186964b8c96f4a4f8aae161a51bc53907a608147668a3718e20f648258fdb037a042c0974a37a67628e4192c2bb064928d60a993970916469a417c4fd105d26964d28ad093ab0e2c8ff493796922d44279893692b7351c4ea895a925324a430589531252182c1c0837d136628ce1c589b08937123424d47d394661f4c5834a3389de13a4582492992520f542108abd1252002c2fb8b4f0bfe180c43a8aca93ef29a42778a6293ab0dec4b049a58a8635923cfc4ef0f3d267e56584ed121d24ce210904689370fd4355849a92531084822449ba7225082193c3270935249e80a8ec8922f1a7434f8b0c91eb1a7434f8b10906f3ccc9db460387ea4cfc2cb92e50695108621086270bee4b9c21088370bee0ee447a89170c06226248bd1eb136523d61cd85e091df014c0dc4837906e108244cd245152d20b634f869b16351f4e2728b0a8c130624293456d8d0a27da25cc5fb126510863e984210c1212e41ea856c8e97290466480c3040205da25cc4b920b1182641d85f72216404c280885d1aaa228c2ae80f911ce356c06d44b988421f4c2fb84b92216140442e8d5507ae38ac45144b9913220ec2fb84b8884310843a586090d2a267a40bc4d907f6137a3a5d0590c1320ec2fb84210973188c9738925165910863e98609102e34fc493874b11de24a451a883b105a002c58789d500161ad4405880914a21f7c3cd891706fe269451988f514ae293c21084b8922f245c5998b3716022cc45a18e31097304ec2ca8413097216ec30d4a3594aa2d02494c5fb1252079a3a5c9270bee1d2a493c83b0bee2104363855d0ab6313a477c8ef146a249a477c5fb11de0de41bf8a36902f1f4c30480d3102d34fe41d85f70ab2290476484ff1a7e051c2c54d55a5ce156c32386bd1aaa162263fc477072226140bb48998fa62262587c69b161d267e3119363195122f623e90d08adb034c2b64899913217ec515484396ae22f240bc1e30c0628aa3e9c00b1076267c63f853d102e034c1cc85010fa5205e42188169af714f46ae4d6781a632a26b0ca5d06f628626aec6ab07ea13f4242870f206534de2b1848d21da4a1a63fc99f001617dc69b93210c82440463f855d0cda3eac16f83a1063603dc8658fdb0306499a69bcd37133e034c00588178bee190440b83a11ab70b7c3364d378016210e41d85f70d4a4c8432083910d7219b418883f31a6e210c9054d579d0e17ba514ca8106f628a2654cca9266e28726aacfab0cd921162a188449aa7014c01b4d4787060df450d499fa7a618221a5c6ab069518266a388990c12267a6a3c899070649423f4c3290fd11d2ea14864923ae39b418d874b26a6351a587c69d0d3e2c3a41cc8390589353e07a82c69a8b104c8014d318c5a3efa68bca2f198b0dec5434cbb8d2e345a659c4130506022c65d4c7f907617dc35284770c820e44627c3110cd92d6e096800c969f28bc1c1897493470e0c1c089a2946b0de41bf8a34906f17dc41b4b4d8212078255dc55b01b528fe85a8a3e80170e34005839715760de44d8860b150d2aee4d9860b153526860698ca91342287251cc04f00a60702005c00b27a6188c2fb92e7071a0e7c1cb85e1157526861bf83791342182c51c45ffa57217fa597c62b125d28ae515837b07062a0c069897092574f8c5ad84f512552ca6556829508262b5a087c10f24cd17fe4e085ff13892c8e06a80c3063d28fe51f826282bb380c305811b82360572590c4ff25c12b9e41d885e95774b2c0f14a4584c64b1c94f4a3f85ba0b12322c6ad0c8a097c2f64a3d87fe02cc89c483990720b1a1efc3df193927b663a8d0902ca35d24eacd3127ba2d32494c9d5169e13b449449d589e6139449a495786f22a02493ca3d06f62c82477ca3f06f62c8a476c4fd1ae922f649e84ef124d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff623683eb0afa21ec330939d05a60724753479f810a020416446778c222942338c7fd09ad15563159228896f3e2443493db01b512763cf8ab109d22ad20d2c1a50af90c6e2438b6510c105f614a817d063623e20bec31b02fa13cc24e84b715f20e044bd44b7893a05f427a84ed063612dc2aa910b070225fa2aac4ed070225f225bcafb22162bfa24ec17d09e6127418d8a62893b0f540be853d063613b427a849d221613b4532449d962e2c2c6ae91871631116647488fc874b236c27288dc86370e9418d8676874b0c6c0be84f3240e0c6c1ea869f02ba1acc40587cb119a482218dc17d09c20c6c1d284330a723ecc2d34433920213bc48343a582ba1a7c359880b0f960f544668908863705f418d836310ce169a1b1c4f509e62ad218dc3d502fa13b40ae831b22161a7c0ae874915890c6e27a869f0d66202c3e588cd15b505f614a817d11f20c6c0be843314bd0c6e18d836302fa351a1b1c3a50c561a5418d817d06c6057422c849d125e12dc5388a610ce223ac53644b78d6e204c3e28a69105229c224ec459074a18ac34a831b02fa24bc0ae86b710261f145348a7103e215f44378a6088b30e940ae8363063636040be837914ba2d246a643a582fa34fa18dca5f02fb0e9482c849d06360e940be815d0c561a7c35888110db61f641b184b706021bfc1c0865d0c6225c430889971bc611641fd8d56893b0e9482c831b074a05f40ae83d50d3e1ac440887d910161e444d986ff152e180c24e8a8e86370c6c90983a582fa05742aa88d511da0e94474c37f11e50e9634a869f0d6220443ec83630c560e9437f92f5125e0f541e988e911d71844301832691d324fc236891c874b18ac34a869f0d62204436d892f11d60e9423683d311d123b62aa88fc91ab155418d890e8aab05f418d815d0d3e1ac440887d906c623544768555063a254437f84590c224a624a8c555257d23b618d8555257923560be831b02ba1a7c35888110fb20d8c2aa831d153626cc37f8a1d152e0bf43088dc88aab15540be875f8d2a2cba2aac55511aa057418d817d0ebe1a7c35888130f8a204436d87d911da0c0437f92f50cba18c44a883d316562b742368aa892a3140c4f683d3134123b64de81f10afa0f4c4da475f8d3e1ac440987c5157a2b843af83790a862a1c4769083238e2b5a476c50313da2b2a46ac55502fa0c6c0ae8b430d3e1ac440887d9153626cc37f88d50c062a5a46ac50313da2a3a301c6110c0515561ea817d82fa2d44904417d96a235542aa815d0d3e1ac440887d911da26fc18086ff11aa222c4aa8ae502fa17345278fea91ab057434f86b110221b6c476865d0c6223545a885550a72202c3d590ef154e2b947648587149e269456248ed96a20c6c57448d596a224242aa8b5106c6442c51a8ac48c330b2492682ca8aab155430c86779ace23f230cc15d06c60c6c2aa8677041a186446a812d0d3e1ac440a876112a2339417388d986020e9a46ac12d041a2a4c4b181eb151a047c67246198aaa18641b1820d12a223b46ad4677841a23546bc84071ae91866106836312c62a4c0f58d7509fa348c54745558c321a7c0ae85551211186630c8d550636057434f86b110221f641b18b4311b2268c18086ff146e19dc56d8ae50d4e295233bc6b1102a1d8433b8ccb83e20e9a51bc50316a227b456249a382ba1a7c2aa8ae891b31a7c35888130f8a14f466589a310de28dc9ba8d388c331a7c0ae8555137d12de1c08952863735f425b862306c6057430a8de31afe0f5433784ff1bbe3bdc0968d0d219e3614752932f063639b40aa944f07a640a407b8619028a376c663842f11b1361630a8ddf0c4619bc2b786950532353415d8c591f1a4a948448cc7006614b407282410852376a6bfcd7d02ba12dc82c861506c608346bc88d51bc635346c289511afd361630a83d50c06140a6bfc363237635fa6bec4b70c461a544978d7c9b0746fc9ca866a9b031a548c54d7d9686057425b83631afa0f546c08d4d23d618546f185030c0646ec87e92449b0312dc1ea815d06c635340ae84b706c618546f185030c0646ec4d98d7fa1fa2a5a6bec4b71afa2d2695a8b489afb05741b184b71a9b0a64931933904ca168c30a8de31b3636c42048c79046e377a5a4cc5903060ccc8cf89208f37165436944b796a248245a88d551afa49e44848ab702ba1a7c35888090f361d5425b8ac51692353456d4b4982ba1a7c35888130f8a1d7c1bc85431502420c8e38ad0896f189c4458909169211ec09d84b70a8606248e28ad10fe62b6c497867f090535f63dd89548cef19dc55a4d5b86c608346ad8d678702235a6adc951280e348e09d8a491a452d4634f8b5093db0d8c15289ed20a24e5c9d58fb6893b258c47e849d151935560ae8a950d3e15526a6c4ff23ce462a6a5c9b3046628726a3c38112bd34fe0ae86b710161f2c4668a6a99df399c8034a5587ea2952674c63307d5332e1af84fd1bc6121429e9033024a0ff43538e6498c715ac67745178a2e216a627c09501b52d460ae855493db0a940aa939703a627b25a4c90906762a02338cc950ce2127a5a1cd6720b12d0686b8a4e966f1aac6a64b33871633a21b6c4ef06d9209629f88248dab155c36a471381e21c4a402c0df10091d4e2268752878f1a341e34b2781de2c9a0fbc0ef03ed18ee073863a9657) (ReplayFast.packedGroup 6 0xf641e581a512fe1a1c4da862b13d222e4193898104b61aa40a1892b05360d941ac814d10be32741178281192a0a52193c9b512fe2604343815d034a1a541ec89e9131e4f541938c9c8d0f26d44c0897f034a1a5480b8f8918b21a1c4578983028522be4c089b51f12316430a901712fe06940ae8695064f1a1c4578365029a0c9a37cc14d0df126064c08539283626d60d2897f135f0e5c6544483a1ae155c241498f8c560a642d1840708160d946cc8c751bba08dc6d6825b84b628fa120c0e50481261e1bc8a8a8bcb01342f24983829a22be1b288ae930325fc0d2839723bd25fe1c681a4915f1a3459e471f9fe21c7c9244847840a14e4457467b865a19ea330c8110db6034c4c78b048cb722d41d845c9880e16320d2c5c9034a057433088470cb6155451989ce908f05f499c8ad50cb519860d286950a7220cc32dc5c902fa0e2c6b045c992fe211c0be89811306172434f898702ba270c35988110db6202c3bd862b0cc202244cb89c10cb626bc4da466182ba1acc40886db0c560b2c17789970cc221544e0863313c9261e4e29339130d2796501846d13c926be23684351406104c4fe4847908e26024c7c295035a25e46748a2a9307069429c8695106626060be85c90716078a424c5511659211e2aa81a48f37155c42045c987aa0a542e481a50d3e0574423862b0ebe15544c086b11016204440986db0f8a260c4bf8997151a212455e8ad7150e2bbc23e879a930718ac5568a51132e2aa24c0c997151a13bc55e8a51157125fe1c5817c90932944013887b15a61a9c2a28ac6908f0a542e481a50d3e057442380d31a2e294451586a5035a25e486a846d1022204c50886db0f8a0bf44c78026908f0a540d2817d0d3e34740d282050a720574358880b0f221eac42085430aae0e2c4238a9f10922a8a4bcca1f06f629da423c8fb108e2c3247dca2506f629f2423d2d5108e39da2e4c17d26722b540d2817d285a498c311869526c61cec2e4892519924aea2e4c15d24c60694a16869f0d6220443ec8623052a28ac2ca85c90c62492a0d6c1ad144d128e9738b32834b06940be86230c2a24949738fed14de2cca0d2c1a513aa05f20d2ca19034a257c4d78a61052a23ec34a862b24c2299c2098a33246a29b20d2ca1907aa298c2518a1914d229840ae84ef034a1ada251ca1902ba260c4bc897f09de11b435b8a55102218ac36d865b132e26020d2c8130f8a202c3c884ef034a128a519c62b132d28660be8295143229445198971132e18ac541c38b12b528ce0be837d070628cc4cb862b0716286a519c38b150528664a9837d146523ee1c18a1891af23ec1be88d6956328941c1896a939f29a45388a6114da0a544e78a6694bf297c3594a9394a231045544a8d95c2294456e4a5f937a204436d89b5138a0a5467489c094ab49c450c4a0991e60e0c46b496d92da0e0c51346d395de2b5c5658a710b2a12041c586d3150d062e072818a93f312443539151200d27c63558c5084b742d412d8cda8bcb22c421580c5052d093e12785e493df0efc4e849eb9dce103a4f4c085010202fc0658b5293c7057435b49db9d463cf416349d981864ac24ebc04b1c561632338c67109a926b64ac89e7011626b2127c24f168a093c50449d38c9634d230ec61d21b1274671e8fc29333083c96b47458d4e4e0c2b0899886d71eac3ef836b25a9181e4f98b5f0c0e2d82192c04f064912de31384b68a0f2c7458b8027160507be3d5874513f21b4c0f789d113de27ac28391b886d70dac70b49d193d227c44f18d6513d5272e4ec89d71396274c4e889cf8b2a283a4e6c9d913ae272c4ed89cd13a2273c20984e52371290e8578e1c8dbf1a7c19486de941f18cc209846d246120d6209883494130bf45214a078f8a15f24fcc5930b2a281a3a2c9f11412283c3a289f8906b229c41a86fe94a3284c81086fe83df11f40f747d58bfa164c82187d4949f104c2a28d189477046c50289fb09c627ca51bc2fd10a91d6e1c8818c844b08943ad92ce946b12348034a019e32228a4f6c4610d91266690a8d369317124467744f196be13c45b7496383b60642499c3bf22f5246628189328ce70e7c2ab88d50a5a0e747fd86728eb701443ad41e983d224640f88998923324640f4898a926f24dc5b141ed83da238a476c96311da312a4e4c9c9147503b687b80ed0a491d6e11280a501861d6a4e4c37b06fe2c92011c023006a021c083842691635074162428390b20a0c45849a58a5a497a0f4c1eb03d22cfa4d1c5f9129d07b64a181ed123126860e78d6892fb11f4981497b966a253a2b6cc791af2057c69e44df89b2100426f42af899a0d62151c2a3055d0fde1fb856c8bff346c2ff8c7a816304140584963969605940af8cd692ab48ac693803692a3109c9748fac91db316c62948dd91e223744e446cf9b5a058c69545bd8d9e3c3c06f8cc28b7716ec2de85bf1bad16ee6d385bb1b6523ae6c48cb905463682474c03d00760032073c0e703f1237609d89fa91b7279c2098a008fe717344c2858c8f7f1efc3f946d19bae36cc2df8de887d71b441f546d58daa1622294c537103614a464b8b6a90430e7c354852d072e155c19c867308c2109441080330319235635483388a5310748e6431b890e0c6c1de85288a8f11342a342e38a5a0b8a135c48d0d4e09aa414c6272631)) (q (ReplayFast.packedGroup 6 0x3ab41aa41858a7e10ca05cc2bd0bbe088c29f85a30fa207ec10090ef06c2061435f8c1f075a2cb465083630c2e154405c41858bbe1f441b085a3047e088c29f90ef040207ec15e83a30d7218940c2836301720eb45968247071e15a42af85510c3e263c2858617064e4e543a68dbd1b9233b46ef8de71902078c3fe85e481730d8429f90ef0402140c6f186170fde0eb405c8b048c3f053c089861e8ffb1ff44d08d1e8ffb072c0e68d3a8fa31f443f147d38aca192c87d47d18b4608fc15e85df044614fc1d487d10d7e307c5e98be127fa14fc35f83a9183215dc2038c1a8fa3177c111853f0d723f4c04b8e63230a1da608592668e9b4e0c2a88ff120c6262a30fc5511315078e30f823303c519ee3bb88968867027c3169049037a042c99d812f004218621b1c36308650af62ef82230cf6027c3168841057a107233dc5df0f3a21042ab855b0aba492404b8b32857b081429f809f037a18b428f8e328447177c2d180250e5e08c415e838b0cf61a5c29e82c10c3e138467581270486088c11082db257519ee0128231057a19ec3b442bd8b461cbc01285df0e9a3ee415e8ce08eef00d490c4769804a08c430f474d8bbe00942d1872f040a14e41b0933b05763b32171c20521a62074171838b19c51d2640987c510221b6c405877b20161ff238fc71f108d1cbe11f80248dab384c82046d38b46411a2efc17d02ba1d221bec15d02fa177c2a7823106fa0a542c98e150d3e0e2c52e467b93ee1a7c48a461f8fa20a522f2c2cf270d177e0ae895f0d3e153c11889148b8b179430c454f804a477c1cb802502f9141e09d86de81db14cc07643c78a6e1b5218dc52f063504f6138813c86db167c33d42db8d2e4ada16cc461078d098606385de84b703bc71041ef960a2d3a0d8c40b1479033e16f80ce827b112c8da411b832a0b6a05ad1dd027900961c6815d1306096c1c58025016a0c4c845811b0c96270208dc1a502ba260c12d838b016a422c4f2802503621b4c1d482ef0d8e0e440ca83a30c2e1cec6f38d7916ea21040e484471bbe046c2ba81f7095a1d342a741b187520c4c36381950746141487b89c10fde111c30b8de71af2377c0e485750eee07da05ac02504b605744c190e7016a192c070c3610b8902d60d2815d1306096c87380250d8e0e2c14c89e50746185c9ca80b505b22cb4230884106c2379c6e48db1194a376c6ef805d05a227144e5807f19221b7c4e740b58c2e1b1c1c7864f08c24e0c52588410fc60eac48c402587160e3c12d81a502ba260c07082d903de422c369861f21f627042318025243609840108f42804b06940ae898304b60e2c07081ef211606c44f286d30c3e0b644e085cd131e4b0c35988130f8a204436d80cd0d4a0e3c39780b5026a0a543b486df004906c635e836c816b1a0434782c90d7e026c0d881b70169009653387d30a0e29840128a6293830e2c1c88b2d0106020486591e08c3f06940ae898304b60e2c07081ef21161b4c1d482ef0722279430b873b183e2dd430f898f02351b4e29e8fb906db0afc159c2b30379046e587815d0d66202c36989cf06da046a4c7c6a7263d187e92482bf125d07be0ae898304b60e2c07082d921ce2cb40f785cd21f615442a183610762079496186b310161eac14a92bb0c3e2b3c5618d6515491da653e8a791502009453b41ef834a05744f2861705d20d846528de91382271208dc9cd023607ba369c6d315e50b66100921d012a1af486582b38382042c7f840e187160e4412d89e5034a05744c185332832259c0ab898f0626422c07090fb0aca2cb40418fee81c3422c1d48299032a185c174873b190235e460f8d9b1b6237a469e8b751ade0b640e3844705660afc6de8cc700fa010c0708768931f05744c1853307160e3c12d90e7131e1a9487d8565165a487458f80950d724494287498f834a05744c189e50f36506430b82e9161e263c52f49c1938618cc4e0436d82ba1acc40588110db6273c14a86d315262a3212dc9e5034a05744c1825b0c620e2c363884103c618bc7dc815d1ac22c14514869f146e0db212dc9e5034a05744c1862f1f720e2c12d8a211451096e0ae89831436096a193c2e90c2e0c9c7418ca484b70e2c42b8391249221042ad83611a4a096a50dc9e5034a05744c194190c5e3ee46b7867f06720d840a18a198a06306a193c617064d27961c6815d1306279431390e5243a0e44501c8e7202127964f2815d1306280c318864101a628645878d6103c61acc408829514561f645e64a1981a6190439d8a26940727940ae898301a628645018a3325860a542c98d6112f206b40f190ad1436288c5128329149d28ce0698857144f0d843a54a21852a0db46b0927503c528660ae898313ca0e44069885714321a9445d8a20943305744c189e51406034c50c4a21965a0c4410087e2943305740f19419161e0a546b08a2b0d6642b44048a1b0eaa0cf2501c1a502ba260c4f28b0093fb47d436449e5871a05744c190d307220814420855b06c205da4c1c38d130526d627780269307260c3a4c38b052a1d2434f8a5d06fa257a4c7c3611949260e0d28981871647c24bfc173150d0db6513836d144122be5c78c0f04ee2f9a3f1c36107611a1e34386050fc51a1e4d3860b14b10c9e174826e84b7211c1c3871e845f507c88d41a5834a28cc4da41a587aa) (q (ReplayFast.packedGroup 6 0x31a400487019df21b0e2038dac884736ac07b8da30e2636cc22680dd08de10b488684750ca203d46b681c901e631a406380c317e60f9440084ad096a16e46958fe51b422c4c3dc854d0a0a4c94211869300661aa40ab401181ea35b40798c6900be36ac22680dd0f0e1e0c76786c300262c7464580110dee357c1f284ad26611b0e07b8da3018e2fcc1698db30876109488686c300450f0e6d78b1f164a36a41e18701197203dc6d182d31b6610ec64647019b5e2c7c5928da91b56113459e86f10dea1b943c687011b4603f407d8d6d18d22b7c597816519fd2cf66d78b1f164a36a41e180bf167a31a407d80f91b4635b416982cf1b663684646842d1c9e45b48b885311b1233fc83e821f1aa52cf65928da9016e36ac22680dd167e368c07e8d6d167a33fc0b281a31efa2b7a59fc3c305a61c046d98787191a1b942168ac905e21fea59ecb251b5202dc6d5844d01ba2cbc37086eb0f661e34237842d09ba14142a64b358332357a597cd6d007601a40618b2f15bd2c966d5844d01862c643c387850dca1bbc5928da301ee03f407d8cb91ada31a4217917100762b7c67f8b2f9df21bdc6d684c500cd2c961678b2519720ff45828afd95fa2b22592cda11b5603cc63483fd1b621fac77e8d88963336ac06e846f085e32e407b8b191b452c7e6d58daf089a054c65c80f301ee03d46d18b1918d201646b68dab089a03743c18b1d191605ac37b8d5f226236b2380cdab01ba11bc2168700963b01643c387830dca004c0018ea08e0313746d58bf30e2650046d98db10ba6443451a93a482a736ac6d7844d01ba01e40a98d2b00b6073c3e387010f061ef4237842d085e36a426e85050a9612c457dc3fb1b59054e6d58daf089a037406380c5017e054c6b680f91e8a31a46d1803b15f601bc375878d16335004587c3fd1b612bee6348afb1b452c2e0b48cfe95f70ff457e488d98d200ec02c8da31b56113406e80c5085e09042378f6105320a7c3c1913b1b42322c84683731abd054e03c8dab1b5e079457d84ad111a054c00948c385320a9c14f8d89201a36820a9c05918d2100c202858b02a636c400588c2911b037437083fb1b5a0ffc634803b11192bee6d781c900f236ac22680dd16161f1c98a87830a0a11bc216842f15f52c2e02c8b0587fe31a2581ccff15ff2bcc6d44afb89ba36a257cd1971b412bce0ca81991abe042c8bf4ad5974245b414c829f1b1229be8078da094c7019c69548c58dee05942608b4d19fd220e048808f053e065484c8da0909b019c67f463f9ada31a437b81650e6a33fa22bcbbf0d7d09fe17e823304fd0f161b2891886ab0d54462889085170f1453185f283ff0a2c16341dba20a088c5ac40e98baa0bac854400d83b616142968539167247342c588b518aa03a406384651a1e29bc45a812d0a9e293430a884d16b20fdc86e800d19f233f467b8cd9085e14245a340e9a39a16142968c550b1614e445a8b39025a076c2a786bd0ca215bc0ff89210cde0b2c20583fd16b20fdc67a8cf119f233ec67e8c4519ee115c07484af1c464dca0ffd1cd0b0a162c29c88b5167204b40ed854f0c7e198c17091a5149a0ffc5ac81ff231a036c44191b1077220ec8a3885883ff07fc0e9836504ae33cc6868c4704f623c20edc58b0c7e033c0ed43279bbe42246ed8241198d076e59c91cd12421ddc5d140998aae18b429b86830cfe149419c81db05da0c9c04c91fd26a603f41634acf8a3e4e3255cca97121607c456e4aa58d362d5492e46378c6e105a54ac199198d2a4e2338588951b10bc6634a79847e2fac1fbc3f7138d28e651c823c87ef2dcc518402f805e0fdc4aa4a6d82ba3102531c9cd20c926961cb817c81934ad40644885873e315a290c557090e40e429089a5205e2212530cca914bf08ec11c803691d323a475048c982a223240a7472184421c8252ec05f00fe114437d4a5982120efc44b4a55838206f40858046949f352c54a4a3d80ae014430c4a378f7648ec11185a3047e00944d7467ba18219ea519c4e91cdd289e0c38d6f0d0a0dda510c15d0d65286e26584d31c790dc61b8906293ef01f487a49ed8e121d9425a845718ba45da4f2c47f1c79054e0a98155003e030c71449cf81aa273a486cc49183a279448681671899279660e8bab1885273e0618322939b036479240cb819602fc9998f890645272e07e832286170c2c09488b91a59270e1978e688ed31a243b444ab880e12aa4e0cda708ae36ba141c28311a126860428d5911a12416270884b0285098e1ec83cb04c6217a37cc85b0595166634a868d0b321be204ec62b004208ec04e934e8df31abc45c86f9006d098e0a68847120a098a4c6cd4f1071260e71e85e4908f1abc4234433865e10ca2b9c26308fe15ca4afc7f92645214e348832d065e35042558853025123ce98788f2925b0de454e491582e62b62423c32f269520764968b5d03d626323fec0651cce05423f7d11b08511f4627e83d710a51da634686911a511d362fc8af08c3f28c41bd8a888bcb42bc458455f919a0a52285c4ed151d10ce2488b96883f020c042808121960b22193c537269a107c06d42bd810a2e9a111c0b902f907ee04f853f20921da40de418383060dda05cc15d0171078e2b29358830b0a444f640b981720f4411140b98bbe088c05c838b03c60eb40c241e39122) (ReplayFast.packedGroup 6 0x2772068c4ad000636ac06180d11b5a12fc2608da71a5609442048c6900da390412542518812000c634815b19fe04345bd40d1800613841288c6901a205ac36781691ada0d3c7ac8cfe84a31384001868b0d2209441ff84da84a3000c3458691069e044c2688e6481a3000c634825101a234aa128cdab04a235b42bb80dd038e51d42568003103e47646af4251895a000c06380c3018a216c65c8adf0dc21c240f98d2b0497207c8338d5e83e7000c068c34f02263e62008c4091b5900262bb816b1e4e3be2001cdab002207cc65c800300122fcc227844b089236cc6d38da90992133c21d9114801307cc65c82511b5a002463480f51ada05ac6d5857701ee368c00880d11e26195c37640d1800612b40f98cb901ea35b40048c69002236ac05f8bf3000a00f401f8cff1b1203446d3863b1a56134c2658a5881a3000c25681f3197203d46b680f7001231a41288dad0022037426883fd1a5627740e38394800709446d6800918d207cc65c80f51ada05ac6d5857701ee368c02c801101ba030c05f8bf30eea369c22584531b660b4c32b871304963c4c3c18d2b000600f401f87c702aa33fc6c481c502120d5c6af83bf112e1474068477584a236b40048c6903e632e407a8d6d02d636ac2bb80f71b4600441fe8db116121bac3c687130dd907ce3ba80bf018e004406281f31ada21f46d1800918d21fec4618ba0900311246d447fb8eea02fc0638011018a07cc6b6887d001231a41288dad1b56030c5f986cf02d233fc033810909a6132c1df88970ea51dd600883c31b551bee5f986be83e70024634803b04a236b40088dab0aee3be40b586e30dce1bac37787290f1a224c6af86fb085a10bc0f946fb9b5603740619171011e11bc67f844915fd1b0e5798cfe801300242a6c3ff1b4d00260798cb9002236ac00483c3885a1532004cdab089603e46b680f3197209446d6801101862c9c3c387851d9e1dcc377917119fe0f0c00483e5095a12cc53143c381e632e407c8d6d22e233fc06e80c3011e1bec0ca81990a0a063e0c78d5e84a310241288cb91b560fec6d3844b0022031c06280bf18d205ec6b6887d1b461b0c20383c28ea7368c6c484231de645b2361c42d0022094465c8dab0a9b10bc9cf8da882f732e4634803b1b56112c06e81e50a9a1d4c36186f10e3a1c9c3ba878702f611bc449842d085e1dc66af81f3a77e36a20bdcdab01ba15bc4ec85050df610bc6d4851f1abe06640e281f306f205ea37dc0dd018645c40478aed1605094600880f301ee03d46348da30d86094458486fa84a336ac00883fb01ee368c3708771080e36c43638db30b7609423a9c4ad098218ec6954701895a4dca37dc4071b611bb63638db28d8735b44628c6888a71b1c00843c39b5603746d88afd0cb241c2008c0110046369c6d58daf0ae22bea011c0c71b5e008c6d48453018603140638dab0aea35b442d8cb901fa368c46180c3018a031c6d585751ada216c65c80f918d203f46d185711b5a1fec37886e5080e2bf2011cdab0aea35b407e8da301860314063885b197203e4634844d076a10bc01188e10de21bb4767876326e6151420a4023818a230a008cdab1b5e11341e18da7002232e40118d6d01f203f46348da3007601d46d4842f111a09041788f6080eb03e4634803b01fa368c03a8dab089a0374361846f1ec21e1489d86ef0ff60a6414f8a6e8d87031c229c42d2051008e03c805f1b56113406e81c90046096c37d854d18d203ec6d186590327102c6d8402380ea36ac22686c318d203ec6d182cf1b42008c3c387851d9e1dcc37787011b520ed4217937308a6105425a8d5f0a0a34ac1b981928e030374062863722da362410f900d19ba0a641b98b35012518de2168636804736ac06e80c717e611bc23a9401085a10bc3288db1004636a2361c0751b56113406e854d0f0e11bc216842f1b5218de1de8c8c8a9b00ec03481e50dca2b7c77c83b38dee05946d68cff015b04245bd407580be36ac22680dd1b660ecc6d180fd01f635b4634854d1b520ed4217846f015a1e1c3c280750ee618da2a6cdb30766368c07d8c6901fa35b402f8dab01861b0c2a687370f0e1e0c37287b315be1d4c37b8165095a21322a6c3b31b4603f46b681c901f631a46d5844d01ba031c31a80750f0e1edc237854d085a1414213407581863b3c37282fb00ea2b7c2568d2b02ca2132361cc69007635b46d980791b56096c00986530dc21c046d843b380f2017c6d5844d01ba031c0618bf305de0b4c32b871304b61e1c3c287831ada1b9437787c7191603e421181cf1abe31a44468d2b007636a40888883085a053c99883571b1638f465540118786369c02f8daf1b5603dc07a8da31ada00446d4807f076636cc169865704b50ece6d78da9076a01fc07a8d6d039203dc6d1805f1b56113406e83b31b420b3c632825b1d9e19641f28db1095e1b0a1d9cda901ee03cc6348dab018a0ecc21182b52019108e634913b287236221d9cdab089a037406380c50dc21bac3b2878d1e3e11d42dc86510c9d004607b8da31b56113406e80110dc21bac3b2878d084611bc38983b3085a17466468db2802303d46b681c901ee368c02f8dab089a03740638bf3002211bc23a94010e2610b43288db11b66008c6d08c6510023b3c2114023a21a32347f285d10045200607a8d6d01e6)))) (q (q (ReplayFast.packedGroup 6 0x3932034ccb9000635b40008da327ee31a401d8075032a02446d686cf02d233fc9b380d1017a36c44ee865900d1034625683bd077636a47f48da6817b000c6b6807500024fdc63480911b5a05a467f86cf26ce3d6435784ad0212065465c803b07fa369c7f48da9021e021c5f984d5112e1d4c216939e812301d40ca8cb900024fdc634803b1b4602446c4913b1e9a3bcca15409180ea065465c800127ee31a401d8da301ca015c2038afd0dc61bbc402808d1b420a6477d40759b4601d432c8db1080e00049fb809118d101d600093f718d201d46d884070121024e14c8240812336b4367816925b233fa03ac00127ee17dc6d18cb9000635b40008c691ffe00eca1580690dd61d0c1fd878d138250042b78e5080d331a40018d6d1b5a1b3c20781690a8e33fc6d7835726cd0136495897a80870394656808e8047000c6b68bf3019d00468e98d2a800f113c2268db3119e36ba001c001000631a40038d2b02b23b1c67f4007800631a40038cff02ce0042003c00318d200043f6400380d207940b583b2800302fc06180030d16008c6b68001197203cc6348043032a001c0b2863f19fe01341854007800232e40798c6900b203dc6d180071b5e008c6b681c91b5615d405e844d0006037406180911b4201d415a913b1e161b8437386eb0e521e341b881f90e6e357c17c8c8a812301640e48575089a01f41678b1318ca096c39486e503f20c04785407580060314115836f051d010e00080d1197100060038daf004635b46d58575089a037403c807508de1e143c187890dde1ca404881f7011e0004021803b002636246348f3d1b460bcc0494091812233fc0118d6d017a030c0ca8199031d02466d580071b5e008c6b68575089a037402081a300ea494c0474075817a36ac063842d085e109c6d44023800e36bc00180c70186031442d80fd1972368c08b8cff00461c7403a8299053e09446d08d5f039a08ac147819d020a3d9a03ac0230de2030c06280c710b632e407c8c69007602f46d580dd11c202446d4842d084d008e08b8cff01860314063885b197203e463480071b5e000c76786e515be056c0b48d2b1b5a044c8e981f3095a369c011937300e9045e07c80fd017a001c6d7800303a2357c0e68055022e08840a9906113b9054e00180c3018a031c42d8cb900f203e4634803b01fa368c6d580071b5e11342de82cf08a5045e06180c5018e216c65c807901f231a401d80fd1b4636ac0038daf089a037489d8d89159216f415386e305a61bbc6d988e1012218dc6d440bd8a0a02f408b8d5f02a632e40ce8cff00aa000c28280bd022e357c0a98cb9033a33fc086800710c23dba0a9c0070006141408b88611abe02f40ca80f51ada065c67f810d1735045e05e8195190e000a05ecdab000e36bc226800301ba034465c81171ada03e407e8c691b46054c2b880231b5a369c0b081f31a5602f49e1824b1abd02f601d805900f21c7475a86e50de602f456482f10119092e07e8da301f231a40018c8704a206a4407815b19fd07ce08984c523a5058600380231b4e36bc6d585711b5a000c0e681cf1abe34ac1a7905282a7045c6b680fd01f2034465c80071b5e058405b8153111a369c03ac0751b51058606e8dab000e36bc22680d11972045c6b680f918d203f46d181610006152c256824b03e5058601d87b70f6a1ee437286ef0f122b2404682fd08e9045e6d580071b5e113400180dd018607942ba81c9022e34ac125854b0f7a1cac0fa86f702c20042125c0071b5e12d42588afb1b4d05ee02f8da681a3000c06180d1022f044c9ec40d19b56001c6d780f51ada15d407980dd1a561bdc31c87270e461b944f6824b00cb0ff46d34007822e31a4008811718d203cc65c80fb1b46000c06883951ada0f0c6d580dd018615dc03281950332132c6af8da904a2226c224824106ce0dd4000800721563682032c065022e31a40798cb9000603441ca8d6d078636ac7bd872b0f1a0efc0bd83bb077a369c6d4842f164d0efe6d58065072a35b400180d107863dec39286ef0aee045c63480f3197203ec6d180dd1f06023c1df84c9885e0ef46d443c3838e07ce4ae8d2a82f703cc65c80030d161a4405f8bf3008601046c48cff021a27fa032c3951ada0344001868f0d16030c5f9816100ca34aa08bc3951ada000c6d580c300d20f0c0f98d2b038e05ec6d68577097e369c1fe824b0dce1bac394878d1eb606542648da9099632e407b811708762774110854f11e1132e0d186c2899336ac2248b18897f12cc31d41178006031c0079127021a045c2828cff079f17a46af417b800601a41ca8d6d07f6369c0bd80f71b4601640f98d2b038e36ac22580dd078601441e786e518ca114e4f08da0879f01a40018dab0846092c110906087870e5406880030d1e1a2c0618bf300ca1bda1cac0d100061a3c34580c317e603e4634839500ca34ac367815b0b0233fc2548502872b02fc06380c510fa368c061885b197203e46348dab07860e521dfc003018a02fc14c82a7053e36246d0822100ae2274147439595be1b8c377803b00061a2c34880dd018a02fc5f98ba122da023c14c829f04a236240ca8da11abe088402b8f65051e067444e83cf173a33fa128c0030d1e1a2c34880c517e60a6414f825086af12fc26886ce84a3296c6d0424b98d22b7c7858cb901ee) (ReplayFast.packedGroup 6 0x368a032c02318d200ec0ca8005000606a40fe82051abe01946959367026636ac03a8061085a10bc2148da880cb31a406f805900f215bc6d580a11b620344055844b00c903466348003016f1b8456f40ab8396000c38487190f8e3acc14482cd066e3da2050c1cb0076037c001806115be10b421786e10dd636a438c878d278614142138c55088e36cc32984748047008c6d58005014200042048dad032a15bc00183ff1b4e112c00bc0170fda34aa00bc1c70c7212cc00b8722814303946d5406195be037c7cf4013895a092a002c0ab00aa21dc0308dad000634ac0028081010e20ec65c8da91b62102c1fe8c6901a2369a002cd2b1b5601846d680130aee35b40028daf000602846d384b30282102c634812700da1414720881f1abe147c6d48c5f016e10b408b41419a5601846d680a11b56004c2bb89eb1ad902be23380da814336ac00980611b5a15dc6b680af015602842568142815f000c05d80af089e112c234846b000e36cc6d38da307fa0ffc6d889dd18d22c2437186e90dde1d4456a83051ea232e2073c42f197102860028daf03ae36ac001800107fa0ffc2318db118d220ec07580db059a42946af81a91f960e1c8fc40178eca1c241f280150281004e0018906801303bc001803b15be1b8c37386ef0e52023c83b8893085a1dc2002c0ab000a34ac0849266800b00240ca8dab089a01846d685710006073c25880a118d2004c38480e7028235b40028016814301846d684b1026a36ac2b8854300060282004cdab089a01846d685710a8601540558003001235b41098d2b0962039c0098c6901430ffc26b8930802712c4001801301422c3c6d340e78962073c00187090f6632242a58d5f0a0a0742050c0eb089a15c437087830f4201c423a860b09f1004e07581cf1c8a27b48d940099b5601846d685710a860154055800301de002469584b1126247ec26b8d5f07fa0ffc0508c88801307246d580ef089a01846d68571000600043f68c6900b2039c39b846f0ca210b47f68cb900f200ec56f80090dc20e8c120801281cf072407780030f0e1e2458e86e50e522b7c03893cb01ce32e417a8d891da6368a095cc6900060004372828e80c336ac0308d6d025602b4695412b87f6369c2048c69015604aa147cadf00e232e44ee825184de3b6405a412b8c7612b428140a198d2000c0008e410dce2b7c0388cb913ba09bc05082bf016901866d580ab0006000402a840907f631a46d382510e8604ac1098daf020234ac25a806122ed09466d58c6901d6369c0018195036606a465c8d5f00762b7c37086e30e321bbc0479077085a36a45bd80ad020234ac0e589ed02f24ef46d74241859a0be41918da2824f000c03684bf1c8235b440f81d11abd02ae09380ab095236b46d5849900060f441e4840b07fa31a46d3810f197210e46b68577049624c2087c00315be1b9c37587290f1a043c25784b31b5e34ac9b38d6d0aee224c5938d5f085e2b3c6d4410f80062b7c37387a50dc21c2405b84f71b5215dc2b88d6d1b5e4d9c567810f1a55049e05584a91b5a36ac24c800317e612b41e883fd1b4e0904093812508160f24634806d1c821e9427b85770ae235b46d7843903ae06a465c8d5f016e207c6d48d2b010e10a419f88c8848312a405583fd1b4e12b46d68dab0932000c000840b18d201b43d284f70aee15c46b68daf03ae082a055cdb1107612a46d68dab000600041e883d5048209441ff80ab07e60a3c2bb85711ada36bc0eb8b2d04210a3e49e89430c0a002c1be8a37128102ae6d88dad0006228c50080ab01ae36bc03384b11a5509466d884a91b5a000c6d3824b02ba24e2125c4af096636bc5a68d2a83e710bc0f9424189520f441ea8db11b5a36ac0018069081e4b8412092151b5210bc65c84391ada15dc49e893f0bf6250a120c91b123e17ec48e422b9d8e31a20fcc1f9128e25220fcc5fb134507de0008ec683e748546d44117887232e2087c81f1abd034625980b7a7f22b7a055c935012312e449c4003800636aa011cee71ad9000e01180031d4631a2001c09101a2008c0018d6d000202ac10585830a6e36b42158b0a8157000c0ea8d6c8123034401180031ada045c00080d1000635b408781f30412024405580b707462fcc011816105321afc16082bf1b4644ec783842283e7008c75180031ada074c69580d118d21b3c0ad8cff032f1404096409181a2008c0018d6d0122045e028926e81232fcc01180d102c231a407583a30122369c225805f05821afc6c482b9057e045a0b0cfd71c4e1cc2087c0231d46000c6b6800101a2082c0e98d2b00462fcc634815b19fe10e47138e8a81a302446d3844b00be008c0018d6d000206cc0d581b519fe357c0688c6902b605a46958dad03a6043c108816102a5063e1c6815482c3000c6b6800103a608440e68daf071a17720a9c3a318d203ac5f986bf00a2000476c84431b1242c482582b9022f368c89d93af1b41043e01180031ada06cc67f80d118d205a46d680eb0356357c0da80911b4e112c02f800117e616046d786bf039a014476c8443209602942118da305721b946328da081a33a8c01140bd9b4e4dcc1f48da9083616ea048c0231d4631a401180031ada2fcc0488cff02d22bea048ccb1087101a600093f68047008c034407598d200ec02a84ad077a0eec6d48da72826)) (q (ReplayFast.packedGroup 6 0x184216842f1b520ef45678daf00da0c846b64043802a015c0028cff002e040c69581051abe07640048dab008200042058db11c5610246b68dad0aee010c32986591b66368c22a82e11b52024c18f40439b56005402b800519fe0ffc6d3844b081236b47158d6d008201e42648042802b002404480011b12005414c88eb054e3eec6d140159b5603940028cff008202343788ecf011e36c403a804b002e04146af8083002a000c0008e2b08120ffc6b68dad1b4e15dc7c1844b07ce07242dd883d1b5d023e2058075801201d4011cc690006203a00bc009000a33fc0208003002e023c634806115be203c21686e305323a6c0918499004601d412285b3081d008e0028cff0082000c011808f18d23e6c0304091853e3bec6d040758532022400080751f7623aa047c3ff1b56005c6d68023000a33fc02080031b4e023c216809102461c1c3d3939f1b5e12bc2b884f6812336ac004801700460ef4047842d081602446d880bd0ca6174205ecdab1b4e112c072800519fe0104001847502421e1a048c4991b5a15bc236804c811f36ac6d3844b002e36b401180e5000a33fc02080030002023c02186f10dea3b3c382878d024611bc593857109c635b46d783e90522102c6d886590b760b846d14023802e36ac072800519fe01040018da9085e023c37887050246000c0028cff008236ac6d68da9085e018463480e5011e1bd43c6844908de138c7f4854c802f10246348dab01ca001467f80410112000c38188e8801319446d5800519fe01040048da9085e112402140098122005c6d686511b56001467f8041000600246d78571089a3c4c58240098122005c6d68dab004635b42bb80091609008e04883bb160a021c0028cff0082000c56f8061085a137456785050046357a048c0170ca236ac0028cff0082369c2258043085a10bc6d483bd25de36ac6d3844b1b5a194400180011b5e15c478993f718d101e6225800519fe0104021842f1b5210b407280030aee2c543c4872903ea224c0e48d5f159e36ba00bc4090ca236ac072800519fe01040018c6915be018437086eb085a10bc38c878d1b52021c03883fb1b4e112c23a856f002e36bc12c92e91abe141454280231ad9005e001873713da35b469591d30222005a03acc691b12000c6d1913b12dd00d603a83fb006901d621d80011fda00148b7800108763fb403a8533027101d6000843b216201441de83e10c561bea01acda700a210ec0008fed21620ef4256800519fe000c204840709fa31a46d58db107c200f4075844b267e3a84095800f0dc21e1c0808765006a02f469584c121d901c61de84ad010e000c00083fb0812101c6d38c691b5636c40758adf089604ac37087870eca0f941f480150b7600d42308d2b098236bc03681471ad901b60028cff034615d40044035800601b4720844b010e000431d881f22ee35b46af8daf05222b3c41e82df085a36cc79b8da28047001467f819d020a1b8437187190dde05e40028cff033a00040e68daf08be221c4398074802f03940028cff1abe06740828041000600049fb8c690e063a82009c08506e60a4c66e8ca3004200d4a0d93d0800f20ec00084752802194c6d182271b6500166d580711b4e005c0018001000a1e1c37280131b52001c65c8adf0455001e21d842a800b01c46d380070122008c6d6844b00aa005c002856f000607dc63480eb01a201e42378cb91b5210b456f83e10dce103c39487a50b66153c27c84ad095e12cc6d78d2b159e4d9c6af88931ad9024600b8b9c80f300142b780eb01a2039c2374013804636b4767801326e5001e6d3844b002e00142b7800100f200cc1de83cd1b523fb465c80e5085e001c2378c690f0e0244767870080f312646d380170006000403c809118d2037c3c386e515be32e41e8842a81bf03ac0118dad089600142b780d108de32e4216810e812312646d380231b5a112c002856f0006092c27b840b07aa1e846d8876501220fa203cc4a70932369c0118dad089600142b78003095a13dc3d087a30eca1e1c9b98da901be154c03c40dfa392162a03cc45f271a449c2168cb901ca11ba038cb051b5601c465c8079000e10b40f9400780062b7c375878d0dce1ca437186ef01be005c002856f08de113422784491b5e36cc6d491d5010e2b546af8da31126001c6b64071802e000c6d583ff18d203ac06887870dca4f2c0388d891da60ff44ee4079802e00142b7800100f232e421580a11b55034600b8dab000210ac002856f01d60192050c00300020ffc1fe8c691b6203ac03287870dca01c41288ffe80f30424695810b1abe072c03d805b0056008c6d680050ade000c0008bf307fe0ff46348db11b56037c56f80a10dc206643848d6d1912207c6d784ad03ae118c2f180db1b660b347c74023800a065c00bc023197206cc6b681af1abe071403d8195000a15bc0018dab01de07d4393872b0dca1e3403c8da700be112c754801718d23c2c9e5806508ea0bdc6c483251b45005e6d580791b4e112c0118cb9036635b4002856f0006065407780010812005c6d64079960a008c65c81b31ada06bc6af81c5000a15bc00181951b5603bc0fa87270dca00045f993cb1b123b644974065885a10ec400846e804700140ca856f004631a40328d6d1b56002606f800315be00243738daf0e5221e203acda1100a) (q (ReplayFast.packedGroup 6 0x36ac0038da9085e32e445a83bb00a2000c0348c69000a33fc01e80eb1d421b8c74d81951166357c082812309322cc41f04009800601a4634800519fe00f40008dab01d63a84375878d000e36a422483fd1b6200246d680231ada11bc23885711b5e075c008400987f6000600780231ada06540048cb91b56006400080eb002900060038da90002369c9b9876f0dd6003c0118d6d032a002465c8019000a33fc001926d002b3a04634400f800200646d380231ada001c6d4800519fe000c6d5800f1c5a31a401e80eb0029003e6d580011b4e001c6d48bf30ade003c00b8cb901ca10bc71240179fae11040b0400f9b56001c6d48da708a201046344001804635b400c81d30002003c1058017001e12b40118d6d0032074c5f981550ed200d2020c0231ada001c6d4800519fe000c01e80eb1d421bac3c6846f085a10bc45a8cb8806b00148d38dad004635b40e9800719fe000c000820902aa4cc41c28d5f284a2d641d2892302e6244a00bc00f095a008c6b6801903a6001c6d4800519fe000c00091d3002e04543a1820b1abe36bc295850911be140408d400f895a008c6b6801903a6001c6d4800519fe000c0ca803518d200f4020800f002e05546af80450b0236bc6d581cd0a1203ac9bd4045804635b40009430808312b400c8da71b5a12bc6d78041003e0782020c4ad004635b400c81d3031e008c6b6801903a600042568035042206540118d6d0032074c0028bf30a7205540a88009081e1da40198cb909562cc41e0844307c100d625680231ada3ce400ccda7004635b40008d2b006a006425a84b31b5e36b43a181951d46002465c4019803234ac0038da91b4e01049b9404386e63872020c00519fe040c0038da9076a1144001800117e61d9c3b587731c82105c8bb881f1b5e357c041883d10a20fe41b986c5148500d66958da7000e36a40028cff000631a401e8041006a4dca020cc69003234ac6d384ad096a12cc6d78dad004635b42c081d7000a33fc01e80071b52369c1da8451000636ac0758ea10dc21bac3b287630f1a4edc576841708e218cc28292f31b65006669580191b5500d63b5876f1c821bac635932a803310b40028cff0206001c6d48da7076a017c0118d6d00fe000c000842f1972014445a90b1116606540da8d5f039600d407580f118d2368c20482b1057636b46d08d890966391410c8018806b072c0028cff0206369c0118d6d000e36a401a870b0e1a1c6c52e8179059a14246d781d710b6119c6d982d305ae368c1588da0806b072c0028cff0206001c6d48da708a2017c0118d6d00fe000c9959177096636bc6d681d7081231a401e8ea102a602ac37040238082369c0118cb9006a36ac2ba81c9000a33fc00083fb07fe36b4634804301420112020c023197200d46d5857501de07240038da9000600041da804b1b5a12bc63b876b1d9e1ca43c380411ef5012e0118cb9006a36ac2ba80ef0392000c0008409080e04ac3938787008207d2022c1951fd9010e01e8ef91dae3d6a01ac0071b5200d42248daa808306540328fec806b00d46d68daf000e36a40028cff000600046d5802301de15dc65c8081107a36cc0208c69007a3be478986e10dd6195c028873f0f1a368c03280a521360c9414c8da11b1208648ad4041806a36b46d580011b5e008c65c8081107a36cc1ff8da7000e36a41da81930ca6415c7678787162900d66d780071b520fec6d383b508a2001467f8003000210242038dab18d236c4077803d1d4220ec370876507ce20f42dd40119076000432c86531b462da46d9400f800a33fc08081030021001e003800519fe000c0078cb900e20fec6d38dab001203940d1819d1ada357c2048c6911d21b8400b8d2b13da09a46d740178222474a007c3bd000a33fc0018001006a10ec02880a3032a005c634803d1b5603ac75086e31d36003c1f084990246040c0828d2b2662357a007c007080e000421d90b1267e003c0208051000210ec051845f21da4962020c43b2051005e2048007800e0ffc0208cb9000e011400080170876028a00bc0431b5e36b46d384af1382001c0028cff002e357c08280411972000c0ca8035087636ac2b887db081614146d88c550b7617bc49a4007808636bc20880071b55010e9cf8041197210fc21e86fa802f010465c80171b5e117c28f9126802f36ac0208cb91b5a104400185710096010c0d58d6d03920ef407781f50e4e1c8c39587a30f1a10ec39b842508ba05ec00b4043808232e420880431b55012e6d58041197206542088043800e3f5c21e87310c5a1bea003cc6901d6001a020c00519fe069c0044023800a33fc0d18008800f36b46d4800519fe31a401e8059000636ac2b8844d1d423c4c37086e70f4a001c00bc7b30eca11342b88da9000611742308da71b6612bc32982fb0b8631dc27c86350d6615241db8c8b0a25001e6d68dab0ae231a42268003000a33fc01e8ea10dd61e34237842d084e14146348dad1b56001467f8003007a3a843708709155634ac00b86eb0f1a1ecc2b8844d000e369c2578548800f001c5874017800a33fc0e981d9079e35b200ad3f91d410026001801500ae010c63480091b46005c4ee906f0532024200bc0091b46010c634801500ae000c2d9880f05320a7c57c40098086008c14c8c69000a33fc00b81051abe00246d580410006) (ReplayFast.packedGroup 6 0xfdc5f040a591e62422050d3310cea3f42049c17d207d0246118861c811b0fd435588f509fa4e22041cb5916b501e614a8093150e020c55e809115ae11f40468695198a47fc51792a10c562ab4594892f15c224ac03c880b0f560dac2868dfb0c62150c7908aca81270e2c4d24091811a1a540498ae10a5a02840488cc524c218ac51740a18d2a20cc5a7409181262b842968091011a06940c38e59041e155c0764093811a1a542b781ef0c56024c5438d6f0716484a049c08d0ade07bc315869506ce35bc8ff40918a6202343149036811b0234565808310ea2af2046cae9011a2bbc92e880b15d2411c0468aef0b22350a046d047011a2b845748083157a0fd427f890f09e61adc40582230f2222ac7778ad6811b05740418abd09de0244574408381062754909408381060234574853d283607ba046c08d0172002c0418ae1121e13d4048c6b710161f2c2af408d81062b8454d808d1596243c0f884f50da61adc40987c50af6150c417918715dd023654d808315c213a48b488130f8a243c0f887dd0af62b5c2a18487205e295a041c0832216267a041c08315ae14042904083811a484c041808d12ea442c565848101221eb440689e281232ab414a8e0b071625fa047c38d0171023629a808d040a442c5658083155a0a540ae86b710161eac6b28543119502360468ae928364af2046ca57072e088a041c3d315d2020c34b9427145e209466240878c621872041c53b0d2e389c5a740798d6e38040058a7080eb053c089898a80e70934174800080e30934000406d871a01a2035c24d06c20002034c3970889019618088e480c3026c163405f8c660c04154405d863a08fc95e805d00be01841b28d9080c30bfc17e89b280bf017495e823f257e0c741b28d910602287202ed2bd149e017418092be80bb4a14030805f00ba13fc9fe929d250a411c03084e10d6e20543b08a4f199623ca030d2bd253a411c95f806114221a7c4d78b7880c34a74942805f00ba08fc03093fd009e3eca030d285257e08cc18e929d257a11b450f83d1280613bc1b28dc680bf4a7418e928500be411c18e8365080e372202fc36511e613b46e3405d937208cc511404f8a6e14e42a7404b909e01161768338806b0804596401794aa1b6403986d6802b00d400589c7006a0054000834b00162bc42df8017000a001c34a827518e6098c3578221055e38f201ac04f002a000419b800518f201140258cc7006a36f2027c005002a001c00b88470d5e1a540278c9d13123a1411e88b91c7a017c1ac404b802a0d2c0038017043e098a022c015000e00144ee845b008a005400289dd0696001c00b800100ba1a546de807d05aa012c32880cf1af2377c12d8de71436098a02fc4c7099a103a025c017002a211c4c48015000a01044ee4045802a005c35785d906b101061c6831c806b3d8c5644017810e20ec6ed8081198e0f4c6ef842f10e1005600384ad043a00542dc83f50cee0cdc00b8083010e20ec6ed8dd51ad64edc3b58e41223e0d4c69e40178d2a00542cb8007043a19dc941885e802b1fe4003c017000e405c2cd83cb0c46498c1e981a5000a29042128a4504de17cc00a839f006a0c441b24035810a020441d88d1116e42fc45f8f8b0592104c1418dbe802b005c00280070c46498c80b859b148a09bc347835b124a0054664401787a606944e3400787a606944e383d3034a00d434a80170d562cac1ec859706960bac1e58019091a005c1a5899707b21a542cb83d3034a00d43558b2b05d60f2c00c869112aa097424880070d7a0f5400292590c96444c020804501fa0c74970838b097a2dec1b0822522862d644a7894d123e505449d84131a29011624892e116f60d840228b5901a60892022ccf31a0209dc623404181b62cb41cd89c88033327c8914017800e001400b83d3034a001c00285f305d20d141c6824f18de372413d8d90802f0c7416f838d0752099c137400787a6069401a8005267e4f5431583d910be163c2cb8af1147e001c0448019058a22c407b8967008209bc0228631002e0d92022c26f07520a2a020ca15142e279c46d86332076186a00cc08905020ac42f98a15142e279c96287e50f0210d421b841111b611b47e68a04800f18ac99f93d50b2e28fc0d28619138e09bc1c5839706b5001600383d3034a00640028035810a0204011862b0591008e41d8081010a42dc0358858800b4fec0028ea30032001c1e981a507b210249fb80fb01f24f5c72f80230d7a0ec42c6824f1b8a36446db82a3197d008e2db8c711322166413240058032001c1e981a506964fdc57880c5018e193c1ff800480330f6400c8e28800f012466f8006801320ec043835d02fa376c45f88d1082622da003c0090092001c4928e28800f0024003801981f62482003c009000e262400c8f93207900669ab8008802f2c6c7904015a66a1cea008c71f12b5003e34d815d0d6619844ad4009800e012471480bf193a262406380c3018a3cfc059834b07fe0f5442f84090442499c0078ea30d2a28d43278927071a11cc1b080050011003e1ea8007009238a405f926710be088420483ff193a262406380c3018a3cfc75180b306961a541b28a350c9e249c002847300132bc425d829b1a11001e34a83ff0b5e10244fc400580d24e043684003818a0b84a054001804635b4004842d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc3548361028e4d742c481550d82054ca148a0b033a509c0ac41538a6e051c2c4855b02061b04354911326ba05542c683610c2e1004206862521d2360c1e3914302ee000411f80a502fa2db45784147820619fc0a38f8d0c2d051e08186a90cfe0f4429b91131f1a051c2ad8581032d051e505819d1082509c02e41038a6e06641e8911302a6040c7c68e0d1416185c31687fd00ba068c0a385810d46056611f8d3d1af2366c68681590149051e29b86c90b12294c1c58857028d068e2ad838d108206761b081db1a19040e29b810308ee156c50586170b123c0460f41038a6e1ae486d819900260674081858901ea441a081c53703321ae486d819d0346004c081841c833b1ae40ce81a39416185c9fd8c1e833307549ae41038a6e1ae407a80f7020616220a9c5372226004c40d8585192e156c0cc86b921b64ffc4518617033a081c1018152833b239c06d82df0cd5066629b85850ab6206c8898f8d0c2e065e9ff88a2832b070475188ec832713ac89f418f8c461a549b1418b948222120c4c00b0d65061e1808c4080bf180402f411f936e047c4a9418581ca41da0bdc69d146505e62cf8d2e82e714c40f1416180f22bda0a9c6250a5105062bc8f208267139431e41238c020faa06ccb5709e1029e29c8fb2805f165c34a862b267e029c4f88955065600ba039c12301b204cc5708ae3137a050453480b906c22b6c1dc860f00e62b72099c295026605061c680d8826726f40998adb07aa04cc56d8ae314d2294456e81231426202c3c88603156a2b0c24e8e5a8273490c1cb83d315b604ce1118ae281b303640be8ae282570e7c434412392da034c0d640d9872e490a062cd830001028631385f725ce178204cc30f03fd011629d941a8027004c04c80450097037c0be40458026026481f401396824d4c86b85570a5a004c050820303524e642938689008a061402540a18a5a155c2c281970027004c2ab852d2471004e05088d50aae1aa41cf90d70a5a0314025820308c2048c29381ab194e14b41cb80132836026465440138a5a155c29385230d52120c02288d5072e026406c86fd06aa004a06cc49300ba0d545d182c2818b02841cf8099041203f41cb867323ae2082050c099018a155c29681d501420ce4344867f0a4606241d080d91f1a40a2050c1d5013203140be90d70aae14b432382ed107e239c43983a10b0a03e41af87c903121824133800116b23f340508132818b04ac09c80c5018e155c296864f06721a24291901f02c218b4814413983aa026486b85570272051c176846107424714104413983aa04ac0a980990aae14b419c86890a464e64827813901b208240a0816111220b0c3bb842482c3026402e41398aae0ce434493990132435c09c80da82a7026486b89cd10e505060d585168273036468781871a2504ce6808c4719a209c446e412b8a5a506c04c812782fa4a7204cc38b01324d4c102895a81330e2c296941b024e1e6c04c812b01ae06349a98031003e22cc1d68e1d237a0b0a095c79b21ae04ac04cc38b0a5a0264713412b8a5a155c1c581270256148c2128033031a030c596412b892a1d6a093c5570a5a4e6429389fd09263844646410f95b2043c56641238aca1184525411b98fa2bda085cad90236049c085838b23c6048c57b4127824e01a427e84e1025604cc1cb926482672b3453987bf148d04ae2808ae2822f045c65a4127821601a42808ae315ee07ac4bb8117024713f4566850115c613844378aaf25520a5208dccb50a02045e069861e8217042c3dd85011056187a085cad909fa14040348cb5021613845718acd0a8a291c3e083d10f56043e0778aae821707940f4838d229903b61ed81a480db20ac222406b88c63f8a034c065085a03b2032c0651212045c488406580ca243c30a8065121e4f4c485862300da116499f8a4500d201aa036c065121e4f4c087890a80cb0194488406b91ca01ac47c406582ba042c1ea89010236019448185a70db90196032869f00da23e2032cec90c621564413885500ca23f42c381218716235a08dc2951216127c03288fd021f0e34087410b87aa0d8c47f890708da208c085819502ba1adc8db80650e9103b6488811701da242208bc223011e01a2087c8f90b72244405c8909034a46ec03588e48217235c6b3838b11f903be6b2829481db0f4c47f40e785d6440a02cc6950c46498402c40df872e0e348ef40d18d121a44245895e814f015c2db40839ad62a546bc405981da188c30a80e70812037c1e980ed0c2a21744658623021615bc490810f014e194433382e100b20344041812d16b2311a041c65101be0f4c07686151242188c33382e10216232c2b7885d021e029c02c80830ca2037c1e980ed0c2a2484311866705c2042c465856f10ba043c0538059135a09d49e982dd0001034663c8d79198e03440b2812d1a1901660d2815d08b63cf46ef8c791b7a35e46638de701de1cdc02c844d03921e1c3c186e513ee2b7c000856d06a61452087c61505320c5c096810f034a05741929259064d043e09682990c2a19445ac8d0b1a0e3434226883b18b2007c01980a31c5210a40418c471a0a00ec217818a82172484082c3a906c9040e363866a81db1b1c311924a81cf003433340df8c46185433380cf206d034648f88f711c5033e2c1857f001902f634a87108157) (ReplayFast.packedGroup 6 0x14040fd918100b901c656c813300e105061e88ab282670f4c047c08f15a101c656c89bb0c162a8c034813300e613d435b881110261b6c3e280270d521a940a08a6706c201c4569413395b226ec0998069004a08c43058881221614d42808ac10fe613b456986d507aa2b42099c13300d104ee40987c510221b6c4da413395462b644dd860b004a0e345338133026a0e2c36f8a7c82672b644dd860b156613cc35b88130f8a204436d871515a20cdc1b0813315821a9c013838b00e629f427f80a7247904ce34a84ad027604cc1528d3d056e140c2d8892e83230e044b5417f97862eda0a3d2fd025903660a3804d0a361d3406c416f96b2002c0ed41679af2059c6f1416d87620c4c9fb41418d521a9417441298b66185a092c3d30c2d03ce3198af481cb14c47ab407587a6069201dcad91dde1e3c3d48fa90a8600ec03a884100e63bbc3ca877f0fe22bda03acad9007639c44bb838b00e900ee56c8e711dde1e543cc877f0e2e10d421880e5034202240b8929d15ee24b481f82990fe22b8c29c8069037a06fc0f2811d02de05b401d8f4f051101fe117842480fb004c270814304d646b40e68fce80f70a54557897715b22a246598a3080ef01dc44f815d052a495c804407780fe01f403b880b0fbe01ec44791cb052901ee444889f00f60e8c0be839d072e0ab40798345113e057403f807d0c220f4c4e9822d205236fa079c89f02ba01f4308822d1b7901de44f807b074605f40ae86b702aa01dc44f81cd01e501de44f807b074605f40c4869b111e057435b815509c2004c1cf8fb30a720e5c1ce85cd0322013c756807681e720c427a88c080f7227c07991c3113e01ec510410d82aa1ada03dc86b10160a543ef807f00fa188433c875d00f601f443140f3871a21aa03bc39f00ee036c19b807b00fa28b46b1885b01e603dc1a38345100503fe0ca8f3f0bfd03860f8806881972eec5da8657178102c62618ce51ae635dc6578d51016235c2064c17d24c9023664182c480eb2454544402d80aa121434b83d5005a35ec35588f51aba0234018802b0d7a052c2a881d707162dd45218c92805b00b406483d707920f4424286970d4e032c35e8983006e01540ee807501720324353802d07920f5434b819723c5032e06483d707aa1a5c0869032805b03241eb83d5005a00ac0e040c980ea01540ee80b915e216441e881e101921eec065883b118e234c45b88bf141e2342065c1dd09fa121402a817f0d4e1c3c1f880e08193121427e817f03ba0f548668563033e06a40658b7480eb077427e8055090a01d418a830d062605041c5873b18c501d60ee86a707aa13f402a84850d2e07a40a0856b0ad201d426d83ff0252032475d80ff012a2cb2064c48509fa05fc092869700aa0f540ee86a707920e2c0d98a43058638f406441298d4e13f4242869700aa0f540ee81e9028215ac03a84db07fe0f5c48481eb021a0eac486410d825204344c541eb83ba13f424281e9028215ac88586a707ae0f241ea83d10d2e0ec41c5838f116a082c521850f017e438c71e89ef2066043401b41e983ba0f5c1ea83d100aa1eec1b0865b0d9906a60ee83d100aa0c6c0d487e283c73bfc16541e1960e077688581dd0f7640fc02a817c83bb0f541e8805500e607740be8aea83bb05840be8af1155e11b408d822883af40fc2ef92088197185c13040c9866a274202ac0550d2e0f543578485199901561ea805507a20e3406480cb22160b6c3dd858f072e075c039926514ae255c22285a5230e13d43e78aa91572281a0ebc00b24c9032e064848507ae077409280550d2e32dc1c680cb057903260ee84fd090a03246a081d6819307741e886af090a1a5c35e83970191077627e83d107aa015435784850d2e40cc1e48f4702fe1af41eb81dd0f3e32ec0f040c9819217120ebc1d7025107862d089d1019300842f2405580aa0cb41978d3307aa0cb4197805501923b0c0e0c12903d240ca02ac0c9065a0cac1ee805500ae014451e86bd03820782064c32b065a032427e84851a821af451e40c98192078c27d853510a5078e19680c9071a1f4410640c983c60e3406441e98d7a090c3cf41e3865e1a5c87085350d7e506c31381e3160e04a20f1c32f0d5e121434b867b13d107862a791e283bb1abc0a681d70866124440b81dd0ac20e5c0c841d797aa04b41ea8697029a1abc2488e191385074e0f481ec83a315841a8936a831b3fc49c1818c839b0e34003886d1f1621920e4c3d9079622e434a83f50c22165c0bc8954800f0e5c34a800725060f2c1c68a6107a6069493240078b5e16ac00341c7871a158413591af07163f3c1f683f106a2428421241b58172210a0d7cbb70d7d069e0da83b0815f075c05741a382ba24620cec12d1d463b9c52a41998dfe0a520cbc031003e399c6284159a37a3fd2067c0cf0cd505560aa85a709c24aec0ac8197109626020cbc17d02ef0e5c4ab41599f7a16d40764155852a088c0aa837900d213b41cb8a7a82ab169c0aa92bb044605740ac869d02ee0e5c4b4417782ba169c95d815502b21a7427082e3151d0566698859309c23854118854f05c6142c0344155a576055432885a30b4e0f443178fbc82ab4aec0b085a70a6a088c34b84e1073a1afc313839712b6215c43f41538b06506a0a3c1f9129625143028af082070f4429b91130206)) (q (ReplayFast.packedGroup 6 0xe3403f4035871a01f405c838b006a47c203fc0b923e100d659d807f0ace159406f8b75006a339a03fc0df071a02e41c5807d111601fc2988e270d0619fc0b985250d922cb4189905b06aa47f203fc38d017201f41c58a8114d60ca434f8295002601cc06f815d23e201fc55b84ef0d62039406e8ac481cb202c55b8aa708f61ffc2ca8ae510521a9409d807880ff0a5406f838d01720e2c03e8697033e292c0168079082205548dc8ae50d4a1f4c03f40df871601f41c680b9145101f61ea86950026037c0728533254215546b7818100fa16c40ae89671fea0374281815101fe0192072c0df07aa004c0728503071a0e2c2b0848d01d60f4c07b839128320e2c88690bd19aa063207bc38f091a1584a0c86a707160e3434a88a51cea180c075910d0c9e0fc40e840eb8d4e1a543498721102d03961ea812d01ee03943518d0881cb0f5407282e7114a2a0a072c3d501ee039400980eb1752282428c83830612259444a811e81d70f5407b815d0d6e20443ec8ee101be03ac35e810109760f5407b80150c223482080c6510b721a6c2ca8c850c660a042e389db07c604a420740f78026071c0a140eba8362a0a072c69501c9037e34a80e5034903761c687448193229400480c8812722948ef80098c2a18ac452839701264b9c1cd866f10d20f4c0044093872e15544528092818329cc12689c6817b0c5c9f740b7825619aa051c83919ba008405181e280e302c42a2807081632b1c53d89b9067a2992054c0591686249431184a2811f4b9c06d88e705be19a2045c059071a2d0a03dc08f0716188c7dc895a80ef3a1466a8496802b0e341b2801480db29dc4d8818714e9015602a898714ed0156039849d0056204c3e288110db6002c013403380e6009c4bc402b806600ac0368055039a0f44397402b839a01b402a802b00b901b600586b706c6002c35b84e1014e037a020c611000900ae015800b0d6e062434d838d02aa387c1cb889880570e34015803380160432015c02b00161adc27081890d360a6c32091010c260fd49448b3706a61d02015c1cd00161adc0c48699090a0154015807309ea0f44036854e80571a5c948402380ee3a3a00fc023022604541fa84ad0222042400f8033098213f401540338b7200c42e58ddf1a1a35ac6ea840f1bc6293422583e91c563a8c06e876b010635e40b387290aee07140fa403182fe306a015c1110066428c08a92770046044c1fa814d017a12b40888033003e00ac6b58dd51bb6379c284914f18bd00ae03b81150226040400f8031081a173c2e58001182a30645c38c171fba2f8407586ca8047044c08a814b017a00ac01182e10082036c32190468083008c2fb8113022a0fd40a6814b0d5602f40888109005600c406380fb01ee03f414e840f1642130c0dc85f109c2130427e82d9093602c40ae899d1326074c40e899b0e7a2dd41fb4023822604541fa814d017a12b42dc81090062008c14e800102ba01046838d031a02112c1f482730cb21832020c5f7008227744e340418bee0444084801f006238ac7518a0d037225641218ca48047052c01589de8033450c03440158c22008c1ec8179003208f41e5801510760f6445c86ad0d2a165c308802302f200640d881c920ba2b9c08a925b027e0f54034850302a6450a011c01510761ab434a859707f600640d883cb07b222e482e813f14be0e5c1c68ca88033005441d86110b2e1a5435683d927aa0f2c64f801907f60ffc09f885f06da0e5c1234019802a20ec4cb83cb0d2a165c1ec8c9f117218449ea800b07a61ab40bc934110be041c72f8119132a006200ac61107a6165c34a86ad011601040bc9341002a405c4cb83d927aa0f2c72f802310be22e464f8119132a125400cd27b01521fbc03d40158b2e184402093411baa05e400a801880830fec308808b00320f4c90a8ddb1bbe1ab42cb86950bce25cc020898901022a3445b40418c2216e41ff8c790032179c00083370116377c07582551b3616d41ea8de307ea165c02080590c8a0a1451d900d13ba36f405a9119198e3abc05b40419bc601044ee89fb13e6139c4884019811618442cb86ad0bda468c060825f07de0f4c90a83fb07fe165c30885ed0d2a0f644d0801910be04fe08a925b04ae01a2045c08b16560642045c18f0b2e01d430881792682375400ac611016631e46ef80151bb6118466040158896184400a85b9276e0ed43b3876b0ee61bbc720834d07aa18442cb86950d5a417409f885f126602042828cc7082a23840458184827f0cdc08081150232496c69e8d6b1a1a072c0ad813e831f184400a818e832318448d1818f82aa0fec6f1414198da450a09cd0c1083d04cea29847f052d01c65338ad313760cf453e401d803a01c456c408f80b22d0a038cad700e2023c09988a5031e23ea099cad700e2023c4528ab08207439459640e182060f44096400d9d9213fc2ac800c80e32694920401d95b226ec305807115220c0400e8aa301c201cc0c88ad90a72219c1b2806902662acc38a8ad128364a2a099cac100d213b444085011672371c2c6855b10e50386548846d25ea4a2c27784e9156600b4560401d80e22b644dd860b003a038435b84ef0281038654889bb01c220543b088d91521007656c89bb00e22a44180801d21aa20543b0813303ca0e9a099c071027248bc4b586511036) (q (ReplayFast.packedGroup 6 0x189c1ce8033256a009428181a3183635bc0998029105215ca014cdbb1836189c32882990ed20004046821b0cc6377405b86c91bca113c22f84631bb200a41434035801600cc00781cd0c2a0f12003c397001e001c00592211032255a003c033001e4ad401283d314ae001c02a4033801e009c01a80110056202c019839724d2488201ac013003900ce27080a702a9009e007804a804b00d435480110d4a2bc401980250d4e001400982ab004e1a6433f8a7315d62b6414a803702c201145578041009e404418a86310faa271a027caaf082628c43f4838b1511010614a841315d62b3453980250c4e0102022c0e10c4a24ba01bc6a900220a540198aeb0d4a2bc4002801315b229cc2fc8633008a1064518827f138d00d635480110066001400986a515e219fc01a865115d62b6414a8a9d0236282c1bf8a31006e01163328aae806f509c0eb4035800a19fc01b8e0f006900de35480110d4a2bc401980250d4e001400982ab004e1a645398acd15d62b640b08295155e104c01b804194621fa45448069191e139c3ca81e70efe48dc4bb403795e2189c1ae80c1018900d63548126806700cc002805902c100ce0199181000900ce14a800500261a9457886a914e62b645578835138d009e55f86a90023003c0be40058d520044002817c804b16442ca8b7680231aa40088161022e00940648aea804b189c4e386a90d4a2bc40608a731b0600041ae831520220a5431887d480231aa43528af1138e29cc300801114620bf401287f701e61972012c9c715e21f5c0cc4011938e1a945788073157e1a9c56686a914e6004434c80251512009c5758033155e00dc2aa8ad90a8a21ec01a87c2806f00948f140358eb20cf2019c69900221a9457886a914e61a9c5668abf004a009c1e98aea804f2a24194847b0b2219f2012c295138e1a9457886a914e6017c72b40118d4e050a007c38d071600cc0138025001e506c00285350ebe00441b08a49028a235a019c027000a156427f858a804f003c01280050ebe46043158207071a009c1c58ec92116028a013c025001e0014a0d838d009e0d843af8535025a3cfc2c18a4904ae0482008c36102d900160128035004e0104002840d0021009e022815d004a003c03988a500f200cc01b838d25861ad440886db10261f140138065071647cc0e1896880cb00949508065154100de270838d004a003c0aa860300230e2c012800f006e069404e862b0f3e00cc1c688a50d2a0044346859b148601ac7a94037806a0e2c1c68025001e1a5411c823b01660d2c00284050e7616b44fc833525e200da01ac03307160e34012800f00e201d411c823b006a13840aa806b0c061cea035c31307220e3c5ba8c6300d619c201ac025001e229403c8071004a003c3158075016a0eb41d4838b00ee00d408e814100d100d601280772542057435b88130f8a204436d880b0f220114019803500e6009c00e8c3f153d01de0228025001e506c01a83d30a810116012869500e2003c452807502ba18ac05a823b075a0ea41778033071600d40228c99005a258c0aa86b710221b6c8ff91f714da259404184c30b5a4f1203ac075004901c6012800f283618ac03881a508820b2a038c38d0fc6009400782390716506c1d58071034e387487140718716003c01282390c560e441c78e1d058e391c42d4033806a0074012800f0d4a0e341c586a702ba055435b880b10121eac3aa8033254232640398295016201c46b2806583862a7a019c025001e22940ae86a702aa1adc40987c5006a0e3435288090eaa202c3d5801d071647fc8fb82950162066c240900112e225841b492d08023069409293d4801f009400792a11505003e01281a5001e0194541400f806600d41c5800f018e035c008400f8716215c012803300b206940078695006a261403b892713ca256c29c8a3880ef00cc1c58857130a01dc2ac88cb12b501de012859707160e340d2800f0d2a00d403b40338716256c1c68025034a0e2c66a90c9001e01ec2d683df015200ca03bccd500ed01ee01a8025034a0e2c0ae8cd5001e1a547f8807b1f7214f42d8820f13324a8c252848502aa348203dc361006a00940d2838b19aa4324007869500661d2c03bc9e500ee43ca032c5b51f7100ce0ae83630d6e204440986db0f8a00cc03c400f8716256c00786c51081003e1c5895b02ba1a9c012800f00f600d495080d3035a2c3414a897900ca0dec0e18a7a80cb2894511841302f5003e3528a2b004a0e2c4ad92a1001d00961c8838d0172009403f8b0100f90096012838b071a422c03e8201071e01944438b2d10b6438c04b90ee80cb01f41c6807f004a02240ae83ab0716422c10081e50172033450186b710261f1404b8065131e0d5403980790afa2a9a032cd110a06306ca138a6b158a0a94032409782ba0e3403f80b903ca00d40168069003a025c58b8a7f0a0e2d9a04bc7dd158902260aa802d0369009603f838d017201f401a8139012e031c0128089013e280c0ae80df0aa220b406e86b281bf245c0aa86b501bb202c3bd807315a201e414a8d45154d009603e838b006a0acc29f853d01ba06e401287771251037603e803507160acc29f8ff1237a009204bcb7519cd01fe03e803521a601fc1c888410ab60e2c456407f80fa434c01a872f07220e3c1c592491082025c55d407d8716) (ReplayFast.packedGroup 6 0x8d202ec01700aa271401b85b900061ae402e8063171a2e0432c865727e62e4c5ca8739009e174c3b782cb00cb2e249db8b8a80c700dc00b8055138a01742dc80030d7250340318bf90cb2195c5fe8bff009e174c1658bf51f8a1b843b28f1f17322fda031c037002e01544e2805d007e16e464d93f280bb16e400b8b7f17b62f9409e86590cae2f8c5f585d317d9015602a805d16fe09c45ed405d84ee018a02ac003170a2f7c1368bf0809f00dc2dc8695009e17dc00b8003138a01545c28bdf17e2503412a8fc507ee1a7c37088551d5e44b202ac5b90cae019c5bf8bdb17da04f42e98be2809f005c0018b8d17f230345f2940d04e20152025c0370b72005c00185f3138a012c0278659171a2fe45f2940d00ab0d0c9f9404f8d2a000c34b805f17bd012e34b804a806f005c34a861714162e4c5fe86951416185c0018c1304e200ce01a89c6802f000c34a86b9049200cc30b8a0b216a2e4c6098c35002e00dc5f582c504ee0fdc4d589a9134e195c552403780061a5435c821d006d005e34a8299047e005a019c07100ca01d4032807700aa01c434b80330baa012e003804e80671a5402e83a3047e16e4340867f0bd6101c019804b0cae2fb461d8277007e0fdc03d8c2909ca0d0203dc697136d012e33f8683138a09dc5f08be70096136c1a4836080971a5c49b4033986e308c5f282d304ee00fc02586e10dd21d943a893b7006630ac5cc8ba480ef01c403285db0bce2e4c61a8c3d0cae271413b8c1f1d6e2faa02ac07100ca015403acb93171a175403c8b9480ab01c403280551846309c2ea8c290cae271413b8c151d6e2f8a02ac07100ca16e400186b900ea175461a805505962fac5cc803f009601dc616407580e216e403a40798cae058203ac0030d72015416582c5173201d45f28c2b007e20dc025407580ea2fb4617803f009601de7998f1e80eb195c4e28277026e2f82038c0030d72015403882c5026e301a038c00300aa2f7c033c6950d2e017a032c065068a0d82032c003180e16e403280670caa196461b85e71846015413e8003281a1a5435c8be5007e3f9c6158b99174a0b2c153868707ed019e032827d138901965c68659138a09e45bf805580ae3182025c27726dd0116001827504e62e1201bcc93047d005e60282a117d5000ea08804500060eb407e80550411000e0228003006e102c00b8c6706ca101c60d80690d761ae40b18169178e4d9c0d74037802e1a5c1d78036808b1aec34b804b008a3a8c52a4045820a005c03480650089012e001804b0d2e04b4033806b800e2d62033c0170d761a5c5be840d08422ef2025c0690d2e04b400b804b0a06050c5eb81651779012e00186bb0b9101165e986bb0d722e1c022816500ce06ba01bc205120a2862001c697000e00dc02a83ad006e01a435d86950d2e000c0dd823f00d60fdc0258b7f1e76067452a8b591761012e5e783610d761a5c0b28071176207640a48146800700dc02a806900ea000c025816d00cb077c022404b8752015201bc06900ea1a5402583f703760b7c06d8323075a1a8c34a86810cfe307c0b68bd314162e1c02283f31e2e00da025c0750d2a01dc0dd82df0646012c1d79047183d012e16f8069002e1aec34b804b09c21634142404b80ee06ec0348075002e1aec34a86970d72036c03c80b5237a3d7c7fa933b02a2012c5ac806480f3005c35d86950d2e2fac5f38a0b0a060fcc549926a80ef01d400b86bb0d2a1a5c11f800300d61ec41d783110842201c549850317cd01d600b86bb0d2a1a5c06180c701f603f4210807706320c4c03a807900d20fdc5e78b7f00e205940338bb080f31a5403c80a5208e1aec35c8b9317b230e40b2815f08ae02b45e5407997d62f84005836080ef03f407d80c3002e01a41b28bd318ce05940228067218d000e34a86810cfe2c8c956831f009e000c50540758d2a43045ba823e80e31a5434b816502be2eb40ac8bc4808b01145e3406b8d2a08fc055406596fa057c5d740378d761ae40b2815f035e1cd45e3401f8d0217dc96e4017803e504400b80370626212201bc01f0d2a08fc01a83f707522f8200fc03700ca06ec35c805506ba005c340867f0d060b7c66985d71cba1b1c96e84df003e053a032c35d0d2a1a5c11f8be100bf001c1fb4037806e01566a489ce80971a5434b8bcb02de2eb201bc2df009606ec9978e6d2666513c34a823f0d760d9463387b117a6293c01b80a48097272c00b869500ba334c8d082990b7212b434b83f506ca319c5cf8bd318323054225863b07d22f1c3b3814d0dde499c7ef90c6802f1a5400b8617002e1a54505804b0752307a027c69514f1012e00b869514160d9460f4045970e057c5e940358d2e001a00bc697002e001c4504017808a00d407d86b9002e023a022c40b006901061fb8bb0802f00d433f8683002e077c20691d0802f035c06a80350d761a5434b86b90082394c76f8ea3035e005c0b78c1e808306ec1d48ea4806b00d40dd86bb0d2a08fc3d88c6706ca0294527817501fa2f4c01bc15f02d607c45e38c1b27fa13042c4403583761a543428319047e003c66483f7010a4cd41418bdc8067038c153830280530044049808a800f009c0088033001e2d0c0198363000e189c1ce8033001e4ad41cb8029031629041cf8317012a1a8425b4029800e003c1b28397006a)))) (q (q (ReplayFast.packedGroup 6 0x17dc029c39b011d00f6004828d0046189c0308075056a090c029803c80eb018431382cb012a0e6c03b403f8c4e00cc030402383aa00fc1878071004500fe038805f007e0186038804a807f189c01f82e5072602649cd8061019201e201fcd8700ea07540388627042244a407a803f058e08c41408295014200243358087000d01e60d58fa680ef361c3138ca080eb189c067803080e30a544528007062a189c03891d70cd617dc318807720b601d405e4077862a189c3358647020501c6808831519ce0754313831521ca01c4473407585020242038c20101ea0e2c775898c800f001c575406f800e045a01dc007007501b6003810e80cf001c0854065800e2bc2031c00707ed017e003926480bb001c30f405b800e32d202bc00723c5015600382aa80a3001c5b8404f800e0e22026c0072539012e003903e8093001c4504047800e2b32022c007155d010e0038a9c8057001c5444029800e29ca013c007157d007e0038976802b001c4e34011800e27ca007c0070f3a4a84575400180021092005c4870039001e00580270052004400380ed000e1aa40078073221600543af836501a2015c00f4029802200ac40886db000e003c0ae802907a2010c1cb837900da295a014c00b000e48940144043800e003c008800b002a0f441cb8a57002200ac40886db001e057454c8a8b19d22a5a005c011001e05dc111802b10161f2c005855e806f00dc00e40418a46007201fc1d510e61be201ec2c7008606e200dc20519ce212c29c801b057e4d0c5888b7a806b12242ce80348003000411740398002498201bc0011add00d600085f480670004497403180024592011c00123190086316801a803f0004951401b80021afa00bc001284d000e7c6800180361384000801700061aec34a86970d72102c1ff866924d6282c61e8c13186a195c4eb804c8037000400186b90cd6000400d8c3b0006303c03c8c308037102400b4001802e1a5435c8001009208fc7ee821f13b5000600b84090036007c5e184ad023a00d4000869716b2050c00b8ea326860d9200fc035002e000c34a86b917ce0fdc75182ca8037005c35d8697033a1ae4001801b059600d434a804080373a8c00b4001802e000c60380010036307c00f8403091e306432c8c1f0006301c00b86950d0219fc50589c50be209e40598be0803f306c00d8c1f002e000c34a86970d06050c2568031008e042470c848f01b1006e00b867f0d2e1a0c202840d1836050c25684db006204240234001802e00042058c1e8003005c2048003180e306432c883b0036005c35d858d0b0a03e405782eb000209cc4e2401b802e000c247840d0006123c00b86bb0b1a325c2c280f908ce006c6018021182a007c000861301cd00862028016803f005c07c8003180e306407886510ade112c23a878b0ea23d7c3a38be0802f005c00186b90cd61b1c010801f002e000c247802300661004a028c1a806719fc341840709a9008e33f868309bd0086010801f0046306c3b68bc88047005c0018407091d008609a80170006123c33f868309be008401a8acc8043000c00b848f0d7219ac34a80330eee008c11f829901d2007c2fb8697004230cc5c88c11184a2fec138813d006a170401c879713e5008602d81cf096a0082011c4651ef1008600b86510006308c6048b8917ea008422682d104e2008a019c01700061ae4335848f0d2a1a5c01b803300aa175485a8c21058a017c5f484b517c500e634a89be806f1a5c01b800713f500de0018017091e007c2038003115d0086001940d01e22e1200fc6bb09c216140018017091e17dc33f86970d06050c26c84d5280a4faa00bc017000600dc2dc801f007e00845c28c0117e2503475e8eaf0dc2000c34a86971f8a01bc5ef8039007a46f40978bb4804300fc00f80370b72005c00186950d72017411f91bd0532324c0108215008a50340278bf905a24fc43998eaf0e9e1b8418183a30095013e001940d0d721a5411f8c93042a008414c91bd138a16e435d86970cb2013c1d1805100de00f40978bb308ae032c09e85d31771014637086e91d5e1d449f88303059e2fba027c6b900061a5411f8c93042a00848de85b900961b8475793f106ca0002025c69700de00f409790c6808b007c35c80030d2a017411f8c93042a0b1c01f89c5006e16e400b8b8d1702196432b93f117262e5439c85d30ede019201fc01f006e005c00186950d72015411f82c7007e012c5c68b81170e2e0c0228b9305a203c434a823f053216e4633836107460cdc88c87390e661dbc3a783070cae2e542e9806480971ae40018695047e324c01082c70eee46f434b940d04fa09c45fc8001009605641b28bb302ca0eac5e8404b97fa16e434a869707fa2e645d18bf517ee027c78f81310ede012c5d9403f803e1ae40018695002e015411f8c9300420b1c3bb91bd006e16e434b8c0d170a2fc4a0680451826505c2038b991746303c605809f007e3c7c098876f176a012e375926c807f000c34a869702d205645da401f803e087c02b8fdc803f00dc2dc801700061a54340867f0d2e1ae402a89c500ba30345c28bdf17e200fc10b804f0be2012c60982990596007c3f5823707de1b843028eaf0c0e27ec129805107f602ec1f08c0f085a138c7b0404f800601745ef801717e22e14a068055009e0a647e286e30e5a) (ReplayFast.packedGroup 5 0x102002c00500031a9436480410c96000200fc01300ad0076299801c803314bc00e4017891a0072004c00902c1004e01c8017052a000c0b080450032001c009807308da008c0128631003e0074209802f005a011c81584eb00d100be0228295003a104c0b0846d004e11f496d803b25fe011c270877d0ef21f343d488cd0a1a17dc422401f8716007c969804a803f007c023801300e601140018161005e4b6c013402f80460094318838b0096121c35289f50fce4bbc90a8034804b000c0b08045002601cc14a8019000e007c28887e50f021fc200fc00302c20114009807308da0a542088413003a0e2c0218381003e27d48e2839725a611e42a18029008e064c034402380060584022801300e611b414a8019000e01943198228802700640038045052a000c0b08013003a008c0328a0b0c661992011c045052a004c00e84130032001c024838b00461af401286310c9a144402587e10f26444c43f804709c2019c72d8026804b0e2c01186bd0b9a004c00e80491d9243ec02383990736150c24080db00da1eb40258793109e333c08e885d0942009a011c03300950066315803d005e01940188631008a0f542b7804900321e4401180248033000c0b0846d0ade1a941c58043002a165c31580490fea061c2fb801918e217b42f581431d6e0fec6ee40318c5600c401ec073006600e61c5804a80630e2c0018161008a11b42b78295009e197c3fa877b0f22012c01892ff003900c696983d5004b011c0128026805f011400a800302c20a5431985950c560e5c01488350246007401c8072804b050c72d40238392180a00cc5f70c0200bc032401188da0112002c411114e0192001c009000a000a006c5610039002602f807100b9000e0378003008a004c00e829508260024012800d0d92150c216895108ee016400380111e22009a008c55d00b217dc41d85e10cda0c4400c400d8026007414a8009004a104c006805508ee016400386310c921904363851100ca1f843c98023107617f465e806b09420042011c41300b222a400340099f7a189c004804c803308fc03183651b2d00267de8627001211dc59980bf0d4631fa004c6c52025001600280710f76012a002c627007a0024162831705921e7c030803f004601c4018839b072e0014029835d10d2290445d854100ee06dc0ab840b00310026038804b007a189c513806104620a540048007003a01d40b88027008a11f42d4407580e2012c01e802306ee01d404d88ee80ef0ccc0c1407580120cc41214061802e018201ec03d05620a541b980230012001c03081bd037214f4299811d003a01d44be802680eb00f418b80850c4e)) (q (ReplayFast.packedGroup 3 0x5c00e8000801b104c97f902d0a21002e00280270006006c2b78011008a150c0068295117a1ebc3bf92fe800b003c023801300a201140028757005e01a2002c031003600ac29e806909d6004c1b380030fbe00b4005816110f6150c14a8019071a0012018c0690f861d64017c02b00260e3419d8028805b1eac00d854501dd00261b38008805700ac009401b8026006c015c36700bd006e012801b00e500960128013802600ac1c5804c8027004c015400f805a0f5402e800f00b500961b3805c802301cc0088160801f0094009800f000618bc019400f8026003a012c01301a5008e0408c4e8037006c00f40198032) (q (ReplayFast.packedGroup 2 0x425680050ade000c0a180450022009c0038037254e0a52003c0030c56001c8239317052900060098009004a011c14a802b00160e340148f210c62007c001801b0ade00440248045000201942ca812300290006015838f07223c84318801306ce15445ba80230002003400393d728363aac8714001871a) (ReplayFast.packedGroup 0 0x9400080210a7e007a000c01300a2004c1b3805d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33981 : (runProg 6 (evenMask 217) (s33981,get4 s33981 0) p33981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h95 h98 h100 h104 h117 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z798,(R (R Z5170 u84 84) u124 124),Z798,Z798⟩,⟨(R u100 Z1852 100),Z6450,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2673⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5334 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z6885,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2951 121)⟩,⟨⟨Z387,(R (R (R Z4789 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨Z1200,Z5437,Z1200,Z1200⟩,⟨(R u100 Z2279 100),(R Z7118 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3390⟩,⟨⟨Z629,Z4961,Z629,Z629⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5978,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2487,(R Z7474 u104 104),Z2487,Z2487⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5198 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R Z6566 u28 28),Z1902,Z1902⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z294,(R (R (R Z4308 u26 26) u90 90) u124 124),Z294,Z294⟩,⟨(R u30 Z1081 30),(R (R Z5364 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6915,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z461 u26 26),(R Z4859 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1232,Z5515,Z1232,Z1232⟩,⟨Z2339,Z7186,Z2339,Z2339⟩,Z3449⟩,⟨⟨(R u30 Z660 30),(R Z5059 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u95 Z1600 95),(R Z6062 u28 28),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2556 u117 117),(R Z7568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),Z5244,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1968 98),Z6731,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z319 71),Z4651,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5382 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2222,Z6990,Z2222,Z2222⟩,(R u127 Z3254 127)⟩,⟨⟨Z515,(R Z4886 u76 76),Z515,Z515⟩,⟨(R (R Z1366 u28 28) u31 31),Z5638,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2396,Z7276,Z2396,Z2396⟩,Z3519⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6166,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2629,(R Z7680 u104 104),Z2629,Z2629⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4258 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5316 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6796 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4744 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5400 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R Z7063 u104 104),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z553,(R (R Z4938 u26 26) u90 90),Z553,Z553⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5786 u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2439 127),Z7332,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3619⟩,⟨⟨(R u71 Z749 71),(R (R Z5125 u84 84) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1763 98),(R Z6362 u28 28),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2655,(R Z7763 u28 28),Z2655,Z2655⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),(R (R Z5179 u84 84) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z6506,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,Z2681⟩,⟨⟨Z247,(R (R Z4291 u26 26) u90 90),Z247,Z247⟩,⟨Z1049,(R (R (R Z5338 u26 26) u90 90) u124 124),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1207,Z5473,Z1207,Z1207⟩,⟨Z2310,(R Z7133 u28 28),Z2310,Z2310⟩,Z3422⟩,⟨⟨Z641,Z4988,Z641,Z641⟩,⟨(R u95 Z1582 95),Z6002,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7491 u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3990 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z5202 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u117 117),Z6650,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z2815 126)⟩,⟨⟨Z298,(R Z4356 u117 117),Z298,Z298⟩,⟨(R u30 Z1090 30),(R (R Z5368 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u98 Z2177 98),Z6926,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4863 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1248 57),Z5551,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u125 125),Z7200,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3472⟩,⟨⟨Z679,(R Z5068 u84 84),Z679,Z679⟩,⟨(R u95 Z1637 95),Z6094,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7591 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4172 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5265,Z917,Z917⟩,⟨(R u7 Z1981 7),Z6744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z324 71),(R Z4696 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5386 u26 26) u90 90) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2226,Z7016,Z2226,Z2226⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z531,(R (R Z4892 u76 76) u124 124),Z531,Z531⟩,⟨Z1375,Z5753,Z1375,Z1375⟩,⟨(R Z2422 u63 63),(R Z7285 u104 104),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3534⟩,⟨⟨(R u7 Z714 7),(R (R Z5100 u84 84) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 (R u98 Z1740 98) 100),Z6218,(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2635,(R Z7695 u28 28),Z2635,Z2635⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R (R Z4262 u26 26) u90 90),Z141,Z141⟩,⟨Z969,(R (R Z5320 u26 26) u90 90),Z969,Z969⟩,⟨Z2032,(R Z6808 u28 28),Z2032,Z2032⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z4757 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5405 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2248,Z7076,Z2248,Z2248⟩,Z3357⟩,⟨⟨Z561,(R (R Z4943 u26 26) u90 90),Z561,Z561⟩,⟨(R u30 Z1453 30),Z5799,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u127 Z2444 127),(R Z7359 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3645⟩,⟨⟨Z770,(R Z5148 u84 84),Z770,Z770⟩,⟨(R Z1790 u36 36),Z6390,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2659,(R Z7768 u28 28),Z2659,Z2659⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),(R Z5184 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z6522,Z1871,Z1871⟩,(R u100 Z2695 100)⟩,⟨⟨Z270,(R (R Z4296 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1072 u117 117),(R (R Z5344 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2125 121),Z6895,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,Z5478,Z1217,Z1217⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7153 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z649,Z5033,Z649,Z649⟩,⟨(R u127 (R u95 Z1589 95) 127),Z6018,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 Z2509 57),(R Z7512 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4027 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R (R Z5206 u26 26) u90 90) u124 124),Z864,Z864⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z6674 u104 104),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,Z2825⟩,⟨⟨(R u7 Z308 7),(R Z4416 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z5373 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2196,Z6939,Z2196,Z2196⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z491 u90 90),(R Z4869 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),Z5602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2382 126),Z7246,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩,⟨⟨Z687,(R (R (R Z5074 u26 26) u84 84) u90 90),Z687,Z687⟩,⟨(R (R Z1658 u94 94) u128 128),Z6114,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2599,(R Z7595 u28 28),Z2599,Z2599⟩,Z3739⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4184 u84 84) u124 124),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z938,Z5286,Z938,Z938⟩,⟨(R u7 Z1990 7),Z6760,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2878⟩,⟨⟨(R u71 Z328 71),(R (R Z4716 u117 117) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R Z7043 u28 28),Z2233,Z2233⟩,Z3321⟩,⟨⟨(R Z541 u76 76),(R Z4904 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1381,Z5758,Z1381,Z1381⟩,⟨(R Z2427 u63 63),(R Z7297 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3550⟩,⟨⟨(R u71 Z733 71),(R Z5107 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 (R u98 Z1749 98) 100),Z6298,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2644,Z7727,Z2644,Z2644⟩,Z3783⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4272 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z976,(R (R Z5324 u26 26) u90 90),Z976,Z976⟩,⟨(R Z2053 u36 36),Z6837,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1183,(R (R (R Z5410 u26 26) u90 90) u124 124),Z1183,Z1183⟩,⟨Z2255,Z7084,Z2255,Z2255⟩,Z3375⟩,⟨⟨Z599,(R (R Z4947 u26 26) u90 90),Z599,Z599⟩,⟨(R u95 Z1485 95),(R Z5850 u124 124),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2459,(R Z7447 u28 28),Z2459,Z2459⟩,Z3661⟩,⟨⟨Z777,(R (R Z5153 u84 84) u117 117),Z777,Z777⟩,⟨(R u100 Z1796 100),Z6406,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2663,(R Z7835 u104 104),Z2663,Z2663⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5193 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R (R Z6550 u28 28) u104 104),Z1895,Z1895⟩,Z2735⟩,⟨⟨Z289,(R (R Z4303 u26 26) u90 90),Z289,Z289⟩,⟨Z1076,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨Z2136,Z6899,Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R (R Z4836 u76 76) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z5489,Z1228,Z1228⟩,⟨Z2330,(R Z7165 u104 104),Z2330,Z2330⟩,Z3441⟩,⟨⟨Z654,(R Z5040 u124 124),Z654,Z654⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6038,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2541 121),(R Z7527 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩⟩,⟨⟨⟨Z35,(R (R Z4058 u26 26) u90 90),Z35,Z35⟩,⟨Z897,Z5232,Z897,Z897⟩,⟨(R u98 Z1955 98),Z6694,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u7 Z315 7),Z4554,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R (R Z5377 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2213,(R Z6961 u28 28),Z2213,Z2213⟩,(R u126 Z3204 126)⟩,⟨⟨Z500,(R (R Z4874 u76 76) u124 124),Z500,Z500⟩,⟨Z1355,Z5625,Z1355,Z1355⟩,⟨(R u126 Z2390 126),(R Z7253 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5079 u26 26) u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1675 1),Z6142,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z7641,Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5300,Z943,Z943⟩,⟨(R u7 Z1996 7),Z6789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2897⟩,⟨⟨(R u71 Z332 71),(R Z4740 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,Z7054,Z2238,Z2238⟩,Z3328⟩,⟨⟨Z547,(R (R Z4919 u84 84) u124 124),Z547,Z547⟩,⟨Z1391,Z5769,Z1391,Z1391⟩,⟨(R u127 Z2433 127),Z7303,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3575⟩,⟨⟨(R u71 Z742 71),(R (R Z5111 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 (R u98 Z1754 98) 100),Z6342,(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2648,(R Z7755 u28 28),Z2648,Z2648⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R (R Z5330 u26 26) u90 90),Z983,Z983⟩,⟨Z2083,(R Z6846 u28 28),Z2083,Z2083⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z5433,Z1191,Z1191⟩,⟨(R Z2267 u36 36),(R Z7090 u104 104),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3384⟩,⟨⟨Z621,Z4955,Z621,Z621⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5860 u124 124),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7451 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z783,(R (R Z5161 u84 84) u117 117),Z783,Z783⟩,⟨Z1817,(R Z6430 u104 104),Z1817,Z1817⟩,⟨Z2667,Z7849,Z2667,Z2667⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R (R Z5174 u84 84) u117 117),Z799,Z799⟩,⟨(R u100 Z1853 100),(R Z6454 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2675⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4286 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R (R Z5335 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u57 Z2102 57),Z6886,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,Z5458,Z1203,Z1203⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7130 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3413⟩,⟨⟨Z631,(R Z4962 u117 117),Z631,Z631⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5982,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2493,(R Z7479 u104 104),Z2493,Z2493⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5199 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,(R Z6634 u104 104),Z1919,Z1919⟩,(R u126 Z2809 126)⟩,⟨⟨Z295,Z4338,Z295,Z295⟩,⟨Z1082,(R (R Z5365 u26 26) u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z6920,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,(R u57 Z3034 57)⟩,⟨⟨Z462,(R Z4860 u76 76),Z462,Z462⟩,⟨(R Z1233 u84 84),Z5516,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2342 u125 125),(R Z7192 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3469⟩,⟨⟨Z663,(R Z5060 u84 84),Z663,Z663⟩,⟨Z1606,Z6074,Z1606,Z1606⟩,⟨Z2560,(R Z7578 u28 28),Z2560,Z2560⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5245 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1969 98),Z6733,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2857⟩,⟨⟨(R u71 Z320 71),(R Z4665 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R (R Z5383 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2223,(R (R Z6996 u28 28) u104 104),Z2223,Z2223⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨Z517,(R (R Z4887 u76 76) u124 124),Z517,Z517⟩,⟨Z1369,(R Z5639 u117 117),Z1369,Z1369⟩,⟨Z2401,Z7279,Z2401,Z2401⟩,Z3522⟩,⟨⟨Z705,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z705,Z705⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,(R Z7690 u28 28),Z2630,Z2630⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4259 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5317 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z6804,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2911⟩,⟨⟨(R u7 Z337 7),(R (R Z4749 u76 76) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z7064,Z2243,Z2243⟩,Z3352⟩,⟨⟨Z555,(R (R Z4939 u26 26) u90 90),Z555,Z555⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5793,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2440,(R Z7333 u28 28),Z2440,Z2440⟩,Z3620⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5138 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1765,Z6374,Z1765,Z1765⟩,⟨Z2656,(R Z7764 u28 28),Z2656,Z2656⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z806 u76 76),(R Z5180 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z6510,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,Z2684⟩,⟨⟨Z267,(R (R Z4292 u26 26) u90 90),Z267,Z267⟩,⟨Z1051,(R (R Z5341 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1208,Z5474,Z1208,Z1208⟩,⟨Z2313,(R Z7134 u28 28),Z2313,Z2313⟩,Z3424⟩,⟨⟨Z644,(R Z4989 u124 124),Z644,Z644⟩,⟨(R u127 (R u95 Z1583 95) 127),Z6006,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7499,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z5203 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u117 117),(R Z6654 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z304 7),Z4360,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1093 30),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2185,(R Z6927 u104 104),Z2185,Z2185⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z488 u76 76),(R Z4865 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1274 121),Z5559,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u125 125),(R Z7217 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3475⟩,⟨⟨Z680,(R Z5070 u84 84),Z680,Z680⟩,⟨(R u95 Z1638 95),Z6098,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u98 Z2589 98),(R (R Z7592 u28 28) u104 104),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3735⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4176 u84 84) u117 117),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z919,(R Z5266 u124 124),Z919,Z919⟩,⟨(R u7 Z1984 7),Z6746,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z325 71),Z4700,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R (R Z5387 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2228,Z7020,Z2228,Z2228⟩,Z3317⟩,⟨⟨Z532,(R Z4895 u76 76),Z532,Z532⟩,⟨Z1376,Z5754,Z1376,Z1376⟩,⟨Z2423,Z7288,Z2423,Z2423⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R Z5104 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 (R u98 Z1741 98) 100),Z6226,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2640,Z7714,Z2640,Z2640⟩,Z3776⟩⟩,⟨⟨⟨Z162,(R (R Z4263 u26 26) u90 90),Z162,Z162⟩,⟨Z971,(R (R Z5321 u26 26) u90 90),Z971,Z971⟩,⟨Z2038,Z6816,Z2038,Z2038⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z4761 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5406 u26 26) u90 90) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z7077 u104 104),Z2249,Z2249⟩,Z3359⟩,⟨⟨Z564,(R (R Z4944 u26 26) u90 90),Z564,Z564⟩,⟨(R u30 Z1455 30),(R Z5800 u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u127 Z2446 127),(R Z7360 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3647⟩,⟨⟨Z771,(R Z5149 u84 84),Z771,Z771⟩,⟨Z1791,Z6394,Z1791,Z1791⟩,⟨Z2660,Z7819,Z2660,Z2660⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),(R (R Z5185 u84 84) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,Z6526,Z1879,Z1879⟩,(R u100 Z2698 100)⟩,⟨⟨Z271,(R (R (R Z4298 u26 26) u90 90) u117 117),Z271,Z271⟩,⟨(R Z1073 u117 117),(R (R Z5345 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2126 121),(R Z6896 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z4816 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z7156,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨Z651,(R Z5034 u124 124),Z651,Z651⟩,⟨(R u95 Z1590 95),Z6022,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u57 Z2512 57),Z7520,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,Z5216,Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6678 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2826⟩,⟨⟨(R u7 Z309 7),Z4438,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1106,(R (R Z5374 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2198,Z6940,Z2198,Z2198⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4870 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2384 126),(R Z7250 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩,⟨⟨Z689,(R (R (R Z5075 u26 26) u84 84) u90 90),Z689,Z689⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R u98 Z2602 98),(R Z7596 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4190 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R Z5296 u124 124),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2884⟩,⟨⟨(R u71 Z329 71),(R Z4724 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z5392 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,(R Z7048 u104 104),Z2234,Z2234⟩,Z3322⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1384 95),(R Z5759 u124 124),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2428,Z7300,Z2428,Z2428⟩,Z3551⟩,⟨⟨(R u71 Z736 71),(R Z5108 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z6310 u28 28),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2645,(R Z7750 u28 28),Z2645,Z2645⟩,Z3784⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4274 u26 26) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z977,(R (R (R Z5325 u26 26) u90 90) u124 124),Z977,Z977⟩,⟨Z2054,(R Z6841 u28 28),Z2054,Z2054⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1184,Z1184⟩,⟨Z2258,(R Z7085 u28 28),Z2258,Z2258⟩,Z3376⟩,⟨⟨Z609,(R (R (R Z4948 u26 26) u90 90) u117 117),Z609,Z609⟩,⟨(R u95 Z1487 95),Z5854,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2461,(R (R Z7448 u28 28) u104 104),Z2461,Z2461⟩,Z3663⟩,⟨⟨Z779,(R (R Z5155 u84 84) u124 124),Z779,Z779⟩,⟨(R u100 Z1797 100),(R Z6410 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2664,Z7838,Z2664,Z2664⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z5194 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z6554 u28 28),Z1897,Z1897⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z290,(R (R Z4304 u26 26) u90 90),Z290,Z290⟩,⟨Z1077,(R (R Z5349 u26 26) u90 90),Z1077,Z1077⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z6900,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,(R Z4853 u76 76),Z436,Z436⟩,⟨(R Z1229 u84 84),Z5494,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2332,Z7168,Z2332,Z2332⟩,Z3443⟩,⟨⟨(R u30 Z655 30),(R Z5045 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6042,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2542 121),(R Z7529 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4060 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5233 u124 124),Z909,Z909⟩,⟨(R u98 Z1957 98),Z6698,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2848⟩,⟨⟨(R u7 Z316 7),Z4560,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1114,Z1114⟩,⟨Z2217,Z6976,Z2217,Z2217⟩,(R u126 Z3205 126)⟩,⟨⟨Z503,(R (R Z4881 u76 76) u124 124),Z503,Z503⟩,⟨(R (R Z1362 u28 28) u31 31),Z5626,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u126 Z2391 126),(R Z7254 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6150 u104 104),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2619,(R Z7648 u28 28),Z2619,Z2619⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4254 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z5310 u124 124),Z954,Z954⟩,⟨(R u7 Z1997 7),Z6791,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4741 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2239,(R Z7058 u28 28),Z2239,Z2239⟩,Z3335⟩,⟨⟨Z548,(R (R Z4921 u26 26) u90 90),Z548,Z548⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5771,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2435 127),Z7304,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3579⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5112 u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u98 Z1755 98),Z6350,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2649,(R Z7757 u28 28),Z2649,Z2649⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4279 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R (R Z5331 u26 26) u90 90),Z986,Z986⟩,⟨(R u57 Z2086 57),Z6879,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,Z5434,Z1193,Z1193⟩,⟨Z2269,Z7091,Z2269,Z2269⟩,Z3385⟩,⟨⟨Z623,Z4956,Z623,Z623⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5866 u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7468,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3672⟩,⟨⟨Z787,(R (R Z5163 u84 84) u124 124),Z787,Z787⟩,⟨(R u100 (R u98 Z1846 98) 100),Z6438,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,Z2668,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,(R (R Z5176 u84 84) u124 124),Z800,Z800⟩,⟨(R u100 Z1854 100),Z6486,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2677⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4287 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z6887,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,Z5464,Z1205,Z1205⟩,⟨Z2295,(R Z7131 u28 28),Z2295,Z2295⟩,Z3415⟩,⟨⟨Z632,Z4971,Z632,Z632⟩,⟨(R u95 Z1580 95),Z5986,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7484,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z5200 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),Z6642,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z2812 126)⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨(R u30 Z1087 30),(R (R Z5366 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2166,(R Z6922 u28 28),Z2166,Z2166⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z473,(R Z4861 u76 76),Z473,Z473⟩,⟨(R Z1234 u84 84),(R Z5519 u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2344 u125 125),Z7198,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3470⟩,⟨⟨(R u30 Z664 30),(R Z5062 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),(R Z6082 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7586,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4160 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u90 90),Z5262,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u104 104),Z6734,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2858⟩,⟨⟨(R u71 Z321 71),(R Z4667 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R (R Z5384 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2224,(R Z6997 u28 28),Z2224,Z2224⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨Z518,(R Z4889 u76 76),Z518,Z518⟩,⟨(R u95 Z1372 95),(R Z5650 u124 124),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2402,Z7281,Z2402,Z2402⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R (R Z7692 u28 28) u104 104),Z2632,Z2632⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4260 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5318 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z6805,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2917⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5403 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2245,(R Z7072 u28 28),Z2245,Z2245⟩,Z3353⟩,⟨⟨Z557,(R (R Z4941 u26 26) u90 90),Z557,Z557⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5794 u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2441 127),Z7341,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3642⟩,⟨⟨Z758,(R (R Z5144 u84 84) u117 117),Z758,Z758⟩,⟨(R Z1787 u36 36),(R Z6382 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2657,(R Z7765 u28 28),Z2657,Z2657⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u76 76),(R (R Z5181 u84 84) u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1864 100),(R Z6514 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2691 u36 36)⟩,⟨⟨Z268,(R (R Z4294 u26 26) u90 90),Z268,Z268⟩,⟨Z1054,(R (R Z5342 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u121 Z2121 121),(R Z6891 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5475,Z1210,Z1210⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7135 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨Z646,(R Z5019 u124 124),Z646,Z646⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z6010 u104 104),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7500,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z305 7),(R Z4362 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1099 u54 54),(R (R Z5370 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2189,Z6928,Z2189,Z2189⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4866 u76 76) u124 124),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),Z5561,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),Z7225,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩,⟨⟨Z682,(R (R Z5071 u84 84) u124 124),Z682,Z682⟩,⟨(R u95 Z1640 95),Z6102,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2590,(R Z7593 u28 28),Z2590,Z2590⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4180 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5268,Z926,Z926⟩,⟨(R u7 Z1986 7),Z6749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z326 71),(R Z4704 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R (R Z5388 u26 26) u90 90) u124 124),Z1129,Z1129⟩,⟨Z2230,(R Z7029 u104 104),Z2230,Z2230⟩,Z3318⟩,⟨⟨Z535,(R (R (R Z4899 u76 76) u117 117) u124 124),Z535,Z535⟩,⟨(R u95 Z1378 95),Z5755,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2425 u63 63),Z7290,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R Z5105 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1743 98),(R Z6254 u28 28),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2642,Z7719,Z2642,Z2642⟩,Z3778⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4264 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,(R (R Z5322 u26 26) u90 90),Z973,Z973⟩,⟨Z2044,Z6817,Z2044,Z2044⟩,(R (R Z2929 u104 104) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z4762 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2252,Z7078,Z2252,Z2252⟩,Z3372⟩,⟨⟨(R Z569 u28 28),(R (R Z4945 u26 26) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5814 u124 124),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2449,(R Z7413 u28 28),Z2449,Z2449⟩,Z3649⟩,⟨⟨Z774,(R Z5150 u84 84),Z774,Z774⟩,⟨(R u100 Z1793 100),Z6398,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2661,(R Z7825 u104 104),Z2661,Z2661⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R (R Z5188 u84 84) u117 117) u124 124),Z811,Z811⟩,⟨Z1893,(R Z6542 u28 28),Z1893,Z1893⟩,(R u100 Z2704 100)⟩,⟨⟨Z287,(R (R (R Z4299 u26 26) u90 90) u117 117),Z287,Z287⟩,⟨(R Z1074 u117 117),(R (R Z5346 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2128 121),Z6897,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z428 65),(R Z4817 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,Z5483,Z1223,Z1223⟩,⟨(R Z2321 u61 61),(R Z7158 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3437⟩,⟨⟨Z652,Z5037,Z652,Z652⟩,⟨(R u95 Z1591 95),Z6026,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u57 Z2518 57),(R Z7524 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4038 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u26 26),Z5229,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z6682 u104 104),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,Z2832⟩,⟨⟨(R u7 Z312 7),Z4440,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,(R (R Z5375 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2207,Z6942,Z2207,Z2207⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z493,(R Z4871 u76 76),Z493,Z493⟩,⟨(R Z1282 u90 90),Z5617,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2386 126),(R Z7251 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨Z693,(R (R (R Z5077 u26 26) u84 84) u90 90),Z693,Z693⟩,⟨(R u1 Z1672 1),Z6126,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u98 Z2605 98),Z7632,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3752⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4191 u26 26) u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z941,Z5298,Z941,Z941⟩,⟨(R u7 Z1993 7),Z6767,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2885⟩,⟨⟨(R u71 Z330 71),(R (R Z4733 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,Z7049,Z2236,Z2236⟩,Z3323⟩,⟨⟨(R Z544 u76 76),(R Z4908 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u95 Z1385 95),(R Z5766 u124 124),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2429,Z7301,Z2429,Z2429⟩,Z3572⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5109 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u100 (R u98 Z1752 98) 100),(R Z6330 u104 104),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2646,(R Z7752 u28 28),Z2646,Z2646⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4275 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z980,(R (R Z5327 u26 26) u90 90),Z980,Z980⟩,⟨(R Z2055 u36 36),(R Z6844 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z362 71),(R Z4778 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1187,(R (R (R (R Z5413 u26 26) u90 90) u117 117) u124 124),Z1187,Z1187⟩,⟨Z2261,Z7088,Z2261,Z2261⟩,Z3380⟩,⟨⟨Z615,(R (R Z4949 u26 26) u90 90),Z615,Z615⟩,⟨Z1490,(R Z5855 u124 124),Z1490,Z1490⟩,⟨Z2463,(R Z7449 u28 28),Z2463,Z2463⟩,Z3665⟩,⟨⟨Z780,(R Z5157 u84 84),Z780,Z780⟩,⟨(R u100 Z1799 100),Z6422,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,(R Z7844 u104 104),Z2665,Z2665⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5195 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R Z6558 u28 28),Z1898,Z1898⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z292,(R (R (R Z4306 u26 26) u90 90) u124 124),Z292,Z292⟩,⟨(R u30 Z1078 30),(R (R (R Z5350 u26 26) u90 90) u124 124),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6907 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,(R Z4854 u76 76),Z440,Z440⟩,⟨(R Z1230 u84 84),Z5496,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2334,Z7176,Z2334,Z2334⟩,Z3445⟩,⟨⟨Z657,(R (R Z5052 u117 117) u124 124),Z657,Z657⟩,⟨(R u127 (R u95 Z1597 95) 127),Z6050,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2547 121),(R Z7530 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5241,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,Z6710,Z1959,Z1959⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z317 7),(R Z4614 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,(R (R Z5379 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2219,Z6980,Z2219,Z2219⟩,(R u126 Z3207 126)⟩,⟨⟨Z506,(R Z4883 u76 76),Z506,Z506⟩,⟨(R (R Z1363 u28 28) u31 31),Z5627,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),(R Z7255 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3515⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6154,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2620,(R Z7650 u28 28),Z2620,Z2620⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4255 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z5313 u26 26) u90 90),Z958,Z958⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z334,(R Z4742 u76 76),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2240,Z7061,Z2240,Z2240⟩,Z3337⟩,⟨⟨Z550,Z4934,Z550,Z550⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5772 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2437 127),Z7320,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3591⟩,⟨⟨(R u71 Z746 71),(R Z5120 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1756 98),Z6354,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2651,(R (R Z7759 u28 28) u104 104),Z2651,Z2651⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4282 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R (R Z5332 u26 26) u90 90),Z989,Z989⟩,⟨(R u57 Z2089 57),Z6883,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,Z5435,Z1195,Z1195⟩,⟨(R u100 Z2270 100),Z7092,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3386⟩,⟨⟨Z625,Z4957,Z625,Z625⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5958,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7469 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3674⟩,⟨⟨Z788,(R Z5165 u84 84),Z788,Z788⟩,⟨(R u100 (R u98 Z1847 98) 100),Z6442,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,Z2670,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R Z5178 u84 84),Z804,Z804⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z6494 u28 28),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,Z2679⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4290 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R (R Z5337 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6888,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,Z5466,Z1206,Z1206⟩,⟨Z2306,(R (R Z7132 u28 28) u104 104),Z2306,Z2306⟩,Z3420⟩,⟨⟨Z635,Z4983,Z635,Z635⟩,⟨(R u95 Z1581 95),(R Z5990 u28 28),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2503 u128 128),Z7490,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z5201 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u117 117),Z6646,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z2813 126)⟩,⟨⟨Z297,Z4352,Z297,Z297⟩,⟨Z1088,(R (R Z5367 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u98 Z2171 98),Z6925,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z484,(R Z4862 u76 76),Z484,Z484⟩,⟨Z1235,Z5542,Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z7199,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3471⟩,⟨⟨(R u30 Z669 30),(R Z5067 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6090,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7590 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z6738 u28 28),Z1977,Z1977⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z322 71),(R Z4668 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R (R Z5385 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2225,(R Z6999 u28 28),Z2225,Z2225⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z519,(R Z4891 u76 76),Z519,Z519⟩,⟨(R u95 Z1373 95),(R Z5730 u124 124),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2408,(R Z7283 u104 104),Z2408,Z2408⟩,Z3525⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z6194 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z7693 u28 28),Z2634,Z2634⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4261 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5319 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z6807,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2925 u104 104) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4755 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,Z7075,Z2246,Z2246⟩,Z3355⟩,⟨⟨Z559,(R (R Z4942 u26 26) u90 90),Z559,Z559⟩,⟨Z1447,Z5796,Z1447,Z1447⟩,⟨(R u127 Z2443 127),(R Z7358 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3644⟩,⟨⟨Z765,(R (R Z5146 u84 84) u124 124),Z765,Z765⟩,⟨(R Z1788 u36 36),Z6386,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,(R Z7766 u28 28),Z2658,Z2658⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z808,(R (R Z5183 u84 84) u117 117),Z808,Z808⟩,⟨(R (R u100 Z1869 100) u104 104),Z6518,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,Z2693⟩,⟨⟨Z269,(R (R Z4295 u26 26) u90 90),Z269,Z269⟩,⟨Z1070,(R (R Z5343 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u121 Z2123 121),Z6894,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,Z5476,Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),Z7152,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z647,Z5026,Z647,Z647⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6014,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2507,Z7510,Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4020 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R (R Z5205 u26 26) u90 90),Z859,Z859⟩,⟨Z1928,Z6670,Z1928,Z1928⟩,(R Z2821 u117 117)⟩,⟨⟨(R u7 Z306 7),(R Z4364 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R (R Z5371 u26 26) u90 90) u124 124),Z1103,Z1103⟩,⟨Z2194,(R Z6936 u28 28),Z2194,Z2194⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4868 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),Z5572,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z7236,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3495⟩,⟨⟨Z683,(R (R (R Z5073 u26 26) u84 84) u90 90),Z683,Z683⟩,⟨Z1649,Z6110,Z1649,Z1649⟩,⟨(R u98 Z2596 98),(R Z7594 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4182 u84 84) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z5279,Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z4712 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2232,Z7038,Z2232,Z2232⟩,Z3319⟩,⟨⟨(R Z540 u76 76),(R (R Z4901 u76 76) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1379 95),Z5756,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2426 u63 63),Z7295,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3547⟩,⟨⟨(R u7 Z723 7),(R Z5106 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1746 98),Z6294,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2643,(R Z7725 u104 104),Z2643,Z2643⟩,Z3782⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4271 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z974,(R (R (R Z5323 u26 26) u90 90) u117 117),Z974,Z974⟩,⟨(R Z2052 u36 36),(R Z6829 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2930 u104 104) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z4765 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5409 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2254,Z7080,Z2254,Z2254⟩,Z3373⟩,⟨⟨(R Z572 u28 28),(R (R Z4946 u26 26) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u95 Z1484 95),(R Z5841 u124 124),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2454,(R Z7446 u28 28),Z2454,Z2454⟩,Z3651⟩,⟨⟨Z776,(R Z5152 u84 84),Z776,Z776⟩,⟨(R u100 Z1794 100),Z6402,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2662,Z7828,Z2662,Z2662⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5190 u84 84) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R Z6546 u28 28),Z1894,Z1894⟩,(R (R Z2714 u84 84) u124 124)⟩,⟨⟨Z288,(R (R (R Z4300 u26 26) u90 90) u117 117),Z288,Z288⟩,⟨(R Z1075 u117 117),(R (R Z5347 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2131,Z6898,Z2131,Z2131⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z430 65),(R Z4832 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5488,Z1224,Z1224⟩,⟨Z2323,(R Z7163 u104 104),Z2323,Z2323⟩,Z3439⟩,⟨⟨Z653,Z5039,Z653,Z653⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6030,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u121 Z2535 121),(R Z7525 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4042 u76 76) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,Z5230,Z887,Z887⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z6686 u104 104),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,Z2838⟩,⟨⟨(R u7 Z314 7),(R Z4548 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,(R (R Z5376 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2212,Z6957,Z2212,Z2212⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z499,(R Z4873 u76 76),Z499,Z499⟩,⟨Z1341,Z5619,Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨Z696,(R (R (R Z5078 u26 26) u84 84) u90 90),Z696,Z696⟩,⟨(R u1 Z1674 1),(R Z6130 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,(R Z7633 u28 28),Z2608,Z2608⟩,Z3753⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4192 u26 26) u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z942,(R Z5299 u117 117),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z6783 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2888⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5394 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2237,Z7051,Z2237,Z2237⟩,Z3326⟩,⟨⟨Z545,(R Z4914 u84 84),Z545,Z545⟩,⟨(R u95 Z1386 95),Z5768,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u127 Z2430 127),(R Z7302 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3574⟩,⟨⟨(R u71 Z740 71),(R Z5110 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 (R u98 Z1753 98) 100),Z6334,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2647,(R Z7753 u28 28),Z2647,Z2647⟩,Z3787⟩⟩,⟨⟨⟨Z194,(R (R Z4276 u26 26) u90 90),Z194,Z194⟩,⟨Z982,(R (R Z5329 u26 26) u90 90),Z982,Z982⟩,⟨(R Z2056 u36 36),(R Z6845 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4782 u76 76) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1189,(R (R (R Z5415 u26 26) u90 90) u124 124),Z1189,Z1189⟩,⟨(R Z2264 u36 36),Z7089,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3382⟩,⟨⟨Z620,(R (R (R Z4950 u26 26) u90 90) u124 124),Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5858 u117 117) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2472,(R Z7450 u28 28),Z2472,Z2472⟩,Z3670⟩,⟨⟨Z782,(R Z5158 u84 84),Z782,Z782⟩,⟨Z1805,Z6426,Z1805,Z1805⟩,⟨Z2666,(R Z7848 u104 104),Z2666,Z2666⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5197 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R Z6562 u28 28),Z1899,Z1899⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z293,(R (R (R Z4307 u26 26) u90 90) u124 124),Z293,Z293⟩,⟨Z1079,(R (R Z5363 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R Z2160 u34 34) u58 58),Z6913,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨Z453,(R (R Z4857 u76 76) u124 124),Z453,Z453⟩,⟨(R Z1231 u84 84),Z5513,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2336,(R Z7178 u28 28),Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u30 Z658 30),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z6054,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2548 121),Z7566,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5242,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1960,Z6713,Z1960,Z1960⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z318 71),(R Z4644 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R (R (R Z5380 u26 26) u90 90) u124 124),Z1118,Z1118⟩,⟨Z2220,(R Z6982 u28 28),Z2220,Z2220⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z514,(R Z4884 u76 76),Z514,Z514⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5636 u124 124),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2394 126),(R Z7256 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6162,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2623,Z7676,Z2623,Z2623⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4256 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R (R Z5314 u26 26) u90 90),Z961,Z961⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4743 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2241,Z7062,Z2241,Z2241⟩,Z3339⟩,⟨⟨Z551,(R (R Z4937 u26 26) u90 90),Z551,Z551⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5777 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2438,(R Z7322 u28 28),Z2438,Z2438⟩,Z3613⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5121 u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u98 Z1758 98),Z6358,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2652,(R (R Z7761 u28 28) u104 104),Z2652,Z2652⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5333 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2091 57),Z6884,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4788 u26 26) u76 76) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1197,Z5436,Z1197,Z1197⟩,⟨(R u100 Z2273 100),(R Z7097 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3388⟩,⟨⟨Z628,Z4959,Z628,Z628⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5974,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2484,Z7472,Z2484,Z2484⟩,Z3675⟩,⟨⟨Z794,(R (R Z5168 u84 84) u117 117),Z794,Z794⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6446,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,Z2671,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33981 ok33981)
