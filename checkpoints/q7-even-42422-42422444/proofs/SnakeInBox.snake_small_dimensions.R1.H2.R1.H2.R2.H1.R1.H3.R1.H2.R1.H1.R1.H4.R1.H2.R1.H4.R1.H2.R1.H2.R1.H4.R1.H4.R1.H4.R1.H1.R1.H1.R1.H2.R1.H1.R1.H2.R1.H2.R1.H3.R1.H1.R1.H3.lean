import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 7010528450110397169700) (lf 57349)) (node (lf 15235063971) (lf 954873077803057176) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 112157300195386) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332689952801) (lf 1130525563669954602) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 1044949474571059248) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 1008892084880883740) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 126456722931776) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 8781316788803793485836) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 100067101294636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794259) (lf 14227947604) (lf 1794259) (lf 1794259)) (node (lf 1126035161941164210) (lf 7969903243938975268876) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 7822284278442500816950) (lf 106115691389089) (lf 106115691389089)) (node (lf 1117015867454554312) (lf 1130491477466808342) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326211) (lf 7305766419586253045782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3547567) (lf 1044949473765752868) (lf 1597573)) (node (lf 125905692565637) (lf 116555346771992) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 1026943867054456890) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397715736690848) (lf 114361558278224) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385041) (lf 3391851) (lf 127557308973136) (lf 385041)) (node (lf 7449468971) (lf 7527172387765978988572) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 8412697192288196706376) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 8781343810401557757964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295474325) (lf 918834388870463542) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 8412580083304722071596) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237781) (lf 9150612004428334268512) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 918820090991050776) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8265060179407863906358) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 828750302701420570) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3260747) (lf 7969849215037097885734) (lf 1220741)) (node (lf 1035927981531652258) (lf 15435874328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012101) (lf 900825485704495168) (lf 15638012101) (lf 15638012101)) (node (lf 13134604257418382426148) (lf 1130525565549002822) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1433759) (lf 3539321) (lf 1044957172092092478) (lf 1433759)) (node (lf 35737416622125) (lf 9150503880653881835548) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 8412697194487219961932) (lf 16040714439) (lf 16040714439)) (node (lf 130307430383788) (lf 1044926382410612748) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 48929945346069) (lf 475143) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 8043735273822407524396) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577716423) (lf 138000521404464) (lf 16577716423) (lf 16577716423)) (node (lf 958557) (lf 7674701299961603538964) (lf 958557) (lf 958557))) (node (node (lf 53328528777241) (lf 1035922479140667416) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 8412724203990356328502) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241820701) (lf 1130514567882424352) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 1044953871141240858) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1638532) (lf 3227993) (lf 7969903260431649685546) (lf 1638532)) (node (lf 95669055742090) (lf 9150359765465805717532) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410282221763) (lf 116561118134336) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400238163494748198) (lf 5534689831825006821388) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1450129) (lf 3539327) (lf 1071984269159415896) (lf 1450129)) (node (lf 3959840787) (lf 123155772080156) (lf 3959840787) (lf 3959840787)) (node (lf 123709085524113) (lf 1117004865827848268) (lf 123709085524113) (lf 123709085524113)) (node (lf 974931) (lf 1044931879968833548) (lf 974931) (lf 974931))) (node (node (lf 981870491076804746) (lf 1026930672914726923) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4228341815) (lf 11543593004) (lf 4228341815) (lf 4228341815)) (node (lf 66526963769417) (lf 1130514566540247052) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014640652382) (lf 7010456384819777716246) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 123708011454609) (lf 116553870163992) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 981890277923356730) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338127) (lf 1130507971215212582) (lf 6510338127) (lf 6510338127)) (node (lf 3408169) (lf 127555698163744) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548869) (lf 3473723) (lf 7010555471708161441828) (lf 548869)) (node (lf 12013887651) (lf 13422362648) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 1008922871206674490) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 12986944728738600517664) (lf 855780694075883568) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112710479126669) (lf 3391845) (lf 891817192172601406) (lf 112710479126669)) (node (lf 792728653582860428) (lf 10469457948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 7822338331533634011208) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870067985174806694) (lf 7674521151578461880332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 981879286095626284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 954857684640153644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569875) (lf 123159932829786) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 1044953870201716748) (lf 991351) (lf 991351))) (node (node (lf 990879889489084556) (lf 15301959780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 52232909905947) (lf 138001058545686) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3260741) (lf 855785095410728998) (lf 1335443)) (node (lf 3691307043) (lf 1026940568519524376) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 125351439925306) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181475939) (lf 1130512370872401982) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3309935) (lf 7305793463174249873470) (lf 647179)) (node (lf 11879702699) (lf 8412616103305648078876) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 13355929156955920744490) (lf 7674566187574735667212) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 30238247673875) (lf 1008906378532012043) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990910679573217428) (lf 136354475212896) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 206716307144792) (lf 7010501419716539875348) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12819112095) (lf 1026906483658555416) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8043735279319965663286) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029609626) (lf 1130517866014703642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 1044923084815204378) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 1044949473899970598) (lf 11074117765)) (node (lf 19864616998) (lf 6715389547731715719196) (lf 19864616998) (lf 19864616998)) (node (lf 15638143177) (lf 8043699256020504772672) (lf 15638143177) (lf 15638143177)) (node (lf 128108474425509) (lf 1130522267282505802) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187857) (lf 3391869) (lf 1044946177512521798) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8486457122796149047324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523156041) (lf 8412724216084984234060) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960495) (lf 7231889365801174908940) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 9150539918246993887276) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 999917878626533526) (lf 138004682154094) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1711431637323710524) (lf 7674728321559367811092) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 53328528744465) (lf 100059450884120) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530236715013) (lf 9150593966940080570422) (lf 55530236715013) (lf 55530236715013)) (node (lf 14832853205) (lf 1130534359092019232) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 828753601639006240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106507) (lf 3440987) (lf 855785096081817648) (lf 106507)) (node (lf 26941055131685) (lf 7527091322972686172188) (lf 26941055131685) (lf 26941055131685)) (node (lf 981896882577490058) (lf 981890278997311552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805726957799) (lf 6124985642184786214924) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 3892510731) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1035913683316555804) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 981901274113589332) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 1008918476045942860) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 900819985864540214) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12691792317210304249880) (lf 1130534357749841932) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018049) (lf 7010501420816051503126) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008911880453079184) (lf 7114014744) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 105560230330426) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321435) (lf 1130522264866586662) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 8191210140623480274976) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 972878685588357156) (lf 548875)) (node (lf 6778298403) (lf 1026932871938015256) (lf 6778298403) (lf 6778298403)) (node (lf 13893181639) (lf 14227767354) (lf 13893181639) (lf 13893181639)) (node (lf 123710025179345) (lf 1130514568956166192) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552835717) (lf 3539301) (lf 1071961177267748926) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 7822284264148849655836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8117504253868195217548) (lf 918844282260521032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 6272586616372495335436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182728842672787832836) (lf 11543085067) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091735) (lf 1035922479140782124) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 125358956118106) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 7674521155976508391444) (lf 974903) (lf 974903))) (node (node (lf 2214846491) (lf 136348770959466) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 7527172402059630149686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12765570287955625000986) (lf 1130517865746268182) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 7674755344256643710998) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3227975) (lf 936849888703545382) (lf 1089541)) (node (lf 6912663591) (lf 1035951066443415576) (lf 6912663591) (lf 6912663591)) (node (lf 14027399367) (lf 15435874362) (lf 14027399367) (lf 14027399367)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 7674737351848366751806) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 8043735291414593568844) (lf 14027448523) (lf 14027448523)) (node (lf 7315742797) (lf 7453223273088327909388) (lf 7315742797) (lf 7315742797))) (node (node (lf 10256632912558071889926) (lf 105557411708939) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526455) (lf 109962706092076) (lf 12953526455) (lf 12953526455)) (node (lf 14564352151) (lf 136354743648356) (lf 14564352151) (lf 14564352151)) (node (lf 141303956185273) (lf 7453250299084138692628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579355) (lf 819749693805658136) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 954863183674900534) (lf 13624729795) (lf 13624729795)) (node (lf 6510321755) (lf 1130493677161185312) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 828755800259641370) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 1044931881982099498) (lf 13221798021)) (node (lf 58827831894059) (lf 7527046286976412385308) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 918839884214009920) (lf 58829979639883) (lf 58829979639883)) (node (lf 1062977070778040516) (lf 1130522267685158992) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3288604689) (lf 3506557) (lf 1044953874094030918) (lf 3288604689)) (node (lf 105564995961004) (lf 8265123215508996046876) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 9150593979034708475980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040902862) (lf 7969759128750899150860) (lf 16040902862) (lf 16040902862))) (node (node (lf 85232590831888008332066826) (lf 12885426187) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 8412724198492798189612) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568218308758) (lf 1130491476795719692) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105581) (lf 7969903248337021779988) (lf 2105581) (lf 2105581))) (node (node (lf 87046201075363972919820304) (lf 954863182198259736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1035927976967716918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 1130507971080994852) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8191120068630932701216) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155211) (lf 3211615) (lf 1071957878195994672) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 8412535038512355262492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1008911876761583680) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 864776894657298439) (lf 1812127763) (lf 1812127763)) (node (lf 12013838485) (lf 136349911810076) (lf 12013838485) (lf 12013838485)) (node (lf 5704933395) (lf 8486511196778003169364) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 1044939576550342668) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 1117004867103031372) (lf 51129505521677) (lf 51129505521677)) (node (lf 864796144030826654) (lf 1008906378532044854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885013) (lf 1130493676355878932) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 7674593214670058078230) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 918839882200645656) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 981894675969933370) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070927) (lf 1130500274902138922) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 7969903254934091546656) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 7674701308757696561188) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 981901273039798296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278210) (lf 1035947767908483130) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9445746397716005191888) (lf 1130534360165761072) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 127556637884486) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 8486367050803601473564) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898083468) (lf 8412670170690432434248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355080077512) (lf 7453178237092054122508) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10182981046451145187332) (lf 100059450884107) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015642841255) (lf 7379562415175108132908) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 14630600794) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 819740897712504856) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 900819988146356278) (lf 1597507) (lf 1597507)) (node (lf 122610379350219) (lf 1130493676758532122) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 1044953870872805398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 1071957877524906022) (lf 2483200005)) (node (lf 100067236438178) (lf 1035953265466703896) (lf 100067236438178) (lf 100067236438178)) (node (lf 119311039013061) (lf 7527172407557188288576) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 1130514570298343492) (lf 1876069) (lf 1876069))) (node (node (lf 1695889) (lf 3424633) (lf 8191291221909447508030) (lf 1695889)) (node (lf 16040452263) (lf 8412634117704157593628) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 954875278302806092) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 7010510422517748121612) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282159251) (lf 119856096297018) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399003) (lf 8486421102795223040044) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577667223) (lf 137998105485324) (lf 16577667223) (lf 16577667223)) (node (lf 1153058410315186360) (lf 936849887495585812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1318945) (lf 918828887084204056) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 6510321749) (lf 138001058627616) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 936849887898239002) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490069637) (lf 3490133) (lf 8191210146121038413866) (lf 13490069637)) (node (lf 90068884532267570048622602) (lf 8412490002516081475612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 8265096213702441074752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062977070777794724) (lf 138004280311896) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10805715085) (lf 3408255) (lf 1044953874765119568) (lf 10805715085)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 9150611993433217990732) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407076245678) (lf 828759097855049740) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407060603027) (lf 918844280247222283) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1026915280154820652) (lf 1564735) (lf 1564735)) (node (lf 53332287332377) (lf 1130500272888872972) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986864223) (lf 8781623037976501747732) (lf 7986864223) (lf 7986864223))) (node (node (lf 123705863954589) (lf 12214255640) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 136351656640566) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832738461) (lf 1130534359360454692) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 1044931881311010848) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3342687) (lf 7969849220534656024624) (lf 1155085)) (node (lf 97318390292645) (lf 900805692213379100) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 1026926275271098432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 10403094675) (lf 10403094675)) (node (lf 11946721428) (lf 7527091331768779194412) (lf 11946721428) (lf 11946721428)) (node (lf 1745107) (lf 125358553464916) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 7674737324360576057356) (lf 2056371) (lf 2056371))) (node (node (lf 85837127663781805736230924) (lf 1008926172627337306) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187619047702576) (lf 12214288438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709622493385) (lf 1130507970007253012) (lf 123709622493385) (lf 123709622493385)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))) (node (node (lf 6644129827) (lf 1026926274868150296) (lf 6644129827) (lf 6644129827)) (node (lf 8412670170696942895236) (lf 981896874993221690) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051161) (lf 1130512369530224682) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 8781623044573571514400) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7969759141945038684196) (lf 90117)) (node (lf 11476983971) (lf 1008916274136809496) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 13690830906) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 53332555800609) (lf 1130534359763107882) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 1044953872617635888) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 1026906483658801180) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 12885770304) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266394278) (lf 7010438364923710062604) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 864785690750566444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 8191264172823892541452) (lf 991349) (lf 991349))) (node (node (lf 121506840682637) (lf 15033171979) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744825) (lf 8043645207327418089526) (lf 141300197744825) (lf 141300197744825)) (node (lf 1794139) (lf 1130494776001740822) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7674701301061115166742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3178821) (lf 828755801064947750) (lf 1204363)) (node (lf 15369281669) (lf 14227767320) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 123152416636986) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746396616225063072) (lf 138002669437008) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647185) (lf 3441003) (lf 127557845844056) (lf 647185)) (node (lf 4228243495) (lf 7822320292945868685340) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 119860189937736) (lf 7449747535) (lf 7449747535)) (node (lf 58830516477995) (lf 828750301761896460) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14295408773) (lf 954863182198259723) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 864785693569187884) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 1035951066711900256) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 1044923084412551188) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375858207) (lf 954848888546885656) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 8412634131997808754742) (lf 5570617411) (lf 5570617411)) (node (lf 120410684874907) (lf 1130507970409906202) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 7010483408616565243930) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3342667) (lf 1044939578295173158) (lf 1351813)) (node (lf 3288653861) (lf 868376) (lf 3288653861) (lf 3288653861)) (node (lf 128107668971721) (lf 109964048269376) (lf 128107668971721) (lf 128107668971721)) (node (lf 13134604253569890156580) (lf 138004280164422) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1695903) (lf 3187075) (lf 7969903274725300846660) (lf 1695903)) (node (lf 4362477615) (lf 8043735265026314502172) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 981896876067078220) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 6494019602851450667020) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233367) (lf 475147) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834534455804051498) (lf 8265096202707324796972) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14966907031) (lf 138001460928574) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 7969849205141493235732) (lf 893021) (lf 893021))) (node (node (lf 53328528777233) (lf 94565113888792) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 8486511180285328752694) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 1130517866417356832) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 8781623041275036631066) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1638544) (lf 3342681) (lf 1044949474168406058) (lf 1638544)) (node (lf 94569476931722) (lf 819740897981153308) (lf 94569476931722) (lf 94569476931722)) (node (lf 8043708269824413548682) (lf 9150539929242110165056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777123) (lf 5682263784414951669772) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1712273) (lf 85771235328007) (lf 1071984269562069086) (lf 1712273)) (node (lf 1499315) (lf 9150593952646429409308) (lf 1499315) (lf 1499315)) (node (lf 1008921229322191048) (lf 136353133035596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974899) (lf 855785093665898508) (lf 974899) (lf 974899))) (node (node (lf 981871590588432522) (lf 13422362631) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96111964126363120197550110) (lf 1116987273641803820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287234073) (lf 1130517865075179532) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640652350) (lf 1044919786011836438) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 864779649745649808) (lf 119852807700504) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 1008911876090232890) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338079) (lf 1130512369261789222) (lf 6510338079) (lf 6510338079)) (node (lf 3424553) (lf 7453340377673756033056) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 7969786163542802956324) (lf 155655)) (node (lf 15235113123) (lf 1117002666804314136) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1026937269984591930) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944727638820388896) (lf 1130507971886301232) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 112711552868493) (lf 3424613) (lf 936853188446388286) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 1116978477548388380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 8043699260418551283784) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 1044917586317459468) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 981879282807029804) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9150593986731289870426) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 8781623033578455236620) (lf 8121147495) (lf 8121147495))) (node (node (lf 990878240020267148) (lf 15435874315) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695649) (lf 864791191127326774) (lf 141300197695649) (lf 141300197695649)) (node (lf 52232909840411) (lf 1130507970141470742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3342661) (lf 882806693175001126) (lf 1597587)) (node (lf 6912532515) (lf 119853881704472) (lf 6912532515) (lf 6912532515)) (node (lf 128106595147973) (lf 15301640250) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181492323) (lf 909831586185822270) (lf 7181492323) (lf 7181492323))) (node (node (lf 253959) (lf 3342703) (lf 7674728344649111994430) (lf 253959)) (node (lf 11879702695) (lf 8486403079600620503068) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 126457259802696) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164155175485482) (lf 7969714092754625363980) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 30238650343447) (lf 100064887128118) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7822320301741961707564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 972894631594852500) (lf 126459138850916) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303956300009) (lf 828753600833699860) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14966595743) (lf 85769020735512) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 8265096208204882935862) (lf 13624713411) (lf 13624713411)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 6272640667264605274138) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 828759099868315690) (lf 13221601413)) (node (lf 19864616996) (lf 774704901707366428) (lf 19864616996) (lf 19864616996)) (node (lf 8560262142083443769540) (lf 8265060184905422045248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 125909316706469) (lf 1130525565817438282) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 3416479) (lf 8781560015069509140550) (lf 2214731789)) (node (lf 106114751783085) (lf 954848890023739420) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 8486511192379956658252) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 7305676342096147333132) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738724379) (lf 981890277923356683) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834533905444192282) (lf 8412697176895033917484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108007568621060246) (lf 1130484879725854732) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105595) (lf 7674737328758622568468) (lf 2105595) (lf 2105595))) (node (node (lf 53330676293657) (lf 864791188308672536) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 8486529194683838267446) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853197) (lf 1130494776941264932) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 7674593220167616217120) (lf 3391773) (lf 3391773)))) (node (node (node (lf 221195) (lf 3490139) (lf 936849889374634032) (lf 221195)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 119859653066816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407277777095) (lf 6272559594774731063308) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 105557411430407) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 126454307012636) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 119860995244116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13651122103079349665842) (lf 7453340366678639755276) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 51129505521691) (lf 13690830855) (lf 51129505521691) (lf 51129505521691)) (node (lf 105565935550638) (lf 918834384642457654) (lf 105565935550638) (lf 105565935550638)) (node (lf 103972048137830297449857048) (lf 1130485979774369812) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17248821441) (lf 7674584207470803320854) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008911880453062800) (lf 475160) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 12885426234) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195727) (lf 1130525563401519142) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 1044939577892519968) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 127555698196516) (lf 286739)) (node (lf 6778363941) (lf 112157300195352) (lf 6778363941) (lf 6778363941)) (node (lf 127007486189767) (lf 1117009263874179130) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025179297) (lf 1130517867491098672) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552966797) (lf 3359079) (lf 909834889216999492) (lf 112711552966797)) (node (lf 1433647) (lf 8043645193033766928412) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 112163608428616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093924) (lf 6493947545257412608012) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83418980732527781374738436) (lf 11543863340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 94565114003500) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133264076869) (lf 9150612001129799385178) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846487) (lf 16643981323) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119008) (lf 7822320307239519846454) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12765570287955624935450) (lf 1130525562327777302) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260685) (lf 7969903249436533407766) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 972878685722574886) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 123152416636952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 868410) (lf 128107668906183) (lf 128107668906183)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187979) (lf 3252619) (lf 7969885257028256448574) (lf 1187979)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 8265096220299510841420) (lf 14027448519) (lf 14027448519)) (node (lf 7315742765) (lf 7969732107153134878732) (lf 7315742765) (lf 7315742765))) (node (node (lf 10256632915856673923078) (lf 105562444922938) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16711622839) (lf 8043699245025388494892) (lf 16711622839) (lf 16711622839)) (node (lf 14967054535) (lf 15435907174) (lf 14967054535) (lf 14967054535)) (node (lf 141303956054201) (lf 7010555462912068419604) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12819095703) (lf 94561892663320) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 116560447045686) (lf 14161600707) (lf 14161600707)) (node (lf 6241869909) (lf 1130494776672829472) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7010528444612839030810) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3342675) (lf 936849888971980842) (lf 188423)) (node (lf 58827831861283) (lf 7822194192156302082076) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 112163071557696) (lf 58829979607107) (lf 58829979607107)) (node (lf 1062977070778040484) (lf 1130525566220091472) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5436088337) (lf 3539325) (lf 1071984267951456326) (lf 5436088337)) (node (lf 97318457409680) (lf 8412697168098940895260) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396576851988690042896) (lf 8486529206778466173004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040902830) (lf 8191120057635816423436) (lf 16040902830) (lf 16040902830))) (node (node (lf 85232590957989897477251082) (lf 12886040640) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575917) (lf 1008900881645305900) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 1130493675819008012) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7969930269934786052116) (lf 2105565) (lf 2105565))) (node (node (lf 87046201075363972919787536) (lf 981884780365135896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 126456051843126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 1130511269615927332) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 828759099197227040) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1269899) (lf 3244383) (lf 7231979457584931782704) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 819740901202378780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458688581) (lf 123158187999296) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3422773267) (lf 918820095219302428) (lf 3422773267) (lf 3422773267)) (node (lf 12416491669) (lf 819749694074175532) (lf 12416491669) (lf 12416491669)) (node (lf 6107586627) (lf 1008922871877861460) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 7453367388276404027404) (lf 2023603) (lf 2023603))) (node (node (lf 85835946946058649289785356) (lf 116557561544788) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105015575691422) (lf 1026920777309962294) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101272265) (lf 1130494775867523092) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 7010555464011580047382) (lf 3195139) (lf 3195139))) (node (node (lf 3422855203) (lf 954868679756480536) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172896167502018) (lf 1008916274136809530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 138001058709546) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 1044946174962384928) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 7969849213937586257956) (lf 1138821)) (node (lf 15369281699) (lf 1008922871206674456) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 119853881704506) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 104465953628222) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7527046286980775231620) (lf 3506535) (lf 936859785516154954) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 864776897476165660) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 954873079279550536) (lf 1695823) (lf 1695823)) (node (lf 61030211084363) (lf 7674539165976971395084) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10537312403) (lf 100064886734902) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 7527136367765052981292) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 1117012562409242714) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023655) (lf 828750302298767380) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 85765799510040) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 109963377180726) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350171) (lf 1130494776270176282) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 8781623039076013375510) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 7231979452087373643814) (lf 4630683653)) (node (lf 126455515504802) (lf 125351439925272) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399365) (lf 7822320312737077985344) (lf 14027399365) (lf 14027399365)) (node (lf 59930162520133) (lf 1130534361507938372) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1302667) (lf 3449251) (lf 1044949475510583358) (lf 1302667)) (node (lf 16040583343) (lf 8486421093999130017820) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 7231871351402665394188) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282224791) (lf 123151745236999) (lf 12282224791) (lf 12282224791)) (node (lf 33539064422427) (lf 918828889097732140) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967005383) (lf 137999447662624) (lf 14967005383) (lf 14967005383)) (node (lf 1153058410315055288) (lf 7231979442191768993812) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 18144022470681) (lf 954857684640038936) (lf 18144022470681) (lf 18144022470681)) (node (lf 8338874188302428700867) (lf 8486484158687564480566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321741) (lf 855771897982861344) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 7453340374375221149722) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1179780) (lf 3539285) (lf 1044939578563608618) (lf 1179780)) (node (lf 90068884532267569981440010) (lf 8486276978811053899804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 8412670166292385923136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 1130534362850115672) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3441023) (lf 8781623070961850581072) (lf 11879456909)) (node (lf 3959873587) (lf 8412724189696705167388) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 1035940071595622476) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407076245678) (lf 7010555458514021908492) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 711654513434574986) (lf 954873077803057159) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356244535) (lf 125355869110316) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 138001058463756) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986864191) (lf 1071984264596013076) (lf 7986864191) (lf 7986864191))) (node (node (lf 106113677893777) (lf 1116992771199516696) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 900825483422728250) (lf 125907571876035) (lf 125907571876035)) (node (lf 1826911) (lf 1130496976098770982) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 855785095008075808) (lf 3227943) (lf 3227943)))) (node (node (node (lf 24740152582149) (lf 3375457) (lf 1044939578966261808) (lf 24740152582149)) (node (lf 97318390292621) (lf 918820090991296540) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 125357211287616) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941351) (lf 7969660049559096819724) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 819749693805658123) (lf 12013707411) (lf 12013707411)) (node (lf 12349374612) (lf 7822239236948668891180) (lf 12349374612) (lf 12349374612)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7969885229540465754124) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 119856096428122) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047702560) (lf 1116992771199549494) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136904298930389) (lf 1130525562193559572) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 936849887629803542) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 1035933474257109016) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1008918473160097850) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690051105) (lf 1130514568553513002) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 1071984265401319456) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1044928583044513828) (lf 155653)) (node (lf 12013854883) (lf 1026930672914726936) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1117004865827602490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 101166881873968) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017453136398098442) (lf 3539297) (lf 1071984266475061296) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1035913683047759900) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1116998268758081600) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076843046387410583718) (lf 7231799293808627335180) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013756563) (lf 981879282806915079) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 900814488306401324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 8412724223781565628506) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 8781559983183671934988) (lf 958565) (lf 958565))) (node (node (lf 720662262378037388) (lf 15301640199) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 8265006136212335362102) (lf 106115691323553) (lf 106115691323553)) (node (lf 51133398278171) (lf 1130496975025029142) (lf 51133398278171) (lf 51133398278171)) (node (lf 3449251) (lf 7969849206241004863510) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3195205) (lf 828759099599880230) (lf 1335435)) (node (lf 1026915284114751620) (lf 1117009263874179096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061658452038) (lf 15033172026) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 3457387) (lf 1071975470918910040) (lf 253963)) (node (lf 7449468967) (lf 8043681221830785957916) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 123158724870216) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535475786) (lf 7010483400919983849484) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 954848892909928580) (lf 981884780365135883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 126458870415456) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161204) (lf 6272631656766815633428) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805829787) (lf 981870486713761816) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 918834386655871030) (lf 5570650179) (lf 5570650179)) (node (lf 9224371956933029675210) (lf 1130512368456482842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 7674566195271317061658) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3490125) (lf 1044946175365038118) (lf 1613957)) (node (lf 162730942447652) (lf 136347495776280) (lf 162730942447652) (lf 162730942447652)) (node (lf 14564335817) (lf 9150485886046581620800) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 1130534361642156102) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695919) (lf 3219847) (lf 7969930296323065118788) (lf 1695919)) (node (lf 4362477613) (lf 8265096193911231774748) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297862) (lf 119860458373196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960551) (lf 828755799320117260) (lf 7449960551) (lf 7449960551))) (node (node (lf 48930482233365) (lf 136348770959418) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834534455804051482) (lf 8486457131592242069548) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16577519767) (lf 138002266234954) (lf 16577519767) (lf 16577519767)) (node (lf 892989) (lf 1044939577087213588) (lf 892989) (lf 892989))) (node (node (lf 53330676293661) (lf 11543085080) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 1008906379203444790) (lf 55530505183301) (lf 55530505183301)) (node (lf 105180088500219139439820828) (lf 1130525562998865952) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277083) (lf 7674584212968361459744) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13422952580) (lf 3359067) (lf 1044953872214982698) (lf 13422952580)) (node (lf 95668988559498) (lf 7084369465202851627036) (lf 95668988559498) (lf 95668988559498)) (node (lf 927853687049044106) (lf 8265123235300205346880) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608643271) (lf 5903624713299868942348) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587985) (lf 94560952975371) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1026906484061798428) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 8265123246295321624660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 13422362635) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 136350985551916) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526963769369) (lf 1130522263121756172) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640521278) (lf 7010483406417541988374) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1008894837821505680) (lf 123151745237016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713432342661) (lf 1026926274868150330) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087631) (lf 1130514568285077542) (lf 6376087631) (lf 6376087631)) (node (lf 3457321) (lf 7674701306558673305632) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 1044931881579446308) (lf 155659)) (node (lf 8338730055520019054755) (lf 981896874993221656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 1035944469373550650) (lf 13490512067) (lf 13490512067)) (node (lf 123710025212113) (lf 1130511270421233712) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 95118293049477) (lf 3457381) (lf 972881985465417790) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 7379562406379015110684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608659657) (lf 6051225687487578062860) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46730922074131) (lf 94567328989228) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 1008900880973905964) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369477) (lf 8486529214475047567450) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 1071984264059142156) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489035404) (lf 868363) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197630113) (lf 105565330604086) (lf 141300197630113) (lf 141300197630113)) (node (lf 50033349713947) (lf 1130512368188047382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 1044942875756363798) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3162439) (lf 891813892429758502) (lf 1597603)) (node (lf 3691372583) (lf 14630469656) (lf 3691372583) (lf 3691372583)) (node (lf 13490512069) (lf 1117018059967332410) (lf 13490512069) (lf 13490512069)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779))) (node (node (lf 385031) (lf 3482023) (lf 7969876249829001691198) (lf 385031)) (node (lf 12819243183) (lf 900805694495195164) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 13422641224) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 1044923083875680268) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 12214255627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 8265042159511796252716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 15301689444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956299961) (lf 7010510426915794632724) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671579287) (lf 10469212184) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8412670160794827784246) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956382669815962) (lf 138004279803930) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326229) (lf 828753601236353050) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3260753) (lf 7010555475006696325162) (lf 11074183301)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8412634137495366893632) (lf 1663051) (lf 1663051)) (node (lf 128108474179749) (lf 138004280197194) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473613) (lf 3441021) (lf 7969930297422576746566) (lf 3288473613)) (node (lf 106114751766673) (lf 116558702215196) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 1008918473831350348) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927727) (lf 7453250294686092181516) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 1008911876090232843) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575931) (lf 981879283881033772) (lf 4362575931) (lf 4362575931)) (node (lf 1108004269683425430) (lf 1130485979237498892) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2056429) (lf 1044943975133790228) (lf 2056429) (lf 2056429))) (node (node (lf 87045020344130017658339344) (lf 900819985864507416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412128261) (lf 1026920777712959542) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832853149) (lf 1130496975964553252) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 1044926383752790048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 352267) (lf 3178845) (lf 972878686393663536) (lf 352267)) (node (lf 24741897609229) (lf 8043600157037493141532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8412724209487914467392) (lf 1679437) (lf 1679437)) (node (lf 131407277777063) (lf 6493920523659648335884) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 123151744958471) (lf 1543675923) (lf 1543675923)) (node (lf 12416606373) (lf 10469851164) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7674701295563557027852) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 13690830859) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550622) (lf 954863182198292534) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101272277) (lf 1130488178797658132) (lf 15101272277) (lf 15101272277)) (node (lf 141303889002688) (lf 828753600967917590) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1335331) (lf 136347495383064) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1116998268757737530) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321423) (lf 138004279902246) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 8781505950983259668512) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 7231979450987862016036) (lf 548883)) (node (lf 6778298373) (lf 13690830872) (lf 6778298373) (lf 6778298373)) (node (lf 15503794375) (lf 1008926169741606970) (lf 15503794375) (lf 15503794375)) (node (lf 141302345490641) (lf 1130522265537675312) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 6346382602072256233604) (lf 3408231) (lf 1071964475802632260) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 8265006121918684200988) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132620) (lf 8043735289215570313288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542600) (lf 828747003226963980) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182981044251920580612) (lf 1116987274916986924) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 11543199788) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 1035947768177016922) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7010456383720266088468) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 16644137080) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231053472) (lf 8265042165009354391606) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12765561280206010400794) (lf 1130534358420930582) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 1044946174291296278) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 999900283486847014) (lf 2483134469)) (node (lf 127005875298467) (lf 15033171992) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 136347495776314) (lf 14564270279) (lf 14564270279)) (node (lf 15504007331) (lf 138004280098878) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 3375481) (lf 1044943977952362558) (lf 1302673)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 8412670172889455689804) (lf 14966989007) (lf 14966989007)) (node (lf 7315693645) (lf 1044925282898968588) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256632915856606773254) (lf 112159514787898) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 8265060173910305767468) (lf 16711688377) (lf 16711688377)) (node (lf 14967054487) (lf 136354877866086) (lf 14967054487) (lf 14967054487)) (node (lf 136904835801273) (lf 1044931880505704468) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966579351) (lf 864785690750451736) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 9150539923744552026166) (lf 15235342531) (lf 15235342531)) (node (lf 6241869901) (lf 1130496975696117792) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3391829) (lf 972878685991010346) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 9150503900445091135552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044961022799544484) (lf 138004280246352) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5436219409) (lf 3359103) (lf 1044953874362466378) (lf 5436219409)) (node (lf 105564995960976) (lf 981870487788011548) (lf 105564995960976) (lf 105564995960976)) (node (lf 12396644407632502292496) (lf 1026932872340865100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407076245678) (lf 1044928581433901068) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85232590957989897410068490) (lf 1116998270033264704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 123156845821996) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 1044949472692011028) (lf 1941725) (lf 1941725))) (node (node (lf 87046201075363972785569808) (lf 1026920777309929496) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 97926681115943860034904068) (lf 12214681654) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832804045) (lf 1130514568150859812) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 7010555469509138186272) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1400971) (lf 3277151) (lf 7305766433879904206896) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 100066027552796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 9150593972437638709312) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570256915) (lf 85769020735495) (lf 5570256915) (lf 5570256915)) (node (lf 12349489316) (lf 7084369473998944649260) (lf 12349489316) (lf 12349489316)) (node (lf 6107586579) (lf 123159530176596) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 7969876222341210996748) (lf 2056419) (lf 2056419))) (node (node (lf 85837127663781805736280084) (lf 14227767307) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1035927976698921014) (lf 1581121) (lf 1581121)) (node (lf 16711950553) (lf 1130500273425743892) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 7674638250666331865110) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 981890277923356696) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 13422362682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1008928926708908190) (lf 1130507971483648042) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 1044949473497317408) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1044939578160955428) (lf 1204357)) (node (lf 11611185285) (lf 1026937269984591896) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 14630469690) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005191840) (lf 138001461477438) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 139275) (lf 3539303) (lf 127556906319946) (lf 139275)) (node (lf 3154468903) (lf 105563585773596) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 116561655005256) (lf 5436465227) (lf 5436465227)) (node (lf 61030211084331) (lf 7969687071156861091852) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14295408787) (lf 864791188308672523) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 7822284272944942678060) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 136354072559706) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 864776894657298456) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 7822338321638029361206) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 1130496975293464602) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 1071984264730230806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 7305766428382346068006) (lf 4630814725)) (node (lf 126456052375714) (lf 15301640216) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930162274341) (lf 1130514570432561222) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1433739) (lf 3473785) (lf 8191327250706466537534) (lf 1433739)) (node (lf 8781505959783715651750) (lf 918820093004709916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 7453232280287582666764) (lf 15906676909) (lf 15906676909))) (node (node (lf 100066162565266) (lf 7114014727) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576115739) (lf 112161729380396) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967005335) (lf 137999716098084) (lf 14967005335) (lf 14967005335)) (node (lf 1121531562716496056) (lf 7305766418486741418004) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 53328528793625) (lf 1008900880973791256) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 981884781439172662) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 1130507970812559392) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 7969849208440028119066) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13422952580) (lf 3178841) (lf 7453367404769078444074) (lf 13422952580)) (node (lf 96218878664867) (lf 774704904928591900) (lf 96218878664867) (lf 96218878664867)) (node (lf 113813212455107) (lf 8486457142587358347328) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 3473791) (lf 1071984268622544976) (lf 14026940557)) (node (lf 3691405347) (lf 8486511165991677591580) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556937) (lf 126457528238156) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 7453277316283856453644) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 954873077803057163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 9150611975841031946284) (lf 4362592315) (lf 4362592315)) (node (lf 48933972287513) (lf 1130507969470382092) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986733119) (lf 5903651740395191353366) (lf 7986733119) (lf 7986733119))) (node (node (lf 123705863938193) (lf 105557411708952) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 918839882200645690) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034767) (lf 1130500274633703462) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 936849888300892192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 1044943977012838448) (lf 42334217805837)) (node (lf 130304007577771) (lf 954848888547131420) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301387) (lf 9150611986836148224064) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 94561892663303) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1035944469642133588) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1044943974596919308) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 14630469643) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187618913386528) (lf 7379562420672666271798) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136903762026697) (lf 1130534358286712852) (lf 136903762026697) (lf 136903762026697)) (node (lf 3285391) (lf 127555698081814) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 105560230330392) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1026932871938015290) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018385) (lf 1130517867088445482) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 828753601907441700) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 828759099465662500) (lf 286725)) (node (lf 15235080355) (lf 109958276907032) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 981901273039798330) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 138001058758704) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293082253) (lf 3375461) (lf 882809992917844030) (lf 95118293082253)) (node (lf 130303739076749) (lf 85769020981276) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 136352327729216) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266164902) (lf 7453160222693544607756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161240211) (lf 981879282806915083) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 918828887084318764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 1008926170412744794) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 1044949472155140108) (lf 958549) (lf 958549))) (node (node (lf 990879889489084564) (lf 15301640203) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115288670369) (lf 8412580088802280210486) (lf 106115288670369) (lf 106115288670369)) (node (lf 51133398212635) (lf 1130500273559961622) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 1044939577221431318) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7010555472807673069606) (lf 1597579)) (node (lf 1368103) (lf 1008926169741606936) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1117015860944044090) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913040483) (lf 138004682702958) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3285391) (lf 130857454469230) (lf 385035)) (node (lf 7449600047) (lf 8265042150715703230492) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475754) (lf 7453205258689818394636) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1237015) (lf 981884783653765174) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9150449846254446313516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573217476) (lf 15033253984) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1693419988264583256) (lf 6493992585651732906004) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805829783) (lf 1008892084880637976) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 112162400469046) (lf 6644392003) (lf 6644392003)) (node (lf 9224371956933029675162) (lf 1130514567479771162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 7969930279830390702118) (lf 10000375941)) (node (lf 19864535076) (lf 16643981336) (lf 19864535076) (lf 19864535076)) (node (lf 15638077641) (lf 7822338327135587500096) (lf 15638077641) (lf 15638077641)) (node (lf 13134604257418382180388) (lf 1130517869235929162) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 927837191354318986) (lf 3375485) (lf 1071984267817238596) (lf 927837191354318986)) (node (lf 4362477585) (lf 8412670146501176623132) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 9150566957436944203852) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 7010528436916257636364) (lf 7449960527) (lf 7449960527))) (node (node (lf 1261056276323049492) (lf 918839886428602432) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 11584834534455803985946) (lf 116559775957036) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1108007568621060294) (lf 138003608412254) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 761917) (lf 7453367392674450538516) (lf 761917) (lf 761917))) (node (node (lf 35736342700049) (lf 1116987273641295896) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 123157516910646) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305051) (lf 138004279853088) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 1044925284241145888) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1071984266072408106) (lf 1138699)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 8412697187890150195264) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608643239) (lf 6051198665889813790732) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027071633) (lf 100059182202891) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 125354795368476) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 8412697198885266473044) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 981896878281670732) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 864791188308705334) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426767385) (lf 1130525561656688652) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018081) (lf 1044923084546768918) (lf 17249018081) (lf 17249018081))) (node (node (lf 1008911880453079196) (lf 125351036928024) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377215173) (lf 1035933474257109050) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913153249393756454942) (lf 1130517866820010022) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 7969849211738563002400) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 855785095276511268) (lf 286731)) (node (lf 1351717) (lf 1008918473160097816) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 116555346772026) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025212065) (lf 1130512369932877872) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112710479093893) (lf 3506533) (lf 127556101013566) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 7527136358968959959068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 8412634141893413404744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 6125012663782550487052) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190542357) (lf 11543085063) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 1026915279751823404) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995625029) (lf 1026940568922259546) (lf 51132995625029) (lf 51132995625029)) (node (lf 974951) (lf 7010438369321756573716) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1138794) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 9150449851752004452406) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12765570287955625001034) (lf 1130514567211335702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195149) (lf 1044943975268007958) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950750852) (lf 3211591) (lf 909828290939273254) (lf 873787397950750852)) (node (lf 6912598055) (lf 1026943867054456856) (lf 6912598055) (lf 6912598055)) (node (lf 128107132035271) (lf 126450951569466) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369789635) (lf 936853183950094398) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 3359091) (lf 1044942878440718398) (lf 647199)) (node (lf 16040468655) (lf 109961632350236) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 136352864600136) (lf 7449862223) (lf 7449862223)) (node (lf 7315742821) (lf 7010501415318493364236) (lf 7315742821) (lf 7315742821))) (node (node (lf 10256524826167014998022) (lf 105557411708935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653868811560468630) (lf 900814490588217388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990910679573102740) (lf 1117018059967381604) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905775456441) (lf 6494019607249497178132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095707) (lf 1116978477548142616) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8486457137089800208438) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 1130534358689366042) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 6494019610548032061466) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 7969786166841337839658) (lf 13221666949)) (node (lf 58827831877675) (lf 7379472334386467536924) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 8486421113790339317824) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 1130534361910591562) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5435957261) (lf 3473789) (lf 1044949476047454278) (lf 5435957261)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750363153) (lf 123158993305676) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503516619794991923246) (lf 7674611223571009454092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85231410240267290920763402) (lf 105562445267008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 119858310889516) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568620961942) (lf 1130488178260787212) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2056413) (lf 7674755343157132083220) (lf 2056413) (lf 2056413))) (node (node (lf 87046200935750735069642768) (lf 918834384642424856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 125356540198966) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305045) (lf 1130500274499485732) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 7453250305681208459296) (lf 3178785) (lf 3178785)))) (node (node (node (lf 614411) (lf 3162463) (lf 127555698294832) (lf 614411)) (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 8486511185782886891584) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805324288199) (lf 828743704692031500) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812111379) (lf 196619) (lf 1812111379) (lf 1812111379)) (node (lf 12416606357) (lf 1116978477548781596) (lf 12416606357) (lf 12416606357)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7969849200743446724620) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 1117004865827602439) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935485086) (lf 981884780365168694) (lf 105565935485086) (lf 105565935485086)) (node (lf 14564368585) (lf 1130491477332590612) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 7010510428015306260502) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 900825483422728216) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 954873077803057210) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 1044943975939096608) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 7305766427282834440228) (lf 548899)) (node (lf 11611185315) (lf 1117004865827602456) (lf 11611185315) (lf 11611185315)) (node (lf 15503777987) (lf 1026940568519524410) (lf 15503777987) (lf 15503777987)) (node (lf 123710025113761) (lf 1130525564072607792) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7526974222789667537028) (lf 3424615) (lf 972886383511928902) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 8412580074508629049372) (lf 3288719399) (lf 3288719399)) (node (lf 8707854107422429315212) (lf 8265096218100487585864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355080093896) (lf 7010456379322219577356) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10182981046450943836164) (lf 100059450884103) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669463) (lf 1116987273641410604) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 126458467762266) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040055) (lf 7674539170375017906196) (lf 2040055) (lf 2040055))) (node (node (lf 6375612447) (lf 774704900767711256) (lf 6375612447) (lf 6375612447)) (node (lf 1153027619828400288) (lf 8412616117599299239990) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12765570287405265141786) (lf 1130491477735243802) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 1044949472826228758) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 127555698212902) (lf 4630618117)) (node (lf 127005875364007) (lf 1117015860944044056) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 16643981370) (lf 15638012103) (lf 15638012103)) (node (lf 1035953273856082082) (lf 1130534361105285182) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1433745) (lf 3408249) (lf 7969930293024530235454) (lf 1433745)) (node (lf 12819226791) (lf 8265060165114212745244) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 8486457149184428113996) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 828753600296828940) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671546515) (lf 119852807700487) (lf 10671546515) (lf 10671546515)) (node (lf 136352328261814) (lf 8412634126500250615852) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564253847) (lf 16643981418) (lf 14564253847) (lf 14564253847)) (node (lf 1153058410315186392) (lf 855785094202769428) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14966841503) (lf 900814488306286616) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 6241869853) (lf 1130500274231050272) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 909828290133966874) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3424597) (lf 127555698245674) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8264916049926136627228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 8043735284817523802176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062975421309026468) (lf 1130534362313244752) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187981) (lf 3383707) (lf 1071984268219891786) (lf 1187981)) (node (lf 105564995944592) (lf 119857237147676) (lf 105564995944592) (lf 105564995944592)) (node (lf 12396644407632502259728) (lf 125358016593996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040706222) (lf 8781415867995595816972) (lf 16040706222) (lf 16040706222))) (node (node (lf 120407194837147) (lf 918844280247222279) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 9150593961442522431532) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 1130496974353940492) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754267504860) (lf 1044953870738587668) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 106113677910173) (lf 100062672109592) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342723) (lf 1116992771199942710) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832803997) (lf 1130517866685792292) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 7674638256163890004000) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1663115) (lf 3318163) (lf 7674701315354766327856) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 864776894657544220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 8486529200181396406336) (lf 44535388872717) (lf 44535388872717)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 10469212171) (lf 10134659219) (lf 10134659219)) (node (lf 12349489300) (lf 7379517379178834346028) (lf 12349489300) (lf 12349489300)) (node (lf 12470404363979179180050) (lf 9150593983432754987092) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056403) (lf 7453376395475658784780) (lf 2056403) (lf 2056403))) (node (node (lf 85837127663781805736280076) (lf 1008926169741606923) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738356162593) (lf 100062672142390) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711885001) (lf 138001058529300) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 1044931880639922198) (lf 3227907) (lf 3227907))) (node (node (lf 3422904355) (lf 1008911876090232856) (lf 3422904355) (lf 3422904355)) (node (lf 8412634141899923931268) (lf 1117002666804314170) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1130511270018580522) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 1044953871543894048) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 7969930278730879074340) (lf 1335429)) (node (lf 15369347237) (lf 1035944469373550616) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 1117012562409111610) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005126304) (lf 138002266783818) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 253969) (lf 3359083) (lf 999913478834339920) (lf 253969)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 9150539933640156676168) (lf 5436465223) (lf 5436465223)) (node (lf 61030076801099) (lf 8191048000041778364428) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10537312389) (lf 900819990360948790) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 8265006130714777223212) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 125359358771296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023607) (lf 7674566191972782178324) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 900805692213133336) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 8043699250522946633782) (lf 5570601027) (lf 5570601027)) (node (lf 122610245066907) (lf 1130500273828397082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 6272613645666841002010) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3244363) (lf 7674701309857208188966) (lf 1155205)) (node (lf 126456052433063) (lf 126450951569432) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270277) (lf 8412616123096857378880) (lf 14564270277) (lf 14564270277)) (node (lf 13134604257418382426180) (lf 1130517868967493702) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1695883) (lf 3506553) (lf 1044953873557159998) (lf 1695883)) (node (lf 1450033) (lf 112160655638556) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 8265123241897275113548) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 7969741114352389636108) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143619768341) (lf 9329000506) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 14161600663) (lf 138000118751274) (lf 14161600663) (lf 14161600663)) (node (lf 2056411) (lf 7453340371076686266388) (lf 2056411) (lf 2056411))) (node (node (lf 35736342732825) (lf 1026915279751708696) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412128323) (lf 119858981978166) (lf 46734412128323) (lf 46734412128323)) (node (lf 6241820749) (lf 1130512368859136032) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 7969903251635556663322) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13422952580) (lf 3211609) (lf 1044943976610185258) (lf 13422952580)) (node (lf 783720904639398026) (lf 94568469331996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 954868681233039424) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219110) (lf 138004683096174) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1319057) (lf 3506559) (lf 1044957173836922968) (lf 1319057)) (node (lf 3691405331) (lf 1008892085552283676) (lf 3691405331) (lf 3691405331)) (node (lf 114912724066449) (lf 13691076684) (lf 114912724066449) (lf 114912724066449)) (node (lf 974947) (lf 7969786150348663422988) (lf 974947) (lf 974947))) (node (node (lf 981871590655615114) (lf 1008916274136809479) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592311) (lf 126455380754476) (lf 4362592311) (lf 4362592311)) (node (lf 66526426865689) (lf 1130512367516958732) (lf 66526426865689) (lf 66526426865689)) (node (lf 7449862207) (lf 6272586621870053474326) (lf 7449862207) (lf 7449862207))) (node (node (lf 123708011454621) (lf 109955995090968) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 954868679756480570) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338139) (lf 138001058676774) (lf 6510338139) (lf 6510338139)) (node (lf 3309863) (lf 972878685319921696) (lf 3309863) (lf 3309863)))) (node (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 7969930285327948841008) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 981870486714007580) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1035933474525855808) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805189808295) (lf 1044916486805815308) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 94561892663307) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 126458065109076) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7674755338759085572108) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 14630871130) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930377) (lf 1130488178931875862) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 7231979443291280621590) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 12885426200) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1035940071326974010) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 1130522265135022122) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473719) (lf 7010510435711887654948) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p35714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35f40269160a3ff02ac90482ad23fe47968f2836ea3ff35a4055920923f2372401491e71b5e05a49058e030e9a0a3c0fd8def053a015401680cb23ae01a439f80c3036e06cc2358e5d1b2a393c8e880f10b1647fa906c8c50f81482e6b480ab241247e46e480cb23ae0ab403482670e7e09e41328dd9005200b401a91e71b5e05a403f878d0ee21efc905836f018606dc0d9846b1cba365472780f10b160542905c0ab23ca48263a6828d052201d41599202a40f02ac3a680b3016a02dc1b782cd01ae0a34902c291240707f4132482d918620b2900c831080547fe0a891fd81621f048fdc8c50f3547e60d482ad070a0dba055c0ab1c4d47de3e781cea3d303c402991e8a3831d2c8e051f581621df63be87cea3e71cfc8f8c07302bd47568ea816900e235a28f7c1a907020dba8f6c0f123d702c48f4c79d0ef21ecc09751e7835e46d28efc0f702791f763da88a70fb902ae8ef91e7066202ac1b68e030e9e0dbc05a80bb035e06a41678e1904d209ac6ec8d6905e601240c38094a3bf02ac1b68e03016e0ab48ef51e781560db4701836b239a0dfc8efce1904d209ac6ec8d6923bb012402d4909839a0444482c7d10f4f23143d340ab815624247138331120a0dca484c0ab120a0dba055d1df0155241605b82b7055a37bc70c82431bb20946021805a81571cfc484890501560db470186f70dda02d40db81b3035e06a472e8d951b5e03c412891dca3cb0dfc713436d80ea0db28f1c48108cd451e03b9146a3c31dfc3ef51df8e7e1bdc37681b7036606bc72e8daf0b16477672791dba2ba154272dc03f00b5228646588a09c770c4409e48418e7e21021b6c2b304c102ae8eb8dc9015636bc0cc8d951c4e045e188838106d502ae8eb8dc9031e02ac052809f06da2d6c39f807302be058c0bd816502fa007401480eb01fe35f46b48d95006601fc3c687910ee21de43b787a9044a37641088111022e00640a083c11cb638ec8ecc43f00c1475e0c7873f0322064c6d78d95169b01cc420c0ff02c51df6461879884a336bc6e491d523a201ac3a7873f0b162d34585825114aa05440c481870f821f1402380990eea1df4236879b10821154058839d01a638ec2458e56a3ab05940b381691afa35a48e9c0470129474639f84ab094e473e722915d1c9d0db61b691cd237a016a8e6c0b5239702dc1b951c9856e471e0fd8238a38b0adc8e1c1fb04750db61b68e5f089246f403051c1816e03848dfc39706dd46f63a686f50086011432b519b8e121d8c879872286db0db43a586ed23350db61b68b64a377011488c51b981ae017a8dbc74f0dee0f9c29351b58e7e46ce039816286db0d641b650f58e1243d28d8d0f30e49352637b86ed0f17106425f854a86db1c243c5436b86da03041b5478b8ec623543c588b51a921c928d7c3e11003175429347898f1220028d6c5710e75081e10282070e0146ae1138302a35315f43c3c68f0e6d1c9e28c88590e4e1e1c45f51a78b7a07043044089811212628d2c14b02e9468e45a878b11aa46863848764a2e745cc401478591721e1440c8378a33f0b8c17b519d8e32466e199873aa3331b843b25197903a0dea8cac1ff005d464e3c58814a32320548c7c78b11aa46228c6c1fd009208928c5c4f90ae246128c4c7110ec9461e27c85d7230b0484294518386f60c148c0c8150ff3235c3fc517f8c0e45f642a88cb10f945ee2e5875690af22ec42b5179820a1c028bbc04d044945d643588831015219646b8864a2e7235c45a517183be188a8b7c7850ffa0c128b6c70122d700a4015863690ff0ac412f44f589de13d41e880191046230c3b744eb917222ec43f44e389c602e427551698ca21d5429351678e220d7c18151658566097a8b1c5430a7604228b0c0e100b5457e2248060a23b0ec488e515d80ee12e41d8846aa2b702d405c85f4a2b31c6c20c515781be01728aac009000a000424f8421080604bc8a9c83322a3229c3da466f883219943378700a29f06ac2fa514d817e00ba8a5c7050c8e45263a4888b117623320ffc1ff04021c022a4c71b0a9212e420c5147897611aa8a2c7170e6d450e0739141888a017289fc0df034e078a89ec4c3018d44ee2e88494a2731bbc37d854aa26f1c5439e513581be069c0f2513381be016a898c0df087e0172437c8c310dd44be07b812483d7174424c41e783d602d40f3512d888e017a895c4b509d144a6070805ea24f110402f512581ca0e1c16a512389a220b4890c8c3108d447e15786d8a23b01dc25c84628a9f153c37885488c2b1d2c3a786228c1b185430687568c1f06ac0f181e50ed6183c3ab44278a96152438d8426a22f01dc1d59116884f12cc21383a90831445625991148c2f06ac30b84b50be9446e259843108314466071843b00b9445e23d84b108c5445621884e8a2271d241bc88c91196205a888c223043600ba886c6bf2219443e74181431ddd443637b910b8bb21d5a884c58f0e922194883c8d7118d441638187250c82440e45b888991962222880c6f721ff1afc87ec5d10ead43ee2d88590a1f3136c27080c6a1ef1c0c38486890d8643d6392876321e722d4878c8d711a943be381870d0e4d43b6876834d06aa2a22876ca9d06a22faa875c35506ae2c92874ca9d06a6297a873c4fd09fe00ba872c2db06b60d341a1424584620912391c7030e45) (ReplayFast.packedGroup 6 0x1cfc4eb8337250238cc0d88163003a03e46bc9283827e44cc6de52818e7e2ef437686f70bb6177c5e291998aea152a87dd19921f522e645d88b8a413368c4208d8aa3f347e49044d6b9ad606cc4208311027a03dc6b64d6b9afe47bc6b54855919621526d0c2f723de368293fc0e1242d49e61328df4a4eb0dd493c9274a4fb15b4294527b97d249e61b0835d171549de1a6926b23270de48c98802a4eb0d7c5bb527383be0e52938ce2d095238da936c07324d949be0d78372a4db098c1308029018246d23bac1a50ee921060d68840a4d70b6c1b08344a3a703648e95269896e1b5a933cd9d0d42369a8e0c0b501be4702932c0431c99498e37b86ed0aa1498625b80c6a4bf130c2fa525b80823932924c1b306220dca921c0d7245d483e15d86d6a3df03e48f34d6f9ade47bc6a581671a9d47be0b781691ad935be6b78d9702da3542726c05b1c9302e436b4e3b836638ea6a9c18f1c9200749158e4d1c76354a726c38101be078a724d1331aa6374e18891cd00b5354e9228d7f032236023b8c0b123f61fa208bc0ab022e47bc02a829b241e034492f8e4900de02c43cc87710f1a3934018803f00860114904836d1b9a090c6a98dd308ea020a6e6cdcd2486355a726c05b016a02dc8e6833106dd392690780ab022e47bc02a829b0e7e39248ae925b1c9a018c03080b5016e035c021836f1ac249241ba80691ae1393639f915d086e3932724c11703c202ac3a7874d0e7e1bd4376868924c2498c724807708d6119c01083ab24aa1262724cd8f2482290412181431baa3934724915f8086457a931c74f0e9a1cfc05c80bf00b6008401f8043008a482424c8469249235da930c1e10dda1bd434480ab0e7e038c02d801b004200fc02192091aee4924258846aa4bf1cfc37b86ed0936128c25484af095a496c7208e3f036e17d492ec6110a99496e39f915d1c8e038c21880629abf12b425484a30936357c9148d611c8e10c492cc03f2371483e08b920f0155494e0fa865d0465492e45987daa493492c6ea4dcd84de09ac6e6520fa41e06a41c080df03c6016c915801d2369483e02a829b241e016c05a80b701ae038c1b792091aa2370c1ba836d00d235c41358db4a41f010c6d8c2431b6147be0d98311239a23d609e8779803a016a08bc0ab05360784924920f0ef206cc188811706d60dcc1ba80bd018a0acc6ed813d1082366c6d981911bc61d3c39f802b01ee11ac6b981871bca059c35088f515aa02c42c587991bd61dc42fa87cf0bee07423bcc1e1241e4924055873f1b061de40c78193033236cc6cd91ef00e646d43ba80c5056600ac9048d551bb611ac1358de50d422d82907c06700d601b46cd8ddb035e483a924c0c924a51de60f08d832492014c0558de3053602c43ce87790f6649646d9838106d60bf43bf5259a4b204fc0a18d731bd2010403084491bd94966924925780a604ba92ac0d700b5378e39f84a9095a37948ae8de28eff014c3bf5253819a396c6aa524981d603c4924525181aa02c2927c8d71005493632e8e42a497099c134836d1bf549268f38d9aa48f030c1b94d5f8e7e01dc8ae84671abe120471f5245832606646cb524384d2354a8abc04122ad49066f2865d1c791e3e462878ea47f48b489a51078dd61d2488388ae91ab1d943a4910711a948f671f85431ca548ee6af85431acd48e60248094a46f10c49165235918a1fa2919c19102d202c404092318f32230c3c6522f80e200fc04a522d80ba48ae3a7803f0082062a8f1c4b123c548a625484ad1c79489e41b878381621e0c3d152258f3a02c2911c8b3106148863ef88771069487e02a80571bc54876707921b8cba48628f1c0710e7e478a90cc3a10815483e8da82b3240f00a41324db98e7e12a42568e1122ba383a420c073108135de5af86c516c1356e52086c514851fde8ae8e4083c31fdc904836d240e37cc0559207056e1d2c036921903c20e5c1b5836f05fa0c7c05a818f036e06bc6c48db9241e04fc02d80411aed078690c80ab0fee481c90482b703520dbc1b982fd063e07846ad4e25808644b26b8c0d509460b220f0cd892436066407881e0921b016c02080431ae1078602980cd04d60a84036890d03c2031c24d877e83c31cfc05c81e10bea38945a785df16a9243603b890d0d42387a90dc6f91b4247cc0bd82f6a433481c70352178082016a90ac0770962031a903c2b7061e47348ebd1e904711fde15b91d703f6481c3fb51dda3ba02c28dfd1bf0161484e45987b2a423320c3628c80a41f0a6c6c48db91b42014c07880d1025a483c8eec7b311661e728dfc79f22a204b23fbc2b7237e47748eb477f81621e743bc87b302690b2605887a105921dfc3fb51e580d601b46ce51d380e206048e947af91861eba8ebd1e5056e1be48eb8238a3db014c8f6520f9b12389402984af0161482e15b9207861e08e28f2c01f23ca47fe05a91e9803e016a3e2c8a70f89479615b8373061e46fc02d51d7861e0bd28dfc74b016a03648df40ab8156481c72d51d1833204b23bac17d23e502ae05580bb23c902ae6b480ab241247e46e480cb055a01a43a6920b1c060a3c8ff91e5036e06cc0d78e5d1b2a36bc0b48775027e483a3bac0f100a647448eb91e901620a746f7823905fa04b43d787b10ee21dd43e787c1039e177c0a851e58156482415691e4a41f)) (q (ReplayFast.packedGroup 6 0x11b435c801303e207e40fb82670eb6053c0b2835700fa441c69c8d3d0092026a97ec83125f94bfe3a7873f0e9612fc2fa80c70a6603a40728622a5fb197420552fb85721b5a97cc2990546377296cc4c3033601ac2a192d91bb64bd46c252f789864a8a97ac0f105fe1dfa979cdeb1cba1bd43768e4125e31a24977c65d185d4bb634f9106a5d702e416a4e3785fa0dca055c0ab1c6d387e1c38e1ea5d31d7c72752e78cb61b4a972c84709a54b8e6b0828d25c309ac1d352df897a1b5a96ec075056a0994016873f097a11aa96dc4b725b30ad436b52d5a5aa393a96bcdc91c6e475419f826702aa004c12a52cda59a37d23d1c7a301614b563af8e4aa5a7364c2c58d8ea39f39742c591cea5a336542548d8ea39f1cfc8e752cf8e7e38a4719915d0b1638b2966c7f71c054b2e05a80c105a5499e9338dae88b71a8422d52c986b60732890c601224149e614f833f002a005c0aa845304b548a63af8e169a870f7432b47f78ebe38023acd2291c8a129472744598f3202c21d3c377067e2c0a1d2d2b7053237d21a0c7f71c950cee03584af031e1cfc1d3875f1bc249e46a18e2d0b161a8460d825708b2116c19d83410eb20e921d3c73f074e36f2963c6a118350e9e6e0833f0d42162c60d43a58d7200541d283a7220e05ac0a852c59b2a1cfc37a86ed04b630bc3f48689118a45743cd8d8f095202c2957c73f095212b495752c384ce0982960c6a11be922c646588b10dd54ac61af92b0a57f1cfc5c1836117c14af619f8362a577030c95cc0c10dad49e606080bb03da07d493c51db8e7e1bb437b806d00de476c6fd52b7853e0a5470552b58cfa1b6a959c60109ad4ac639f835d16dd4abe6e0915d1b7d1df6058877d03a54ab605a80c105a94aae1b08930a553129c05852a79c160bfc6c352a5a4261f0a8fdd27517d11dce00c80b123f61dca3d0c7a104aa1fbe43b87eea40701d4901529b83fa4a6a413c8b3104d20de4098836a5470abc36b5231a46202c2950c8c5253f1e6c05851218162135c8908798a53b37c419f8e0a9aa701d46a9529b80ea09e4131520b83f6482a94cc33f04a94a5e0d79295855a0dba949c06d04a946668cc80b0929f1c0c4a75291a36a4a3e07c818ca51b0d4c162837ca5170b146415287869a0d741bc525b8e9a0a441478d6d85520992402c8d90703232c40241bba4261f4a08bd28b1b2e4a1c6cf83811ada1d3c3a5804100b6495405b818924b6290c57681bf0376320c1cb811707294a2e1c08d6d251301048995287870249fc6b6528181ca0b52922c85110261e5a3cac7ef10ee1e5291cc2ab05a9374e03880db050a48e21c0cdd31b320e040858d7b0086495402d91331ade02dc05a8a9b150e0dbc1ae8da2a3cf22e440c47838f0621426e9c10b0df2368610782f89af71d3c0c5922b24a90e06085838102bd354e10182b104c90e0637c833105ed057e1c08c3306c21d2c1c0927524f60d6492281b9072a057c6e9874f030e29cc6bd8d6e82bf1d2c1c0927524f60d6492281b9072a374c3a7873f00e6354c0d8815e9af7036c9404d53870230cc6e9924523ce0d846a98d7b027e275a6a9c73f177a06e493a927b06b21d7c2ef8bc51aa635f409f8da0a3cf0d8439f8bbd108206e493a927b06b24a1c0d88d930ebe177c8f38d94a50f01cc3a5927524f60d640dc83950e9e1cfc0afc15f236a063400e80db00b54a1639292838e9222dc46588c88fcb22b43f25245a48a30cc1b08380a48b49146e980df25031be402d924980860be2922c92b1ba60e0493a927b06b21d3c39f874b072a365c070805b02c3007401f818d02c1482607c8d792369479e6a98bc4a36347d40e85199914e1e7a6e9c38124ea49ec1ac874b0082016c07080df072936861b089d69af302d490b4d538e9e1d2c1ca861f13870abc93447278e0613bc2af85b30e4d200e15591c68ef3090c6e843819b420e0449f928707021be417c8779241235e494189e88ef31be417c838106d627a49448dd2870346641c089c3239a36843bc8b8b06fe354c15d88029aa7473439f8bbd0dda1bdc9248373036e36ac2ef8bc50a9629162b9806293873874904838125020bcc6bc928313ad253e3848724870346644a7838106d6387490482f31af24a0c4fe438187023682401cd9f1aa6045a1c0c94f0e221cfc3a582f3066a0e049048d431b4635e40399283148a28ac4018395034a057c0ef8a330bbe46c48d04803a41235e4941812705b61bb437b838713860d14401880d11ae208445a88e121de46842a985db0a95270e3a7834f06a2270c4d5828503190e064a78381239a49143bcc77923cd4916179874f1ba6061c4d58d6f1ad7012492a494fa3321be417a82f90216253c940838123de0dfc6b592451b32367c12181171b3636b415d866d047d4a0637c82f90e7e368c0399280929f0cdc19a836b129e4a146d148679196219a941c04325054a268f391cd0ef1374e6d18d6d0702365c09f8d7f0086374a943d2851b46473490b52858e7e4a0607c8161236a047c93bc0b500b5368637c8da11c3946661a6928105b60d14406882111c20dd41b58e1d2412049c19b918923320d3416d8345100e22ec3fe880311ae205470e920924ee459c1bd8243027e37441798d78a333176c39f86ed0dee28ac2ef919914654a061ba836b1c3a368c0399209024e) (q (ReplayFast.packedGroup 6 0x13164e182af0df21bb400b832f0e9e1cfc3a5874d098a03cc1ff84c10db619ac34a92ff0bea01c429984950c4638d439f833f123624e449f893506be113c70f89328d2b270c15786f90dda0cbc3a7873f0e9a03840638071092a1a5471692cf1c624c246ae46958e7e0cfc48d8939127e24d4969844f05fe3792262c9c3055e1be4376832f0e9e1cfc3a68df51bf6376c6c280e105fe03cc26080c700e224ac4938259892a113c49040f38dda1bdc97b8550802f1d3c3a58df701e6054c00b80e1098a150c12c86950a6e07a489f92370c3109666fb80f302a6005c262854307fe038447a873f04b238b46de92cf01561a841a08431245a4cbc56a81691ab90d067198dbd0e9e1cfc3a5861f1c62180468342598a860ffc0a991e50fb60d0419f854307fe049c39f84a90d4224f460d858b03ee3714462879b0162032c0698d6704b210c499747db867e150c1ff80e10e7e37248e781c3086248b49978a7f02d235a20e1ce5d0e9e1d2c0e144c5898a1a543ae913e8d2b1be437692e6898b1bb437a868901c213147168de11c5202ac981865d0d4217b6617814b15d2133e915805a898b1bb437a8689067e13146f28e3d25e2393a262c33f0dda1bd434480e10e9e1cfc3a584c50bea14d431186951cbe1a84617924d1bd9131619f84c50d421d7c97944c58dda1bd434480e10e9e1d2c72e858b13c61a540e1c61f237a395a0a9d267022d005e05c80f31bee1d3c3a5801702a612fc25985370822186491f4153898a17b43ed40179bee03cc24d80b911ea479439f86f50dda39142ed8543096a487c34481531c5a35146f28e3d099e393c19f865d016230643cd879d118a22cc00b8831264e10120a9c6ed01e61bd48f28df71c8a150c344921f096a176c24d80b911ea054c6f08e29038602ac1d0865d01621a843ce8d15185e22cc0a5883115d2101420d922c82a7487c24d80b9024e1cfc19f91d51afa306c3508dc901a602c43cd88c50f821fa496b8152a3ab34e412c4d7d867e1bb437a8689243e126c6be86a103ee30bc462879b0162034c6d9865d1b7d35f624d80b91bde37240fa80d301621e6c46287c10fd2095412d8267089e47540a7800501de48cc6be8d69008e4952722c4c507fe12cc951874b0e9e187c24d88f51c8a38cc6f58e5d1b8a394c96380552543034c95081f69c8b1cfc2c58e45237a36f405586010d42341a8dec73f067e1d7c60a86011b91131605c86f50dda1a242628695237a4a8e96a8e2ca37b46f47198e5d067e1a8497951bd8b16278c68a86a10155278e3af8e5e8d2b111c34a91bd00bd03ce95180f301ca1be437686f7098613042a389e325cf0e1c1938d3b8d4604f24f1c1e9227e15cc91647dba26a1d7691591328d47007489940f3938623d40798da91b2e034c3ed92a281e74a8c4e18df711ea479424d84c309821f6c0e184cf01e63714069930a899f391c0698dc081e70cfc90f874b0e9e187c39f858b01e63054462882f13c607246df8dc30742133c20141c39c62034c6de40f3907a1fa43e0858b0e7e0cfc93c92e704aa305412d815502a611543ae86b30d4603d407985c306ae070c69d91069bef23d48f2873f1bf6376c02a8df71c0612a49989325265a37ea992c0b1259a185c9928dfca66337ec6fb8e030952376c02a80e111ea47946da932d0162032c72d8d56a65f00fc894532d9c0612a46ed80550f3a22cc41892cd0a8637e41d092bf0815019602280649bef4a8c6fd89c31bfa12746ed805511ea479426184c11bee02c4992c0cf1aae481e01f92549bef37ec6fc83a11b3a38042c5849d23ca1e6c462883d08aa11bc2388df71aae011492a48f591ea0a7c14e8de091eb481c6fa47db8982487c261849b13864794058879d0f3e22cc45387db101e4c9447a80b926570abc16a52e7802607d40aa8de50b1637aa47ac0b925ce0bf447a5329803a04f2973c3750982487c99492bd25ce366a994c4c1243e3784973c2af03ea4b9c11953278836018a992c79f114e21d424d8dfb1b3a37f47008db52647162c990c6010bcd4c7e08887ab914e1eaa98ec49b094a0e8c714531b897a4bea98cc37703994c4e9898d94a56f38446f886a11c310e9695b83a51be14c5e1b089dea62b01b43bf43418ebe0d02989c6a11b094afe701865d1bb5353e3a7873f0e9a01cc03880771a9e12549848da6a40f0a8c6ed4d9380e6481c0b141a3833e068c6c988411b5534566f080ab0e7e1bd437686891c52197468a52b1a5624afa988c377257d0d0639f83409b7336e470c530d8d8a102a914c46d09cd44269148e189c8b44249868e45261e1d7c963530f9c6212cc7144e45a61a395c2598e44a61b12dc2608e3ea617130c25b8e52a58f1cfc7208e011cba457419f92c71c954c262388966837706ec0e953078742116a982c19b033a38ca960c70321e925ee39f8075258225ea981c0ab1bc21cfc37a86ed07fe1a2432e8d16a603231441e52f580ea0aa4063446780ee119a978c65d18614ad639f846b80ee11aa91ec6a116ed442625a84bf1c7d34f615580c69a73391c72b86a11a7107de3e087e9107a07da69cc3ff0dea1bb49788de687470ae495a4259a47a36420fcc19b00d64bd200bc7e90f8201ac00a80170746053c12d82550b6e0d5c34e910883ef0cfc14f819b00d616342c392790d42115c12d893f04b2) (ReplayFast.packedGroup 6 0x1d2c1ca87711bb637746d980e3067e0ddc068892f17d22f8422784510b162f740588deb0f3217d446185f709ba1f3c0e8816702d235cc6aa804700b9243626e805e8ee3005c2f687b525f21d2c1ca84b70e7e17d42fb9207074f01540cd806b0e9e1d341468189185e0cfc0fa890d122e0e9c6a8826b019a2c4c12a84510ee10e9e19f89170e9e1d341bb83a717d23734227804317ba446424b490d867e0154035873f1b6e356407180cb02d2292c5438a7f04da113c228923300662432617c19b00d61cfc6f88d571b6a05a406683771833074454d8a930faa11448cc4bbb8f3e02c23dac74b002e0e5490386138e9e1d3414681890c260cfc3da89170b1637149708d66922f1cfc5f08b0b06ee09ac6a847b58e7e36dc6ac8e1702d2162c53f46138e7e37c46ab8db51c0205a41bb858b152517b600b86131bb60cfc2f689c31bba376c6f3874f0e9a0a3424a8d5508e209ac58345ed8c26376c19f80171bba1d3c39f874b072a17b46d980d7007e0ddc5f0858b122e37aa309c0170f6a24cc4e18612948b127492849e38d0a1b42309c4c30e7e17d430985f70bb6015497c874f0e9a0a3424a8a45067e278c7098d6304d62c4c585844f160d278e02a819b00d612745dd8d591aca035405881f90f3a353445989e324752eee24e833f01be01540cd806b019e11c40588b070f3209ac13688c31b9e211c02184d116d7106c02e4a45a5f2066c0358df11aae37f46ff80cd093a02c496c879d1bf222cc4f1c3a108424802499c933138700fc89949338e9e1cfc3a6828d092a24cc19f89271386384c729826b0b162c2a493c74d051a1cfc6ac8d670b16249c58549c38e7e11c45838bf904d6162c70b49338e9a0a3439f8df11aae38046fe858b08e22ccc493cdcd1237010c89947b5802e4be43a7873f0e960e542f680d7007e1ed448bc4c30bea188c47ac57300b91ed602a819b00d61a5419f81f50fee1e6c46287e904aa099c3da47f78fbe384c6e18e5301a24aa23efc49d016203540698db68f6b00fc06b80710e9e1bb43a686f7245e0264916848f087e10b42a346958e961d3c30f873f1be236d47008dfd06ee162c3008c648bdb1d2c00b83950e9e1cfc37c86ed0e9a12540c485ed098613162fa86230a6a0cbc26245ed8e9a0a343a7873f0e96187c34a833f0bda162c53f8bf9182a2f84585807d038a354234ac74b0e9e187c6f88d571b6a38046fe847106ee180462540178d2a005a3d9ce311c5a1d3c3a68d5d092a0624238816915791a5605a86f900b635e492444cf808645820e1c58b0ebe070a262c74f0e9a12540c48695067e13143d982ff1bce36cc2678d548f6736046c884cf1a991a566fe8db51bb6355c6c2847102d20bfc53445ed9ace371472984cf82d211c453d44c58e7e2ddc5b7844f16d5114e19f923c868310dc02f40f381d212cc0634017802e01d415480f304c90ce619e83390eb6441a0d1c0e9029b12d406340f381c247a203dd2310105005e37a86ed002e01ec0a9819b03324c147168de11bea02ac6c585430d421a247148d150cba0534617407b80f6368c97b81a280f74bdc9824017a3ca1d3c39f874b0e9a005c0798153098a17b403d8e2d015603843508e1d08a6133c1a085f50a66188c218805f0082010c01f922b1ade0a3c6e88d5d04da29721a0c3ff0e7e4b3c1a0843100be010401f922b1ade2b52267c4bf1c89114e0708387025f133c0f1407b8df21bb419788f5067e01ec6f28d8f1c9e01540fa80f105fe2ddc36282330fbe21dc3db813480f70cfc37c86ed065e23d439f80e100f61a540978c1b26261a8417f8dee825f0cfc070807b0e7e114c2fa85330f6637bc6c18de31bd21a840fb805301e249d44628ddf17d21ec41c3812f028636ca3d9c0e1067e1d3c3a5805505fe365498992d11b1207dc93a88c517d21e6c1c380b10c46360421880cb00be00fc6a646958df21bb419783ff097e391422992c725621d7c1c38e2688a7162c96982ff1bd501ee19f873f122e246c5b78b7708a24c4c350845301e237bc0fa81f9026a1ed43d988a711661dec3f687c3003209540a7803100f6099c0b280951ad117b626280f302a61bb437a86890d2a38b46f08e290156038432e86a10bda345234ac6ed01e61bd434484c502a61be400b832f067e1a546f28d8f1c9e490417f8b748d2b131407981530df21bb400b832f11ea479493187f7096a1a523fbc0e10e7e1bb437b85f5148a15323acca6306be29da34ac33f0e7e1d643fb869516dd1fde37686f50d121fdc6f786a124ea377c1c38be88fef0bfc6c68d9526264bba3acc33f0e7e1d6460d8b6f0d421fdc6f74759867e1d6490f86950fee37bc6f392a11b651fde90f81f505fe36346c08d911b2a4c4c32e80d325891a5605c874f0e9a2ddc350844f16d612542478e5f007e449a262c0f302a61be43768017065e23d439f8df51bf6376c6c28e0301c20bfc25484c50fee07e434a8617086236d40658d570fb700fc02f46958e7e12fc29985f501c21d3c3a5874d1bfa188c0678d57007e1a54247842d00bd1a5601f807101c2025c0c08d7a898b380c69f873f0dea1bb46fc8689257e2dd45dd8bd104b30cf419c858d0b0e1d6c34f869b220d03ce37c86ed002e0cbc3a7874d055e270c26281171b46369c6cd8d7f1b52038417f80f30982031c03882591a9d)))) (q (q (ReplayFast.packedGroup 6 0x125202ec01700ba07dc6f08e0b12361de20fbc05d002e38b40358dbd032207dc93882bd1c6a38747058dbd01a2378402a829701621e6c46287e90156095407184470592017c6fa801b06710b2614b81f50d42095c134826b1ba235ac6ae42559c1636f46f080ab0e960e54164807504aa09940fe877884ab030406282548593034402a829701621e6c46287e91bea07d4350928b04ad0af60558e2d1c66162c4bd82c9057a38d419cc0e30e9a111c712805f003e00fc1488262857b38b4719858b0592038c26380ab12f636f40c8806b1c1603446f08055052e49c4058879b118a20f43f487c11bea0af4983833b261e031a164ce331b7a1d3c39f874b1c62187c3008d0883ef38747058de103ee0b2407184530671132615a86da88a7130c47e43a78086017a19cc24300be010c6e842c989861d2c1ca92b904ab1d3c39f86f90dda1d2c2fa86230aea14d4197833683ef38cc2c581f725b637d4071873f0e9a307468c824f169e0a2c7128e3483ef36f40c8806b1c16034402a82971c66129c058879f114e21d42c593211c6104be5f583611719017600b84c903ee017412a81ab01be04ba12ac25525f20b243a6833912360a2c1d38ddb1b960cfc1348b14874f1cfc30b891b06ea066c035920700aa37343b84339a56e4a7461942c98592386202ec1f7002e01746f28e11123617b202ec1f704aa0172164c91b0b0d095603a80df1236016c00f803f24b6098a02ec1f71386005c0fb805d09921e84966405d9be2017449941f78992005c97c819b00d61be4376874b072a07dc05d80c104aa37947088e4f1b8201541bb80d125d2392c0da832f1b1e49ec17f8b67067e1b1c6fd92c3059109560fb80c101761d2c00b839509920e9c0da845304c2095413f83391b6636c46db433984ce1be4376832f25624be40cd806b06720ddc068927b08a216346c180530591163602a82c88b0f1d6c6f743398df21bb41978ddd1a823864953833906ba2de219cd2b10b0e163419c927a88a71be4376832f0e960e5497c869f0f6a36cc6da8dc91b020bfc22947b5a562066c035837701a249ec228931300a602c43cf88a7101e1ed435081f91bb51ed60cd8def1c060bfc95e469fa56e4a748fd43a7802e13241d391088bcb1cfc5f08be90b161a8472e41f78e96005c1ca84c925f2066c035874f0e7e07dc6f28e111c9e370402a837701a2179403a92e91c961a7c03c803f01ae1ed42fa88f50c461d743ea88a70f3e357c058469f9c223704068806b0e9e1cfc6b0818904aa05a40628a9b0bea1b1c2fb91b08bcb38446e083770e960e546fd833d867e2faa0fbc74b002e0e5426481f7067a0e9c90385e486731a7c34d833916cd1ed602a8075018a12d4130826704fe1dc66b882431bad1d762fb80d7007e07440b2890d012d1d6e1218dd88bcb176c97c819b00d61d3c39f818904aa03142fa85f70bca36cc6e492af1aa2015406680b103f21e746c088b30a8620c490d8dbe8bcb066c035837701a21d6c6aa816911e217923adc19b00d601542f281691ad212a40fc80b11a9a1e7491d88b307424bf22f2c73f18310e9e00b84c9240e1d2c1ca874f03120e9c6e4875f1b890e9e39f8377074e1d7c6a38d67098b05a45498a7704b22a6a1d3c73f1cba35a42c5816915250cf697c8ddd1b6e36e470c875f1c2e481c02a819b00d6356406580b10f3a22cc41881f91b0e150c90e425580ea1d34902826083ef1d2c00b839509924be40cd806b0dea1bb415e875d0f6a0cf403880d7018e126c25a84bf243e1a241d3833f0ee229143cd88c50f821fa412a801303ea05540fb8dee84ab035c01f80710e9e1d3412a825b04ce1a8404c848f224e397a1d3ce031b6a0ddc908433d802e13243a583950eba1d3c3a6828d03120cf42f287b50e96005c1ca92f90e7e131425a85f50bee0e9a262c01709921d2c1ca875d0e9e062419e833f0e9a0a3448b87b50e7e1be437684c503ea015419f92f9033601ac24d84bf0eb623143cd87df0ee334e471f475b867e01ac3f481f704aa09ac6b4433d8e9a0a3497c873f1c0634fc6ed8db51aae01541bb8169185e2a4c5268a77153616c42c686b3069e0cf43ad92ec8ebb4be439f86f90dda4adc6ee8df1253a36e470c893d18362fa43af835f03ee49d470b88c5065e1f642a192531c1d13263a68017099201d415a826104ca07f4148801f24a917b61218dd489934aec26445e59b664b846aa44c9802e4be40cd806b0bda37946fd805503ea0cfc3ae89c31bf638443a7873f0e9a0a346b0826b019a2c2c12a87e9118a1e6c05885e51c96185c7238495093e2c1c71e84c908ee2c142168e388ebb37ec19f8e110e9e1cfc3a583951b820ddc3ae80d7007e1dc426185f511ea188c02f88fd8dea1bb4218844713c51dc639f8be10e9e1d2c72585df17c623d430e475d9bf638443a692e28bdb005c39f85ed0ee2185c3ae805d13861e8619f801725f2066c035873f0e9a0a34493826b019a2c2c47e8b130b1611446f580b103ea1e8202ec33f01ce1cfc30b874d0dee385c2c5893912360a2c6e78b0b04da356401f809923a6017488c9143235e35d47068e150a2a301a3aec73f0c2e4be40cd8df11bb6380402a84a70b16270c39f86171c02039c0358d57019a02c43cf88a710ea1d740f285f70bcd1dc62f684b7002e4be40cd806b0e7e) (ReplayFast.packedGroup 6 0x1c02468c2bb2279233e3d48790915722ac08848cd88ee0202465c0e3225923262208060918f175429448c58c0a073a461c2ed0e0122ee92b91510ef522ce05b80b506dd0a1e1438756915f00b41fb48ad83fe0892455c7af0f4922a622c91f6914f116497248a58a2a044a44fc2bb0db1226692b92a502a12206440813c912f0c441b5489387361012446c81f0e91222e15d836e9107211c268488182020bda43fc07f0f221ea4088487981ba122c04c48778e92207c1bd43ad875e0eb4380448d80920a1c246809890eb03c409a486d8e6a1a5a228c04703021142196c71f064d0c9619286f3065921ae910840480f701a403d44f5819648ca279c4f309e915262a4854a90c701b494c486189424aca42cc5db23b5116e037845a83f30a8c0fc485380ae494a428c4a7243105860c981608c871c1432146458e0a19120a7c06b029d020e034808284af01b412b415180d605420aac06b02a9101e02b8406880b015c202407f80d201fa22bc06f08ad100e02b84028817015c205440980ae1022119c055046504d602981348263014c098413380a604ca096c053025911560378454810301a4040408580d2021228dc7070a35147e383851e8a3b1c1c28e45198e0e146212dc06d04b51c9638187248e531c0c39445178e0e145a422d0eb21d1191e38286468c7f1c1431f46418e0a1902421c8bb112d1ff645d87fc8fc722ec3f147bb91761eea41ec8bb11151e76465879c8fe7232c3f947cb91961f2a3bbc8b30eed20ee45988608f5322cc3d44459918611623b7c8c30edd2086461883a903f208440f480d904220323f3c8210fcd1ef641087bc9073220c4404831910621aa415c88310b1209644188449027220c41c47cd91061f32408c8ad1149203e45688988fef22b444646eb91ae1baa3fac8d7113d1fa646b889289ef204c27b47df902622aa3edc81310f11f6640988628fab204c42847c1902620aa3dfc87711511ed645388748f67229c3ea47a1918a20923a4c8d30e911e7e46887488f3b23243a4479b918e1d223ccc8cf0e911e0646687488dd722bc37545c590da171227bc85309ed00663c080188ef71dec00c47778eee00623b7c76f00310d8e19f819b053e0d8a3bcc0f100a64742262c19109891dc638a91a88ebb175c8c5475b8e2e46b2351c07510fd1a7e03a91648d2b038c88a446380ee118a04dc07101350266038809888cb01dc232446980ee11a2132c07504c9097e03a825e84c301d4130426380ea098a2d3c73f0b4d16a639f85a88b571cfc2d545a58e7e169204bc071012d0256038809482bb01cc0ae415b80e6056a2d6c73f0b59185e03a8d6c8c27010c89445ed81c638922f2c0452261163615d92608b0f069c8ef44c580d603bc0b3814e88a722b43fa445181b201c404b809503ca09640f143a58ed643f21d1c1a702790cf635f828a867715dc8a242c9834e34ea12cc76b21fd070e43b881082c7204c421411791861efa02ec069019a09bc01a807e802f005c039873f00ba0694351816280bb005c90481170e9e016c92a80b500b90586076813f0259054e00f802924ee46d2097c0730362068a08bc04100e61d3c39f816080bb06348f94017802e354c02e815305721b4c3368dac80bb017406f86f91236016c02082f8816310d434040ab8a520fea02ec0171aa647943a6805d025e38b47058df5016202ac350811701c6070c02f8041008600fc915828b1b9a35bc52e41c3888e38d208bc12f1c5a005c6a98df523ca017405880ab0d4236f490387b281630ae4934931d1b7a064470580d11aa60e9408b8e2900ae02c43cf88a710ea38c497d84c3264638ca097c74b00ba0e5400b8d53025e38446e08dfb06ee0cf2097c01700ba04bc0e18259067e0b2412a433983f6089212cc0e30e960e546a983a51be2380c6da837704b210c43ed8db51a7e1d3c39f8189098a355a12ccd531be236d41bb875f1c0212d406884a901c6066c8f2873f0dda1bdc6fc805701621e6446187cf04b201c401f875d0bea06d48a0854c84b312a48f2819b1be236d4068805701621e74459883107420ddc3a781891aae05a49868a9a8387005c02e874b072a354c0978259067e0b240e1805b0e9e1cfc3a580b5017217d4311857300c1096639f8df11c0634fc6da8377190631ac12c8bea83871a540e1833f1c2e37141bb85e4825f005c15c9269025d0b263a7873f0e9a010401f922b008a35bc24b8a7f150e113c53d425581c6016a097c017022e0ae402e874b072a066c6a983a523ca4bec05c84c30c261a54097803f0fee1e6c3ce88c511661f043f4883124f21b4c6a98117025e196c3368b6b04aa101472142bd882a153212ac4a5093a38fa0fbc04500b5017602e8016825f1d2c3a7861f00ae37e47208e3f1b7e0cfc300893a822f13041d1405d899e03841558d530e9a0b4c72d828e802f045c02e80171b36367c48d82431b31045e02e8da7002e368c97c8d9f0e960e546cb837703ee045c6d78da30df21bd43769211025e0af434441179b46366c08b86f90dda095425284511b4a4c4415ec543065d0956068819500aa01bc058879d116620c426186d11b5a196c33592191b4907de00b805d1b461d2c1ca8d9b1b3e365c1bb81f701c6090c6cc8e251b5907de6d58d971b4e045c3a7873f0e961d346d4861f0c0231942278c4b240e)) (q (ReplayFast.packedGroup 6 0x1e5614a879490eb066443a52cf8a060ee438052cd853a08ca963c19f026917c62e5845f0be122660cc80f102ce04fc44c52c583964b0e6d88728a57f15cc87c8618a57b12f41dc8464a57322dc444863ea56f13e4959c71f0e014ac60208060a55f13f41fb52a9878e4a9e314863e8c3f174c30f45118dca144432252a58eaa4a8e0c48187008e026293ac62d24e94a8638f8546a53b0b9c08e82f8a53316c42ef858ea5171afc049828ca50b0f6c1f5802e84ef1adc1a98213058a09da8c2c35f23094a0e362865ea4fb408c81786a1207149ee1189036a4f31c5439cc7690e711fa6443871304621fa432f52758d1a194292dc5b90e0e496a938c2130c8d383e2bb8e0e8b5301dc03985cd0b513a269388e8908de3a12938c47108ea3e2a937c3a10ee549a637f82f6a4cf15d4707525b85b6496a931c4dd0c45496e1b0820aa4ab20ac28b4f1b8bb21252789cf1b1e2605a473752538e92203493552518e1248b2900c07100ea1af4900524d8af2149a924c8b70e4949063aa828ca47f01c403985d70242062a910c07100e6488215ec71b057937d62e78df4a47b41341378ec6a1eb1c0c1b090f4a47709b41348edaa46f170c91652339d5e09ac804522f8e1a48b63819284a4570dcc1ca52218ba6077c0c44dbd8b7236f290fc78111721ca26dec7030aae1e7c3c0882b1b7948762778518a43701dc03985c909f616aa4f1c0b313c5198e3318700a4331e643fb863ea423084c7205205851a02f490252098c521902902c0b305a9480610f828e8feb1fd435351db860a47f4392420b869e082a78ac6fd05f1263e4c786b312253a967528f149e3b1c349004ea5a3b63c740b68ea4a2df45bc46d4f159e2a3e8a900c3050e4647f63c488c0a3f713a424a51f78bbe16428f9c07700e647ae28085aaa3cb008c05d813c9d3705bc0b38e9aa3bb02f405982d29b571c0c6d54f159e2a05bc74b51db82ce05a473851d582da3aaa8e9c2b1040608ea8e8c2ab2385473e025809884171acc127879b249e0d0a104c20904161c023b7c05503de1dba617c3a9185d46f632e8408a363119423585cb1c5146b618d813ca353036c13d8098a3331c3c3b1518ba2061c928c2c35306f545a6206802ea2cb174c2b684f923094516314864491a70144469430988e211bc739430186021b8c184479584d61e528a0c7df0fe144f614b91fc8f2b01fc3ca9292a2631a8422b512d833203c40a748a580762292894c0750566031a893c2b7047144662e6818aa22b03b40788e62a21304148d9510780a647aa87ec051005d43ae31990e98e3a1c0277bc29503e209a412b4e5d818a02e411d801f00bd384e25c8e129cb7064c8ee813285af036c04c42d185ae02dc1684e5786c243bc87987649ca71764049818c9c9f0ab41b94e479c8e0e5a725d0f10ec1391e0d186229c8b29f41aa8bde9c83189c3204e3f8fd2221a71ec6091c7320e446f4e3390ae236a718c7690ead38b62e785269c5314042d34e2781f2056a712c6ed0ead387e348833a9c3b149c37d86509c3313ec8d74e1789f6149a70ac57b1bf137be1a68dee9c270ec420c4e11866a383e38b873a87fb20f445143f387e600841fe4e0d81ba0262701c6fd0cad37fe3b387569bfb177c2d886089bf3172427d85289b471abc6d14df790aa222431f86e50a2d37d627c927c9be313ec2964def86ba0d1a6f6c21f05f137ae1f6852c9bd31c7c2a84de78e3e0ca26f2c3e71bc713e42954de18ed618626eec4f90a51376e45b87289bb3176c8d04dd787da195a6eac7811ba322e44a74dcf9b8614626e6c76b03be0e4a6e5c4eb0e4537261f391689b8b18c401745938bbe164a6e1c82b117e1c8a6e0c2b306dd36fe45b87229b7b22e428c86e10e4536e6318862f005d367e2de8d9e8feb1fd43cd4db7898e181a6dac5570a32145c08583bd031a12640dc84c70c1536ce27d85a49b2316cc6c84db1a3ce0dea6d6c12105f136ae94187229b5307f412f4da380de01b46cb4d9f80d601a41aa81c502ed366643488b90e45365e31486a89b2b1dac3ab434b85b60d841a54d9189de16526c7c2b324dd363603784a908b1362e03880d9018d36262e585aa9b0f012c04b4d8388ce11ac1d581ea9b031e3c417485180a621448a9813482c300cc02980cb1afe05843d7878c9aff05bc03f4d7d8ba606326bdcf050cba3bda6bac03f012d35ce25b86d48be317c428085a49ae306b407f815a9adf1afc24b4621817202dc36b461b8c421d4c30d4d6d820a056a6b5c0e11ad301148934d67835a04f26b2c19f05fe04b26b1c5010b8e17a42d24d5f81f206940bd815a9abb089417282f69ab3033c01b8477010535560ad91f1020e16926a8c1a903d1353e22280628cf319cc33c87009a9b18dc3804d47a40e06121d9c3b507661c026a2c2ad06fe34526a0c3ad07e934fe1c687569a770e243ab4d3985c60bd268ac0e905a930be21584189833128422c4b6b81b60b525b3c1b502792c168c08378948b1ebc8fb49e38036016a4bdc1b3055a0dfc1888368927b0abc167493b8182078a49cc2ad250124ce2ea8756925f0ab416a41a3855a06dc0d14927836e234248bc12501f60bd2486c56f09f246ba47ec60509a123d61cd84028b1b06cc2c648f18cb6106246bc1cf01021f463c787d091a70eb41fc489f8986227a190c3210636) (q (ReplayFast.packedGroup 6 0x16fc3cc54278b7229ba6e2c6270e1644121f7c6590ca60fbc6e254258a024a8242dc85b0f7a051aa11c71b082a151aa10c6c327c15076357941ca83f18ac36286a496b320f48a24b3b96b21adc35a8b3a96b32d6435c8cd4a83b1acc3588b36a83713b428c4ab3a836507455985bb158950762de85c31965506e2df85b90b822adaa0cc1c510ed505e1af837aa82b0afc145541389621862a08c6b10d5e3322a07d1030e515036415851ea81737dc6ed5409877218daa03c0790521501635a92b8a8070ec425c8464a80342dc859841d21594ffe3629198a49313bc92453fda29219029c8d3910a9d4f5605b80b927a94fee0e281bf145d4fe638d86889553052c55453f788d612c424c539ba7362a5a9fac5610aca28124d5c1c51355372e6e58608a7e700ac23553f1837e4fba451c8a3107a4a9a6afcd5f0c394fbe1af93a8a7db00a40158265018a11aa9f5c0c101864f529f4c1af06dd4f9e26f80c6a7cb1bec34053e38a0600ba6cbc6af1b2d4f86388835f0ec536d62ec88b7117e215441c8db4a49318ac38588b124914f7e2ba93dd8e2e151a6c8d1751b214f6e28e93d99056223a9ebc4bd056a4f56132802d08d5366638485571b324a629e9cdd111b54f462ab855b19494f3e1f19274a79b06b407f815ca79707140bc53c980ae01ea9e3c7170aee151a9e2c6c519554f0e3628d24a7831b1467f529989de4a629dfc5050e014ef628281391bd14eee2ef9324a773043c3934dc39b86147a9dbc5570a3d4ed61668290a76703040f444eb89d61ca28d1d1a30e451aae31586c50d554ec626e857f0c314ebe1f18656a75b014424c53ab87ca12629d4cdb121dd4e9e1f793a58442195a9d1c1a5018d396e0298e5aa74318a49cfc70922094e7615482d4a73707044fc4175838a05d29cbc2b104c94e1621786890d254db60e28c86a6bf1abc67c400585320012962c5652589395e3888e56822b00ec08a533b89564d7a99cc0d126754cd60659334a477037c03144518e9a1142919d23b246521460d08850a28b1abc8a248d180e223428d2c3512349020e01a8082a3af0aac8eb52d1833a4b42954c6af255146f625691bc919b033c4664d7f806635fa2c9c5b10b25218e14f886290c3034c4304859824e216222dc4a908b5214e1508852a49b173c9265307840a4e12982c49d26d94b760d89306a24b06c49a64daf80664ce26d3c5d92609369615791249b3b0d7c8c44d6781fe359a1a0c0e10681366e035873f00de369c8ae8da500da36746a98d9b25ba36bc37a86ed272d167e0d8859ea4cf1d9c933539989860ad406353978cba1a244c553958af218624b0c1df0c3d25762bf857b12c20f2c4ae53938af61cea9c8d2a10b0d4e3e2b78526a71b15e427d8e2ca7171fcc139538984261adc7205387855608fa3f0c2471c8222243f041158a2a04529c2c30b04794e0e0fd823c880f0e6c20352cd897a132284ec1f525993916722834d06a22a4282bd09d214e1a8482b5145879645128ead1d51a5a1ad466f51d58d621abc66b4fa79346267c2ad89ae9d3b3a748ea8fa6a703173c294537f943216dc4d1537d8e3a18b4340537b81c20b522cfc1070b3d234606b88d0a37300fc22391b8a6f3111492c4d7581ae35d29bbc041225d4dd627d85a6a6e706c47135371819e128c03d51a58b6e46929b7c635005d392e3848e4aa6db0e742378454a6d719ac96c46a384061a8a9b4c1070b4646ca9b3c0df25c94c1e25d9306a6cb0b8c967536381ee0c3409e46d38e361a02368c6d1018a1b4a9b0c2ab04751e862118477006e033c24f839b25b620bc91187a110960f442ac84d0a6bf01ac02b819d244e4b6a9aec39b093e35643c8922308054d6e0f28d9503c54d6607092e4a6af1ad431f52b98e16189c95c8724a6ab1ad4882533b82de4cea9a9c17d012d4d462d984ef0a2d4cd60199334a69f042c6fa47858f0a1ca29a6c5a102b94d1e0c99346a6970dfc1b8534980d201bc75e4e9d82de059c74e534781a2441a9a2c6bb22154d0e1ac9324a683068492b533f88f6445c99ecdf907e94cee137807ea67305bc0658080a66f1ea43e1533582de235a467c0330196233a999c6fb0a594cc638d8550810709bc04147838f061352997c24f21c94cb63848dc2a64f1bfc3798550a64b468c4a753238286064c0e9521d8b664872725c7231c9622d2308c61109d14c86419922322a248940069256a63b18a43578640a62718b432953118df61bbc2a6530f8d321a5c316865689eb01ac27a530d8c4e18fa467c16f119d4c2e39486290d5e4ae2461c64b118537ae27c85d51bd54c263848760a60f16842fa53058d7e024c24c51a186ba4682981c3a108a947b60cc91ec919f02044678112a5ff16e430452718d6e49c2095c5b111a904a609581290ee54bf66c08080a5f71af43ab4e118ed2384297cc2330fba04d2343c6d70d0d4bde1af918925e70de4978c81f11c14bbe2e68756a5db1af410f8e0305e94ba635e8658a5cf18b434252e58892018a8c1c1990336460a971c6fb0dfe0832970c5cd03194b6e1cd841f0805476602291d8a5b3130420c52d7818602e40f446db817202dc36d52d5890a4b4e1d584628f2b03bc0b681508b3f167c8d94007840e08e2002c33f04d6001c0a7800500261e52003c7c70f8a1fbc3c98863000e01fa968c58b02a9) (ReplayFast.packedGroup 6 0xd12aa6c2b70475552e25f8418aa930d341ae837aaa8f0d34935554585c64acaaa1c461091d543e2e6850902b2543ca4385aaaa1f1734a8785a708ca05648a6554182ae169aa9fd1112a6254fa5c7c71d2a5a1c025bdcb7b171d54fe08d82f6aa7b0d745b4553b875254c2a9cc1cb251954de631835d18254efe38f93bea4930b6c3819248aa6b194c37e862f0c620be4a99c11b005d54c617282e7005d54ae1ef952aaa5b0ba4a964879809621e229cc5390a621c02a97c5012a1d437e87090bf0ebe437aa96c2eb005d325e15c823a9407280c5008565192d280e2af8557140554ae0909524971f2fb41b08b8e994f422c3028fda993f176ca874555994e155464f8cf6aa5305642d5552786ba0d343b28805068d549694e82f905ca00ba5c5cb8b0d8a2e22a91c35b069a4ea2a90c12105f5547e38f850505d61c02a8ec2fb05f20b8c19b551b843e0a42a8cc0931e35545e38f86ff064d2e065ef836117012dee1af835d16f554562e681570b55544e3fe88da9bff174c6ff40fb81f603f43804d6f8bb235baa88d1b30309543e2e685a4aa1b0d74834550b85b6459e1189166aa1304042a655078a12169a9e9d3d3261144ee384918a99371c24382918b0a263752595c7092861117689d8d8308ba451a4dbcb2b0ab6157c4db4b2b9656159c4dd4a079936156c2af8a069937326c2b38a2088ff11fc3ab5505878e52c2a81c71b0d0554062a68b670a8d53fe126844d0d510dc605b80b506e11a9631486a4a9fb1dac0ef85d324c553ee1e5940aa9f333ac2da8cbaa9ef083ca7a51038e12440a95cc3bd2571498e2b99262a48b1daca7b44d5a48a1352a7bc6c10ead53d619b82f4a9e70cd41c954f1a5e21d8aa77c7150ece15fc3c354ed8ece15fc93154eb878e49c2a74c5d70a51539e31586a6a9cb154420a8580a9c716d466654e18e361c049b7c63326dd537ea29802ea9bb1c34a1854db89f23774296856f00a20fdc0168224a2071abc1099102a86318a43579430a3471c248d1540fa81e1902a6cc4f90a5a0ef4323548b86a6522aa6bc6af220553562a98ddca9a715bc6ee54d180a222b2a67c415089509c61388378a99b140c319942aa9970f2ca069144a967140c87553d9a48a1342904d3d926a1228e45194b296b31c145ac51038e46440c90454bb9112215490494bb0a31532619b82f6a98f0f2c1e38c928fcf4f648a2424591221f9c12254bd866652f23dacbbb0f6a179a89bc3330d1e44daa1dc353287553162ed88d4a98720fc22a54c18ae23772a5fc68f067538f671e8764a97b048417b54bb82163682a5cc353111a4612a5bc55913fd52d62bb873ca8bb517435986af16b552ce31486a6a963452495354af8b7216c467548858b7216c467347bd8f7a2212a56c0df0319197e118865e84e3205c3f98270a7cf13649f3541d8a3a4f649534f938f7620625accb590f012ceea0e8b3a9ea33e4c7a850c5a7b2191a7c9cf93027e3fc277ac54b0a9a12fc2fa43c38786431486184711de952ae15c8006a953176c9924c9f8ac6327aa53c0c309c952962819110a947205c94654a18a0610341dd549f8976119aa4ec5030e01526e2588466a9331e9c41754978666467a2c8c8650b21525608f822305f121a6434885726a1524e672804b031552469428650a91f0fac32a548d8b7e333aa45c2c525ed52263a88396a90f12ec23246d38c5a1b4a949c2b904711fae0f887770fd64a4aa42c7510cb150be31686548da710543694cb1a85e32c2672c1870316036404c4cb3803e00b41fa4cb1996616ec2d88cb0996732cc2da8ce4a1d318b48744d99889e36628fbc4ef23ed2d4e5a986b10d662cd25a9cccd0d722d4aa41d4710f39329e6538554a90334043598b46a65b45742a34ca78ab215746534d0ba65a146a213c587084d28de2dc85b31a1528961628378941716e42d98c648aab28dc5058555144951fe22f848ea3f701c403b80b3017e47ea9dbc5b9276d51f686c8ff70c02437a85cc5b119d93fa6a3e90b90c0a3fa2a3ec5ff0bfa3f92a3dcfe7216e180485e547983d20622a3bc187031603640f453f7a7ee125aa3ac113120a073aa39c3ab08c9518ea3186b10d662cf2a38cd190d662d3a670cd370d662d925b1cb630d621acc59f4b6396c61ae4670546f8d662c02a36c1db07294bce9798762a8d71acc5aa546989f215c429353cf8d764f3aa33d3e106be4bca2cac1490b29519640b837ca8c7337c35c8b60a8c316f42dd8abca8bf0eac23453dd89f24f72a2ecd2d0d6e2d82a2dc13d0aa151662dd85b11985515e2de85b115a905d62de8174a8ab16ec2d88cc0a7bb15c49ee54538e3a18d43805451a8a2342c2db8ae2a8a316c42de8ad8a89f33242da8d04a89b2a4c2d88a94a897149ca24c3bd2315511e8818722a88b16ec56e54438e06487aa15c71b0e014fbe357942aa32f1f348cb518f86be463c30185f9232346441bd518f86be43bc9f788b50bf6463aa1fd43f0b7616f455c5441a882312c2e18a94a88316ec2de8a8ea87f33242e18adaa87b172427d8051009a14b2a1dc2c522254f969f28546a3171abc8c592a6a8731adc3ce5255a4aa223a044c5d9011150de2d985bf198150d6362870f0ec150ce1e58df6a863084c882542f8b6616fc2dc8cbea85b036404a542b8d662c828ebc0e123ad5036a06888ea853))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c2db8d06a9e30d74a789548acd30d5c2de879caccf0f2c953566584f6490ab31c4cf072d59860768130acbf1984180965d8f122272b2dc82d10b9596624080dd0962139ab2bc1df0c3913de1ff8546803313dc00c56558f1e36ba97ec0cf2b9211c497e5653833e5562b28c627243152c635794b09b631c346d8564f99e2159450f4a318aae157c518564d8aae157c51a55c180765702b25c71d065d540e1278348a7f3540c9fc84150d31197e389865ea82b0d341ad90e506f20934a0a5649869a444aa84d5092a01591e109931cac8b03ec0175643a6e61692b20cdf71b7d0c663808689040e0c62457c01f115d0c6615b83190471026e023809aac7f0b9417a563d85a258ee35e821f262558e635e8652ac6f037c0f256358baa0fb429353bfa77e00ba8fec3610e1a56e48fe894eab7308c4adc56338c020742984c5df261158c60b78033019601fc35c8daea8eb03b40c99474ac5f171c2e9815cab3300fcacc562daaa20eac00b5625809e149a751c36105b60d0a3e8d6250fa23a8ab15c6bb0cb158a607c80fd0b4d589e2eb852ca71f13e49c7562582de3a8a5f3c16f02ce3a3a5c4cbe706c22e22b11c19501a61e8ab10c2b504c9464e872835b2325404e809906f048640dab09c5d50a5d039e30c80e70c39432638385c10f39411682290c90cba435a7d0c02100bd3c8673d8f1902d23c82751cea302ce3a523e8c16d1f410756065816f1b5e1f440ea447b88f6584ab0fc23f04760c54103561d804e0fdab0dc0f124ad5866104825eac2f08241324203840619b411d469f84121a7a7b0c1951ec1585605a80c309cd584e2589472868b0b6c1a256118362056a77cc06d00d63a420ddc4a3095a3be2096c193037604b2b07c13f1cdd58368dd8622ac171f043cb4d4f81c6353ab04c7670c45231606988c4a8f73fa4a3d4add94de08c456e56078c5a1a2c329560584060ac411c560381ee35e409e51c7a38e580602195ff816e016aae8d5d1047e040cafec0c1027948e60709238a8ef51dc0d3818683d3037c0f455fb867257e61718331009a0bda88fc2af25d6447a47ec42111f957de1d59486abeb12bc2518606860f014c02a8306a8271d4414545eb8bd6504c2d255f38abe17046d555f1893a134aad5c7672b5552d638b94b4abdf1704087851eabdb04848cf43b98df6169c2d583b9290d216e42d851ea82f0d54a0b55eb824237e25a1cb43137a155c4dd4b4996922d5c2ac89c6968715942af8b42abd3179c0a8920d10e152f617194bcabcf439c29355e586ce0e3aaf1c80f11b95786282854cabbf0cc48cf55dd86a21e726eac70306a2170c6ea55db866234e28bdc73f22f5487e38185c306aa487a996d14726595766028900aabaf197484c516f8e2245bc8c455d5834a056aae9c0d509a51dee1ce803d0ef55746103823cab9f0684aac55cd89564b6aae5c49f25b5053607181b70299572625283a10805571e077819102a1571607f9124ab87068409a55c18736107cadfc51507a14dd62e49374ab7b16ec3ce55bba122197484455b985b60c0a8a4d14926ad372e2dc85571b9556de16d835b060556d633e8c9682eb0d540ba53b18ba24ec299cc033267156ce09f95b2ab571c5cad5556d8b9a55b26b7c0931add53b62e894ec8d4b1abc35249618ed625829d3c6bf274d4a9e35792a69baf1aec6eb48d1836e2342041c0cd010535fe0658d7eab0b171cac255078b9a541aac6c6bd2b19385e2e48e16a643457400b412980a604a28dfc053237d460e0c891828927014c990449189261d5424855b3832655628f6c06b23d946560219194a8731c14a1c4e398c0e38e43b255b18e0a1e72ad7c2cd0596031aad6c5b50f0156ae2ba8736ab53010402f4db19b621c92ad3cd370d62338aad2c291051e0b2c13255a38bbe46229dac087276951e6039807128f156860388077092d567e03980770b551e2e09c878b0a99567609c832aa77f54b49df559b8de21bcc084559981ae0262acbc62f07be1942002c0cd000954fe2e6953e8cf719ec380559583be35f2ac9c4ef0a3956462ed861c93930d744e4558f836e0dbaa95c3f12a5506a66e081a9035e0622ac6c6310432194aac5c0b7276556260d291b2aa7f47cca87802ea6e300dc9b8549d8e3e527294cc2232a7d21a64349298aaf706340c4811b2af5561e17190eaab0b17a47145583849a05241a3558187be13f4296557daafa30542da8bfaaaff1ae43598c00aafb16c42dd8bf8aaf701cc0175579835222cc0f45573aae633dc2dd8cbcaae716e42df8cd0aabb48cc8268ec704de4002a3cc0b3017651e2827d1b30311402e03b955c9dbf1cfcab94eb39d66413c76f826d2015400e1ad83449d673acc134826f1da13ace759826b200555de1af835d15e555d61ae8344aae754b495955718b72182a167c0b3017a0b3aab7c0e503d155b608d81590315541e0ac9506aad70aa413052b38a024aca948c75725220622ab4c04500c1529e05a94a6aacf41a4771826f201d5596162824aaa230b9ca885563a176180486048cd806e2332ab0c1af2365557e0c4818d00e6054c07c91ef009e005caaec3ab005d556e92b800d08b155660769256aaaf155c4f042b385660992aaac36117dd554e3508256aaa34ad400b554f876e118aa52d545277e5292512c353144916261c088b10b12) (ReplayFast.packedGroup 6 0x39e4b688fa12da60e1c73288351cea35a47348055031e0a8c5dd87b32db239840da8e7d0c025b6c0e9853725b55b6e05a80c106ea0ddc16a8e6ca5b706d496d8e7cadb335a473496bb1cf25b44b6bc2a304655b560a18e7aada75aec73c96d11ad239a403580a71cc606b40d78e61046639c2b68c0d325f13e8632d88351cea3e848ffc4371cfd3e8641a8e75018602d47d08418906b20d4b6651bd883a23d241ad6bb1cf2127c8ff8e61035a398c035818f1ad239a402a81a71cca034c0d98e710546489491180c30182106c20491bd0cb620d2b67c4491cfd47fe8ff8e7b016a4b9473f51ffa5f25aec73c80d323fe1ee43ea96a0ad775b3c73f51ff828635a4734813323fe5aeab0ac447018602d406082d31a2a13a412c9614ad9f111cb66c0b500c5464e1a69192ad770bfc738533b81a24be61c38e64a3ff063c0d981af1cc2445492b4e5bad6e39c26b4cd691cc202d4060805b003e450411c4d699ad203048ff82389ad34be432d83871cca02d473f866d0ce23a0473a8d690286018c2248e7a9ad302d46b48e7305fa0e1c73296bb095a0e6c069841d1cb610147388833035e06dc8a891152b8639f297cc0b5018247a411d52db9cf602d406083871cca016c0a1801f1cc239bc96d8e69062608e296dce7b070e39940a18e61035a398c05a82a31cfe35a47398063086e111c73a8e7901a64cea72dc18f054e12b42498e5b00da0044735840b0cb6474a925c2fd0471446e24f884b24464b6a6d2c3a10809134e2188fa122350e1e73f924b1cea134c73483871b4a3a02925c4372475369692582431cde3694736524b9236399a119c19f00a60bfc00792250efe492c0098232801f003400792f890eb0a4c15582ad1cd239c40fa82ff04661f7443a56cb8cda39fa890c4a122415b2673c842f1cfd5b1eb6384471cfd5b1e07196c580be5b0e0218e6704865a44736555b9096211c909955aad8310dc03156bf886e19c472e8418ad73006c03b80b31cee39fc02f84471cf210dc4358e74acf70384063536782ca056a87ec06d053e489249cc3ad21f921ae2cc80d300ae1274037886b1cda080cb3d884b244a065c0c98e7d1cc25a8429a8e7a90d735ac18480d3093a4d6473d88fd2cf6212a41ac6d91d01080e1498295052e0a6c7358e6904063a022ccc41d1ce6011420d8060829b12ac0a68e7c89a70e1c74082b90cda08ec00f9132870f1b0c2cc8e61070e134c73643879ad639cc25693671cf64b6c41a91e1099e399c1c382ab2d710e1e73482a50cba07bc1198e6f05fe0e1c49c8e7089a7037c02d80df1ad239cc256802126ce018c73d841b088e4b6c73c922301aa212c26984d708da3d3c2fe886a8b33037c2cc96bb9cf2111c03145999d02037c0d385991cda44cc00d81bb018a5ae694083871cdd06ee69e92f51cd206ec73545999d0212b406f8d691ce60e6cb5c84032446212c26381a72d760354ae98e7b09ae3d3c2fb85fd03ca39f425d85f525ba16640c556bd808a44cab5dd3671cfd5ae6210841d1cf617947395141862639ba12bc2a104ae450436756b7861e39bab5ac3a1073a39d473996b3885a0192b58c2431cfe399cb5885ed1cf15ac632e84ad01aa39fc8af891b1cf63994b50842110a6212a0a6c4a5093e39dc73c807702995abe2d0915cad5b11b4232486ba90e39f2429d223081106ee73f9691083635ac7398437088e39d40dd865d073621ac6b58e7301c201b415280550cba214c256839b05fa0b247328e6f12f639c4031841b088e1014b3a8e7894371d7c73e46638cd2198a501c42b26d5021e043818c8aab15544d7ca0327a2159c2b08a1a9347268c4d38557135d3c4e17a919f184f01340924b898abe15946774b759826156461347d18fa23c4a5b9cb73170e0d845f24b7386be0d745b94b0397120d7c1ae8b7495eb55dc57a836116055aae5c2836117c55aa6313866096932d0c5a456a78e3e152aaa0c5cd2a815a962ec848ead470c247a44f4fad463d3c23a8e78ad4711dc2378e768267064c09956a1893e181421084d6ad3f008420c51bf80da46fab4ec05107f557c623795f10d4221249808456abe311bcaf8569ba20e124cb4cc0150805166e0d8859b23e127264e489ca96e30d741af8b70ad2f038cad456958a2a107c500553d86be54f2b49c355069a29e20b8c17104ed4b261a98355149d38ce7199350829f03c43c8878d0f26484c08b87b30ef24b240a7569181c2018ab47c5c10b8632dab46c4f9285544660388073223145ce35d968c9e4313bc0878518927f43bc8b990e480fb01dc038807500e601f47668e91089e052c49f4e9d9d3a3c82b46c5d507da56824bcc3e7271d25a64bc89690b62259a4bcc5b50b7625e2b45c57927015a263a49687903e5522b42c75328f146fe14f91be9e4f09b41358f26ad071afc88556818de61bf4340567f8af246ba913d2272b9149be252926eacfb02f405d836eacf7488cae451fb8d7647ec1f195a0acf3148c1fc5677a4461012b3ac8372c450fbe35d83eeace71bcc17a56718d761942999c5d507da4ccc6eb56118d62170c3ce4d898056141c6c496110b4959be62c85bd1521511ea2392a6a9c7538c2db85b314f9538e53f85c1180d5136a2685bd0b6e3192a2cc5bb0b862a02683d45929c6341a9d2c6bd07e24e92b36c28f2cd7036c04b5457a8ae)) (q (ReplayFast.packedGroup 6 0x39a417e825b0982176c0a68e63020e00a4998823c82ab096c730815505fe0dfc738415582aa39b42608e7503863a0432e836904b639840d0829d01d60d8c007877e86ff055473684c11cea070c740865d06d204b417e87ee86d3096c73080eb05520ab47358e7105fe116cae141c382aa39b412d8e6103420a74075812d055e286c120877f03860bf417f8e651ce20e141b44241805201b43f641c382aa39b41578a1b04b639840d0829d01d6441c3bf960f05fa0bfc8f08e7082ab096c73081a1053a03ac00e933b070e39940aa8e81038607e688381431cf65b3c03041c3805201b4b108e6a82ab1304b588e74829b070c73881f91cda05542608e75029a070c73881f91cda05540968e3700d6096c730819903f239b499d846a838707e40e18e6c83f30dfc7408023025a0abc50d967b06fe3a0412d8e61033201ac2608e7500a60a7424d84bd096e1e8c73b8e79106e0e842cc84028387055499d82411cd2096c73081f9098239d4011812d0936127c8a04155a6760dfc74082411cd2096c0a4959b1cc206642608e7501d604b415d82b51ce239ac17f833f03861f1c0aa84ab093e160c73e8e7924be141492e437f848239a42608e751ad20dfc2608e75048239a432e825b1cc20aa443a8e6a86ff130473a82411cd2197412d8e61025a0dfc3ee933b06c639b417f8e710fdf4d2c73747dd898239d41208e691ad2096c73082411cd21f7473782ff1ce20dfc8e547dd89821f7473a437f898239d425682411cd2197412d8e61033201ac14e80eb05fa1dfc1b1c4c11cea096c73080eb004604b406496d1018e39e425a84b11cfa214473b424180520dfc120933b26c239b2120c14906fe090401483630f8d09062608e7504b600a42568e8105720904175850502110dfe014837f056e5adc11c437f9cfe0dfcb68933b1cf24454736437f8cb639c473f866d06fe130473a8e810fbb12b43e3c25b1cc201ac0cc846b81d60a743bf437f898239d474084ad04b639840cc806b00a60a74075802b00520bf41bf8e6d267608e4b02929f0f460314735920d106e0cfc0aa858308d639dc1d0840a8f8b041408396c68983130420a8679803a0182331c25b1cc2008c09681a301d239c469e82ff1cd1130601584c123fe1062260c25b1cc20a74075801d0172126c25f84b9096639f473b8e79034201bcb68910700be130473042a59cfa14cc73d8387054a050c73244c1870e10d4b6a8e6488b71f7484e437f855600a492543718efe0d8e17e823c83871f1c0e187ef03ea0bfc43182c506c5096e12d801d2bfd096e22d8103020200ac6a58e7f04b639d421b866e84b7008c096845b018e096c7388e5b1cd2130474096b11cda39bc188837f06e1130622d8e7f020604046a586630db1116e12d8e711cb639a402a80ff1cc601ac14e80230172126c33c845b1cea1304740858d098612f473c8e7d1cee06742cc922689835ac43e2445b9cb639a433c96c51cd6126c05c805501fe398c035829d097e12e42608e7d1cee3a040ce858b0f46058cb5a845a8f8b39bc4bd8e6c8cf3096c7388e5b1cd25b4450d8e791d0212cc73a96b11cda3514737425b81fe398c075802904b619e43e29163098612f473e8e7725a20cfc3f6516384b6040c0808d4b22c6198c73f51638db2096a33cc25b143603fc731819b1cb639a402a806b0206040414e802b177619e473e9163093e150c73a516384b603fc731819b00d60a7472d8e6900aa286c5dd8023025a126c8a0c0c701c639e233ccd4b094212ac73a86792d924b6250dc023025a0324b6880c7096e39e212dc023025a3a0412d80c92da2031c73c84b514351fb61328e6a84b73a0407f8e630336396c734805500d60a74075802b0052099473581f5067e1fb412d86a11cee45045dd87c502aa160c8a38a1aa283040407f84af095a39f48b18e748fdb01ac14e80eb0fda48d43e2929f02aa12b425485831cea457473b4e5ba282396ab63c6770cfe1c0272dc02904710a7614e8293005208e414e96c71d020a9c72d56c7853a0a4c01496cb047519ee33a867a853b39a414e8e6b05265b160148264ad7700b400f96bb086e1062b5dc0b90822017a890c197224159de25182a72449554e73a841b1cfe112473d911b10c14b6e7398e750736127c02b807708365b4409684bb25b63a041c38e6501c259ec69e92f5055a39a47358e710cba0654b3b90fca5b712ec0969261855e59ea8f6d11d0b06179a436c65b1cfe112443651e18576472e096934aa22b111c07480629f430abc9304d69ad6239b24abc2a12aa5124e2498402906b038c03142a5854a008473f88cb00420d047368203070e399406883b11cee01bc1d48e731cf212447a7849d0a6639ec302842309a2255c42384590326150c73042a5aa960a9473486711cfd0a962a18e610a76552c32d812d1a965b1c73c88352da239fc332866b1d020a948f682331cc639c4b61807300be2e3c8e54835ad8e39e42518e8126d639fa0c7d1e1213904b6096841b2d9904b6b5d8e79031e128473e88351cea04b42998e7a825b35a473496bb1cf2063c2508e7d036e39c40da8e6105fe06ac73281b1222a5b4430281432db604b20c7d6bb1cf2063c1c38e651f4239c40d981af036e398488a8e7d25b6495c3dc87d510c14b6e41a8e751ad239a405a81431cf610d4b624fa1ad76) (q (ReplayFast.packedGroup 6 0xcfc8145163866634e271dc62714350ebe27c8ddd0a4e013c1fb802b075e0eac1d485470a9a06d471d813d26c6005c95b514185c65292898d1810605445616d88b0a1fb210c32f50b98ed20cd4707509d806e0f44b058080a0a30d74a218729234623042fd9686a01b159439450058d8a539a7d0c5fb2a913c56a638c9d078a32ea770c2f306553b560c981ce9d6b05144524e818d5e541273fc76929e539f61f1962a9cf75a9c950813922d129de1a9834f14ed39e61ab8355163d12a61ab8351162d0a9625482a49cef3a247c44e75803e00a4092493b816e24ea739c029005a32cc1f783f89077047c08d936e814715a442e883b105a1f4c20180af0146073a738c4ab0bfe100cb2d85688233145408c4e6f894e17fc2f34905828a231448288a49cdb0134024818a9cd701bc9374e6987965072733c0fd27c53996adc965d0cbd398e1718e61ab0e537a72ed64323d5396e6dc821f08d538de10f952482bb03e40ae4e0381b2379e023809689831d542608d6b9c060be26b4d5312aa21c0212dc6ed04b5352e2ab8daa9a8b00a400e82249a7b010c0304c1986a236aa51bd53105f128c678a865494370f2c9ab4a038c5a1a34a4749c98ea612624bdd5f92bb5232610e8893823e0be243ac2e305ea379c10e8139005d21b60df837b103e170c3a4486b837e4b0a431c633082e1a02428c41525cd20d61aa834d14fd1fbe258848108cd0c26518964e84d30c247708eb504d23b523f6c751072107ae26e81ea8fbb331435a8d108f8f0694b1b47b7836246ca336c62f07660ea43a686568cc71afc273459989f61c246fc852d0aa60ef4a2344d389f258d2260c3df07e21494a92449b85ce046c6f6446b8d7a195a22dc6ef0de237221a1c24f05b60d841a78342880b0d7c51243b586a650e21c3c01d023633921c2c21d02460be21bfca37217233da1b8c7530ea2123c24b80dd01290da635f9518820b0344082434193920d7c1b089dc86130c24828826d20190c26137826b20090bfe3a9818c8563034c60c42a5873a44c214ec1fb1271096e35f8d948467081c11d409f813e39fa101c05f1cba5a7a0fcc0e309a5041614d9224813f0414740809f1cea10dc9b581bb8042018204fc1051d0206ec7368203025a39e4b6883871cca027c730819300a6127c0e18e7b089207e4b07956922be39cc7338233244a488c4368240846701b473582431cd219b48e941f9870e399404f8e61025a39e4b6881bb1cda080c0e18e7b0892127c0c9823303f25a6a119c1bb1cda080c04f8e61025a39e424f83871cca064cb6881c31cf61124008849303f31074ab48e728387127c0c98143084208cc008969a820b06ec7368203025a39e4b6883871cca027c730819300a6128c0e18e75020a39ec0a1955b2d41041673a812d1cf207e408242338286108412d41c3825a39e425181bb1cda080cb6883871cca027c7308193086e39bc0e18e69053a01b4037806b1cd639dc7318e130cb6003c1198e7105fa363a14ec437013e3984152812d1cf25b44251809f1cc2014c0dd8e6d04060e1c73281930f461f6c21b86010f0611b414e91ed1ced0a760968e792ad20c220e1cd4b0ce25afc98396bb076a527411e41bbad2235ac739812d1cf20e1c73284371cea554c4358e7d25b639da04fc09f1cf204b62238834813f0e1c732809f025a06ec0cb81911cfa398c2a18e7510d639dc2d091b283770e1c732812d038639b407096b9053a0ac417f8e811cfa12ec0dd429d870e399473b886b053a39d217fc1c31cda0bfc21b834107625afcb618e6885ff070c7368d6b1ce603841c38e652aa6018a158c4bd24c10a760e18e6d01c25b020e1c09f025a352c0e18e751cde10dc031813d00c202e429f830d004219ba0e1c1c31ce6074602288c88387127c10183871cca5b4420e839b03a214d473e8601038507461cd841d070e399424f82032da239ec30281c39cde015c1c38e65013e04b471d8e7108060ddc41992230f6648940e8806b0385096e0c984928483127c20e889283f311241c38e6510d639dc24f935900c6476403081f91cda02e473980212446107442596ad2ba507e624f806323b2018405b8e73003e10741cd823b0cb610120e1d3671cc5063e33586d482ab0ea4501414d81d23e8204fc02b098239d40a68e63013e126c25584a5093e39f473b8e790b42118c96e84dd1069027e97c809f0482055473e81c304b6398414e80eb003a064c0fc4105ad6239a204fc1051cd2130473a825b1cc20a7404f82b11d0219741198e71055a35a204fc0c5020a39a40aa8e7d098239d412d8e6101d6027cb68933b1cf239b433182af055204d47408e6b0f6e19740c742b1820a39a412d8e61053a03ac15d82b51ce239ac0cf82ff26290416158814d1cc6041c0828d4b0e360dfa158c369056239ac036829d055639b499d825b1cc20adc738819f01d600a41b84369829a398c083802b003a008c0148d4b047208ec1b48b8e86ff1c041b4c6671cfd0d8e2fb84d08387008c09680c92da2031c25a8e7882ab00a40aa8e6903860adc92581551cd2070c15b825b1cc2068414e80eb06c61dfc0368d531cd50d8e014836283870554734802903860da499d8e6d05560d8e1b1865b04750da673880eb04b639840e195c32426055473481a100a60a743bf90fd1cd60ac412041c382aa) (ReplayFast.packedGroup 6 0x3fd424f8dc7008607ec26791c700b6481c7ec82fd016602dc0648ead238601a438e968701d60bac07b80f901fa3d9c7d4867b03323fec14d877ead0f0bc449c5645ac8a07ec0218339046e133c903964f84ca0a32b22d37d085a49d2b18cd53051957f618991c6aa971c749be862d076638829cccffb1fde19747e640e781ce152a7d1c623035618627b2c7670aea18627b0cbf50ace27aa7aecf5d0332064c0cf8fa29ebb3d740c8819b1ec93d767b08f5ca5371a44a5a5277a786349a879c6a306da0c9a835d64f157e16f466750538d1a4df27bdc4bd08c919c62848108840710dcb5f8671005a080c05b823a9b0336046ac4f3980ea4e62793d0ef21e64f82774d54b2271388602096449acb14042a54a7786ae2c2243fcf27013d01fe8318f0704d64202002cf392d3e01fc6b88fb901de01ac8cf82fb05ee4794173800520d6374c94d88031dd2414c81881f500aa21fc965813c90ff00cc1738267043a54c41cc87770f2235fcb43400585ee0b9c03f919f000a422c0d9813c8d3f03bc0b6887e800b0bdc17382fb233e3ce4b4f807f1ae23ee453b869f1dd205b400290532bfa36a253bc2f705ce0bec8cf807f043a49dc09e49099ba60bea03fc2fb123601fa34fd69f0092035c04a407f9e723dec7ee969f233e0bec17b86ff0de601fc9038ee880ff064c09f80ed1c4200cc0b780cb022224246b287a906ea1e443e9807f010258c40e7826714ee16ec34f9112ad3f3ce40b2919f2d3e0bec17b8fdd05ce5a947bd813f240e3ba4b5080330196359484556a5ad3e481c711ce23030935960ca80ed022224243d283770f5e41ac6b2880320615a860c2818d0b9a5582a63c3d7298d5a7e48d82fa9c474b845a6469f81da03340198e2302221e943d487af0f2201fc13590530d461a7c8188d6521155a5e10e8060ad0f04f40d38fdc81d303a42744ecb80da01a476552b5836212ec8da802b25692d7637986fd0d052cfe59f8cd90d722d7259fc6b70d6a2cfa2c8c5910f9159ee38785df0ec944c6898837aacf309341a34b0586b62c14a8554b18e0a52c2b37c57109a545d68ba8592a32f465c8d2565d8aae4872b0ec01b2c3955d63469312a7530d74b2d50e59a021ac465d5011a02241b412190329133177caba45dd86b60b6c87793a91e3a22dc460813f032e03b4ad98381103e484c872834506f21f4c036829502ce226406893470bba073ab2dc37b23cf479c4a7565798061ad4615554baa964c42073c61d034e039aa48d58d2921464688e954f0a9929961af91908eb329943ac4e2d82da0012532c35d06c2299203dc47100f530be27c8e2c80f7127403d40e781ce078c30e46658cca30baac8c1b92b2150662de9418a9bf04249b746e386ba1e6c46a924f0dc6537a5fdcbfb0b7a29eab27c5bb0b862b82b21c2d5051159060e29416ac6f0d6c1a2563583965522b10c1c52a9146668789198a39714048e5561bacde17042dc8a94ac1f34a42ac8d02946728bc3578a3298bb31743628c5ea5a34b44394560b839606fc54051cba3961692afcc5db024e45baaeacbcf0d5e2f52ae9cc7b0d5e320aae3ca3d0d5e290a151cf371fb604fc7bc429f85460a7c81149ab935631c456f81bf146528d651a89ff038a26b29b6cd2926da2bc28e5c501239638a2ae1c6f30a9956e65d991fd19fd566e2578256aaeb0d748d1555b9ae238a26afd5850bd2357aaa9c6f30df21bfcb0b5543abaa186aaa0c361231136ce2e48db2a5e31ad49784f218b663c8292ec70f24b940360e5900c8387034c0e14133828604ca6c4c4611b1117ae2e385eaa9cf00a4a73400583360012981c4a5260512de07484b6a5b31dac96c425b8ba2096a8dec49f2379463635f917a90c71c6c431427f84fe4632a8cc043067124f6074893caa1f0504ae7550582ce571a6f2c56f1bc94ec63b393b09c07060470154f3888a5a5a77cc0691df12d360d68b4c99371abc64d5385a70a1a629b2c71f26c94d7620e935c96b31ad45ac54e7803a543aa65c5bf2995537e1a69574a98f172caa152b38e7e4aca931c5d124c5228e35788a2a3ef16cc8fb545385d2514aa52c0d91b0d4d4e06c9352a91f0664b0d54338ba2188c3a8848ea85706bc894541d8b42451a9f2c2b7047d36866d08646935726ac0e081cb153526ae4d589fca7c716ec1e585572c8113ae2b284eb234d4036aa491e72019163e303858f098e1134b5243af8ae20ebc3ad536b8e2e15c439b53678ffa0c0a9b1c6390d254d2e38995b890b7043c42d533b83fa588271cc5df1c714cc62eb938ea63f049c2a852798d1e49e25ddd31f17754b0e0e292c2a5ff072c2ac92fe846b08d410653158b9e0eba723c2d9116137363b585d31c8e37328b8c5d322e14c1e38d841527c94be60df9548a5e316fca1952db882a1c6c27c85469b9f043c6e752d98ba6595a6d9ce1708f636ca32fc6270cbd109e2138e2ca5a3479caa452c39b3a4bc4a0b52a19a6a1b1469b52838b961aec23083dd092d12de25b84e8a4df1c6c2a65261865a04f292fc6af0d6e2c8a92ec62b250517ce2f99540a4971c143838c98a44f18d413251ff843e54728f6c04f2cf1478627d856d0bd256146b183ab239735c42a44ca7994e4232213c619084e18728c0c62d285545a62a680f72a0108ce194832b056e08ca727c2ad05a602d4727433fa046)))) (q (q (ReplayFast.packedGroup 6 0x1bc766407b81fa01ec7568377027e04cc761407b833e014c01981611fb20a6403d8ff289073d1479a83771e45104e2838482881303ac401414f9c42010c33f83390cee04d426386670f8a482c058807f03f6112c204814f01da03c478c414f80fe199c09a84c70896010c0fd87c512360bb49058413081e5544b63877f223a1024ada82670162351c0938f5d1aea39240a78fbd1dde3f9c7a18033027e1a7a0a7ce491d3a393472188531ff23d647858fc3029e35fa726ce491d3a049c7a88fbf21863fc4780814f1ab1392606780d31d55390e03782a70946014c912921306be4b1a3bfc31d00ee44643bf8ff68813104c03984089c4301fc3338135098e154ca67467f826a131c03f8667299e010c21a91c700b608dc72490528cef38842b98135098e1f140fd807f0cce0bb448d80430896186c30a96c70b3e19dc3aa85d30ba249d46ba83392472390a33bc07f0cce04d4263844b0cee19fc0fd87c505da246c0218623030e48e43a892750672390c0388d750a0e4574a194e43a72e0a3271ac5790b9e14ba710c1350f8a07ec03f866705da482c48d80431aa6471c38e84cf00b6481c05980b91b4a06346e38e212aa2103c14e4e2183f6131c6a98e352c365b1c874844b0672154c14686ad1c4138d637b86fb1ad1388687694429b8f439c2964da580fe1d5492092752a31101e1b08bea826b010c02d80e30166471c38e82fd0f8a07ec03f866705da246c32d80b10836105414e8d690c5a4dbc19c8ff501d6064c09a87b9106e36947a484071e953696133804300b6038c8e382fd240e058478346678f8a010c0fd868d0cce0ce417691c7099e016c90380b30cf635a6a4e93be90a73fe409f8f588907120c8d947c585ee0b8c8e3447fa15a42cc777935d216d11f623e847e8d03145473845078e7e1c0418ec5090a0e00ba066c0cd00661a7a058c04303f6133c8e3805b240e02cc05b91c30e3a02c4afe831d0d021a34333833905ee19eca598e208d03471c18e95fd0086016c05b91c30e3a02cc0fd82f701ee00bc20a829d296502c68e3804300b602dc8e180b106171a3c0f0c333296902c6903804300b6133c8e380b3016e02e48e181e124161a04058871d03f6102414e830b076f07ec1db826508ca4f3c19c86bf05190ede1db95868813103caa887c4861702c48e381e10d020c2c905804300b602dc8e180e30166481c03f81fb041e124400b84090f8a112c2a994b3005e041ca8f90e90c4a4754671940f19ad1f1620787c5005d200ea59802e8163010c02d80b71c9a010c02d80b3016e470c8e381e106160bcc3bc86810e3a038c03f80b1299d1de637d94de8d03471c0f0830b0086016c05b91c30e3a038c05c80b5240e133c48d81fb22be080c3468667067219ec380964f0ea21d54311854f0a0217d233dc74d2c61120e01581071ad110267448e7709063a1a0f0c1e1238e0b8c8e3804300b602dc8e1871d01660ca4204936f01f20bda204c04300b647048e380b723861c7405981fb08121c020f0c04300b602dc72681e08813399c17b41e18646471c021805b016e470c38e84cf00fe414c19c826705c6467c19481e129661022241c4771f2110268e3804300b602dc8e1871d01c6032405c80b3240e133c48d81fb1c42199c7c68f971eee3a2c7b38f631f3a3e3c20480370322128c14d93c8881311b474484651f1211dc7434323a38e010c02d80b723861c7405984cf03f619dc207952d0652078471082f6863f1afc0f5407f888201fa15cc03302de4bf214ec05b016e1bd4726868083870d7c1aa887681fb127c251849d219502ae02181c280ff46ec03f80ab1f2e46ecafe90a0815702ac15c92648157010c0fd80ab099e0c7c20d842d01fa01fc14e9383064610b4b4082f686474e0c32d81fb04720a4c8e4849f00ae246cafe8f671f2a3e1c03796751b490c7e0fd804307564c6c19196050472031418f833908ca1214241828c863f0eac18f432383f6010c055c0ab03850c7e1f18464853b3e3cafe90988263128c26b407fa38e01fc8dd813112363fd2098c1fb008604c40e1d5ff047504ce0cf91be8263106c32d813302621ee441b81c282630bf403f80fd087e246c7918ff701da0504098413380fe10b448d8fee80ff106c8dd842d087e01fc09996012386499405541c3893e1022055c71d01fa10fc216804326fa591434083390eaa1afc37d8633015504ce069819300a607ecb028803047247249c182930572196c191813321a2419485f90e1093e01b442996768267034c0c980530c0a070c82f90b521a601b41bb84a323ea4c8a03fc19301fa10b48dd81fb1eaa433c09f80ed00fe5814401823920c6420414982b900da034488384ad21b901fe8dd80fd1eaa0bf426792071e0e058413386a300fd03f621f842d053a049c09980fd0086016c05b926f238504ce14e91c705fa19ec21f842d2376106c0fd95d9063e1cfc72c8e551c86005cab08143093e553432d8132863f471c021831f00b504ce204883322a204cc3bc8fc08eff01c40398f0921aa3f04238816911e50c8e3bf907c863f07ec05980b71b8e5a1a14ed1c71f520a747c3920b1ef90a7618f921701ee0c741918e3501660a727d4d1c706b23ea490b80f7063a0c8c05980b92c5a0a727d4c2f31ef9371e38e91c28eff42040e190828cf710b49448fef2376) (ReplayFast.packedGroup 6 0x176c1c083450292052c5024aa9829616dc9294a07973605ac09085d717ea1624a6a83610e52468c45b88b50bb60e04878916524d632940a495a3140b4dd465149cd9e4614a248fc76d221518ee09085d729a916262c4863a8b8b1dac939458982d616246548bf5069e48fc09085d70e1a2cc429683bd231632b22c4c16b172e247c5b48b930e120d3c2eb8af7024214b41de94d5288e2e620b5ccaf193a16242e2816b139a154c9e885c72b0a17a46b191cb1ae20ec42a749cd9952327439488b7155e3c1c86445c5993a17140b589cd1409277e6e88806939b326c50345c597ea16242e6816b249632a45cd87090e520d8445b91a30702176c93581490b8a169a0b5c16b0c77323c5fa416b995e16245fa816b0aa62fdc4e683611c3a15520b5cca9193a1ca4384834f069a1d1c3a2873f1b7e2e6c1b091a30bb6310c5988c932d061afc3b5816b1949162665789df0c76162464e855f1411281664c855f140916269258b9b0e1a2fd416d872906c222dc1c08345155232742c48ca293bf18ec5f889df06a22a8c2af8fa693bf2fbc2af89de97e318ec5f88c8f86a22aba5f8c63b17261c3439188b710aa2fbc53c8bf11e42277a5c9cb6906a2299a31dccaf1e2a325431d85530aaa4b642ed89cd17264c922c4c589234518ee5cd870d0e46323c5fa8361193a0b6c386924b1cae328c2c4c723116e21549a885b30b1218ec9284c8f916e219c42a8c99194216cc277921d26a2510c647810b077a16547564dcd83be48846e692d89e2b32bc7bb8f1497274c5c2af9554939b2e4c2af89cc9eef2e6c1b08bf49e2b325478a94a90aa64b642aa4e1d9c3a4c9278acca917362fd46518c9d2496253c45b870d069e21543a387451bee13bc90e83bd222a042c3148f15116e219c59785958bb21652554caa9194132567bb836b0d320cdc8474bf79f1232542af8bf6992b27bc1a689de991f22e445b924b191e1e747558c952b5a32227c4cbef069a30ea756cead19513df67838ca89eef54f45be953d06c22f6a7b3c20904c53d8e38292189ebb01448734f5589f25382558cab1133e15945534c8b8b6e170c6454ea98b6a2a82296c52d0b0a13fc27e821d042e00ba73bd6931d522f6a6dac0b90186078a647ce771b6a323a772cf5508e211bc7724f55a12611dc7734e599cb2062a7a8c21721cd3d2e2eb81211bd20ff49c08051255d31162da8daa97ef2fdc1a68c449e93093c8c94f359ace51da791c1210dfe532278ece7505f109161099389058a091278cc355037e0df2436c35510d93c1e3578cac9d874b24546835716313ab635b8b309d5716cc2df8c8a9d530d341a88a8c9b6b1ad43578c908b8b13b46568629222905ae04985cb116e36d44448df709da1b941de85a50c82369c22f820f01d303a414840f185b658dc1ad8f1d23060dec078816b02a2045c2e24e318d7e38c2401c5bf0796200c36f86e124aa4d5a6dfd2f11b7d376e2af8dda8b2b024c6b7818b089a165274cc2d905e93a2e35f8093051d3a26901828c853b113c14e4ddba5e2376a06ec0dd09cd39de35a8ca89ccf0f2c61d4e59ab12063272ac11f2a653936072939c9c930e6c1e843a58d760e92721d097206619748524e218d6a56b270ec5db25b116162c282f89be304846d686ff2c4d37a60908dad0dfe14a26e3c71106c238f26d2c3830ead351e6a382f89b031c2491b4d558dfe570a6a3c6ff270132162e48df098fb127c20145858dfe14b200cc5850031318e09083fc985b024c5acc6bf0521214e35e8dfe90071ad49f147c58d6a189c8a4477f824249a4b13469f8b9e4e5233fc6af297519ee2db95dc8cef0d3c1a88a608ceb1bf437986f90dfe1a14a5596808ccf01446ae459d95e60d5c531449387c659c2241c69107ce15f439b87510ea63872209c691290a1a4439b86ef0ca90ff62eb852e876f1bbc378857d1b910c8e31881fb0ca50a7695383fd0d4908de11b816d02d23c7a11bc09f02ce3aa20cfc073274505863b5861c80f701ec69e414f9b020902008d69b0022124a09ac193033e3f92058c06900de3a6203fc59d0976553a03dc07b05e6471c021805b016604d4058812703f601fc101813280ff010c02d80e3026a02c4093807f03f6112cada8322826b010c0fd807b238e016c05b91c308920bc421a84cf0e3a0a7409a8339240e58c4021807b2512471c02d80b723860bc417984cf0e3a02c409383290ea20e5c459413581661124310954a82671c7c2a693110dee02ae37f8d6880f707ec055807b2bbe471a03dd1c70f8a07ec03f8667099e01ec09a84c705da246c05881270086083c38e82370666016c90380b3082a112c14e814f1ad215cc37d862d0ef2489c6f483390292369414685db0266021c3568af12ae605841db8a9e88130b145b243b798c62fb462a8c7d190a0d445ac4161876e0d543718160876f1c143838cfa82c330146098c2d16b230d20a7c7c503f601fc26782ed0086439c6e38701244e369203dc07b008619fc19c81338d7e133c903963080f7010c33f83390cee1f140fd82ed0162049c710814f099e471c02d9207016619ec03d87791ad101ee02181fb01621f1448d920b0cce0bb409a8435099e471c903805b016602d419c867b0812032405c82370e3a0bf413383b7082619d49138da5010e35542ed848300f6468a07ec06d00d2)) (q (ReplayFast.packedGroup 6 0x27fc63095f31539564663d8cf919322b9aac3cc61176634045a38603182155ce68c8c6b177e30743018b4eaaab48fc6d6cdf128ea36b2aa7c55b0ace288aa70c73f23e61404a70554b99e616f4565553f8b6216f4569553daa7a17042d98a6caa7b2ea42db8a6a975b2eb42dc8bc0aa6748bc5e0551f980e16c46044cef910a33ba539ca730b822ec2a30c5bd141d330e6618ad50b6a2af2661c5b70b86330a9ced461273a170c666452f87d20f6479190e72d15112e70b85af12d2149c225852e89fb105438d84f922d2378a225c4fd1e45095612a844aaa37246cb314dc38e8e370a2cac3bd0b29546655f835716795426a848a8306ae2c3aa84c34f06a22962a54d4a915060d545f2541ba8361c02a6fd4df15120d3c52f54df86a20d5c58a54a9869a0d4454b4a2f945e16f44d4417b82f6186aa46c5732951075e05a81d6a527214494986d2a703359ca4653238bb6508a8d1c5b3234549a66808b4706863042754c5d71d5112360908df12c4e088c99140878af2175c09085dd1bd24e0471a876b03be565437b92690eae021c24654d58bd25112a64c98d1b46261a16bc28505ad52ee4b0843925b137261f3852b1b9218bc791524b8b9e516a6d9c5e91ac636cc92584648bd715e470b8e1909f617ac59783d908c94b6e2b792daa9672ecc2af89d8a95729d45768a5f153a4cbc5444a038446280a963c675081e54c2957d2c70b864abaa54c5010bd2508aa4ecbc70aae2eca564c5b1156d2aee564968f157549969328acb0b7e2af2932c5c10b8632e2849d265212550de5d185c314e12aa61a88aa8a7df4fbc56685bd19e94fbe2dc85c115c1494e5e38c7301e2309284cc9a90b862842849ccbb0b862b325aec56f1bc5001e37f86f3000e2d72214c54b08521542831d437196a16d46734ff3a4a6424a7f7cc6d0b72316a588d3ef16213aa609094d296433aa47f78cc896233fcc5634ac9ad1e2b22542d09916422a5a52dca8514b60d445884a8586ae0d3c5424baf9786155c5d74b899712418aa48c5011c5216946b8948da806153aa42c1210efe51de17b947587d20f64a98545b8e3610542b784f922d2534a4fec9fd139551162f985012a0e516aa19c6ff2a11509e17a82fb023e54c2a12ce5505f14e8e72a953105ed49569d185bd0b862e825d5d255175616f4535518f8e8e463a9f7c5c10b7e2ae29f1d3e3163927f64fe89b5068627729f1cbdf0686317a92fd25f27de31e29e8c04d005d309e17a8c2705ed4f262af8ac4984f35146134f1d85ca3c729dfc71b082a4c4434246458dca19129d1ca690b7629ba9ced46115bd2e769ce8b9d0b8629aa9cec5c10b7e29a2428c71b10a14e5e62685c3152d4e562bc8e18a6fb170ca2253578bd2109a991c21b21cd4c6e2eb81212b0237a429484ff2221324664985c3155d2cbe72e8df89653324459486b1165d324635986b919214c5e3cd90f11b3a0d7c2ff8876988b314c6228c6aa5fb4bf455f85b515ad4bf62e185b719894b465d385c314e94b261ef82e51e452e7e2e185b7173d4b1e56985b515712c861ab8b20a55f16dc66052a3a5460d341a98b14a5472c941a78beaa2f71aec8bd527396020d3c5bc526f9a4e31cc5e38b550c063092934d17110f25652932c5c10b7e2afa92ac5c1284d494e1a68353161d180e127893e8bf317e43018a64a49736d430d524187ba59c291cc28f0516036c6f35141a3a6450290cc0fb0249482e024804d031947d60178db929393e4695986312a7d3dde3a88f9099e3358ca018f769997290c35989c4996f32dc66585bf19e1472e8e58cf50b7632ea8e5c5b92919471eb268cf50aca288a8dfd2890c46138490b51a38b7e33128c1c6bd2a35430e31790c2a2d71af4a485149816e361a8a0c23b05560a2a072c0e505a5446669986b316bd38de7918e368f171c7c3c5488b835e222a885c71f09f23ea2865d1110c5e4502861c6311e453ba63178ee8a14345ac07d4b379676334c59b8cd50d8a18ac353824f17f942661a9835514b1425e2df8daa957716fc55d509396420d3c5f24cb78b7216ec65b507da2d6547a831ca2f0aae287282fc6b52b79414e016802104493fce2e18cb49fe34dd425d8e5c9fdf16fc67741d783ae17340ab92a28be714042f94fc385c60cc4aed95fb064d397627d85c91cb93efe0ed81869ea30e147a84fa98e021d3c2944fa786aa58421f2c46907ca02449fb4f2382463c8a60ac5b30b7230527cbce5503193e56b1285289f231d543114eab8ab63aaa7c7c34f18613e3619895ec9f1304e40994f778bd25092791c11d005d3c8616292869e2b17042d98ad28ce305643384ea98b7616e465a4dd186ba466a6e7c31d1cc536561b380c69943299c2e18b9099330d548644c8b81f20492552cc8b1d522a9264ad5af0b89323e2af8dce97ef06fc5044bf1827e51d25f7c21d005d235643b959111a9109e27c85cf084d2e4e1de8b698ada30ba213cdf50ada109a57bc73f0b8e3652503c357287128162e886228e4f04fc28f46c9869e50e22eec1211e464e020e3c70d0abe395c79392d10bba065c25786c9038e1c9c3da45498a0238a4a9785811ace153c2a484171c25162604985d9031105ae0b58cae868b0d84878924f2312176c2c483448257177c095458982924dd20b5cb9b140e2fd42c4816b06c22abc4a79325116e) (q (ReplayFast.packedGroup 6 0x1c8c45b838112a62faa0ddc1bb2531254e39080190efe0eec386833718c2254c10f92ed25320bd46e183dd0de659347f88c448eff0eec00c89850efe4a8c937498587760064386877f1309081634688512526081451cc21b29e9261663092a32cc51dfe39083372402087c976929905ea0f6c1d486f30b0250ca333cc2d1c9a3a2a1ddc019073f1c8419b81c78efe48fc1ef9298803300640e38a3d18f64fec5734307944632644d64019860e071c3908337073e1c3439188b711124c7410786af21da48bc74c8018873f0c1c35781c718c22a742e090ed24a103c638687231182207c45b83810e0626b41aa921f13d648bc33d80f0860f0c1c3868723116e22245c992a6838f0e7c51e8667073e0eec18385f70e1a1c8c45b88a1299233e44c29693038e30aa333d165060d0e7e1dd870d0e4622dc444931d041e1c8419b952105ea0b64357870d0e4622dc45080191b564a8cb1992c480331c3439188b711124a9c381862911620e7c98e803d1142368c45a850f003230421ddcc7b0e1a1c8c45b8889263a083c39083372a42084c1dd4603a3561a221ddc723116e222495383bd263a083c31486af11425a1ca7f8b24860f1c8419b830703ce0eec30186af0cce43b49f7922e8ccf1c3439188b711124c74357850b0e1a1c8c460881f116e0e04876922f29ae494c54443bb8e420cdc18381e70776180e6368fe11fbe112434c43bb860e1abc1dd44f3a56254721ddcc7321da4ffc54e43078e1a1c8c45a87f9116e222439083371fde0c1cae383bb147a1c843868723116e228444488b5263a50c410794f505b213ccb1989bb1876143c91744f38e1a5a2a1ddd23f2a4204843bf94850cce083c10e82f70d324c744f3953b0cea542c51c43078e420cdc85183070d325a02183c72121463fbc3868723116a1fe445b88a111120cdc381841b2a46180c314931d254e368c108820f042a0ef4a7a86ff05b21bf418388b1288e11b42ec84f328f2509c20683bb08c255caa91c72121463fbcb478d1f0396548c6155693869a30aab47c70d0e4622dc45086af2c665a2e8e59443258b0d34b008dbf1805428e19b9521290a34f27f7c721066e3fbc34c90a30b0234f4a904fef8e420cdc38694852d165174b478fef25895a3e386943116495a2e63d8721066e52143868723116e2284b19968798c236fc629553980c6496495894aca4bb08c492e4ff3a56237d2301c70d0e46230440f88b707023fccb1b8603161e54e461056818b02428ab3bcda720160da2333d5210242199c3bf54d7a1de230440f88b50ff21c341ad95b704860de2a23c70d288e43bc45b87030c5222c41cf88b50d5e535c6df850f17ba48baa6bd0ef116e22846d1870d288e535c01e86290d5e2774917801904262c229ffc5bd28852ba61ae93fe947f2ba4a278a3eac3732e42dd8cf2a8ab515450950a1a1420492614cc291b7e3002ac3c6b3164949be386926f2b0e352c3598ccb2c362c525f5cb2506862faab31cb2524de1acc6a5564f8de650cab26c6b118a54b167f9922c97bb0d341a98b0684a72c6c1a78bdc803343bc45a87f9116e0e04386870305b6551c49f8253222a0c1c07a80188c07180c1ad92c516a159163799433081a54c2b1bc9bf265e279ab19c6af2c6554d690086bd2a69370e17d92ed02160ef46e155358ca61bf4a9a493b9276362ab19d4d70c52511cb12c20f077a53faa9ad4952a69274e70b89d294c70d541a68a62ac370d6c9625597837e283a564cdd722e62b22ac6d57f16254cce4c794631bae2b268619332956b2b2455a53fb86aa4fc29cdca9d03962b82774d29d1cb611ac37e83849c6f480435e95972b1a19641f88e3698db586c9fd939b18d939ce3168ee882d71c840b548038aae200a098c0d50261029e0128e72801f029c00748fd81a623f2920c0d32c490fbe92083ee97d32fa4246d23f09191b4e34686d2a90b48fca4248518d1a21428b8c76b22e14c6e91f931aac6306bc8f84de98bae37a21dbc691076d36262e58d88a9cf00aca73555f8e9e557a920c62f248102c603580b0ac4f0a44732c617051d163e2d8858e8e271c4c73255f1893a57c21d7c717075d39ae02b8e6a9cd31ad47344d4b8b72352a789c2e31e2557a60ce95e8823300ec08c4e73803e39ca737c1971cdd003e052800e8563065c15848fd893e23f2b12c1972c651dee037877a9cb7480472d5299a532509aa7fce8b29fe35bab0dca971352072c56d4917809e245a53bd61b06a229dab0dca7d069e294a52eca5d06ae0d3c5434a4986a2292252ecb1306a2297261dc353069a26ca58ec9b706a627be58e855f0ab627ba58ec9f30ace30ea4eec9dd163a0d3c5ef49dd86a60d34584499b93ba0d541a6899aaa5726741ab89b49cf339e454a49dd933a0d444ee4be3952a0d445f14be9a47e54aa591d61b16460d3c5f4561b86a60d3458955fdabfa2f741a88a8eabff57fc5f4835115355806608834d18c157fe1aa834d150d57f61aa834d14f553961eb81eaa9ab539489c5455957a2e94a27c1bf282d3fc66b1940329a93976a2a944e9c4f397423280c31c4e3fc21fdc04f07f557ce38d841509f215bca8055ed8a5e4932929c5bd0b6e170c929450f8e0618a48c5850f0dd549a69348bb290d72e344ec8b7906ba21aaae1cb551a4e2f1c1a18c24ab7b2f1c2dc8bb2ab6b) (ReplayFast.packedGroup 6 0x15864df8c3b19350e7e125816b037608143868725116e0e044dd932f13c108160dd824b129e22dc1c089fc837706ec00c816b0abe081460841bb8032157c0b5824b0e1a1c9445b838127c505ae125870d0032154c381816b03760e7c31d893f0e4a22dc45c84f909a6200491785af0bba25e429391e10ac2463cb088a0e90031acc35889b88c770e7c0dd816b04961c3400c89b5133a54ac359855309a648dc4f8439f873e06ee0b5824b0e1a00642a981bb0e4a22dc44484f90c7621ac4cf880090d724fc3868b3b10d648ba49fc35506a6265a435c725117222dc381909923160ef470b85dd8bba58442db8a0c8bbb2694ad689a08a1b00641dac553060f1c8443541bb82d6092c4da94dd13f105ae125870d0032154c39085670aca05ac0dd8205060e173c5b484d312f22ca42ee8ec323c22a9491643078aa6134c5a98bf307ce25e499885af245e0d541a98a56837705ac00c85650ace092c38681bb0b9e25e458c8725116e0e041a18bda83772c7c0dd86b30b5e175c73c922c82d700642b3824b0e1a154c39087030e4a22dc444886b060e2da41de92a702d62a145b4890d07b22cec6d992af0f390c1e39080190aa621ac38683070e4a230440f85650ace092c1da8b2d12a62ac21dac90d16760ed4542943f2a650ed63868725116e462c1de938f0b5e0ed4917835514ad0c1e00c85650ace092c38685530e421c0c39288b711122284183886b152e2da41de92a7150a30fcb08890d24962cda183cc3d121a461c6258e792c222a52125c70d127e0c1c35e821f0a1a1c9445b88c10702207c125455baa9e2822286c93f13fd0c1e2ad893f0a1a27cc18395c70e1a1c9445b8c9914450c1e3868725116e26a4357830693e7143449f855b0e1a27cc4fc86af133a170450849a793e6155c4fb455b8032154c390855b158a156c49f870d0e4a22dc4448b69133f0ef49538a3c8ab71c842ad821f24023ba41ef83f12a6253d22adc93f0a1a1c3400c8553151a13e42ad856106aa267c91786af27ea28ca4cfc5af289628ba2b0c9a70ac2267a2adc70d0e4a22dc381890d0ab629f41aa922d2c22518253ec90d0ab6269c4d085bb14f92a364ce89f713f216f43578a7d8e1a28464cd922c927f24fc50880190abe14343868725116e2a34102870d0e4a230440f8a7c951b00643908703152227bc7229611188e0f8c19b92ec927f006449f82050e1a1c94460881f1422157c2868a7da89e29f249fca110032157c2a989ef127e316a508ca110032154c3908a8d158b087c9008d471dd24b24a7a4a8d8e1a2a3439288c1103e513c3868a8d0e4a22dc4448019040a28442868b69077a4a9c5414a8d8032159c286870d0e061c9445b8ac5043e2b245318c39151a39dcb084ac58032159c0b5870d0a1a284454b8725116e22243818ac52c222da448683bd254e3132562ca970e4a22dc444835116d20ef49538be4952f03c454b4a11803215942af850d142231642af8565158a2a9e1aa81bf06be36c2508c0190aca159c286870d0e0628441028725116e2dcc10f8ac914c632347d38aa696e71c3439288c1103e2dcca278aa696e71c345b9890d282248bc2d7943f28924e3a5b9c3551501284600c85650ace14343868a111879298e10f83e71dd12846486944118961ac45f1922c8ab71abc3588a108a1b00642a9872110d627342868a2314c6156c504450d939a1c3439288b70e4200642a9886b0e06571c5118a3d0c52462c5b9850d1c8d2dce38687210c5253dc8824a63a402087ca8e8a6329e927364e68019040a157c390855310d630424e6c9cd13fd298e08f9644939b1c8400c855310d6157c630493f8e1a1c9445b87030c522f7c5c0911521ea4c94276932318b921ae2eb812113990eee3589250840b1c3439288b50ff20d3416d835b060a050c6d841bb92f230f2078cb932315006600c8bd50e1a1c8c460881f003203c40dd835f144a2d820ddc01901e2099c3868723116a1fe48788c332b6e24fca858d9d1e4e08a4acd40f19906006600c89d9003203c410281bb0e52230440f8b01058a3c6453a420581e20064390833703761ca445e87e528de0b441dd81c716020d4c162944320da56f42b9820487771ca4460881f160228948818b7281e306ec078801914c621ac53a41bb80322e32078c0190e420cdc39488b710aa03c40e3920123fe4bb494c810b077a0f740dd87430a3e43920ddc21f0e122ecc5d38dc3212d03c600c8721066e57540788bcf0e5222dc45088890c52503c953820f077a53fc5d392f1176503c6a9094852d2d00660dd8019077627fc3868723116e1c0c4d689c519963264b3480f0930b070458f4019803206ec1dd88450e1a1c8c45b838127e252aa4a9c1bf2309244e316968c803306ec1dd884500321c3454e958727fe31ccada8ff30eff173c4bc43bb8376006439083370efe1c841dd477f843e47fc48b92ec89e706fc9cd43bba402087c8ff92ed25920bd2125d41513d50816125820f09e506ee4a9877f00321c3439188c1103e1c8419b83bb130a08142028913037526161688721130a1a5c83782c512262d7c94c927b005a08f24c2c57320da1b441628d7721490eee4a9877f0776006438687231182207c45b885507021c8419b86bd2402087c8ff92ed25320bd4a0a810b077a0f743798c110a3e3fc48d149538e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e42a872698771bcc20a943298730f647914c359e8a3e1c09f8fea984f13843114bf99f46078c3114bf38246579a5f5d40117d642ac21090a897d7107c21190b08b5316a418e85a697bf2f7c72c4be58f6e4a925efc099016a46ca5eecbdb0b7249da5edd3c11a01272e65b89a1139632c25ebc73f25dd2f46643834d186d2e7e5cf8d3097873bc485d8477215d094e5ee82528a0f008401680770a0e119a5e0c7110ec64d9c46d4ba186aa29825cfc6b519c52e66b36828a94d329a467685b7159d2e065c0835d06be2db25cbc915049e25125cac35706a62a7a5c9d0e72bd92e4682d907b04d63bc239dc7670e75285650a86b514792e2e2de8cbe970f1bf437f92c9158d2e1638293fc96ff333c2ab8cba96fb4dfc2e085b313492dceb078a4696a733e490e8d10966f0f2c6814b2d8ea61d4492194f3087e1262527c753071a06222c0cb651a6e30dc6948bd924b6340a2aac6f30dfe10ce2a584330aa1110e3798443085e50ca12bc52904ae1dac17d8063066202dc05a80df01c248aa294c6f9098334f41e1d2b105f1095e17d8d3d2562018400f8063016e496407082f90dfe1bcc53e825f016a037c00e85291ada008407180b92ad2278c19a8257098206ec2aa858108ca3acc74e8a51149e0f0c5294a7dac2e0a2212bc331066a1a6403180b501c2037c030801f016e097c12b922a8707420482482432041095e03180b51a7a4ac417c925901c2037c030801d0a5235b419a8753070629f42aa858104ad14c6298832a9653509c10b821d27451c4e3158712954f1d3c39f874d002e58b4553467785c6309a254c67709522a2a562cac517ad244e178891284db09b45b24b19a0d6537c6d54417882e19d2577d15d2a0200ac9964aa5a1aa2a948324adf9bda087c37e963884af420c7e09065217e3d5c7168f0883eb07d412b44fd9e9e5a8c7a344c1898213f2563c5270eaa195a457d5db06e514a617f96a107290fce56383f32c3a22bc0908de91eba14a256dc655146218c43178e54958f175c2ec83f2958b34bc5778c351a361c145544ab183ca0e3a556d3c519590bdea9882f68e730cd4b3987388efb032c3be4aa78932119a552c6a121c12a5e015802102492a463a1851f29012a3608582ef2835079605b80c103c92a1625a861c94fb4ac469e8585aad2161217dd2b11a7a0bea17bcf2305ed29c62e0810f078e50349544a698b8216cc56c4a67899a338a51fc0c5248d28ce3828e80922f0bd417b804d225d1ef6976821f122e0bea1cbc7bd028d0e4e1cb8e4f072500162718004945f173c2bf95ab09f2534c38b9469085645a2508c55319e23aaa507c57319e127f667585b7159927e639f85cd25f527de8d194f893e736e4a9692b693e316ec2da85c315a105ee6788e191bea2da46b195850bd2478423d817a93c327842e185b514a9278652885b71665275e4eb85c30b6a29fa4ebcbf90b6e29ea2eec5dd189216dc54749d597fa170c54149d39e2a339c2db8ac6939f16dc2da8ab6939b30b474582a92c2d272e3a1941f286a113464f49c1985a4a2c6d3836903fa5764a8393ec934f269c2b2855f18b126fe3628bd293732e7c53485b514d926a6aa585b90b822b7a4d0d61b0b7e16e4666499f80ea01c4902499d9112215431f86e50a3926662ab95708b2b48749a8810b0b2925a603a8071051d254e10f86bf05f2254c37e8d4292a7087c90082f9146e1bf49d3493fa43a4d4408583bd1ad519fe38187230cfe22da442d0f50d3a3a8a33fc6291c8e19fa435c90d23c22da2400c6292316589498e47eb8d1a4a4a3bfc5c70bd2524231dc3c51ccd17762e185b51525159e2e489788ac333bc44285b31a0914be6d186a51b2e0a843f5450d8d622c1a27ed5810b0a0fc4a9243bba43625a21dacd050b6e2b6a1cfc0b704c90c1e10f920125da0bd41ed83eb2a610a7610b89388497085c51b42059c6a14bc10b8d4683771aec987962a82d74a142354019803205ac0dd89d70ace157c2b28b9917622f1448685cf16d2492c5d28979077a2f44a028bcc837705ac521816b0032157c4e681bb18be2a9c56541bb939a00642b2856702d61c340dd87251182207c102824b289e2ab2125cb69077a173c38687251182207c486924b12f2515451f9405289e2b92102c70d0e4a230440f89ab282e2b7a0ddc16b188231c4486924b0b9e2da46288c7f12f20ef4a028c7882d700640b594b302d606ec4e580190aa6081426989cf0d620ed44cc83551b0108160b581bb139600642a989d5060e26641aa87090d5e462c91683bd0b6e274a0ddc16b003252cc10280190aca159c0b585530376092c269829d0b9e25e45338ca117220d541dd429d89a629bc5ca925517420d541f386b109fa48b43858bc284972df43bf8b848377081400c85650ace05ac2a9824b03762da41de829d22762e5a14ecb69077a1c0c48687090e4a462c45b8a711f4e2e8a0ddcbc114de2e540dd86af06aa16bca58922d077a1c2c27e8bc284972df45c28b8716d2243492583bd07b22dfc5c58db3053a2e0a102c0190abe14340b58bb283772f045ca86af28b64e3c95c8bc282d706ec0b5824b0e1a00641028725116a2304878881f073e15841a08a248ac326dc9f086c30d8a1b4c4e0439f8032092c0dd82050e1a1c9445b838111120e7c2b083530d6648bc28992a72c6d) (ReplayFast.packedGroup 6 0x146e95189f724a10c56344850d05c6525417c811b14ee24fc18a874d0882194a18ac3bd0d12143417182f90216576c69c8729116e21545f48a9d0a3613b449f9495023629dc380831514b92a766258c6094ef3a646dc4a5d94ba4a14059921694bb083413080b7242d24fe28683c385c60f0a286c9e30032095c1f5868907b654c417c811b17d214348e3893f137317342a9876b1abd24fe2a98257238e174c0ef94bb22e217bc43c904e8a1b1a244f1801904ae0fac1ed953105f2042c38483bd17d21c8c45b838110aa49a49db850d0ed62fea344c93f0c5a1a2438e89b905c629745c3957493af3c847b0493f94ba1a24aed884513721c8449f89d513ae1c7c7258e7d0df649442d793ef13fa17a4559493f94ba26e434495db0e4229dc35d8e4b1cfa1bec37a86ef0e5222dc42a8a9d290224fca3885cb15661d5c2f4876c9567556c2194a9d8e5221149288ae918c2170454e4a77908a424ca31944294bb1c84ab481bb0d12576c4dc884513af424ca31925093ab332c2af948093731a24aed8ac913aa275c9998845129e4944460881f137213ec926906a93af1a2417182f9024601824eac3e72ad126e62ee89b3144a27824d9cc5d13ad1a264f1872106da2b2400c8257279e392c37a86fd074a0be408586890b3a52745d5944328de2f52344c7090e4a22f440784eb0a1a1a248fe85c28d13296c88c8dbc8b874974619450d8e121c9445b83812b8513ae5ed90f518210db61b680190e12095c4a788b50ff214342e1859d09d629741b090f505b61c6c20a93251c5a0c0c36185db024e089c2a886fb0d1113ae4a788b7111213ac53b89b9160e4bc42af89b293730d5c93883cb14f513ae3a2894f116e222412b84f90ade350c52d9389261a292c4d983bd249a385c5868b0b0bbe13aa2e1c50d129e22dc4448709167648b42e189d513722e7492a876b26ad2756384922d0b5e253c45a87f9116e0e04444836124d643d48fe82db264a0c0c0a486c30bb6089c71489e1042649c488283bd0c4a4e3c9fc8aba8b87275c5a085c30a0217a43b5857326ae4e24a118aba8a1b253c45a87092a12143459d922c8b872c1c2e18a4a8a1b4abc4ea8b11068a50da1b6c01906da3c24286946314ba49445ce91fd157529762ce91fd14b514363848725117a203c45b801906da3c24381850d15661e742ce8a5d24ba296a784c2570e3618b4aba8bcd170f280c3a6921905f12ace12b8ab329c61dfe2b9877e8a1b5634abf850c86db095c27c83e7253a37942b78d4316d22b1c5c386ef06d935e68fe8af897f735e4899921724fe02dc9154b41a8b22fea1b6c12329ea36e412b83e70cae1d343a887011682439c97182612ad60db40f24ec3858a4132759cd150b460da2755cb550b722d1a74cc0b300b53a061d68d4c9ceb4f9c24c46178d7a39d4740861724713a0673a91831d020e7e1cf8de69d030a2c14486bd008e428205ec07500e202cc05e96429cf3309c9584e4b8d76392c3294e6da40e133c14643fb875a0fea697c04522665832689c355283133662048c86889f3364689844f1a5d09c61a982709c974ebc34b4e4787ae44aa6a6c1ff1a9933967368ce4870f17340ac838694730b9451c452da47e048429683e907b237c6125802e99fb105433a844918752d1609085d71c8e392c72c8b45016a46cc7df4b458132473c6f842d7968a440c67e404980920b5a733c5652aad393e9c48b489c9b04343bb4df1809237c2725cd45253932c658a8c2b242230c2043c08704ad1c2e3858cb1069e49cc5b08b4724922d3a658d463196248bca4e8daa9c8f095c71bc56f26352ebea218baf245927962af89e4942f334465e8559142d0fee1fd969d05f1268e4d18565279138d66128a8909d627aa716c70d05b6476a70cccdd0d6a34aa524cc25180630ac4018c108b3b16741a78a489ba3087c53186971c6d370e1218302998f331c56c85b51581331e2e185b7198d36ce346963a9873486c70b8c391bf136c6612835115c12f36501868d258d1de637e8778970b084c5c24ba5979a2ec45e28803174930a66148c0e8f7b0cdc3de4d81847a4e0cb1f4d77a1f2188a6b5d30d1ad6221a3e2c6b519750e161e587c485ef0e1417a821705ed2d069c3823f056e0792599cb331b7e2d02613d289184e016a6b5c7f9269507960f28394876b54fc1da4cf799ee0f2c66845498e361734a2284150a912a0e72c8a832925350e94e95f29943328454f835117d9346e69b86af1a61125e967849699e30afca034cef803e0252676cc2518e6400c5e34ccf8ade13e4a3b852a966f2cdc6714ccd827e3fda65fd2011b7132861aa834d1515327e68f86b5199d326e43f8f24991b4acca048d6298bb0d742ee4a518d6e29425f9c11d024600bc1d68bf294af072c52b4c5b8dbe2e12574c8b521e22ba2628c6b716bd2ba662585c115da2a245748aea98972f6c6e88c1093fb27f42e085b315ad2f7e62585c10b6e2d025d7c70b0e1a2eba541c04b17bd279e4f38c0b182e4ee45414c4d980616fc6084c4b94a616cc52a4c218b723082624cc250b723042623d4af1a1216cc67a4a57837e295a622d5f50bc2392a5d0c6b50e912dc65b896aa972b1ad435b8b1a964f2e545d08b2698831c14b284ba1972a2e825bcc35d06be2de261fc5bf19ad30f61e593db14350c7e04983d7063d)) (q (ReplayFast.packedGroup 6 0x222445e880f149256e4b338ba724ba3372184c087088617bc12b95552bb60c3c27589a1061249fcaed811f17f61d444e5d2070521268612b95db19fa0be2275c9a1174a475438491c709d630a48fe8cda8bdf095c18484dba44215cc52e8e1d25b2136c1ac85ef192915265ed930888870c3c04391d504ae576c4e58549088615bc17444eb89d6471ca7d48039a4e337c4018d0093971dac12b89cb0b9e15e46a381231cf1272e1878549a3aa253c45b88890e06424c2a489cb1baa30ccb338c1093972bb4b338acc937300ac08d8a368887253c45a90f1116e1c0c83592511b6224fcaee8a7508862b5a49fcc1d0bbe38d23bfc709183a304454493b913d5152655f95dd1805021eaed894f117a203c18780870a922e8c12b877f1a86334c92e8cd48eff095c1878cc91746253c45a90f1196a155c3bf8bfd23fa0d8472b8cd32b46176c38d8415288a33023bfc30f1642253c45b87030efd152604382570a9255544a788b5061e24fc8788745193e595c5e7834513951526043894f116a43c418789b91856347c5c48721179e272c8fe8e571a56176c2a449cb979e110c68849b9861e475449f4087861e021c66b477f95722ff48ea95dc810f0c3c39086b90efe021c49fcae71baa30aa3bfc30f0efe095c4dc8bce8eff1ae41878ae71baa1dfc49f49bfa77228f23bfc77f04ad24fe38489e68d730c3c8ea468998b648b2184d5db0612095c6a1893f06121ae48e5894f116e1a2418786c914911a264f18b470e422d243848dbf166a2be43448b071cae176c2ef854916651ae6184893f13c626fc1878b210d722cec928834f17f91ae618786b924a20d3c61549bf861e2e243908b5115fe1a245878e570bb6177c2a48b4a937315cc70e836118550db61e5864686130c24390825713c636b41b649af877a4e3a3c5d67508050c264a788b7111224fc18787210f162e2472783088f1724fc4a788b711121e2c4d78cff27122d1a4dbd38915f647f458449af929e22dc9788889135e32dc59c86c917fd26be9c48d79160d1e2e49f830f0f1524fe49f876b2b32565408f8bfa927f278c34447bd85361e0a3c5cb3b1642510c524834f16b51a26390836c8cdb1cfc90d84fb171d08ce09c82328c2f2a14311455ba73a2af4aee8c0082671ae46624047808e04ca28dc6f50cad13862bc8d7687e313e41ef878b07e20f7c4f942e9965e37e470b83ab1c4d08d6174823488d72ecc5ea8ba7178e36645df444386c2568a219c68d285d0e9635e8290873f403c814824320d10c3e0eb804f2a6a480416c830f08d6110412b43158e3e1c042a68311002d0c3e0eb801905c634e4027949524020b642358721093654d45f48315073e1a3438e8cb31a820fd480580170cda0d6418790f6873f1c840eb804f24020b64235953508821a5a18ac2e3292a480416c846b093617640498c2d1c963a2c333955f03120aa468a82d51cc60da405a936882670e7c5cc404f83ae013c23586310dfa0be4390862d0dde1bd477481330c2e0e948e3872103ae013c77486bd0cb211ac37d86ef0c5a4c3c37e82f90c621bd409995a5008e396c30b83a52bb603dc18a93d31c6a395c4df8bd4862b176c21941338d7a450417c87bd0c2e0c5419780f7024a011c7329182809f075c027825714c63c7435e83eb07c62e64ad2914904c9013e39081d72a3a013c35e81330dea1bf4377862d197e18c46e880f70032450430b832f062b22cc159892f067904ce39081d72a3a58e4099868d256104ce0eb96390e42547402792010d2e374421e842b0f7a3c7409280f70265075e3448be903ae18b418a82e32bb634e438e949505f2146ca1786570d1a1ab43a686bb08862c744d792510e162844a7c44438e5222dc4608855103e13842218a8c8a371a245f4851b127e157c4db83e30ab526de28d893f0abe0ef4344831505c60be408d810b292a075c95895750e9a1d5487484ed129e22dc42a851d0b6616fca708a0c927f1a245f483152bb6146c4a788c1103e24fc1f189ef13ae26da49fc689062a2fa40eb82e305f2146c4a788c1103e2754aed89dd24a216bc95895750ea224fc6308f21189924fe2a98d2f1685146e18a82e305f2146c1f192b08b872d1c7908c108a370ef4344831505c60be40858be903ae576c39488b710aa2a442708d0b09da43a43a695752561138639488c1103e2774a218c61189a3c845a3431593c6075c00c82572aea280c5e687510b85075e39083150d122fa40eb82e32bb6525427094630a361c2e959862f1f2113862ec86bb1c96568416c44438b7e314c62682d39e422cf20ebc3150d122fa439089e300320b64725865703ae1d443aa84430de6471c7f882d28887154c00c825705f2046c8e381df137245c496c84e117c90b6637e862f0c6250920ebc31528c61a2400c825713c62b6c3848be90cae1d443aa893f05ce0b642218a5d0e4636ac45e880f0e16075c09e85550bb649cc72b850c8e1749cc286870b0b8b0d3c5af42d98dfe1ca445b88b50702228487889cb0e8e0b6400c81df07260bbc93481870b7e05242e28c4d2a06337a2e2caf924d62c1a169c2e703be0e4c17781872212558406080b505a6171252ec57322e124fe18a86570ea21a2400c94950b872fec17c450d8b8630c218ac6890a1a0b8c17c811b292a576c5f4872114ee0c5472592b313aa) (q (ReplayFast.packedGroup 6 0x77c905876b07260bccaca8099009223ca16bc1db02be0b5c2a991c72bd62d1216bc15f03b618e459d8087041e503c3948629116e222432383bd100604846428b4483b7057c16b825707c2076c1f2838d123630b21f2c0930d7e1764b41918d23f2005c1f2805a87c3024c2ec82571ca6062408d811f00e6359c1f0874b0cf62ca4016967709be016a1f0c6bf0bb25a0c8c68e2507c247bc990450d81261afc12b876b21fe077caaf81ea87c35a0c88691ef002e4ad42a842d782be095ca7e82d68113137c04442d782be095c16b8553238e0f8463142d784ae243431c945d129e22dc1c0888904ae0b5c38492692b8616e46a59273082a1c6c28696470d9230ca286cb1516c22754276867e85af18e4a2e894f117a203c45b838111121c2416b95c31a9649cc28685c5196114368fe850c92434fcc8d948f3a39a51b2441caa528fa349a3bfc45f09211c3695d814d25be0da233dc6bf0bb234ec1798c2c8c771d441ca42d7936e0b5a2f5c0c727ce51fa2adce6713ca3022297c6b7170913c60a591f682bf057c00c43459d82197477e421187c208420afc55b04ae24340af42118ed64404926415f8ab60d140af86bf04ce14bc4a788b711124c74384918b007a22846d186af117e20e423687050bd64fbc3ce95dd1b622504608893f0aae08441e08583188a13c433f45eb95ee27f4aee877e8a5f057c12b894f117a18a44078a7524ba2bac544894f116a1fe445b87090e421c1431c836121ea0b6c88a8e2d264a0c0c36184ed024e176c113942327f21c6c2b994d489e313c43bb94c30a5d057e2ad834515da057c2f5826704ae24344d48d271a02253c45f88390aae311461983510e1917ae31c815f0bd60d445bb415f84ae1afc384876b21fe440457b815f2cfe34640a589e92772303a2f5cbc52baa16f492843458e0a18e4a2e88f3068a17ac4a788b70c76577458a45eb929e22dc1a2825711e618e4a2e87050bd619ec58a45eb8ab6253c45b863928ba2d3c9ca85ea8e8b208444145eb8702537c864926888d7243412b43458e1250c4479894f116e281c2db863928ba0d5c86487052cd2095c45a855b0e8a11aca2b8cf3068a2f12235c5af04ae1dac26e85eb06c24c942ed846a8bd729cc2f58bbc8e8b1d146079395184523ce52f8b2b15d91d164a788b70e121d142db943924a21abc5894745961650c460d470d929e22d43fc88b707021c2487a83611d460b6c8fe81f506051ae635c85b10b6e2b8235ccd090b7a2b5a31dcb550b7a297a2ced65d23ee059c6fe455b81e2083c35c87450c7218ec2ce87050e12253c88288b70c52156a35cc63901e2083c2ce870d0d721a22386c63923a91ae6078820f27424e7231dc0f1041e1ad438493550c522bb46ea8c328b3b006412b859d01e21c0c31d8217043a475435c8579172630e4490896711e62aa449a46b98b3a03c410791d50e124414372862919722af44f38a128c7703c431d85cf04ae083c59d894f116e222432383bd249a1bdc922463b8b3a5464078820f1676424c344459d8032167438682570d6a03c410793550e4a18a445b88890c8e0ef41e5863b0d122da45658351181d18ee932938d1985167612b86b501e2083c96886890b3a085c10e86b50e12253c9aa88b70c522224495864717260f2c5d845659c82466444340f1861e03c42b28cd68b332fc418245658b3218ec18780f1010e00642b292af02f650fa31dc0f1061e2c442cc80870ac91666043801905c61664078830f0e8a1ab43a186b116762b944a782f9116e230451d810b0f96207c0df8f1919e205e22ccc0f1010e0c3c9cb8c790d621596a54925081e3159407880872bf9159607880870b3218ec27c8355069a266caff8709129e462c45f83c514f220e473b8a812c1615bc2b28dfd05d220d22ccc5990d7226cc0438a8501e20b8c17c812309f21c7c422899b17c657fc2b28729116e222495383bd271e1d543a78b990412011e023962693671ae40788087134e1ca445b92f11c891ae607880870c762da41de913b2bfd18ee07880871336376c722459981e2021c2cc899b1cee2f8caff8565078a4c2a2ccca850e3e34e418785990ada4c522ccc0f10e8e1d14043863b13de502c384918b18bd0eee1e5851c81e3021c1dd80f10d724944a208b41129e22d487893a9234217ecacb8ab681e31ae42cc8a850776021c92880f10b6e2a340bd89b3141a06fcb2d4a8d82f61772078c70901e22af253bc7031119166635c909324a10eee5468a8505c61ad45488a77077627c4384894f0e7e13ec45b88a1273a16648c5811d024611cc730941f26f92a465428a8d14ee05ec97e4a8da12629da53cc3bd078a493453c4a85810e006253bc6b524a1292635a8b7e933b042c4ce45a98b9a16a2508c9f1156905ee2b6817a8497007c125463585c6593a11ac6350469273e2d889ce9407087ca9a43b7876e120a4f9c351232d1b8e1a686e287cb00841f249e78b82323a4eec34d20a116662e4859893af034c89049a1873a57c22fcc7470bf11a9e98d8f4a8bdf16fc734446b8ae63782221c189031a03e4ab0430991421a9a043c2572bb6021c18784432aaa17bc18489a104ae555418795db082a1c6c314894f116e22243848a49238e11ac4ea8bb32cce2e9a4eac3611cae38b42ed931e88d71c0c2768501222a11aa4d0c94f116e) (ReplayFast.packedGroup 6 0x42dc7de9079216601a43ca849f22790a8e90381b9161a359c752822b029e0cdc0fc839505fe1dac3a582570a8a10c420a854328f6574456e8b3283f308ac0a7833704ae481c0dc927f01c2133c8eb805b05f200741518b0d08fe2ccc6b38b671d4a18d461d81f90c3651ec56e42a38456053c93f8337099e0be48eb82571a9e112421a86751e8a04fc224920703723e1c8218ef1217614d4711816f0ae643043008adc8457481c0dc8ee30456353c8ec908b210e2c3c1518b0900c634f40709567150908ae903908d028a3cdc958921701c608ac3438441211d08ae21b908e829f481c0a7868501c608ac84681451e6e4ac439e94b48457053c1158b0fa5622c26224908e8457053c8ec90870d0a038c845920704560384ab381b91dc60a8c542c53726ba4222342c14f00b6010479b8145211a4b94847422b8086016c0718d3d029e481c11586850e7b10dc0e88687a11a3b8c84590870f424222342c73d0e322c22115d15f211d053e903822b0cb61c54542804300f634f402d868f016e02e40718aa70d0e533c21a90b525ce1a140a786fb04ce22b2343c68f0e2a10b43434aff9efe04fc79d4a8584562a143478735161e4ac40318b0d01c20c4c5998b43028a2bfc121901a96873ccc1218f28966741040a28f2c950b08ac32d920703723bc480e8a8520f609bc12190431622053c85a8435256214dc61a4b11a17e2c240a183131f0d053e9038ef11a9e476485d814f215d2a160dc927f186a3d140a290bf06662c42115ca85045615dc597cd3d14152aae796813f1edd2a161998a849543406480b8eaf202a1e8480d4a85950a1cbc5844a8584562c3c903847f00822a8454292172c061cdc21b84e095431cc458444e18a9a153c280915a88ff06e45868d67030908ae90381b9165e1d9c11580431a7a016c2bf94ed016602dc05a80b901c61384553861b233a0bcc1768b0d027a1c5c70f854307f6351413389d5028a11fa27ed35d216508ae5978575165e56ac5978767240e06e409681d10c46186c50285c716662c3c958806300c22c3405c8021279a150c18984631d4a2fac5558aa1045613f2599c1b90ece04b431185cf0c2a1cbc21b8b33161a01049889218966706e43b3812d0c46173c30d9377233a2cca5a0d01b028a3ca259cc755051e0a44154937a96672d9c08082f8965f06e473f84f296433ca409f8f689553406480090171d5e4054919935c845f2aa480d422b828a3bbc8208055045e08ac019816f00d2051485b90ad08ee23343c8878d056242f42a18b1d904e42b45f590b31c920e6c7264b13a17e05147a24b118aee018c03080b526512c3e0318061256202d400e813d161b2c3409f81431e852c3678781451f092c2685f814502863d14b018f8689e74e6c0e084f318e52bfe347873500c641e406f81451fa92be6028804b2c4d2a0e2eb8df929d20ff427f8a8295d301c403b849495cb14ec3374adb9b66095a565c20f2a392b263839428957f0b6435d93ae957b0d343cc4abb882a1c6c8b44ab78aa605848e349dba93a276a0b0c5e90b8e058255ac5410a7607fa559c47722460902554c143028a3da4b018f28954b1c5c39e4a9d81c6035c24844ab8f5e20b425596992681271654689c513691b6696b86db27661b624e2c2c513892a465a382c518c12a3616289fe950b174c6134271858a09c253cd28d166124beb13828b01b624ba539c0c525d5266e0c6899b0315299eab780c125012986b0293870511282e958920700c6282c17c80b501be1734a884a498ece43fa51dd2cf08c5284e05a8d6c94231c4446a4a0d8ea21cc432c4a0ba40e2556a568062928b4ac469e956914611cee38c873a83d31d4c17f818b034a07a2175c2eb22d90b3e167807512aa251448a899106ba3b0a4c8cb971321281e02d807b23820c9a4f8cdc1252a0a324f7c2c516b527a668a928a93cf087c69c49e5897617d211bc2371f4a08dc74d8f1693ab3d0479d809f26ba3cf24e7c6fb0dea18bc119c71f2a5a08cc01749c78d7a18c410c8656936f496424849b38bbe45fc90e49a98e7e172c718496792ce37f24cdc1a52add259e8be921c8fcf1c7c3f344e18b9e1382269c56d09a5250695086d11eb11fd631587f48b1f0ef42c741bb87da06ea49fd587190524d62ec86bb252124ae36892a12109245e382905e91e734a42dc8d0290d3369c1b483bd089a21a2332c7190cca1d9c9c94665a4360b8c05f80bb0e3215c43ad84f90bea1cf43a587530e024f743329468918f3a2c61683bd055234546d3487f98e616e46304803813e21fc1378f2e8fcf0bacace46c9a59e11a233fcb57138e0704530467b87ae35ba301c7e707750e1638285bf0709171646383f70a5509ae9508f0d20ce09ac84244eb9a52299c65744db84122e621fcc9f11422273c5c54099941602621f2c73f1b9d0f8603a807105190e4e071849886571c7c17182f5042e467c54b891710ea471419540278566354c193401b8036009c1fc95a0871b093445142d780920062047c5d9011e4eb20edc5d9011e4eaa04ccc570b623162024c15f0092026426d82568133095c0af8ea903b6021c107809914921c2488286291005026631c81db010e083c39488b711124c745d2870923aa503c3738625116a1fe412b8c2909d643d41b084150e361b0c301404983b6021c0af82d70ba6)))) (q (q (ReplayFast.packedGroup 6 0xd745fa41f9840607e4657894f1182207c0fc8caf144a07bc5984203852e07e4657894f1182207c45a90f1116e22241018aaf12ca258c6548bf5250e4ea48d0835d05860b1c0cb92c1095e1e8c3ef822f0d9e4c741078a0a845f196c556420383f232bc12b8c4306aa08bc65285bd04064942117c20303f232bc12b8c4306aa059492885c10b6e324464e886b1945080e7be81f9195e095c621894f1182207c0f78bf714f107e61178aaf04ae310c0fc8203194908be3ae826e840708bc1018ca90e0a3c1c689426f83f2329464e85b904ae07e46528a091886072c117820319521c145fa826f1e0e21da14bc26f17e907e611585750ece07e48ce8b9a83f307e455783550ece0bf450481bf14ca176c21381f9155e0d541178a09037e0dec40b8203195232742948c990d6a3ab45248c9283f32fd40fc826f869a08aa0fcc76704de15d414b8ca3040632a478381f917361c442e9822f0e0a095c62188d50b66459464e42978ba61cfc6b185e908fa1862137c5d30ece08bc1018ca90e0a324c35a825718862fd40fc834d17361c441d78575193a16fc46a42418af61a9a117cbf506ba08aa101c203141108ae12b8c42840708ac5cd825718862fd41b5834d04060afc1688b05043e1af4b038caa8407095c621822b17360d7c1019069058a2cc410f86bd2c0e36041cf422b84ae310c10189e716620b441628bf503f232940e58fd32af25432110c7110606544c8c442198ab2259a101c94504ae310c1998b9b06be1a2c6558cad155a1c4c5fa41f98666499a0f7c21f061d06f636286af0ac906261b0934a829f27bc63d410d858a2d3a081c221043200ba02ec9db293a2ed42ac8bc880ab0d842ad8b7506c227b2027c257066d00f602b806f094a4892018d2070456013c01e8055037a04fc0188eaf1d060c4c1218eb8806306f40f7822b009e00f402e8055020611240308031025a04340a7816f03f2080c189822f2032405480b847703122332117c26f048640fc81e935d2075080e115803d03de017402a804f0206112403081bd027e07e4018812d021a053c57f8b211f023e0c99c8477031107e610185371556090c59041bd83de481c115804f007a017402a810308920184018812d021a0afc0a7809f1e523cec7a0826f08ee35640c48f3d04062d0c29b8aaa831310741174103961a2d0418982431665015602e81ef025a0434027822b029e481c0dc804300f634f48af805b086e2c340c481f9166602cc05a80b9061a015455382410df6040c9598de30a7a35a4a3d861b03da46cc0c28ea515c6268c7a1803b0379090690381ef025a010c02d80b9154e013c115805d22be2c3418b830d016607e408681891a7a10dc09c8701232a1924829826713aa051427e8eee80bb07bc096810d0456481c9588449086e01741798aa080bb4ac401e824303de10dc224841b025a043401e804f0456053c903824100ba0a8c1cd8477052d0e6e81f90b70626050c7c142a3a15a40ec0a183131efd0a5e01a80830f2e08bc3ea88fd2159017602e910e848340f4859831302863e02117c791104e488c1cd824107a6196c9b141ef821a00f41159207215e3bc414b92b1242e038c85d82a3045e40740f7826f086a4d7485a42a384560bcc14bc10d215e481c7788069007a013c11581b9162630d47a28d4f062605bc85d9043119a015414b878d056214d48604087a40e021c1ca410da3b255a42208b13021a55a422091d9007a08ac80e824303dd08be121901c83df2c44821410d85e608aa01ec03d008a55a4220805b01c241ea01ec03d021a49fc07084cf00c6016c0f781f9088e2c4a0fcd0b7028a3d020f7c1890456013c586831316662d040f780550062481c5898437037a027c79e87a11e8506f626381451dde01a423b8b1d0f2236ba0c4d0ad028a3cea086c03d240e3b6c8399079028a3ccc958921701c641dc3d09075086e41ea01ec10d089200f4267907a807b0434224803d203904368ec8d4f240e5a4495890771db641cc7998477027e36bc7b987910a6e488c8de9074807b353c22490bb086a112420d91d90456353c027920701a606e485790b520f63bc45e1803d073649fc0348f45186a05bc6d78313213a1e34821810d0edd021e3a889c880bb0c4c75c404f8456053c19b825703f206f4b01804f0d0e112483d404f8456053c0de82f3066e095c90b80e3037207e41ca8751240e0a443a9804f23b2112421a8499010e2d9415196050cea11fc1218eae809f08ac0a781bd05e60cdc12b804f2aaa06e40fc83950ea6481c0c48165242e038c05b87510522580c3b58375045e443c02e824304de1e4c5a487b3208242dc920823f217a167c15e404f837208ac0a7833703f20e543a89207037a0bcc14896030ed61a14117910f0d0e09bc33f815f009e29640e08b508d0f41e40a18f728d0b08ac0de81b9029e0cdc0fc83950ea2481c17982910ed6095c2248b2d01e219fc83d8ef10ceb09bc80e447f9ffe3ae41379026854748cc91e8aa8837b08ac0a7833704ae06f42248d4f037207e41ca920705fe1dac61a81b9024e359c29a8ea52ac611fa0dec1b90456053c19b81f9072a481c17f876b161a049c6b38ea5054618d417c804300f6016c59980e3037a11fe5378ae31c5a2a020dec0c9037206f4a3d915b0b0611fc7a186051e8111fe02a81451dde) (ReplayFast.packedGroup 6 0x128406d884926021e3c04780fb81c24092047c0e32062377c14c829b052a40a481c902301ae3adc23880831ffa07f4104902b00a2037c07d808f1f91082698288cd0b06162c0b296311f5903ee05c80b3075210b4017841922b219cc07d40db8132038c81880c909a211c42378eb72056036c812829b02a9016602c818f81ae3ada0acc09901c640c4098903902b240da02cc0e3206240d42508099019201a402c8f6d00a606840c7405980b2075e06f8fc882ab40e40aa903680b340d40cb806901c640c42508099019201640c7c4590f6a211c2c184d108da11c40c740598372026407180b31bbe03840eb8437086a10b402c90330c3623b40a29013299e10342a2853f1e5607fc119960283af257c29b861a8133038c81880b91bbe106c04c903308461084815902d206e038406b80df075205548128eb71f9240e4302829b059640d410481970cde075c29f80531ed90b2e0719031013240cc0709025084240b481b84232056055481c829b0946037c7e4860501ae3adc03480c9016a150c7b680530286064c3c18309115211c414ecf2b025e40ba104c0e320620264819842320560114210902d075202cca9680df1f921814070861b05960e3c5b890288133026481b41d781c640c4250806901921e0c3da846d08e2160c0c7d11d205d02660eb841b01c640c405c809902aa19ac29b85331c263db481a80e101ae037c772934900a6409475b8fc9031e1e3415882950992408a04cc1d7083640e41049035053a40ac29b8f6d00a6068404c430982de2914ad942cb816a02dc059952d06e5026607190310946032407080d701be409475b8fc9053601a49188098853b082481a80e32062128c06480e101ae037c8128eb71f9211dc0c7860109a9082629981d78836038c818902d083a55a48154099808a063c2368471205e0eac04c83f50a463caa0c7c08322be3ff204cc099267219347fe4159817202dc0c7412f82ca05a47d680f9269903d62d08b4c81330fdc8f6846d011f36bc795402781ea3124013808f049e02641629192813356f46238c49013221fc0478027058a4fbc8e582670e7e0264168824f025e1db49a288f31656126a097c71905c60ccc879904a81eb026443f40bfa0120bcc8344099a39602fc04c85af188e47cc9f7833105c6467c41d92b28133026402480bf09364f3c12b40bf817e009c04c87430936084c6e291c7220634ca05fcc490b5e4fbc623873f17ba47ec04c802704ce02fc69291fd2b7a4f4c2ed95072196075a05fcbdd004e02643a185b919fe253c04788b7049e18ac1844099854623ca047cd010b72349a013cc470b5e47cc9f7837f01321cfc8e58eab01261afc05f8bd70662023c37d86fd0dde27340ff802725160b2c5278d3f025e05649058e612811023e8e585f10b5e4fbc04c8eab23961afc1bf873f066247cc23f80bf01ea082423085010e3e17cc76f89cd2b5e023c9458d5327f24e145ee90a6841316bc8f9837f1d56472c04c93ef04121bc437f85092bb6472c75593ef1ade1cfc14e42099ade0da48f9873f0b4a5454ad7871f25664a2c61682092aa6014405b8e4709d10dfe279809927de472c75580bf01ea0dfc024856089e703d404c84f3009223ca279c09927de472c75580bf01ea16bc3a384fd175a1c245c48723116e0e042798c21181513ce39f86bf1d4649ac1268149251634fc2c440f581ea3aaa23ec33524f2095a07ad1cb013226a46234099a39603d475586bf27de13cc07a8eab08fa18fc04c447d81ea3aac2b2847d0c7f1cfc35f891f27dd1596755874727de14f64a793a906ba22dc46081b90702207c2c48379057e0524b3c928a89fb33ec2dc8d2089e70dfc39f891e89d30c74a94802e86b70bf400c40f59d56311c9f791cb0206126c27e93ef23961d0c43f8c4906b603d42dc87111a0218a42748887112243c440f8fa10ec903d627e887f27de472c2d791f309e631241ad82db0b0605943a187410e8e1c44693862901ea221c27440f5a1e2493c37587630eca33b407a86c72bd113f69f791cb0b5e47ccade84f3812655b439f871922c60b8c199821712722ca42308d6e89d3190431f820f118d131e0d5956e893733e42dc8d1e88ff11fc157870c88ff30b499d928a88fb3054a8f43ef8df21bb41998a0722c50f768f38f2085ab1c5439b42a989e628d2081c093017e11f4729858901f2040cb4189f9126a55840a980c101862a9c13289e8820711fc16a874b08fa394c2c480f900e6024c154810307ba4a0c6b792cf27d64422154c47d1ca6162407c80bf185a131c61682a908fa162416a874b017e3accb0b42d588fa394c2c480f900e6126c1f7872b05a904be2ec8369025e1692263d2ad2365126e23f847d1ca6162407c80730126040c1ee92831ade4fac8d9447f88fa394c2c480f900e602fc0498e8b2516040c9569283236511f605f821f0ccd109e9f591b4817f280c05f82d507a71a4412b40bf80ee02cc05f922106d235bc1f184e885ab024c35e821f12a6126c8c18e8b05b2195c08f82a907c60f7412b802f1a2a0b5451c8f1b1dbe4f521d7ce092c9108660e08218873716c471c43179c66568a189c2e30662576c0fe871f004d0c361ae8270854742e412b42978a8e153c28283a284df1bec37e8108845f07042de860a8457200c64d42038b1657a20fcc22b03f2)) (q (ReplayFast.packedGroup 6 0x17fc06d8f2b01060e641d583b1205640b428a841f014500ce2d087ee801340cc06d8f2b00f200cc0048fc9019605bc0428015206a04147d685a1222e40ac28a81111eda2fc42fb92dc822357146be92dc820b00247e48085206a036c795816f002a40cc0eb81b501361ea415d409b8fa60412004c111013610c4004409b8222063c81584b901b63cac818801508ee05940b68fad01363db40cf96af2069067e06784a1033d04468168111063740cc06d8f2b0106000402f80452056378cb4a411188360324816903301b63cac0419031002a033c0b2816d1f5a026c7b6831b083240d42fe81108833168425d914e8637020c2fb8111206a1684892802b228d044624f84ab108e135a04dc1a52b8a44fc89a80ff2c5e3782042c0db1e5600cc81980830002032c0cb816f0bfe235c00a81cf08da0c6c3e9902b2446573481684310972139a040c3ab267a447200ac09b2062036c7958033010640ac466879124461ea400a842301010056818902b119a1e443d492230106036c7958033002a0206819811101b63cac0768084802b23343c887a9019e145445280150101100e06d8f2b010614dcae78f6c87ef00042428d8700ee0eac59491ce80cb038c03243f5883601960008064833f01a406d8f2b0106000407681a1220e556414987b1033e1e3c6d78fc886ff036c79580ed02de00cc04188ab2b650cfe2588001088a139a15dc0db1e56059c07780832066229418d902a820b000490a84b101b63cac3e184c5020a409497a82ad067d041606d8f2b01de06443e181510b06000490a82bb207204148ae902c820b06440358057095a041215dc083055e0aec81282cb20510c6e1d5804508764cfa0ebc0db1eda3cac0778083237640ac45281d70f490b2e068931885835734a4c88a4856310d4031429da4b23ada104d3910c35075e3d7948e831f0004b59405988da121402c84d082d3064c76a81550f9d05768dd902a82b346ec8184155905a1ebc201801524ad04be816842b206d03ee21b903681c710f481b40db8002485a041c083006e40c206cd03101af4964064c447206d020e90380832056026e00081f68133471c5b940859eda46f429b902c81073adc81b800100c6112421b90330f4240b2040c477213900de0969036806b481c75b400980c600060c78037206a037c7e480e3206218042508099019201a404184d11092211c426878f0f6600249208081000200d41588ffd099e409416080848013026c79580df1f92002405a816502d20562041c0e3206211dc041902a8137038c8188037206a037c7e4860109420264064803302de04bc815808327b20202041c00901c640c405c846d08e24b4c81740098b06020c06b8fad00123adc0b481d6801300dc00486ff0b06035c2d385cb0eaa3eb4041816501b23f240b38f2b01360bc4172804681af002404181651425020e0eb80d71d6e038c8188037206a12840048099019202d4300819701f640a406d8f6d025e40ac2f388730fb6484c3eb95b3039e3cac0a18083206504be23b93d9119903ee01b90350ebe188481c40db820246b2041c43f256100de04180db205600240719031019202d406b80df006e3adc7e4902d0a66150c8198f6d0c0a064c1848f2b01f61e443c992130f66523c76a8fad02ca35b207dc0e3206223340b2816926e63eb2041c0df1f9200dc81685330a8640cc0a18f6c806f036c81580d71d6e00dc071903108ee46f441793010f1e020a06dc0e32062036c24f902d0946055206dc0fb01b6154c00486f30dfe02cc022812f0a9a0ea4a9691cc825f002437986ff063604042a1950081b7075c81481b901c201141c780db01f7476481940db81c240941bb8299032a035c75b8069001202640719031016a02cc30280db028a050c7958f6d0a86477c816952d00ae0e643c540db80d223ac3be40af9ae23db202cc49d205d002606d903300b202640719031019202d406b80df1d6e3f2430280fb205611dc004816502de05a47958fad025e05748178583093a1d14982400981ae3adc071903101f640ac23b8009205a036c81980df1f92181402c8099019223343c987970f661f5426880af118a050c0fec5431ed903ee004902d00b202e46ef83a9085a2b9481b400981ae3adc06d903300b2038c81880fb2056002423684712bee40ba004c0e32062127c06f8fc901b640cc02c809911fa212c424922326021e3c04180090805020e06b8eb701be3f246d78f2b019202d4040808302ca05a42c1815982ba3eb207dc0df1f92035c75b80e3206211dc88d88fc81b7036c224903681b702640fc408f89a2212c91191bc8107032405a8daf01024c0c14e405981c640c481a80590c02075a02cd03500b240b406b8eb703ae01a402b80e32062128404c80c90172020c158884709a211b42388477011e40ba041c0fb01c640c4250809901c2409414a902301b6212c42492230f1e020cae4902e8107038c818815901064cec7fe415988da11dc7bd83ab2055036e04c80e32062032405c84d108da11c481b80db205d03ee81c80fb00d2015c071903101320a6c4eb81d681b74af47bd92cd0cd2141a047d473205501660c780590f2e1f540ac80fa80b340d402c808f205e0ec405980e101be40947e4829b052a40e48118f7b08da45740418daf0b963ff4795962903fa4f42047c0e32062) (q (ReplayFast.packedGroup 6 0xddc0e985f70c0a017c8188695087640b4ae0902a81370654004902f00de4a7c3c784590f9e025475b8083118a036204ac19501b63cac041816f00ee35fc16581cd04ce40941ba893c8017002c81580951d6e46ec03b40958066002c815807f20520a9c0089033206a00046ef8013205a015c04a9031096a21e4245843b0cc618342724095832a0024817806f0106000406986052c4622a43ea805982ca01646c34013885a4962005c0112066002481780db1e56020c1de85150026014c00580571eda40b40478eb700660254236846f1aea40c41fe843112b50256004902f073a036c795803b01060f44411882910421eac22a81130b0605940b393cd1f59023e23a88ce80270024817806f00fe40a40ca82a701b63cac00980331d6e032c23a9655253d004e008903300fe40a4009808181a6032c81880d71d6d004e004902f00de0654153839d01b63cac28a803b0106489494f8d8d0f52209c91a87cf07a211b423a8eb7007e35d4acc816504ce0b2c4529025002646a44ab902280ff036c7958011206602048158515206a00248178083000201fc81c88d1124e3adc0398475119e03bc7d6407f81b63cac040902b007640d40db800100fe12d489490230372002481782a1011e068c03980711f5a06143e88eb711c611d427a408f801240bc81186a1205600048129037088e17b47fe8ef70fe2058c91482a4810346ec03fc0771d6e004481990310c0a034c81a8009205e036c795803300fe40b4047902b08de028c040408fa06e1104042408188de570203fc00100e2249c81c81b7001240bc25f8081018e44a414982ad20464094098884f13421efc81586cf075210b44784011a06a004403f808580ee0a72040c009000223440db912924f901fe81a8011000212d4308407781b63cac0b78014806b032c14e40118a6640b4004902f01b63cac20d85352b92026c7b6400980223adc01a8fc901b63cac0b780151a9e0022008c081090240c401a8fc9002240d430084a101a611b403f884709a200ce20d92588023004481685330011004601a8fc90102120481880db1e5600cc815808300223eb403580ef0322059c04a80af011e021403b80010526031c0db9029053e0a64812827b19de097a057c0db006a00440408487030d025624f805701a600ec5dd4011811e02140408481206200cc815841d093e00d47e480d3001201dc04180010362031c14985351eda064c008408f8102120481880332056107424f80351f92034c23690350c02023a042c081090240c4019902b083a127c01a8fc901a611b406d8f2b010612ec22f9035010a065c30081cf09a205940b388471f5a12ac9e68f6c8103020481880351f9200cc815800901b63cac04a85330a6a40b47b6849f083a23d404dd1532b65025601a8fc9010240c40698083206a065c3008085039e05946ba408580fe1f3a040c33f001101fe019902b001220b43d791bd205a14cc2019034806b00d4019902b0012036c795807f205a353c8188015019e11dc8de849f083a05940b692231f5a212c1b187c680ff0004158800880cb4d043dc883711e900ce032800981b6002475b803f010a00cc8158485085a0202019c09b02ca02141d884b900663eb403f9035033a036c79580ef00123adc8198083114a1e9408b81510b06118c2409031120a025204dc0091d6e00fc03f903500663eb481980db1e56020c000809709021214818902b084617f428a856901b63cac077808310be1e9c4528167012902160048eb7007e40cc06d8f2b000240b4042809708da12042429031013640aa042c07f206a40cc81680db1e5600cc7d680ef00123adc041816505820fdc815407f80fe002475b848520561204818846d2066036c7958085205a026eae08823105a572a04ac9c31f91021603f80091d6e021404980db1e5640cc242902b0a2a120481884232c26122424380331f5a025407d8aa2812b036c79580011bbe059c7e481ab26b5021606d8f2b2066002475b807f090a40ac28a803b090240c4211846d00663eb40778083000200fc04a8165114a1eb43e083d50c72357406d80091d6e01fc242902b00023cac0198fad01de11b42409031007e02540b280832066229401d84230a2a1eb43e083d1073201dca13407f80fe0084a43407f810a40ac03f84bb01b63cac0198fad01de002475b9033010600046ef809702ca22943d2811701363f240c1846729ce0ee42c181510332066c7b6902906420e8a04dc0db1e5640cc0198fad01de020c45287a903222414818809b036a075a042c00907ee3ada019c085206a16840d8803302ca47c2019c033206240cc0048eb7010a40d425d85a125aa40ac06d8f2b010602bc7b680ed114a1e9441695cb2d5e40b2057c08501ea40d2051c827109623f2042c0332062002475b9033010617f404280a302fa3f240cb80d3039e1f5c3ea80af20560fd443040af81a617f40418197039e1f5c3ea842310c1028e04280091d6e40cc06d8f2b1aea121481596130a2a2b32042c0091d6e00cc81890330bfa128406d8f2b02ca35d423684852056108c04284d11096484ca8780ae810b00cc81880091d6e059406d80d512124092019c0091d6e000425884810066059404240338002002475b8481096200cc042c09700421192019c0091d6e00cc81a8481096240cc0be8fc908ca) (ReplayFast.packedGroup 6 0x1bbc22d85410ca259c430d86d10d7a500c179959900b602dc12f80152542471c019c61b110500567ad90d71f3a431c8718ffb1e1a43840a081a10bfe00ca005c04304a900262bb833b0e2e1d2c004800b003a1414af080f702021c0417c864b04a9002e00495ab0e2e15dc19d875100164c4427081f70ca1002e2bb8aa506761d44005804300b602d4199813c8017196432983eb03ee02cc6dc40098aee0cec3a987170012002c6b28e2903c2359a005c00906761d442bb800b227210b4328400b801615dc19d875122ba1034552853f169a078400a86fd05da194a00ac33b0ed215dc38b8483170256ac5b887530e962a943808015003a03dc1a082f915be3cd42ac864b06e256640f38e9d0eb1005631891e50e964a148ca8a0c801715dc19d841522ba002438b84830ed22a94ad58015085a002a00ac33306d6079c00a89ab1fd500d668c85df1a4d00560f3833306d61b4401390ed055236ec7f38fe31fda1a6c5ed927710ee52da005caa506661d4c3a887692b56283432882f31e6a44e2004c00904460cec3a88577154a1c5c3b4874b081a14ec00488c30ca21bf455a85430ea6120cad582f30666002c77a959f005e19c41b581e705523fdc7f58b7100272e04008c5590681002e05d81b104de00ba004c33b0ea210b432c40018016063c00580fb01b63cac8158009205e00dc818846f000240cc28a8423002226dc64440118002036c6f1400180160004158400ba05a002c6a780c90635002e008800b1f92059400a89c31d6d0046008801300163f240d380db1101004e0058fc9000200440d381e301b6577a008d02d001240bc1d084a51eda004401a840b0026196c3684013a05a002481783a1094a3db400880350816004c3d8930108ae1b1481c4013801240bc8168f6d002200d4ae4841b0742129406d8f2b01da015c0378083000259849a0948f2ca60bf481a8fad20520e9c7fe80390026115c41f877703e2363c8114013800201cc4938009002500d606d8f2b01da002481783a1094a020c000882f10664c048a884572cc24d04a47965305fa40d47d6902900e6249c009cd8f24f900467b68009205e40b423680112062004c81584751d6e036c79580ed001240bc252800b1f92020c01f8d7526a6450c0b28fad2066066420f88a502aa1e92009cf6d02b2004623680db1e5603b4004902f205a0e8402b800b1f9201bc041800108e211bc75b902b009652948e7935302ca3eb40cc801101aa40942f2827b050a40cc8118ffd22aa07c445d40118332036c79580ed205a002c7e48009205e00443d89213241a00f40a882930b1640d40d58d8b098640e414d82a1204a09ec81140118332036c79580832ab1002e00580110109002e0058011206218040698009205e129c06d8f2b0836004c8168035205600ec1ce846f09a2212c21a88272b7e40ca01ac12f0027106c00880771d6e002c818860101a6065c004902f010600041d080132056038c8198c7d1066488c3d9884b00b22312009c009205e0e8400580112062180406984a708de1344425922318f900460098445002646ec815800b001240bc06d8f2b006a3adc23a8daf0f221e3c9098011080640b201ad379002500460088009205e002c253819700de015c01a929e806711d499a4013801240bc8dd902b0016036c79590330a2a00cc7d6805f0b06019400993cd07fa020420f902d0d2a40cc8dd902b001240bc06d8f2b001600cc7d680650026017c2c193cd206e06e48dc8d7c8103020c5004065801240bc8dd902b0016036c7958515073a020c20d84311ce240b202fd1bb2056002c81980db1e5614542ff808300be2174032807f883615a2032d03300be217406d8f2b001240bc00591bb2056129c28a85ff073a020c0008e6f0ad221c420f9301205a1154259922880bf0024817800b10de39ba019c0ef02ce162c75a93372a090046004902f237640ac1ce800b01b63cac0418011083610c4222902d0d0240ca008c0111eda002c2ed800901b63cac01980ef1f5a2d34a978d70806700447b68033204a184c7fe80ad014246ec815800b032e002481780db1e56020c000805f20460a7c15081f1205240e43bd858d096e1ecc03980710bee2f9c0e7405f80223db40199025052646ec815800b01b63cac041807500be40e41539029036603cc8168065058240cc9ac903680cb036c795816502de599475b405f801240bc00584a701b63cac0a684b7035a17dc7d68167040500ce0008299052a0a6c8149023207201d42c64011a37640ac005837f1d6e496406d8f2b01da002481784a70106106c21880652059002e81a8011001240bc00584a5205a12748188431237640ac2a1801381b63cac8198515001240bc0418f6d01da49640478eb68017002c009807700663ada009c15d002240cc0059035083e40b40198eb70a860dfc7b6400b801640e403f9029206a00046ef8081012a017c14c829f204a3ce40099615206d004e06d8f2b206a002c81c800100fe40a4040809500be0a7c79c81b11f5a059c07781b51eda06540089033010640c403b8605120a3adc0b4902b002640b204ad03500ae40b402981fc80bf40d40059039098601fc8148195002240cc004902f00de036c79580830002489494f8459104e1e3c3e780951d6e01c401f809b02ca059c04b8fad08da06c406382af204a))))) (q (q (q (ReplayFast.packedGroup 6 0x385c3a7804d03fe01dc6a6805522b6094203bc56f09f20af496d90eb027204ec8a685f4808f34f400fc3c31d520f0c0d095db0ade243417184f901e2007c2938f95077a34e40238077017a068a023c71f0e9a1cfc0238b9928be097400b958f062210a203bc077121a038c171871f256e189436892a10d26069450781e726da3fea0d2cb9f0d92331c86b8ca11ec6113a00fc3c30342243438f84f90eaa1d3c00f41a18ade243407182e30e3e13e4a6981a116ba442ca7487550e9e0fa40cf89691eaa06920d1c4f9033e398200fc01f008d038e1718ded05c6038c95b86bd043e25a486140e38e9e25e437a93a500c101de17184f90ae2068c0d383ed07be0f9c071874b0dea1cfc3ad807728be005c18a83111a91038e0d386bd034615c417184f9256e4604325896901c5069e0d382e3298215c427c8f950e3e0fbc19991630cca044a0d3c1a30ae20b8c38f84f90eaa1d4c3a785d50bae149495b83ad034a514ca5f8af90b89069631b8d4d003f007c26d41a38ae251a43a9919c83430f645ae419f8cf204e438f819f085a57820cfc43f0cf10676313852e833358149c3828a832b00ac2ec8461240e39620c8ca1b0dca03fa0c7c0c9174d060e86690db0cba411a0b8c20f273d046628a81190ad605be3ec87ac82db3814889416988fa1a2cb1e416789f245a20aecd451cb105660ac815c82c73f1c7e682431fb105764cb89b5038a26f20acca57130a29320aac1d12562378a0a8d3c31a4505361a986b70fe605c4ad84081810205f46da41378e2a1e1a098c6b5111216fc1e5899d1b4104be27d91af05d1045e10b829080e31acc03841118af648fc09081111505044e27c81ff17e504462bc8204810b1d9c0424081834a020201bc711006d042639f8426820b043c10c4101a706298207fc5bf0775008e01189b881f7175c29640f58b66564a079c025049503be0d7910881d7346c56240e387ce0fc206dc0411cf10366ad08e7481af0b8cb2240d396fe285a064c5bf1879031e2ae8a708177112c8e540af8ab2286c1e59208815b12345f481c70c9a0bcc051d4c10ea64daa050c6af1001026e29888ac80b321544338058812f0f6c93a4095944a0d4c9c58816811f49640319569072501766c0805c810f1a2cb1d40858ed22dc2041c35d190d02060be893a80131a4400440778d160b5203ac65f1c7e4c32039c6c524ba578c9f04071849e0c32032c6b324a1017e317865680bb08c4000405989de165202ac3b30a8d012e34794b4807b3604000403b87a61ce201cc35d258100de1a982c506be4bca019c49f15650056a358d2680170024005830f002a01d403880330d7a0a3a019c07100ea47741348914802b002c903801503ee03841d2843f07d610b418780090c421b4c4958cd92bb618d40fb80e1016a02dc89982f92c064c4432987512455005600a800b0012195421986fb0dea1bf437786310066547419b8041242e47d409c80b72c3e22cc1974033801619643a88033242e28c2019c0b7016a038406f88af07290056005830f0012005401b86550cb210cc9748631192e4d84aa687ed006500de00a920700160c3c00483eb03ee038406f83a50d4600dca448cd9200e412c1368ed8806f194c9898323139e08f200ac00b002a016c0fb80411461005607090128017002c021805b016636e400a916b016e36a403d885101721b5405a891b099e481c004803704d62d9201bc6510ea21d34865922b00310056005804300b602cc1ed9110801701ec42880430012002c216843f0072005401d805b066e1b6c01b403b808610b421f8039003234d200ac043001610b421f803907ce0f8c21d807b10a2002420d920700b6133c48d8015007647341c7403b9a6a1c24179803b007a06146be80ff007f456c2a7403d95d633fc68b93b9148100ee0b08ab725c234945758a4103823fda00ac04300b61b6c05c80b5016e246c2679207007200ac03d8465002a411201cc02300523e2200ac375041e0054179803d0e124e6401c803b17b60d142388725117a1f9401f90d11e9a155c2af81d4807f1974123403da54200ee9cc803921a63d6c15c8f0c806f00dc0004039a092437432e90ce806f575c853400b80f6002c3f388510086002402d84cf123602d405b92ed0db6005400c8033a5423364838401586e60e3a005c02b0086002448d800b0aa615bc2b9920700b602e400a8535027203dc07f81011bda06148d88a9d0065005600585730ade0024021805b002a133c9038d4f0aa6246c10f82f3066247341ca808705fe00ce2c094630e122c6200ac04300b602dc282802b004601ec19b82f30e3e54b408493e9065d002e282802b004600a403d8851008600240058431002a1c7c09c952d1cf60cbc2ed82f306b2246c07593250071005600584310822246c282802b005201ec4288043001200542a180f7026e03fc08084cf0c36481c02d852b1bda46c405b86d104be0dcc0198b4900ba01545c84015843e01ec4288505002a002c218891b01d6008c014800905e6372401b8039a5421b44903803912823fe47cd813f148d00e67ad8f9d218e3fec86e8f0d032605bc4824037805614142a58043004654c41798109283a06c42ed891b00321c2490384cf092200dc3b59343072900dea3185051dea0e1c55b8b18802b002c218891b005201ec42880430012) (ReplayFast.packedGroup 6 0x118a060c0c1124103be04f8ef900d201b46ab808d02324a5c1b580ef25161c643644119813e00a408c40dd811a4f5c06e8dc1025f0424014809f00d601a474f812f1d41037604693ea8053023404f8717005202d406181b1035606d40588589030a46442bb95a88053023404f89e50e2e01bc0348d61016246cc884859f00521c042fa806900de01b476680c5098612fc91380dd131504be3af8e96823301a40368ed71da61d7c76340fd8ebe3c0a06ecd7b04763af2046c08d013e03742e680670b12062c058866708c203f206ec0670e7e55b435f968302ae27c406e85a308c22ca439689cd03fe2fba06ec06f00d23bac06e8950811b173404f806b00d201b44a8808d1d2206a406e8e96811b25444c1809f00de01a40368157011a3b346e080dd1dd5044650a86e281fb0bcc59440a580d601bc036894d12ee309467a8d911bdd027e04f80a481bb0d744a1409f813e260c2e6895100d601b44a18def101620e43ae80dd1c51027e04f80a5130625444a1806b00da37bc40588390eba54bc06ec9750bb64bfc47740a5930601ac037806d12a2250c4be91751bdd027e0498983011a119c23480c3005646ca046d40325ba168c04693c703f102565a6911d0e2e4c9c2a88a3b01864da2046c96d099a16ec035806f00d201b44a8898d12861ac46f78479104a202a006c165013a0034052806b00de01b42fb87670ba6025406e96831bfe03f4141808d1f6a05fc0be8f311f9e15d404f90610c4605140e787d308761ea475a905c811b03743b396830ba60234a4f949b1ec902362f4876701ba174c143808d1bfe019c08881d908a205f42d4802d146d04462e987670c3a187c2bf965881fb1d9c06e96830ba6214c08c8ef901fa500c08880fd28063b2c3b3806900da527ca2f949b1d923b3c30c841d0afe25744ac4119823201bc03480dd1bfe0a04758827d1dba090c6a98ebc823303746ff828104fa01ac03481191d263a346a982431d1d04663b380dd2d06500c08481118b4616849ef4109a7d64fb48d940dd80de01a4036873f1b3603746ab81091ac103766cd81530e7e024c06e82b304ca005c062846681bb366c420806f00da36146fd8859256a380204ac76700de01a403680951b3649b46ab8dfb0eea478c95a861e812b069404a92590ba6255204fc5d30ece05f4b04861701b902560d285d30ece15fc09780952926027c43c817d0c45027e2e9818d03ba07da04ad4ef025e04444c5857f08360694a4b8dff0ba617dc0b2806900da56640c5809f1ace046404a8ed10d464b34a018ebf1e16197477d40958d5a01a403680951d923a1435181411d7608c44734095829a01a403685151206252449182c506be025208cc06f00d23bcc7808e8702820462097c57f034a174c3b384dd025e4ec40ee81f7240e062c2488195283906962e995390ece15fc2e991be834723ec3889526834324c4a45891882134fb4084414d8546264a02ac1a1029a01247c681a3029a01244a788b71112068435b863901e2083c32383bd04ae0b8c02a41a3829a11ac0d0414d83421adc390814d129e22dc44485d70242547410794d8829b1c240a681a328622a6a0d1c94f1182207c384814d1e4250c454341a1804e1adc133863905ae1c7c0d195db04ae577c4bd8fc3041e57ec085822506b208040d08dc5069e156c394940f116e1b9442a8519181a105487b41a383420d4c4d3910304ce2c8a0d0c0270d6e49420a6c21302ca0d5c35b82670c721a240a681a104ae4e7c01385af0dbe1c9445b8889135e191a0a6c15f06ae1adc34485bd2bb6253c45b88c11112207c98e814d18e106861ab86b702be1a246e29053129e16f401386b7116e2304444881f0c8218940a6944d034231ba0a6c14d25190686a1e866c827b2114916412f89ba2812080c365156103ae1b28d9481c72b0462a81c519a102ce00f8047066e0bea03bc04704ad01466b185e908f6500c104404780a20fa474c856f00ee085c61c805107d213e4af6804725b6456c02d404780ee085c02883d91e46333c00f83e7008e13e4a3a8d4d0e2e0cdca6987530eaa57b47548e6d04f20acc0f2826480ef01441f483d913c654944f1805107b23c8c754805107d215bc486801f09f2009407180772cd6379c70180b523be02cc07583370e2e28bc77a40eb803e47346a18ea9121a03c402883e7077a15bc70883951a62504c950838d01d502ce754856f025d01de00f8d43253a3aa402883e70ade243427c812f05ca0ef4a2f842d020203c4a8086ef0e2e083469a824d0d261b4495080eb208a228c22740518ade007c5b4938f16ba385c3aa875300a20bc405983e1027a01dc19b82f7007f10341289603007d04f69c78b5d00a21d4c179951a8167133c028407785e6383a028d38f0ea615bc70b8b69003e13e403b80b30342383c94e92ad027a01420d0c01f271e1d545ae80b312d20cdc071c56f0246035c17a40b380ee2d74166921680ef4e3c3aa9331121a35d41484051866e1c5c77a40478ade007c3a7938f0dda13e437c86f51f5210b40b3401f89f21c7c17180e3003e011c486856f00aa0f6403b86f50e7e3ea4234801703421c7c8e28ee100a21c7c05941a180a21c7c15e80b38622281a03bc01f05c6038c02380550e3e13e40ff856f1d020af409c89390166094202ac56f0e3e13e45b4938f16ba)) (q (ReplayFast.packedGroup 6 0x207c01d802724a21ad40ba80952a9230944f58c07021e03ba0baca7f15a240344d240ef929e230440f88bf107222dc3e580c108361c24b1081c502ea4f2c49b8c0706fa596c6e589990336033c16180ee836b030401d81b324a2009c48683f8836706bc63541b193c224345ef403b906a06d41a88be100760a8c60f403b836a0d4401d8c17106a2f840d9815f2bb606c460d41b5906a00ec5498ad305462b640af894f2bb622dc1078889263a2b5201dc835036a07bc10f81b706a22a4c01d8ad8836f2f8401d8c1e836b06cc52a8351161506ce1a7835714fd06c64a788b71112083c98e8c1703de2c2a032c34f00c905c6357862902e2576a0d7d5db0d5a0c4c73641ad94a22ae20d4c03f0181069e89b80c0834b1b1469641a38a1a024c35f84dd06d211746c18a73138101662ac805883430d34b44419987b6396a02cc5df00b1065638286b7287503be2f080ee8317095c060801882ef13bc2ef858f26a105360a68b148037174400d84dd15d105ce00a8557290105ae2db879c82cb4a3c3db4159875a125a0abca870d66292a0a9c68b2b5505363598c32825f3e6448d8ccc82531c0c3ce411991662a9a001c0030f790426001877281fb000c9a340f9800604a2077c003114d03a600187a281bb000c94f400b8d1a002a060c2e30981026e38f82e30672026a058d4d105f102a60ac805518d9029e9c18198813f0fb404f40a58a0610349e340758d5e1b1403a409f8af630ba04ed3e52392449c053942e812b02540e081bf18c902564fa81c5144d02360868c6a80fb3434a778d0480ef0cd423e803c80df224c0f1406dac7205ac34b403f94c638dc01f921b22e6245447c898112e2264403e403f9bca13e408e8567024636e41f3924d0ade035c8db8ac7256e00fc888406b86a6067202cc05910d221f46db406980ee02ca007c7990fee599a006c6b32009000e001800d06ea253c45b8381001d0036001800d0e4a1c24001400d92a222dc45094c91286000c45b800d0fe601a403681ef2bb6083c488834f04ea1acc4c6400d800607bc1c0894300d6003447d406b80d601b41a7834905b624b2006c06b00da0d2a001c003029a2542001c06f001a000c1aa899300d601a447281bf011a23eca0b88170f96367c0bb8173121616dc2e0810b120e3854481408d801a01bc4c98333011a499c485408d801a01bc001806b00da367c3e4924f1bde23fa037c00306aa01ac034806d058a023403782730e8605dc3e6881d2519023600181bf11dd01be229881b2519000e00188f680cf0ccc33b40298e0a2e82006c98d029a0034007c06b00da250c6f78950801b01bc03688091022368c355898b1326021c4c340039326053400680030666000c007806b00de01a477380b11f6d000e4a18029001e019c1b5806b00de01a40368def06ba20347dd8eeb1c5623840bf817d1e7e3f8c00195411259000e035806d1bde202c418806f0bb6000c49485932a5e2492001c5db00d601b46f7880b1062201c3fe835d02ca01bc38880031216164ca97890680070b6c04e8003011a009c2fd850b0b310236105898c80cf01ac03789011262253448e834f06c249ac405880d106223842c991891296176ca97400f805201ac04685db001e019c4808931123a0d3c93588052a81019e007808d0bb600a4035806d00ce0684a9387111259019e035806d034623fa007c00f011a4b7438c8d9b00ce01ac034949702360ccc17191631d2a4b3c888827e801f023496e806b00da003c04a83331f610256498806b00da0dac48e83611f65003e04692dd0052260c00788ff00d601b44f581cb058a3e7c2638fae801f176c035806d2a4e0d7438787111f660dac0db836f056e3ec47d58311001e3d7a046c98300da025404f808d00d23b4c0be8fd1014a24c40e588e8814b01b404f8095011a01a4769817f014a525c1b5891d06c24162052c029013e0234034806d012a3b4c0be8fd1014a0d7406040a5921624040e588e4813f00a4035806d013e242c48088ff1bde0e0440b963511c9027e4a18983013e01ac036834f068e0e0440b88091022203405480a513190306035806d069e0d1c1c088171e4102a62fd837b12a10296037806d0d661aa436e8748813f025404680a9013e0294058c17f292d027e054809f014902a61af92aa814b24741ae8918813f01a403683331d890256046802924da04242d187171ecd0236014808d04c2098c062802d23610236036806b00520b447d78911058a2542014c0c1013e0254058806900de01b476680291dd622cca15402980de0254034809f00520374782402981d20304046809f012a02c45a6802900de01a4781888b1dd61c5c3ae80a90a9e15442bb850523665624a538ea71dfe180405240a980de01a40588b4d1d0e01b476684c9013a02a403780690cb619f4b6b8ebc81d30304037809500d2027c04680b1169a00a40368ecd0bb2040c35f84951ade06a477580ef1e0a0ad46b987150cb601bc0348e871ac20274054875d2dae3af433e854f264e10e446980e881df027c0378069012a01b476685d903523bac06ec02901f90306046809f012a01a4037806d1d9a031405880c31b2502560468095018a030c25e836f025e03ba04ac029011a027c06e8ef90182025494592ad01f1025603680691df2355c04a40f9a36600ac07c92811ca6) (q (ReplayFast.packedGroup 6 0x17469a40ef805a03ca06bc35f1421031e0ef857302c102fe0a4824d149e4a2a056c6f921e637ca055c817102a219c87890fa814b04846318de929d22a0c1f994751ea1028600f8cf8813b072c523408f842e3c72046c90d004d021e71b818a80fb13643bf40798df602aa039c5cb0051012e1628b3c806f00c47ed40298052095c02585771c2200a663580791a2201cc0258087169e0284014804b015a023c1af837500fa01cc0a98027010e02340b4862d0d161c541a98037080a1b0c40b8683013a3824a4140a18012012a047c07d177d01ce039807d809601e40149163292e046c08f83ef1a2225fc865407980f2306c014804b01de1c6431c82e3011e458c10e83ef297a0dd4060833300fa0feca4b810b19d63314107833301820b8c38c86390b7e0f2c8a294cb0c06223c2a984ed1072069c39d8d4d0da2029484a85db1ab64bfc9e1408f811e028403c8b6e814300a4025863906ea1c64a5e9163292e0ccc08f83ef01420b4404688ad0672499ca8b802706b205b41a98b4e80f3012c1ba802906ba0d340638079297a0ccc05082d1011a499c013816c80f3023c063835d00521c1431c837506d62bf435b82c504263c84a1d88170b5e1fcc13b82d100f2402405f815c818f00a41ba804b01ae07e406380ef0e32458c171833319d608741f7807d01fe009c2bf873a81ff012c07f94970216458c107834d0e0a2af43c087f710ae00ec66240ff8c721f7203ec5d90d7e024c03e815928f22ca2077c08f177d035e047841b01822efa047c0d7011e0284025835f05fa18e41ba80290d820dac168808d1c1637fc5a78705042650ec1388d07049e55f206bc08f169e1c14025808f00521d74050835f29161014a1d8ceb0bb6205c01393b1111253ac0fc408f8052012c1ba82fd06be03bc662808f1a12024c2ec897f06d603fc0638ceb0aee035c4648a2d039615648998fe681af0b9c72c811f01ad03fe01485d92a71023e2ec807d011d03be23680ef0b76012c01489f71a12031c12040ef8052012c3ae835f0e2233ac1e58147069a3072063c1210afa03ec27f94e881431adc5a740958ac607e203ec0930d7e4ec426e845c80cf042c565404b9a3a01f40f78d11012a346468e804b0032253c45b888900ce4c7204acd1d0e1201f44a788b71142222401480a11a3101f668e804b129e230440f8c6b169e3c8460e4077869a14f2033c20f0052331417180c12aaa04c4675404b9a3a012c024894f116e2224aed820f263a3462025cd11183a34744a788b71142012c5a78d19049e095c006800b1a2d012e0f78d1c80770f2c32280fe805303bc15180ef018e012c03380290ee21d4ca2d4029807600a456b804b01de031c03394ef012a01dc013807d18d6009c1af8195169d01f657e8b83176e0b14a1c81c528c901de03e8bb880cf02546888d17009600a45a78bbf048a31aa025c02901de031c04a833305c61c64168808d1c0e019c2be866522c646743a9811329a500a607780c7009653bc347847d00522b5c5df8c6b00ee3422025c0ef054631ac039802980521afc07782a30666267c025801f0655012e07783330096031a014c0950052344203ec65b08fa1a3c03e8c6700ef590496188150bb643c42bb9421260d00a601d81750052007c0cd4029826605d41fc80ef0076342456b8cc51a2e2efc0148231103e01dcb208c6a826705d407780c70afe1d9c708919d026501ce68b8073177d066e6628d17070a33aa0bac0ef018e53bc1fc8cc5018e03bca77803b0052207c68480ef02ea03bc063868f15ae59040f08bbe82eb11f463540c78182031c02782fa82ab084cab241478e0a1ad401491131ec6452c3c486e71b85031e0868257018207e404a80c715a62ee46338a2919ce06fc2ae810f028e3e4ca0b40c7821a07e401d80c716fa28645198a2a818f043412b81f902aa2a4c63080c718d105560fc810d01820554536953d175206fc1e3855d10b505560aa81bf15ad023e35f808e82ab0d7c0fc810d00760dec40b888902aa2b0c9548ad482ab04340fc81550aba33aa0aac10d00760d7c1bd88190f76051c0878cea821b04342b88154821b4ac4051409f84ae496469e92b11672161204ac0951a3a043412b80c1013e021c099cd17177e31ac039c0731a31043600480ef812a347204fc0951a3a002404f92fd013e095c06082d1169e2efc635810d02660d7ca1d836b1c11027e04a80ef013e51442698a68813f03bc35c809f13f903be12b8c6b012a03bc68e966f19d503be06080ef06be2efa077cb4f0e0e51c4a1d4095812a00ec077947124a103be2d7817501de066c187822304361aec0c583e32b421ae45c989fc833705d44e9815f921a062a077c74302ea0254384815f129e030445b81b1286224340774175a5fa05d401d925082eb0254099c133169d025604a8175129e230440f8c1d03662b5c97c8a2c82eb025401d9251003e27f2077c03b15aa43246744095812a07bc01d815f1772305c1ad825702ea277c75180ef24a24abc10889d282eb43d45dc40ef8d3a343a04ac1ef04ce1c2401d809502be2ee460b8ad3076a34141ad82db06c247f412b804719ce155c60c90ef1cae466c45b88b50bc20e043fc8ea306061a740fa409583de1c0c4a788b71182207c04a8c1715a60ed468295dd2c4206bc6334095803e06d41ba894f1182) (ReplayFast.packedGroup 6 0x6c03b814f129e230440f801b011e31ea03bc01b00fa31ec03b8066811f4a1c033407da3aa006c0c5807d29ce03ec0338c7b00360d349288c3f19f101f68ea894f1172006c381808f1cba01f2047c18b23aa253c45c801b0e060294831807d8f02006c033834d18f5019e00d8c2a8093006c2a99187171100e62ab8729117e20e445b886710aa167201ac5730ed603cc0ef85d3018e297496c82f324c6061c7068164804b088c187401b806a012400d801f004900d601287210166006a012c2d7004a00d401c807d00ce300a01cc035129e22e401286390e06475403e806719be00e43c0834d18a500e64a788b711124a9c1e083cf263a1c2445a80250a1e07cc1708c53129e230440f88b521e24684aa49287007212bc0688197053625ac0844067929e22dc42a88890e420644033815280fb009401a894f116e22240b895db041e054c66f4035804a32ec01a802500fa0b8c00d88c90f8a253c45b88892c02047caed820f042e4c74320862512e635a203ec2e3006a006c46480250f8a253c45b88a1111222e43818e21122e1e740148cf50226539c68092a7263a11cc1078d970d4a02f41268bdb046a0f9201ac02501e2253c45b8889041e4c74680402fa4fe272a016d48d0051009616b80250316243400d802d0116253c45b888911420b8c1eb802f0d7e01f426e94c7005200d4576407d80360b5c4a788b711122284171818b121a00941eb802f005a022c54b95df0e06009c03e408b87ae1afc044c08904a100b6016890d05c61afc17c8a970126589a017c6af0c524c7410782f929fe2a5a012c2d713c6062c48682e30036253c45b88a111121afc31c80250d5e18a4953931d077a083ca7f82f91e3a589c048802f01ee023c0758d530566022a075c2e305f203dc35f96272bb60cf44978b6b0556022e00b808a811f0b8c17c80f70d7e1abc31494ff121a3c74b1395db0c7211346cb824d067a24bc5b58a7305565544045d64b20f900d63848a4327723402012c01b05ae253c45b818b13c604a448688c1103e1afc3818035004a2bdcaff807d0e862bb4864813080fb57fc460881f117218e43c095d32b8e2bb497c8c32804b062c01a84dd0ba2006c48682d713c604a4047807d012200bc35f8025091e45748a393bc804b009400d40358036062c48682d713c604a403e8091004a006c0c5890d05ae278c094808f00fa0244017801b0116062c48686bf0e4200d439f918d0b961db4aed95df0662374cb1481010c1e57942f54035804e253c45f8839006901f600d818b121a1c8416b894f13c604a404788bf10721afcb13815503d6009c03e85cb006b03ac4d58d011a4e00d409940eb8052009c390801b129e22dcaef81af024a49444d183510ab501f635f81eb27ee12648c6807d09be1db419880eb10e9055600d821d004904c65108c0f25f2317a094c2e30d7e024c59488c90252068cab6802f22c2045a094c33105c623240949161185904a604985d9042e0bccabd899b2b16480c94541258216215490e8d00804b067c0928df08037009400d8049129e22dc4448129263a2d82094c20f2bb501562d28028804b015400d8049129e22d487886390316576c4bd804b1a8a08941ac836706ca009487c8dd901530cc43b589610d3e3c4a025c76b2bb60cc417183912bf6351419292cb24c1006e4a788b71112006c02583dd2c8e30ca046d3750051012e00d805505ae012c014817b18c2253c45b8721254650e439f85010bd2222431c818b05c65514938948d0ae6323410085130da21a4c89c8d39112e437a025c04b254618e40af81688097006c02a85f70251006e95186390e06062c00d85f7129e22dc4608917103e012c0aa890d004e05b2025c01b0bee062c951863924be04c4046925080372c940258b5502524a8c58a835d129e230440f8379031624345a3863925820a6c9d480d1264a12bc0cb85db116a22dc44481b90e1202a426e861f24a205743a8802903b6006ca639507005e07b45b092a70a1e0f041e782e1121e0422098d2a300aa2c7c4a78b1b122e22da094c04b05ae04a44a788c1103e22dc171815918c204c4629415982b204c42e1415985a6300a0aacb0706ba0562094c6390316029691f80a4815318e4a2e404b81524a8c0c58129121a15e4078820f009605544a788b711121c0c32383bd1c2e05ac01441558c722cea025c18b0252243431c804b0d6a06b2025c7032546253c45c88b7111204a40c5890d02aa03c4107864702c2012c1ae8a7a82ab29345ca8a8f02c249c2094c94f116e22240948155149a591c54d41558252297c4a788bd0fca05520b6d45d0f3902a6951863900aa2c7c61280a9275105a692f815d18c104a6951894f116e18e4a2e8129111217040b489bb2c8e28820b4d2a3129e22dc31c945d0252170463088c1103e06fc548837c82c30ef41e295ad03f24e34014415d8b664942025c3bd0c72094c0258b3b02ba05848f3815882c3062c6308947249a494405284fb0bb905761298055166a2c6c58389dd2cb617fc992404b84a618e459d8c53009605643c2851314ed0566025837882a71ad41b640a58af202920a3c54f085e186a099c5570c11047e3a6811f276a481c8f49626823f133c3a7873f0e96246c1ca92070885044e3b585d304ae481caca857301b503fe2bf8e1081e715cc6e6405d85fa)))) (q (q (ReplayFast.packedGroup 6 0x2a409986d1214e0cc402a40a982ea189c07f803909de0322025c1330d26061c0ba804b0c4e028403e87e92711012eaed804b066235141b290a71ae6227c05441df835e06d495f4055835e06d40d6857300aa4e0401440ffa69e095c07f803904ae03fc0898177021e02920eec4bb0399076e84f858b1f71076621281f883af10040fc41d5879207e20e9c55d03f1073e2c185f4839b160c23340298b4e00a20e3c5ab005107062d68028836f118401441b58bd200a20d9c5cd005106c62e48028835f171c01441ad8a0200a20d1c73f0051035637681a280f301e473d40a98152095a01dc6b50075000e06a800283370d3458240cb8196066a0d4c7051c4101e637b8078806710740194023803a008a01fc3b7007d069e8f585f48347010c503419f8bf24c5a001c4a30005066e09f8308819f16cc4d94033819e00ca003c6f9000d05a6087817680a3067c0cd81a302d213ec0288df48347067c0cd886b005216dc052419f80721704052419b814a16f4048419599ea318468980648317177c6e34105820a05da02ec1bf02ed005e00b805c830f005c698409d802e02720bdc017035100fe00b803e82ef005c52340e3802e038a041c017010505d600b8d3482e7005c1674171802e10220b5c01719ed05a600b8cc682cb005c6504161802e2c9a0afc01709d5057600b8b3682b3005c5b14157802e2f420aac0170b01054e00b84a8829f005c66c414d802e4db209ec017167d04ce00b92a08263005c5bd4129802e54da092c01719c1046e00b8d1a8233005c4ca4101802e2fb207dc01718e903ce00b8c8681e3005c65e40eb802e3152068c01719c5031e00b8cd0817b005c4b740bb802e2b02059c01715c5029600b8af08143005c5b24091802e34a2047c0171809022600b8b16810f005c61b4081802e304a03ec01717b101de00b8a9e80db005c5454065802e2b3a01cc0171a0500d600b95a6804b005c1de83cb1a62087c6d989c705b201b200dc0171a6d00665af82c51901005e00c8017010e006c00c80170ace062a00dc7090032006c032818b121a0fe403e4019804a006400b818b061e086c3f540258032006c013802500ca44645d78f8f16bd009600c801b002e07bc4a788bd116a203c3fc802516c200d40c48b00804b009461991fd17a900964a788bd101e009c3598025175d00d692e8af2804b497493940198036253c45f8839116e219c42a80270032005c38181ef004a0b8c19895df021600e403b879d006a0224040870b005102263908b49069e156a040c18b0016253c45a90f1116e215490e854919e900d601c818b002e0c3c35d803480ef046c01281ef03161ab4a31898f002a05cca40817707c64a646dc802908c2528201cc0190316005c198800b2bbe042c187821b004a07bc00d894f116e2154013870329be1e74a31898f02e6520490e8519005213b439f8d890465006600d8017061e006435686bb0c9e01dc187821b03164944013856f0175006600c8017003600e42d781ef28c6494403bc01703de4a8a01cc5af03de062c4a788b70e0624342ec85cb005200e4422879c807305cc00a893f2902226401c81568033005c0f7818b129e230440f88b700361c0c00c8077121a009c422879d002a24fc0a696211e42297a03bc019002e07bc00d87210eda518c3ab873f108a0fe492840678172046200cc01905c6005c18781ef00ce566448d807b04a2063445982f30659019e00b830f031600d61f1808880371c2400d806500ce01dc01a946325fa04f203bc017061e005c01280670316006439f85010e3e07fc2e385e90ae647cc2808e7a80cf1c2400b801b00ca019c0c5802500ee01f6a3194df245901de3b586bb07c607aca16926280cf0c3c10d818b0ed6019c84992fd0af230e2033c90d22f627f2032c1ef002d006e00b81ef003500d60c58049002d006e00b818b003600d4024c6bb07c6481c0f54035802e021c18780250316518c4fb9251006a4a8a00dc18b0036012450780188093031c0c5401b8316137400b86bb07c607ac2e385e92b0a15cc30d8de10101005e00d804915ce01dc0338065002e49440af8b3a80ef019427c80170092006c2d785b7005201dc078943f29b601465b4856d00a101de0af806480cf005c024801b2a11019600d8049002e5424032806724a2012400d85c115cd019e00d8cf880cb517400bc01b1a5a0124032818b002e006c61591d500362b9c6ea8cd6802f243426e801700ce1cfca4685e90ae61c7cac2850105d6550a033c7090052006c57389bf19f1005e35f80190ed62bdc12d82592202006426e85d10ae6378457785db2686005a032c04900ca01dc4a788b700361c84573807d0a1600e401480670eda56448c691d480cf006c57385bd129e22dc38181af00cd01f603280490036028403bc01b129e22dc1c0870315ce2f3c2de8c2b06a22214aee4067abba30aa032c01b1a3d012603b8065023e044c0c5801b0e42253c45b88551a5a262461580672bb6577c4bd83311f1a0c4c02482170216046c5a9831d07ca551436886932812415a033c01b1a3e253c45a90f1179e0d84aa091fd2776176c6958029082a1c6ca22406580ce01f4032894f116e0e0400d8d2d06862d6a032c01b1a5a2d6c5e780651f1a009a03ec01b00ce062c047804b00fa0d845e7408f86b201f62b98e1c80ef) (q (ReplayFast.packedGroup 6 0x47c00692fb030e006c01f815d00ea359c0ba871b082a15442ed954122de38f439388d8801b008c0058087069e02843a892070019003e08f82570bb21afcb41809302ee0164007800d1651003e0db867a801b047c6d2838b07120bfc17980468017003c0488027001600e43838023006a021c00680a50e921e743cd880d10fa2194278807300520524935807d2bbe25ec6454029812206b401485db02ee02648d3400d810e003c013800b00721c1c01180350e922034006811f01265a0c016807d1d4602fc935402d8232095caed833101162ca2006c00f001a021c01380390e0e008c01a80a10036055412780690e3a576c198897b06260264056809b20a900360058103001e009c01c8707006a1e64408800b0046095c9e7800c801f002c2e880230ed603fc01c825709ba00ec025800f24c600b42b98a5d0372021c2d98619014a46942ed814b0b2100ee0248256801f13bc016400b81a2006c01c800b030e00d438385bf001d002e01c8707006a03442df87991022008c01d800b04ad00ee01a80390e0e03442df87490f12008c56d821f02ea576c03e8189010d002e005800d8142006c0ba800d049e021a011c0350046014401c80f3014a1c1c0278086804700e4079811900be00d406080870046034402a80a10076083c1098abf030d00ee038801a8047021c041815702ee03cc38381190b7e2b243cf964903421fdc41582bf02e2072c04880650046087c0c383cb007614440a2851680471c1c2df879f10562b243fb80232a3a0094085803b00b9019615f87070b7e1e7c4158ac90fee083c011951d004a042c0c8805d80ba061c0bf918280bf021c079807d00be0194013833700ee03c42d9806a80ef009c2da806b85f600b400b4065869a0dac098803502ee0cdc70d803110ed017e1b58131006a017c02a814f05a20eba02fc36b0262009c02f86bf0206267c19b8b29063e1a64847405f829e02847a4801a80bb147407a84ed0dc206bca628028809f01740d04035806a046c3568125043e00bc4a940478c760a4201fc1c7290e00a200fc6bf00e60362002c005007e027a002c005007e019400f82570d32053c168804f20dd0016032803f003e013c01f8065008e37d46f5815f0009011e02f803f008d017e01f80650376019403b8121007e007c02f84e302be020202fc0770ada017c0354081866e079c0a68fdc80ef00fc12b406b80ca05dc01f801f066e0dac0988f79211a455c0a18fda80bf007c01f8065009e0bd402f801f23ca4b2202fc01f00be00fc03284f916d2149c6b3853523be0234061806b0dfa375c0e682ef013901ae00f91e500be13e4293806b218614e202fc01f09f21d54292852100ee0204563805f0c624794791408180ee03dc2928755003e0134040865123ca36e2040c74f122600fc032869680ef00fc2908e730a4a1d5432b804785e60bea01fc0770ade007c27c8abb00ca011c2b78175007e461c0288153030e067405040778ade37743a784f929d2378c6f2804700ca007c03b871b2be6534494e4077830e1c1402883bd121a05640ba930d0fee054c3cc406da16e060c58140658e2e15c400f806502ce043421694690ea610dc9b540658ae2028c0e88de2803f007c03283b7018101ae3a6851a80cb05ec00fc71f003e13e4171806b024601b403b95db030e007c0608ea909f21c7c035812300da058427c801f0e3e0b8c03580c10246047403b856f00da243409e808100ca398c20a92db26de068c0ee83151a7101960ba87051d5201443c0883d00ca4e3c1de930c810359f40b94077915a0bcc06a406d87de22b48b1406b8e3e007c27c82e30182534c5ae874f016101a60ba80c9003501960ba80a902ea0594034806b070a0192035c06b00d201b42e785d101e203ac05d835d02d205dc0df89f280db01a4035874f0ea61d540368933018e03ac05d85df2c420d740a580aa80db05d4035806900da01dc059835d2cf6238440f814d2a9101b60358069029601b46308cf50252177c055962080db041407d835d02d205344f940658d6a1c1403685cf00ca3184094886d02ed01b62d780f30d6a1c140a681a080d701a40b28705036201cc0d7806b01e204a435a819480d701cc0ba806b070a03aa035c1af00e606c40ba85af00d602f406380bb01c60674387835d29e258843668817102a20743e5885521e220e43b285e302d205e40bb80d32bde4dc4117406b870a05d2034c16502ea01a40d8807301020e14047406982ea01b403485d50ba202040828c2480d316bc080806b01120594047838500d20202054c6270b5e06cc2ec85d30bae02a408b8c25015e020208bc0a90d6a045c07d816b069a310208bc627022e02bc09441178e1e1ad4382812b2cf60d3446c8c61111238ea054c0f1018e023c07585df06ba02a4b3d40c982661fd2054c8df107202a2057c0af02ed02a697f8176813b138c0af81db2135015608181870e0a1afc079808702ae0154048891f013a068caa4811b0b62223202ac0870106055c08c80a9249e032448d82170126176435f80551ca503263338e8b2b061622054c8150126176435f80f30232021c9439549057e06e404e8b59022e394c04880559f2e0bcca7282fa80970154349804b04b204cc3688e5e80ab034434980ff00aa04cc3688f5b0b9e1dac12b857901b501560c3869304ae) (ReplayFast.packedGroup 6 0x1c540054069804643b2032c0231529018e0118a9880c3008c63f405f8046318202ec023189d016e0118c5280b3008c63d40558046079a028c02313fd013e0118c828097008c4fd4049804631da022c023190100fe347800a8077008c5c640398d22002a015c7350015007e0118c72803b1ccc0054013803a29aa004c03f0012004c08585f7004e00ac00f83970c15007e00580230086004c0159207242e019c05b810b004a072c63080cf003e08fc11c8715035a081a00fc00124fe006c179801e8057008c01283410071007e02283828027004c021800b00020bcc80c80250096006a004c00b007e010c01285f7004e006c0278553002638bc7a08009203200ac01d8413003e42aa01dc1d12175007e28a801e805700ec024401f8046318401289eb13a228741a6863d033d00260058023240e3bb471785f7123601ec12884cf1fd2012481f80b7016a02e483b85db13d6073c00490bb138a2a3401584410d1e007c066811113f5013e01c800b0046006c01285f7004e2e042bb800b004600941a09207003617dc7a9810f0eb207a409b804f0bbe1d7c0d990db0db20632027c0230016009400d92070bee0d047a9810f0eb207a409b8b030e1e181c43d90f10ec21b0c19d8437030618d403d82f88027008c0128012808f008c6a8403f807e011a01cc0230072002a023c0230016011c01cc02500020dac01c404d8aee002a023c0230016006c023800105e60bb40128b71010a2e041a0857f1ca23d4c08787591bfe174c7bb8fa30079011e011800b004a011c5b894ef047e08f405b91e8808f002c0118359004a011486c857f16e101160058023004a000439a868f203e411c121907f086e0384995806c807f008c00d8025008a011c01f834100160004179802500864064025d27f242e41dc05b82432176012c81f403f80020bcc085801b004a050c944800b007e3f1405b80e11fae090c7fa8fcb00971a3c11f40478046002c02281270aa6006c012836b008e012c01d8b710e2e56ac21b82971aaa06ac01e404b80460dac1a08f4101da012cb5e90aa8097145408a816f00fd011e011836b008e04d41a08fe51e82481c0658eec808f05040a18f1e808b008c00d80472512010c01282c922663e0c7888045170214547c5404780860094000804705e6008c005960324fe485c7c18f6b1eea02dc5b8824329de08fc7b840478aa6002c011920700860094023804916e23ddcb04861b0c2a37fc2cd82370eb101260188fe4808f008c90383411f063f947a08d671d3606144d64043804600941b5403fa42e3c7a01ec0232266037c48d806e807700ec7c18025059100ee0a081431e824a247f24039a16e1cd485d403583a6025467a401d803a009c2db8034803b007467c80378016002400d402580160ccc000401d804a33d4011800b003a0ccc3828c611766288c0df81c30d5e340201ac00b004615d438b8767035e06b40da80e6804b008c0058c61038a1c1431c800106662ecc0e1935f1a010046a1c94a28003002c00080c100220024a5a868f22c6083c01a8025148228f40de8a42806b002c00080c1296a1a3c00e8d25001600040609163041e002400e80111a4e06f468f40258016009400080c1296a1a3c0029163041e0024008855919fe33e40de8d00804b002c00080c10aee00448469163004622cc12840018016006c2bb800b000238441b540018002009401a823f001600441cf908f26b238449bd4001806a004400d8001003a1b448488151001615dca5a80110086232c48d8ca6806b002c00d80110d1e423a000c01b00160a8c1b5800b0cb61b44a5a8025047e000400884372b75009600d800b004a52d4347803d005b2904015c23113b100a6011836a804b002c151801d2b160dac01b801180160a8c00840238546002a008c00b00220304185800b00220b8c1ac871906520c9c00591d30046030400e80051c1e15dc09c813b22c61d443a587531e2647440fd91c328f2525c062804d22ee395403c828d26ca05fc0d3402380164a6c0604011803600745b88023000a2e04008800b0d1e2c0c6c08577004a447c21b8e42804b002c3478b031b0215dc808804300161a3c8af843700b61b6c7214023a96a002a010c00b0ece036a00ed2670015006e17d800b24b2030412b836b1a7a2cbc958806100c614a491d9691000a1c5c00e80b7016a056c17c86ff14fa586400d8ea52aba265c529803103a63fac39a8fe680370d045c0875915ea043c115401784a2058a007c00b0aee1a3c9df400d85e60a42005c005001600340528351010d0036011800b04ae1d1c01c8119006a021c1a780a10226047c048800f01a2003459483070056061c01280172bb6577c107810b0132431428f4017810e01f416d8361002e533420786330e36140c20b801b087a421c51f920f0631006ea1195f90579003601181190072002c3a38087069e02840898091001e03441988177013201f416d83610e2200342ef818b07360c5c110916f0392132c1e683bf045208b407c400d8046002c12b8087069e02840898091066201f4388836105b6026408c80390e8e003c068811f006a00340158021033200940c38d6b1bee05d43fd88d9299a0c148c48417024e176c2aa400d8046002c12b8087069e0284089809102ee0cc403e81ad03661c441b082db0132046401c8747001e))) (q (ReplayFast.packedGroup 6 0x4001801e800b0024000c01b0056000c0008005004a00345e34005803600040128077000e111c00580110ba206bc006800509de2764012800d000a00a4313800f021e063a007c025001a29d2005c01b00ee001c22384370ba60224016863500790006001801b004a481c000800b00ee001c2238441086e019c021809321663bbc01990ac8017000c69240018006349400d8007086e111c0008553240e278c31a801305f2094448d80b7016a008c6be861b001e005c2ed800b1481004e012960300420104988874f0ba600ba008c03101be0222001c01b000e10dc01280270022004c01a803f00061c3c3b088db11be210c41c865f25fe00ea01fc01b000e004c01f80450036001c21b8035007e009400892ff10f643c46ce8bd28027006c003803f0026290201ac01b0bb6177c0d6807c8027004c0284027805200dc02c801b0056003401a4011803600ac01380090396005c012800900061c3ca788009001a004201cc02b0035006601b80490ba606bc03184ef021e17bc030400b806e16cc0128707008e002c2e8801914b600e497b8c511795011e3838025006e2f4c1af8aeb19ba38644364039803601dc05d8bd2806b00dc6954029806e00945e74027804a0024014800d004d004e012800d13b100160028012801f003c0ef4031801e0272017c005243100b60078fa28057003c03f4029800a287a013c00513a1005e0028cfe802300145b6400f80e6001a006c00304620d7c9f08bc111b61b9c87e4007800e003402180251ace024490396030592061475289ac801b001c012800d2c0a02440148011240e01ec144800e802300948eb400f814641ea006c01b001e0094003802d004a00a400380912085001e021800d004e043c012810b000e025404380170136006c0268010802f1d4c03c801a8023001401280110216005c0158074802f042c379812f05f1001e0438005000e0034013810f0216005c01a855900f20194015d2070141005e006810b240e006c0188079009a028402a8fe6800f001c006810b240e006c043802a800f005c0068027021e009453a835f00522a24034819b250e519c97b8aeb102e205436185db000e021c431838121e22b8404c95472b463f540a481ad038202948d84017801a009c087802514ea0d7c38882bf151201a416d80870132005c1139130802f009402a80991fd6473400b4027800a017c0128bb306be00a46088031000a017c1af871129e2000c0138cfe8057028403c4027800e3faa00ec04d003500360128029001a00c47a292891fd500365bc800c802b016c35a8058801b02b401d4009800a017a001c0030d8a00945ea400380061b14027400380060d4c1af82c506f220643f182310491000e3628003069a30ca001c6c516c2002400186c50cb6003435f8cdf070a00145ed400d84620d7c17e865b014e00a48214009800606943628b61043e1af40178ade8007000c01c801a80070694313835f0e1e08c4001805300ae597a001c01504620d7c0048301024e1c14313801d05b60b7c16e8231001a0d7c36586cd0e1e00140138661112a227444d880f1086215440f881311ba0de41bd8d9d058e06e40cb80fd0bb603a409f814303961f6c2f381a9243a000c67a814703b1009e0938001001a0ffc2a7854d0bb606b453292f71b3a064c07e82c711b2236c0df80dd10ce1f8c123920d042a44b4735859680131c143138015003a0b7c16e8231000200341af86cb0d9a1c3c3fd87ff0f121ff4444880f11c22064b548d9d06f20dec1ff85db058e065c0028547035a06a4b3d80030012111c0eb8109042a0754321401d8e1e22c43fd9166802b0004006835f0e1e13b4374823122ce08843ff85db101e13dcb544011812202042ac809e800301bc000400d80560002003c007007e48ea003c001000e007403c923a800f0004008806b00ea01c43a880550152001c0c0800c800f0094035807500e202ac00880ef047202a402a808d002a02143a886d7000e1a0c46482f90ef205f47444011800a004200ac07100aa1d4c05840118022017c035807500e20054012804700a200ec2ac80ad217d00460358075247601c402a808d011602ac0728025008e009c0dc808f017a00440608afa80230d4c0088cf8811f01ac03a923b00e2015400a8025004e06e404b80ab01ca0d4c023808f0ab2028c06089b0811f0d4c1a680b9011e41e204bc06b00ea01c4046808b012e5174383957710ed025e38382c506fa05b440b408b80021d4c3a5875100d6022c31680b3012e444417980af19c90056035807500e2009401381b919ea1c1c05f8bc716aa01ac03a8071002a52e2060c35f20f502fe035807500e2007a05ec2c5168d02ee03880d681730b1458a40b38072124a058c5870135011e8e68046815f041c8bc407380e60002033c0050011008e01180668033008c00c40ad8046101a055c0232b1502a60118a66814b008c539400b9492002a051c0231389028601181e8813f008c5b8409d80462fe204dc0231e69026601182a8812b008c3ac409380462c0a048c0230681023e0118af4811b008cb42408bac0e002a044d6090015021ead5800a810b008c96b4083a9da002a040c023170101fea5f800a80fb4f1c00540798676002a03bc57f001501d639b800a80e71cc400540718ece002a037c72f001501b638b800a80d7) (q (ReplayFast.packedGroup 1 0x224005805d0032012a005c01b006e001c0368003003a000401280130c6a0be448d8083002a083c3f082310075001e00384370035002609680068007) (ReplayFast.packedGroup 0 0x13806d000e006c004801d0072000c0028001002618d417c891b0106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35714 : (runProg 6 (evenMask 217) (s35714,get4 s35714 0) p35714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7503,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4839 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,(R (R Z5538 u93 93) u117 117),Z1768,Z1768⟩,⟨Z2463,Z6484,Z2463,Z2463⟩⟩,⟨⟨Z269,Z3762,(R Z7725 u52 52),Z269⟩,⟨Z1109,(R Z4972 u93 93),Z1109,Z1109⟩,⟨Z1954,(R (R Z5644 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2660,Z6900,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),Z4203,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R (R Z5219 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7023,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1638,Z5433,Z1638,Z1638⟩,⟨(R Z2294 u76 76),Z6176,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3327,Z7258,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7559 u52 52),(R u65 Z23 65)⟩,⟨Z909,(R (R Z4864 u76 76) u117 117),Z909,Z909⟩,⟨Z1823,(R Z5566 u93 93),Z1823,Z1823⟩,⟨Z2505,(R Z6549 u28 28),Z2505,Z2505⟩⟩,⟨⟨(R u7 Z305 7),Z3803,(R (R Z7761 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z4991,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5681,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z6931,Z2735,Z2735⟩⟩,⟨⟨(R u90 Z485 90),Z4328,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1386,Z5241,Z1386,Z1386⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨Z3071,Z7078,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),(R Z4740 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5457,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,⟨Z3388,(R Z7297 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3666,Z7601,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u67 67),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u68 Z1860 68),(R Z5594 u117 117),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2582 u52 52),Z6644,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R Z7794 u52 52),(R u71 Z330 71)⟩,⟨Z1184,Z5010,Z1184,Z1184⟩,⟨(R u71 Z2022 71),Z5726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6969 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z550,(R (R (R Z4409 u56 56) u93 93) u120 120),Z550,Z550⟩,⟨Z1464,Z5269,Z1464,Z1464⟩,⟨(R u107 Z2232 107),Z5910,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3189 62),Z7140,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z771,(R Z4779 u76 76),Z771,Z771⟩,⟨Z1720,Z5488,Z1720,Z1720⟩,⟨(R u62 Z2367 62),Z6328,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,(R Z7393 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3727,Z7674,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4935,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1902,(R (R Z5614 u56 56) u120 120),Z1902,Z1902⟩,⟨(R Z2637 u52 52),Z6884,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3886,(R Z7851 u52 52),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5039 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2074,(R Z5748 u117 117),Z2074,Z2074⟩,⟨(R u57 Z2940 57),(R Z6990 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4491,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 Z1566 63),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2259,Z6080,Z2259,Z2259⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7179,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z804,(R (R Z4816 u76 76) u93 93),Z804,Z804⟩,⟨Z1749,(R Z5513 u93 93),Z1749,Z1749⟩,⟨(R u63 Z2409 63),Z6416,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3509,(R (R Z7451 u28 28) u52 52),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7513,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5544 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2477 u64 64),Z6497,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z288,Z3776,(R Z7734 u28 28),Z288⟩,⟨(R Z1123 u94 94),(R (R (R Z4976 u56 56) u93 93) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1960,Z5653,Z1960,Z1960⟩,⟨Z2665,Z6912,Z2665,Z2665⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨(R Z1366 u28 28),(R Z5225 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2128 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7032 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4684 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨Z2308,(R Z6196 u28 28),Z2308,Z2308⟩,⟨Z3339,Z7266,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),(R Z4877 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1846,(R (R Z5573 u93 93) u117 117),Z1846,Z1846⟩,⟨(R u57 Z2512 57),Z6576,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3824,Z7769,(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z4996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2744 u61 61),Z6941,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z496,Z4343,Z496,Z496⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨(R Z2185 u122 122),(R (R Z5850 u56 56) u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7086,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4745 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5465,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2345,Z6276,Z2345,Z2345⟩,⟨Z3415,(R Z7305 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R Z7625 u52 52),(R u65 Z67 65)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),Z4922,(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨(R u68 Z1864 68),Z5600,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2590,Z6660,Z2590,Z2590⟩⟩,⟨⟨Z334,Z3874,(R Z7821 u52 52),Z334⟩,⟨(R Z1206 u56 56),Z5016,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2031,Z5732,Z2031,Z2031⟩,⟨(R u63 Z2840 63),Z6974,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z599,Z4431,Z599,Z599⟩,⟨(R Z1472 u61 61),Z5275,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2237 107),Z5950,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7147,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z776,(R (R Z4799 u76 76) u93 93),Z776,Z776⟩,⟨Z1728,Z5492,Z1728,Z1728⟩,⟨(R u126 Z2380 126),Z6348,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,(R Z7413 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R Z7688 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4955,Z1077,Z1077⟩,⟨(R Z1922 u117 117),(R Z5628 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2644,Z6888,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3995 u76 76) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5047 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),(R Z5764 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,Z4528,Z654,Z654⟩,⟨(R Z1600 u93 93),(R Z5419 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2264 u43 43),Z6100,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3303 126),Z7206,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1753,(R (R Z5517 u93 93) u117 117),Z1753,Z1753⟩,⟨(R u107 Z2428 107),Z6436,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,Z7458,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R Z7527 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z868 20),(R Z4853 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u107 Z1796 107),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2485,Z6512,Z2485,Z2485⟩⟩,⟨⟨Z292,Z3783,(R Z7740 u28 28),Z292⟩,⟨(R Z1128 u94 94),Z4981,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1972,(R Z5659 u117 117),Z1972,Z1972⟩,⟨Z2706,Z6920,Z2706,Z2706⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4243 u56 56) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1373,(R Z5230 u93 93),Z1373,Z1373⟩,⟨Z2145,(R (R Z5825 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7048,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4716 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u94 94),Z5443,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2318 u61 61),Z6216,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,Z7278,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7592 u28 28),Z35⟩,⟨(R u20 Z926 20),(R Z4884 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u68 Z1851 68),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,Z7777,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z5709,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2780 62),Z6953,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4371 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u90 Z1421 90),(R (R Z5255 u56 56) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2219 107),(R (R Z5860 u56 56) u120 120),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3115,Z7112,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z746 71),(R Z4769 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5469 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2351 62),Z6296,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z7333 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R Z7641 u52 52),(R u65 Z71 65)⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨Z1885,(R Z5604 u117 117),Z1885,Z1885⟩,⟨(R Z2607 u122 122),Z6676,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z3878,(R Z7828 u52 52),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5029,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6978,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z621,(R (R Z4459 u56 56) u120 120),Z621,Z621⟩,⟨(R u62 Z1510 62),Z5292,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2241 107),Z6044,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3201 126),Z7159,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z782,(R Z4803 u76 76),Z782,Z782⟩,⟨Z1734,(R Z5499 u117 117),Z1734,Z1734⟩,⟨(R u126 Z2388 126),Z6368,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7431,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3752,(R Z7696 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨Z1928,(R Z5634 u117 117),Z1928,Z1928⟩,⟨Z2649,Z6892,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z398 1),Z4069,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1322 90),(R (R Z5054 u56 56) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2093 57),Z5769,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z7007 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z667,Z4548,Z667,Z667⟩,⟨(R Z1604 u127 127),(R Z5424 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2271 107),Z6116,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3318,Z7222,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),(R Z4827 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5524 u93 93),Z1758,Z1758⟩,⟨(R u107 Z2438 107),Z6452,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3525,Z7475,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7534,(R u1 Z18 1)⟩,⟨Z897,(R Z4860 u76 76),Z897,Z897⟩,⟨(R Z1814 u67 67),(R Z5561 u93 93),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2501,Z6532,Z2501,Z2501⟩⟩,⟨⟨Z296,Z3789,(R (R Z7752 u28 28) u52 52),Z296⟩,⟨(R u7 Z1137 7),Z4986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1976,Z5666,Z1976,Z1976⟩,⟨(R (R Z2718 u84 84) u120 120),Z6926,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4315 u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1378,Z5235,Z1378,Z1378⟩,⟨Z2159,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2159,Z2159⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4736 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5450 u117 117),Z1659,Z1659⟩,⟨Z2323,Z6240,Z2323,Z2323⟩,⟨Z3382,(R Z7288 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4889 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1855,Z5587,Z1855,Z1855⟩,⟨Z2560,Z6608,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z322 71),Z3860,Z7788,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z5713 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),Z6962,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4392 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1450,Z5263,Z1450,Z1450⟩,⟨(R u107 Z2225 107),Z5878,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3119 u122 122),(R Z7132 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z758,(R Z4773 u76 76),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2360 62),(R Z6312 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,(R Z7357 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3713,Z7657,(R u68 Z180 68)⟩,⟨Z1047,Z4931,Z1047,Z1047⟩,⟨Z1895,Z5610,Z1895,Z1895⟩,⟨(R Z2612 u122 122),(R Z6696 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R Z7844 u52 52),(R u71 Z362 71)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨Z2057,Z5741,Z2057,Z2057⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6982 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z632,Z4471,Z632,Z632⟩,⟨Z1553,(R Z5299 u117 117),Z1553,Z1553⟩,⟨Z2255,Z6060,Z2255,Z2255⟩,⟨(R u63 Z3228 63),Z7169,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z788,(R (R (R Z4810 u56 56) u76 76) u120 120),Z788,Z788⟩,⟨Z1740,(R (R Z5506 u56 56) u120 120),Z1740,Z1740⟩,⟨(R u126 Z2394 126),Z6400,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,(R Z7442 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3757,Z7701,Z247⟩,⟨Z1103,(R Z4967 u93 93),Z1103,Z1103⟩,⟨Z1948,(R Z5639 u117 117),Z1948,Z1948⟩,⟨Z2656,Z6896,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z4116,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5211,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5776 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),Z7017,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z678,Z4624,Z678,Z678⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2279,Z6136,Z2279,Z2279⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z830 1),(R Z4832 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1762,(R Z5534 u93 93),Z1762,Z1762⟩,⟨Z2455,Z6468,Z2455,Z2455⟩,⟨Z3572,Z7485,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7508,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4842 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2467,Z6492,Z2467,Z2467⟩⟩,⟨⟨Z270,Z3763,(R Z7728 u52 52),Z270⟩,⟨Z1112,(R Z4973 u93 93),Z1112,Z1112⟩,⟨Z1956,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1956,Z1956⟩,⟨Z2661,Z6908,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5222 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5786 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7024,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z693,(R (R Z4663 u56 56) u120 120),Z693,Z693⟩,⟨Z1639,Z5435,Z1639,Z1639⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨Z3328,Z7260,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨(R u90 Z910 90),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1829,(R (R Z5568 u93 93) u117 117),Z1829,Z1829⟩,⟨Z2506,(R Z6552 u28 28),Z2506,Z2506⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R (R Z7764 u28 28) u52 52),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z4992,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R (R Z5684 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2738,(R Z6936 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u90 Z486 90),Z4331,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1387,(R Z5243 u117 117),Z1387,Z1387⟩,⟨Z2177,(R Z5843 u117 117),Z2177,Z2177⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7080 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4741 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5458,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨Z3390,Z7298,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3670,(R Z7603 u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z971 20),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1861,(R (R Z5595 u56 56) u120 120),Z1861,Z1861⟩,⟨(R Z2584 u52 52),(R Z6648 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3866,Z7804,(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),Z5013,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2023 71),(R Z5728 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6971,Z2825,Z2825⟩⟩,⟨⟨Z553,(R (R (R Z4411 u56 56) u93 93) u120 120),Z553,Z553⟩,⟨(R Z1469 u61 61),Z5270,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u107 Z2233 107),Z5918,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),Z7141,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z773,(R (R Z4780 u76 76) u117 117),Z773,Z773⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨(R u62 Z2368 62),Z6332,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,Z7394,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3732,(R Z7680 u52 52),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4952 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1919,Z5615,Z1919,Z1919⟩,⟨Z2640,Z6885,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3898,(R Z7852 u52 52),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5040,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2077 u120 120),(R (R Z5750 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2941 57),(R Z6992 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4501 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1574,(R Z5308 u117 117),Z1574,Z1574⟩,⟨Z2260,Z6084,Z2260,Z2260⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7186 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4818 u76 76) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1750,(R Z5514 u93 93),Z1750,Z1750⟩,⟨(R u63 Z2411 63),Z6424,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3510,Z7455,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7518,(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R Z4847 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5545 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2480 u64 64),Z6500,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z289,Z3778,(R Z7736 u28 28),Z289⟩,⟨(R Z1124 u94 94),(R Z4977 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1963,Z5655,Z1963,Z1963⟩,⟨Z2694,(R Z6915 u52 52),Z2694,Z2694⟩⟩,⟨⟨Z440,Z4227,Z440,Z440⟩,⟨Z1369,(R Z5227 u93 93),Z1369,Z1369⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z7033,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4699 u56 56) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1651,(R Z5439 u117 117),Z1651,Z1651⟩,⟨Z2310,Z6200,Z2310,Z2310⟩,⟨Z3341,Z7267,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7589 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z921 20),(R (R Z4879 u76 76) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1847,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1847,Z1847⟩,⟨(R u57 Z2518 57),Z6577,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z311 7),Z3825,Z7771,(R u7 Z311 7)⟩,⟨(R u71 Z1161 71),Z4997,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2745 u61 61),Z6942,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z499,(R Z4356 u117 117),Z499,Z499⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨(R Z2186 u122 122),(R (R Z5854 u56 56) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3102,(R Z7097 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4747 u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5466,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R Z7633 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z4923 u93 93),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1865,Z5601,Z1865,Z1865⟩,⟨Z2596,Z6664,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),Z3875,Z7822,(R u7 Z336 7)⟩,⟨Z1210,(R Z5017 u117 117),Z1210,Z1210⟩,⟨Z2032,Z5733,Z2032,Z2032⟩,⟨(R u63 Z2842 63),Z6975,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z609,Z4439,Z609,Z609⟩,⟨(R Z1473 u61 61),Z5286,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2238 107),Z6032,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3195 126),Z7153,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z777,(R Z4800 u76 76),Z777,Z777⟩,⟨Z1729,Z5494,Z1729,Z1729⟩,⟨(R u126 Z2382 126),Z6352,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,Z7418,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4956,Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R (R Z5629 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2645,Z6889,Z2645,Z2645⟩⟩,⟨⟨Z387,(R Z3997 u76 76),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5048 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),(R (R Z5765 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7003,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z656,(R (R Z4541 u56 56) u120 120),Z656,Z656⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5420 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2268,Z6104,Z2268,Z2268⟩,⟨(R u126 Z3306 126),Z7210,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1754,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1754,Z1754⟩,⟨Z2429,Z6440,Z2429,Z2429⟩,⟨Z3521,(R Z7459 u52 52),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R (R Z7529 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R (R Z4855 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1797,(R Z5549 u93 93),Z1797,Z1797⟩,⟨Z2487,Z6516,Z2487,Z2487⟩⟩,⟨⟨Z293,Z3784,(R Z7742 u28 28),Z293⟩,⟨Z1129,Z4983,Z1129,Z1129⟩,⟨Z1973,(R (R Z5660 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R Z2714 u84 84) u120 120),Z6921,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z462,(R (R Z4244 u56 56) u120 120),Z462,Z462⟩,⟨Z1375,(R (R Z5231 u93 93) u117 117),Z1375,Z1375⟩,⟨Z2147,Z5826,Z2147,Z2147⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4723 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u94 94),Z5444,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2319 u61 61),Z6224,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3376,Z7279,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7593 u28 28),(R u1 Z40 1)⟩,⟨Z943,(R (R Z4885 u76 76) u117 117),Z943,Z943⟩,⟨Z1852,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1852,Z1852⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3854,Z7778,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5710,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2781 62),Z6955,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4372 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u90 Z1424 90),Z5260,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2220 107),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3116,Z7119,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4770 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R Z5470 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2354 62),Z6300,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z7334,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3706,(R Z7647 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z4927,Z1041,Z1041⟩,⟨Z1888,(R (R Z5605 u56 56) u120 120),Z1888,Z1888⟩,⟨(R Z2608 u122 122),Z6680,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z3879,(R Z7832 u52 52),(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5030,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2053 u56 56),Z5738,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6979,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z623,(R (R Z4460 u56 56) u120 120),Z623,Z623⟩,⟨(R u62 Z1515 62),(R Z5294 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2242,Z6048,Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z7163,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z783,(R Z4805 u76 76),Z783,Z783⟩,⟨Z1735,(R (R Z5500 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u126 Z2390 126),Z6372,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z7434 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,Z7697,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,(R Z4962 u117 117),Z1100,Z1100⟩,⟨Z1929,(R (R Z5635 u56 56) u120 120),Z1929,Z1929⟩,⟨Z2651,Z6893,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z404 1),Z4080,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u90 Z1328 90),(R Z5208 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2100 57),(R Z5770 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2957 121),Z7010,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z673,(R Z4576 u117 117),Z673,Z673⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5425 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u107 Z2273 107),Z6120,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,Z7239,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z819 1),(R Z4828 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1759,(R Z5525 u93 93),Z1759,Z1759⟩,⟨(R u107 Z2440 107),(R Z6456 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3528,(R Z7477 u52 52),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7535,(R u65 Z20 65)⟩,⟨(R u90 Z899 90),(R Z4861 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1818,(R (R Z5562 u93 93) u117 117),Z1818,Z1818⟩,⟨Z2502,(R Z6533 u28 28),Z2502,Z2502⟩⟩,⟨⟨Z298,Z3791,(R Z7754 u28 28),Z298⟩,⟨(R u7 Z1139 7),(R Z4987 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z5668 u117 117),Z1977,Z1977⟩,⟨Z2722,Z6927,Z2722,Z2722⟩⟩,⟨⟨(R u90 Z472 90),(R Z4316 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1379,Z5236,Z1379,Z1379⟩,⟨Z2160,(R Z5833 u117 117),Z2160,Z2160⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4737 u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R Z5451 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2325,Z6244,Z2325,Z2325⟩,⟨Z3384,Z7289,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7597,(R u1 Z44 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4890 u76 76) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1857 68),Z5588,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2566,Z6628,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R Z7789 u52 52),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5007,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R (R Z5714 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z6963,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4393 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1455,(R Z5264 u117 117),Z1455,Z1455⟩,⟨(R u107 Z2226 107),Z5894,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3120 u122 122),Z7137,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z759,(R Z4774 u76 76),Z759,Z759⟩,⟨Z1706,Z5483,Z1706,Z1706⟩,⟨(R u62 Z2362 62),Z6313,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,Z7364,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3715,(R Z7658 u52 52),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1049,Z4932,Z1049,Z1049⟩,⟨Z1897,Z5611,Z1897,Z1897⟩,⟨Z2613,Z6700,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3883,Z7845,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5036,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R Z5743 u117 117),Z2061,Z2061⟩,⟨(R (R Z2877 u117 117) u127 127),Z6983,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z646 u93 93),Z4473,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1554,(R (R Z5300 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2256,(R Z6064 u28 28),Z2256,Z2256⟩,⟨(R u63 Z3229 63),(R Z7172 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z798,(R Z4811 u76 76),Z798,Z798⟩,⟨Z1741,(R Z5509 u93 93),Z1741,Z1741⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3501,(R Z7444 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z259,Z3758,(R Z7703 u52 52),Z259⟩,⟨Z1105,(R Z4968 u93 93),Z1105,Z1105⟩,⟨Z1951,(R (R Z5640 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2657,Z6897,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z4195,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5212,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z7018,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z679,(R Z4636 u117 117),Z679,Z679⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5429 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2280,Z6160,Z2280,Z2280⟩,⟨Z3323,(R Z7252 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),(R Z4833 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5535 u93 93),Z1763,Z1763⟩,⟨Z2458,Z6472,Z2458,Z2458⟩,⟨Z3574,(R Z7488 u52 52),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7510 u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4843 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5540 u93 93),Z1788,Z1788⟩,⟨Z2472,(R Z6493 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z271,Z3764,(R Z7732 u52 52),Z271⟩,⟨Z1114,(R Z4974 u93 93),Z1114,Z1114⟩,⟨Z1957,(R Z5648 u117 117),Z1957,Z1957⟩,⟨Z2663,Z6909,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z430 65),Z4221,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5223 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5817,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7026,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4681 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1640,Z5436,Z1640,Z1640⟩,⟨Z2302,Z6188,Z2302,Z2302⟩,⟨Z3333,Z7261,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z4866 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z3806,(R Z7765 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z4994,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2740 u61 61),Z6937,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z488 u76 76),Z4339,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1388,(R (R Z5244 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2180,(R (R Z5844 u56 56) u120 120),Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7083,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4743 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),(R Z5460 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2342,Z6268,Z2342,Z2342⟩,⟨Z3412,Z7302,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7621 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4899 u76 76) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u68 Z1862 68),Z5596,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,Z6652,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z332 71),Z3868,Z7808,(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),Z5014,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2024,(R (R Z5729 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u63 Z2836 63),(R Z6972 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z559,(R Z4416 u93 93),Z559,Z559⟩,⟨(R Z1470 u61 61),Z5272,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u107 Z2235 107),Z5930,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3192 62),(R Z7143 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z774,(R (R (R Z4781 u56 56) u76 76) u120 120),Z774,Z774⟩,⟨Z1724,(R Z5490 u117 117),Z1724,Z1724⟩,⟨Z2370,Z6340,Z2370,Z2370⟩,⟨Z3446,Z7406,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3733,(R Z7683 u52 52),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4953,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1920 u117 117),Z5625,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2642,Z6886,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z368 71),(R Z3983 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5043 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2078,Z5761,Z2078,Z2078⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z652,(R (R Z4503 u56 56) u120 120),Z652,Z652⟩,⟨Z1584,(R (R Z5310 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2261,Z6088,Z2261,Z2261⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7193,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4819 u76 76) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1751,(R Z5515 u93 93),Z1751,Z1751⟩,⟨(R u63 Z2415 63),Z6428,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3512,Z7456,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7520 u52 52),(R u1 Z12 1)⟩,⟨Z859,(R Z4851 u76 76),Z859,Z859⟩,⟨(R u107 Z1793 107),(R Z5546 u93 93),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2482,Z6504,Z2482,Z2482⟩⟩,⟨⟨Z290,Z3780,(R Z7737 u28 28),Z290⟩,⟨(R Z1126 u94 94),Z4979,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨Z2695,Z6918,Z2695,Z2695⟩⟩,⟨⟨Z444,(R Z4240 u117 117),Z444,Z444⟩,⟨Z1370,(R Z5228 u93 93),Z1370,Z1370⟩,⟨Z2138,Z5823,Z2138,Z2138⟩,⟨(R u57 Z3022 57),(R Z7036 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1652,(R (R Z5440 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2313,Z6208,Z2313,Z2313⟩,⟨Z3372,(R Z7270 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z7590 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u68 Z1848 68),(R Z5575 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3830,Z7772,(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z4998 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,(R Z6944 u52 52),Z2772,Z2772⟩⟩,⟨⟨Z514,(R (R Z4359 u56 56) u120 120),Z514,Z514⟩,⟨Z1392,Z5251,Z1392,Z1392⟩,⟨(R Z2187 u122 122),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3104,Z7098,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5467,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2347,(R Z6288 u52 52),Z2347,Z2347⟩,⟨Z3420,(R Z7322 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,Z7634,(R u65 Z69 65)⟩,⟨Z1023,Z4924,Z1023,Z1023⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨Z2602,(R Z6668 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z337 7),Z3876,Z7823,(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5018 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2041,(R Z5734 u117 117),Z2041,Z2041⟩,⟨(R u63 Z2843 63),Z6976,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z615,Z4443,Z615,Z615⟩,⟨(R u62 Z1504 62),(R Z5288 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2239 107),Z6036,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3197 126),(R Z7156 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z779,(R Z4801 u76 76),Z779,Z779⟩,⟨Z1730,(R Z5495 u117 117),Z1730,Z1730⟩,⟨(R u126 Z2384 126),Z6356,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,(R Z7421 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3742,(R Z7693 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4958,Z1082,Z1082⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨Z2646,Z6890,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z389 1),(R Z4021 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1316 90),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z7004,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z657,(R (R Z4543 u56 56) u120 120),Z657,Z657⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5421 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u107 Z2269 107),Z6108,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7217 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z811,(R (R Z4824 u76 76) u93 93),Z811,Z811⟩,⟨Z1755,(R Z5519 u93 93),Z1755,Z1755⟩,⟨(R u107 Z2432 107),(R Z6444 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3522,Z7460,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7531,(R u1 Z16 1)⟩,⟨(R u20 Z880 20),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u107 Z1799 107),(R Z5559 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2488,Z6520,Z2488,Z2488⟩⟩,⟨⟨Z294,Z3786,(R Z7747 u28 28),Z294⟩,⟨(R u7 Z1132 7),Z4984,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1974,Z5664,Z1974,Z1974⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6922 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z464 u26 26),Z4248,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1376,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1376,Z1376⟩,⟨Z2151,(R Z5828 u117 117),Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z7059,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4724 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u94 94),Z5447,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2320 u61 61),Z6232,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,(R Z7281 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨Z958,(R (R (R Z4886 u56 56) u76 76) u120 120),Z958,Z958⟩,⟨(R u68 Z1853 68),(R (R Z5582 u93 93) u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2548 121),(R Z6596 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R Z7780 u52 52),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5004,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5711,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2789 62),(R Z6957 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4380 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u90 Z1433 90),Z5261,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2222 107),(R (R Z5866 u56 56) u120 120),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3117,(R Z7126 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z749 71),(R Z4771 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5471,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2356 62),Z6304,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R Z7648 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1893,Z5606,Z1893,Z1893⟩,⟨(R Z2610 u122 122),(R Z6684 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R Z7838 u52 52),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5032 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2054 u56 56),(R Z5739 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6980 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z625,Z4464,Z625,Z625⟩,⟨(R u62 Z1516 62),(R (R Z5295 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R Z7165 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z784,(R Z4807 u76 76),Z784,Z784⟩,⟨Z1738,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1738,Z1738⟩,⟨(R u126 Z2391 126),Z6380,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7435,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,Z7698,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,(R (R Z4963 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨Z2652,Z6894,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z405 1),(R Z4105 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5209,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2102 57),(R (R Z5771 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2958 121),Z7012,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z675,(R (R Z4579 u56 56) u120 120),Z675,Z675⟩,⟨Z1606,(R Z5426 u93 93),Z1606,Z1606⟩,⟨(R u107 Z2274 107),Z6128,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3320,Z7243,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z823 1),(R Z4830 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1760,Z1760⟩,⟨(R Z2451 u127 127),Z6460,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,(R Z7481 u52 52),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7537 u52 52),(R u65 Z21 65)⟩,⟨(R u90 Z907 90),(R Z4862 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1819,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1819,Z1819⟩,⟨Z2503,(R Z6536 u28 28),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z302 7),Z3792,(R (R Z7757 u28 28) u52 52),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2723,Z6928,Z2723,Z2723⟩⟩,⟨⟨(R u90 Z476 90),Z4319,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1381,Z5237,Z1381,Z1381⟩,⟨Z2161,(R (R Z5835 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z7073,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4738 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5454,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z6248,Z2332,Z2332⟩,⟨Z3385,(R Z7292 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7598,(R u1 Z45 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨Z2579,Z6632,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z325 71),Z3862,Z7791,(R u71 Z325 71)⟩,⟨Z1177,(R Z5008 u117 117),Z1177,Z1177⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z6965,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4405 u93 93) u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1459,(R (R Z5265 u56 56) u120 120),Z1459,Z1459⟩,⟨(R u107 Z2228 107),Z5898,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3121 u122 122),Z7138,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z765,(R Z4777 u76 76),Z765,Z765⟩,⟨Z1712,(R Z5484 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2364 62),Z6316,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3439,Z7366,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3725,Z7661,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1050,(R Z4933 u117 117),Z1050,Z1050⟩,⟨Z1898,Z5612,Z1898,Z1898⟩,⟨Z2632,Z6708,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z3884,(R Z7848 u52 52),(R u71 Z364 71)⟩,⟨(R u57 Z1250 57),Z5037,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2067,(R (R Z5744 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u57 Z2935 57),Z6986,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z647,Z4475,Z647,Z647⟩,⟨(R u63 Z1557 63),Z5301,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2257,Z6068,Z2257,Z2257⟩,⟨(R u63 Z3230 63),Z7173,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z799,(R (R Z4813 u76 76) u93 93),Z799,Z799⟩,⟨Z1744,(R Z5510 u93 93),Z1744,Z1744⟩,⟨Z2403,Z6408,Z2403,Z2403⟩,⟨Z3503,(R Z7448 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3759,(R Z7716 u52 52),Z267⟩,⟨Z1106,(R Z4969 u93 93),Z1106,Z1106⟩,⟨Z1952,Z5641,Z1952,Z1952⟩,⟨Z2658,Z6898,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),(R Z4197 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5779 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7020 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,(R (R Z4639 u56 56) u120 120),Z680,Z680⟩,⟨(R (R Z1632 u28 28) u64 64),Z5431,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2282,Z6168,Z2282,Z2282⟩,⟨Z3324,(R (R Z7255 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4834 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R Z5536 u93 93),Z1764,Z1764⟩,⟨Z2459,Z6476,Z2459,Z2459⟩,⟨Z3575,(R Z7491 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R Z7512 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4845 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),(R Z5543 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2475 u64 64),(R Z6496 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z287,Z3775,(R Z7733 u28 28),Z287⟩,⟨Z1121,(R (R Z4975 u93 93) u117 117),Z1121,Z1121⟩,⟨Z1959,(R (R Z5650 u56 56) u120 120),Z1959,Z1959⟩,⟨Z2664,Z6911,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5224 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5819 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7029 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4683 u56 56) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1649,Z5437,Z1649,Z1649⟩,⟨Z2304,Z6192,Z2304,Z2304⟩,⟨Z3337,(R Z7263 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7579,(R u65 Z30 65)⟩,⟨Z917,(R Z4876 u76 76),Z917,Z917⟩,⟨Z1845,(R Z5570 u93 93),Z1845,Z1845⟩,⟨(R u57 Z2509 57),(R Z6568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R (R Z7768 u28 28) u52 52),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z4995,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u61 61),Z6940,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨Z1389,Z5245,Z1389,Z1389⟩,⟨(R Z2183 u122 122),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7084,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4744 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),(R (R Z5461 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨Z3413,Z7303,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7623,(R u65 Z66 65)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R u68 Z1863 68),Z5598,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2586 u52 52),Z6656,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3873,(R Z7817 u52 52),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u20 Z1199 20),Z5015,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R u63 Z2839 63),Z6973,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4428,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1471 u61 61),(R (R Z5274 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u107 Z2236 107),Z5942,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3193 62),Z7146,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z775,(R Z4782 u76 76),Z775,Z775⟩,⟨Z1726,(R (R Z5491 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u126 Z2377 126),(R Z6344 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7409 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R Z7687 u52 52),Z194⟩,⟨Z1076,Z4954,Z1076,Z1076⟩,⟨(R Z1921 u117 117),Z5626,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2643,Z6887,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z369 71),(R Z3991 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5044 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2079 u120 120),Z5762,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z653,Z4524,Z653,Z653⟩,⟨Z1585,(R Z5418 u93 93),Z1585,Z1585⟩,⟨Z2262,Z6092,Z2262,Z2262⟩,⟨(R u126 Z3302 126),(R Z7200 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4820 u76 76) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1752,(R Z5516 u93 93),Z1752,Z1752⟩,⟨(R Z2423 u43 43),Z6432,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3515,Z7457,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R Z7522 u28 28),(R u1 Z13 1)⟩,⟨Z864,(R Z4852 u76 76),Z864,Z864⟩,⟨Z1794,(R (R Z5547 u93 93) u117 117),Z1794,Z1794⟩,⟨Z2484,Z6508,Z2484,Z2484⟩⟩,⟨⟨Z291,Z3782,(R (R Z7739 u28 28) u52 52),Z291⟩,⟨(R Z1127 u94 94),Z4980,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1971,Z5657,Z1971,Z1971⟩,⟨Z2700,Z6919,Z2700,Z2700⟩⟩,⟨⟨Z453,(R (R Z4241 u56 56) u120 120),Z453,Z453⟩,⟨Z1372,(R Z5229 u93 93),Z1372,Z1372⟩,⟨Z2141,(R Z5824 u117 117),Z2141,Z2141⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7044,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z705,(R (R (R Z4712 u56 56) u117 117) u120 120),Z705,Z705⟩,⟨(R Z1653 u94 94),Z5441,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2316 u61 61),Z6212,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3373,(R Z7276 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3644,(R Z7591 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z924 20),(R Z4883 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1850,(R (R Z5577 u93 93) u117 117),Z1850,Z1850⟩,⟨(R u121 Z2541 121),Z6581,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3833,(R Z7774 u52 52),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z4999 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2777 62),Z6950,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4369 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1393,(R Z5254 u117 117),Z1393,Z1393⟩,⟨(R Z2188 u122 122),(R Z5858 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3106,Z7107,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z745 71),(R Z4749 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5468,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,Z7639,(R u65 Z70 65)⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨Z2605,Z6672,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z338 7),Z3877,(R Z7825 u52 52),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z5019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2048,(R (R Z5735 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2848 u56 56),Z6977,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z620,(R Z4456 u117 117),Z620,Z620⟩,⟨(R u62 Z1509 62),(R (R Z5289 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2240 107),Z6040,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3198 126),Z7158,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z780,(R Z4802 u76 76),Z780,Z780⟩,⟨Z1732,(R (R Z5496 u56 56) u120 120),Z1732,Z1732⟩,⟨(R u126 Z2386 126),Z6360,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7428,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z4959,Z1088,Z1088⟩,⟨Z1925,Z5633,Z1925,Z1925⟩,⟨Z2647,(R Z6891 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1317 90),(R Z5052 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7005,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4545,Z663,Z663⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5423 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2270 107),Z6112,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,Z7218,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4826 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5522 u93 93),Z1757,Z1757⟩,⟨(R u107 Z2434 107),Z6448,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,(R Z7472 u52 52),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,Z7532,(R u1 Z17 1)⟩,⟨(R u90 Z895 90),(R Z4857 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u107 Z1805 107),(R Z5560 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2489,Z6524,Z2489,Z2489⟩⟩,⟨⟨Z295,Z3787,(R Z7750 u28 28),Z295⟩,⟨(R u7 Z1135 7),Z4985,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1975,Z5665,Z1975,Z1975⟩,⟨(R (R Z2717 u84 84) u120 120),Z6923,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4313 u93 93),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1377,(R Z5233 u93 93),Z1377,Z1377⟩,⟨Z2157,(R (R Z5829 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7063,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4734 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u94 94),Z5448,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2321 u61 61),Z6236,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,(R Z7285 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R (R Z7595 u28 28) u52 52),(R u1 Z42 1)⟩,⟨Z961,(R Z4887 u76 76),Z961,Z961⟩,⟨(R u68 Z1854 68),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2556 u117 117),Z6600,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z3859,Z7787,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z5712,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2790 62),(R Z6961 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4389 u93 93),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5262,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2224 107),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3118 u122 122),(R Z7128 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4772 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2358 62),Z6308,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,(R Z7356 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z4930,Z1046,Z1046⟩,⟨Z1894,Z5609,Z1894,Z1894⟩,⟨(R Z2611 u122 122),Z6688,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3881,(R Z7842 u52 52),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5033 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2055 u56 56),(R (R Z5740 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6981,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4469,Z629,Z629⟩,⟨(R u62 Z1520 62),Z5296,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2254,Z6056,Z2254,Z2254⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7168 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z787,(R (R Z4809 u76 76) u117 117),Z787,Z787⟩,⟨Z1739,(R Z5504 u117 117),Z1739,Z1739⟩,⟨(R u126 Z2393 126),Z6384,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,Z7439,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,Z7700,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,(R Z4966 u93 93),Z1102,Z1102⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨Z2655,Z6895,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4111 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2105 u43 43),Z5772,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2959 121),Z7016,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z676,Z4623,Z676,Z676⟩,⟨Z1614,(R (R Z5427 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u107 Z2276 107),(R Z6132 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3321,(R Z7246 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z828 1),(R Z4831 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1761,(R Z5530 u93 93),Z1761,Z1761⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3550,(R Z7484 u52 52),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7557,(R u65 Z22 65)⟩,⟨(R u90 Z908 90),(R Z4863 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1820,(R Z5564 u93 93),Z1820,Z1820⟩,⟨Z2504,(R Z6548 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R Z7760 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5670,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2731,Z6929,Z2731,Z2731⟩⟩,⟨⟨(R u90 Z483 90),Z4324,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1384,Z5240,Z1384,Z1384⟩,⟨Z2162,(R (R Z5840 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7077,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4739 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),Z5456,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2334,Z6252,Z2334,Z2334⟩,⟨Z3386,Z7295,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3665,Z7600,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4894 u76 76) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u68 Z1859 68),Z5592,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2581 u52 52),Z6636,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R Z7792 u52 52),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5009 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z5725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z6967,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z547,(R (R Z4408 u93 93) u117 117),Z547,Z547⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨(R u107 Z2230 107),Z5906,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7139,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z770,(R Z4778 u76 76),Z770,Z770⟩,⟨Z1717,(R (R Z5485 u56 56) u120 120),Z1717,Z1717⟩,⟨(R u62 Z2365 62),Z6324,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,Z7384,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3726,(R Z7671 u52 52),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1072 u117 117),(R (R Z4934 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1899,(R Z5613 u117 117),Z1899,Z1899⟩,⟨(R Z2635 u52 52),(R Z6712 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3885,(R Z7849 u52 52),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1251 57),(R Z5038 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2069,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2069,Z2069⟩,⟨(R u57 Z2939 57),Z6988,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4485,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 Z1560 63),(R (R Z5304 u56 56) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2258,Z6076,Z2258,Z2258⟩,⟨(R u63 Z3231 63),Z7176,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z800,(R (R Z4814 u76 76) u93 93),Z800,Z800⟩,⟨Z1746,(R Z5511 u93 93),Z1746,Z1746⟩,⟨(R u63 Z2404 63),(R Z6412 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3505,(R Z7449 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z268,Z3760,Z7723,Z268⟩,⟨Z1108,(R Z4971 u93 93),Z1108,Z1108⟩,⟨Z1953,(R Z5643 u117 117),Z1953,Z1953⟩,⟨Z2659,(R Z6899 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),(R Z4199 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R (R Z5780 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7022,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z683,(R (R Z4640 u56 56) u120 120),Z683,Z683⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨Z2285,Z6172,Z2285,Z2285⟩,⟨Z3326,Z7257,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5537 u93 93),Z1765,Z1765⟩,⟨Z2461,Z6480,Z2461,Z2461⟩,⟨Z3577,Z7492,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35714 ok35714)
