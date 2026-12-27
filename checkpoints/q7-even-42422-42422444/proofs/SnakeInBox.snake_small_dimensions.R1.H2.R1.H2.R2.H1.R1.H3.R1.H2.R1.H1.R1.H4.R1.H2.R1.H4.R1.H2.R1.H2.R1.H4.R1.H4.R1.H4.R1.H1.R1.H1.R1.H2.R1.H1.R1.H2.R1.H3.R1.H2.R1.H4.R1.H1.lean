import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s37617 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879282806915083) (lf 909815092638990368) (lf 90117)) (node (lf 57727112241189) (lf 1117009263874179112) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726246480931749908) (lf 1130522262853320712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 761917) (lf 7453340364479616499720) (lf 761917) (lf 761917))) (node (node (lf 79791760605869320014209030) (lf 126452897726536) (lf 972878685991010346) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 981884780365168694) (lf 1466419) (lf 1466419)) (node (lf 12765570287955625001034) (lf 1130493677161185312) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260711) (lf 7010501415318493364236) (lf 3260711) (lf 3260711))) (node (node (lf 116558232961156) (lf 4832165912) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 1117018059967332410) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307497435301) (lf 1130525565012131902) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 8781370836397368541204) (lf 3539285) (lf 3539285))) (node (node (lf 4228112411) (lf 1026940568519524376) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 981901273039798348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960495) (lf 6125012661583527231496) (lf 7449960495) (lf 7449960495)) (node (lf 136348770959367) (lf 6125039693076896153626) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597573) (lf 1026920779927552054) (lf 7969786163542802956324) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 7084369473998944649260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 8191264170624869285896) (lf 3219847) (lf 3219847))) (node (node (lf 3020038157) (lf 7114162187) (lf 891817192172601406) (lf 3020038157)) (node (lf 11946721428) (lf 1026920777310076982) (lf 11946721428) (lf 11946721428)) (node (lf 761947) (lf 138001058660388) (lf 761947) (lf 761947)) (node (lf 3178801) (lf 765688909446594572) (lf 3178801) (lf 3178801))) (node (node (lf 7896026205551422750854) (lf 1026915279751708696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 1035933474257207360) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 131407143526599) (lf 138003608305758) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 7969849205141493235732) (lf 3391845) (lf 3391845))) (node (node (lf 1318945) (lf 1035922479140667432) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 963886875604074580) (lf 57730333745161) (lf 57730333745161)) (node (lf 13651122103079349665842) (lf 7231844327605877866504) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 119856096296984) (lf 6272640667264605274138) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 4630585349) (lf 125351036928011) (lf 7305676356389798494246) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 864785693569187884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804250415255) (lf 1130522263658627092) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 117657073172566) (lf 7969876249829001691198) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 105557948629050) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 1130525563401519142) (lf 1827037) (lf 1827037)) (node (lf 3244351) (lf 5903633724897170210836) (lf 3244351) (lf 3244351))) (node (node (lf 3959676955) (lf 7114014744) (lf 3959676955) (lf 3959676955)) (node (lf 6644359235) (lf 9150566950839874437184) (lf 6644359235) (lf 6644359235)) (node (lf 66527500754985) (lf 8190984947447971807240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309935) (lf 7010456384819777716246) (lf 3309935) (lf 3309935))) (node (node (lf 15235063971) (lf 119852807700520) (lf 15235063971) (lf 15235063971)) (node (lf 119860392116362) (lf 1035947768177016922) (lf 119860392116362) (lf 119860392116362)) (node (lf 991351) (lf 828753600028393480) (lf 991351) (lf 991351)) (node (lf 105557411561483) (lf 7969786158045244817434) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 319495) (lf 981890281211904064) (lf 7453340380972290916390) (lf 319495)) (node (lf 4228243499) (lf 954857686116761644) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 1130534358420930582) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 828747003226963980) (lf 3195163) (lf 3195163))) (node (node (lf 3422773267) (lf 1035953267949748324) (lf 909835983359918150) (lf 3422773267)) (node (lf 34638710399003) (lf 136347495497786) (lf 34638710399003) (lf 34638710399003)) (node (lf 15369789603) (lf 1130512369932877872) (lf 15369789603) (lf 15369789603)) (node (lf 3375433) (lf 7305604288900155785236) (lf 3375433) (lf 3375433))) (node (node (lf 1812111373) (lf 7114129432) (lf 1812111373) (lf 1812111373)) (node (lf 55531042054213) (lf 116555346772040) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355929156955920744490) (lf 5903633718300100444168) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3219847) (lf 747680008495218710) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 119852807815208) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107603027) (lf 138004682154094) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 8191120055436793167880) (lf 2039929) (lf 2039929)) (node (lf 9329000488) (lf 6494001599448057430048) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 286727) (lf 1035922481624170540) (lf 6494001601647080685604) (lf 286727)) (node (lf 26940786647049) (lf 1117010363385823272) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785989) (lf 1130534357481406472) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 8781505937789120135176) (lf 1941725) (lf 1941725))) (node (node (lf 1122438) (lf 136347495497735) (lf 882798992432857130) (lf 1122438)) (node (lf 1499315) (lf 1116992771199549494) (lf 1499315) (lf 1499315)) (node (lf 12765570287405265141786) (lf 138001058627616) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522857) (lf 6272640659568023879692) (lf 3522857) (lf 3522857))) (node (node (lf 47832447000599) (lf 119852807553048) (lf 47832447000599) (lf 47832447000599)) (node (lf 96111964126363120197550110) (lf 105558217130048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062975421309026468) (lf 1130534361507938372) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359067) (lf 7453232284685629177876) (lf 3359067) (lf 3359067))) (node (node (lf 6375858207) (lf 1117018059967332376) (lf 6375858207) (lf 6375858207)) (node (lf 126457193447558) (lf 1117009263874179148) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958125) (lf 7231817306008113594376) (lf 1958125) (lf 1958125)) (node (lf 9328459800) (lf 7231844337501482516506) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1597575) (lf 100064887128118) (lf 7969849213937586257956) (lf 1597575)) (node (lf 94569476931722) (lf 94562832302124) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 8781623031379431981064) (lf 3293443) (lf 3293443))) (node (node (lf 81000834017446539126980612) (lf 1026937272333533268) (lf 1071961177267748926) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 954863182198439990) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810651) (lf 1130514568150859812) (lf 1810651) (lf 1810651)) (node (lf 3309873) (lf 855785093665898508) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 864791188308672536) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389089) (lf 8043735284817523802176) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 5534653800828964536328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 7969876226739257507860) (lf 3539301) (lf 3539301))) (node (node (lf 10625612834976808763408) (lf 864791188308672552) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12101532535098123517960) (lf 9150566961834990714964) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023603) (lf 6125057697579801018376) (lf 2023603) (lf 2023603)) (node (lf 126452897726488) (lf 7305658335394219212826) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 11074084997) (lf 7114014727) (lf 8781415882289246978086) (lf 11074084997)) (node (lf 95119232770189) (lf 963864884029227052) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068487) (lf 1130491477466808342) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 1026940568519524363) (lf 972881980096708670) (lf 1140957193)) (node (lf 105015642742935) (lf 981890277923356730) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826977) (lf 138001058709546) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 7010438369321756573716) (lf 3408193) (lf 3408193))) (node (node (lf 6107389979) (lf 954868679756480536) (lf 6107389979) (lf 6107389979)) (node (lf 13624713411) (lf 1116998268758081600) (lf 13624713411) (lf 13624713411)) (node (lf 57731139051561) (lf 5903624711100845686792) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391859) (lf 6125039690877872898070) (lf 3391859) (lf 3391859))) (node (node (lf 1351717) (lf 136347495383080) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1117019159479009382) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 7453232278088559411208) (lf 974951) (lf 974951)) (node (lf 9328754728) (lf 999900282681540634) (lf 9328754728) (lf 9328754728)))) (node (node (node (lf 1368199) (lf 105562445267008) (lf 882796793409601574) (lf 1368199)) (node (lf 7449600047) (lf 8486484153190006341676) (lf 7449600047) (lf 7449600047)) (node (lf 48933972287513) (lf 765696606900404250) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391773) (lf 7453178237092054122508) (lf 3391773) (lf 3391773))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 999907975907491910) (lf 12013707411)) (node (lf 32439015923739) (lf 126450682921018) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 138000521297968) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 8781343814799604269076) (lf 3260747) (lf 3260747))) (node (node (lf 6241394701) (lf 119852807847960) (lf 6241394701) (lf 6241394701)) (node (lf 125358554259650) (lf 1035945568885194824) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742797) (lf 6493929528659879837704) (lf 7315742797) (lf 7315742797)) (node (lf 3441021) (lf 855785094336987158) (lf 3441021) (lf 3441021))) (node (node (lf 88859811084653856798556166) (lf 136347495497768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7305703361494888349704) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 819749699509993516) (lf 765699904562872352) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 286739) (lf 100059450884103) (lf 7969741127546529169444) (lf 286739)) (node (lf 10920940892388331929636) (lf 1117012562409111592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510599237781) (lf 1130491476795719692) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986733119) (lf 8191237149027105013768) (lf 7986733119) (lf 7986733119))) (node (node (lf 352267) (lf 116557292929100) (lf 972870984980430890) (lf 352267)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 1130514567882424352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 7305658327697637818380) (lf 3260715) (lf 3260715))) (node (node (lf 84023517546408279848181766) (lf 136347495235608) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12886466718) (lf 1026926274868215872) (lf 12886466718) (lf 12886466718)) (node (lf 61029942616103) (lf 138001997692998) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 828755799856988180) (lf 3490139) (lf 3490139))) (node (node (lf 14966595743) (lf 94561892663336) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 1035947767908483148) (lf 57729259987013) (lf 57729259987013)) (node (lf 958563) (lf 8191047997842755108872) (lf 958563) (lf 958563)) (node (lf 9328607256) (lf 720660609754202138) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 1335443) (lf 9060286522) (lf 891802893152731172) (lf 1335443)) (node (lf 26941055131661) (lf 94565114003500) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 1130493676355878932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 11543879818) (lf 116557561544788) (lf 972886383511928902) (lf 11543879818)) (node (lf 65424633159703) (lf 8486466144289054965814) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 1130496976098770982) (lf 6376087639) (lf 6376087639)) (node (lf 3522871) (lf 7305793435686459179020) (lf 3522871) (lf 3522871))) (node (node (lf 48930482233365) (lf 1026920777309929496) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115624272032) (lf 9150539929242110165056) (lf 106115624272032) (lf 106115624272032)) (node (lf 1071983720075411622) (lf 6124949611188743929864) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359083) (lf 891794097059708948) (lf 3359083) (lf 3359083))) (node (node (lf 2617548835) (lf 981884780365135912) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 8486484176279750525014) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795)) (node (lf 136348502523928) (lf 6494019610548032061466) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13221601413) (lf 136347495383051) (lf 855785095410728998) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1116987273641525292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 1130500273559961622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 6051207673089068548108) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 1035947770391609434) (lf 891820485338775620) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 1116998268757737530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777825) (lf 1130514568553513002) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 8191029990041315360788) (lf 3522881) (lf 3522881))) (node (node (lf 981871590588432522) (lf 105560230330392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 125351037075528) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084331) (lf 7010429355525432049672) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375481) (lf 7969714098252183502870) (lf 3375481) (lf 3375481))) (node (node (lf 125905692565667) (lf 963875879145439272) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 137999045009434) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8781397851398063046664) (lf 7986667575) (lf 7986667575)) (node (lf 117657073008680) (lf 7969876230037792391194) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 22541666230281) (lf 9060319304) (lf 8781559997477323096102) (lf 22541666230281)) (node (lf 26941055115281) (lf 9150611975841031946284) (lf 26941055115281) (lf 26941055115281)) (node (lf 136903762043093) (lf 1130507970409906202) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178785) (lf 6272613637970259607564) (lf 3178785) (lf 3178785))) (node (node (lf 14161240211) (lf 1117019159478976523) (lf 1071975465952804952) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 1117009263874179130) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 59930430971973) (lf 138002266783818) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391821) (lf 6493974571253223391252) (lf 3391821) (lf 3391821))) (node (node (lf 10478164998019837231116) (lf 963886874261880856) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1026937276495052932) (lf 1117012562409111624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315497005) (lf 7305586267904576503816) (lf 7315497005) (lf 7315497005)) (node (lf 3359103) (lf 8191210135125922136086) (lf 3359103) (lf 3359103))) (node (node (lf 127005875298467) (lf 125351037075496) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 16712122552) (lf 855785093397463048) (lf 16712122552) (lf 16712122552)) (node (lf 864785695783780396) (lf 101165808025632) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1106053) (lf 100064886882358) (lf 7010528450110397169700) (lf 1106053)) (node (lf 58827831894059) (lf 126450951569448) (lf 58827831894059) (lf 58827831894059)) (node (lf 990910679573217428) (lf 1130496974353940492) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 210014640521278) (lf 7969885227341442498568) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1400971) (lf 125353386082380) (lf 7969885249331675054128) (lf 1400971)) (node (lf 12416491669) (lf 9150449851752004452406) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956382669815962) (lf 1130534359092019232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391789) (lf 828755799320117260) (lf 3391789) (lf 3391789))) (node (node (lf 819742003734659206) (lf 94562832187416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356260913) (lf 954868679756578880) (lf 35738356260913) (lf 35738356260913)) (node (lf 65428391780391) (lf 138002266128458) (lf 65428391780391) (lf 65428391780391)) (node (lf 3318163) (lf 855785094202769428) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 1117019159478976588) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 6272613635771236352008) (lf 974899) (lf 974899)) (node (lf 9328754712) (lf 7010501423015074758682) (lf 9328754712) (lf 9328754712)))) (node (node (node (lf 1089541) (lf 117657073008698) (lf 1071946878650482724) (lf 1089541)) (node (lf 59926672416805) (lf 7822284272944942678060) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610110881991) (lf 138001058529300) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 647185) (lf 1035945571099918422) (lf 111063023288394) (lf 647185)) (node (lf 101717107957911) (lf 981884781439172662) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913148743045081579550) (lf 1130511269750145062) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473723) (lf 891789699013197836) (lf 3473723) (lf 3473723))) (node (node (lf 10330573011789929414664) (lf 5100748824) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4765294659) (lf 963875880487796800) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 7231754255613330292744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506539) (lf 6051225692985136201750) (lf 3506539) (lf 3506539))) (node (node (lf 6644129827) (lf 105557411708968) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 1035945569153761366) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 738665112659066888) (lf 991349) (lf 991349)) (node (lf 100059182333963) (lf 765696606027989018) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 7231862348606289805445) (lf 105562445021248) (lf 999900283486847014) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 1035922479140929580) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 6051225687487578062860) (lf 3326231) (lf 3326231))) (node (node (lf 1812111379) (lf 1117012562409111563) (lf 8781623064364780814404) (lf 1812111379)) (node (lf 16711622839) (lf 119852807815226) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 1130534359763107882) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 6125012668180596998164) (lf 3227975) (lf 3227975))) (node (node (lf 2214813717) (lf 117653516124184) (lf 2214813717) (lf 2214813717)) (node (lf 8338874188302428700867) (lf 963886874261880904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 7969660047360073564168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 6493992586751244533782) (lf 3473785) (lf 3473785))) (node (node (lf 15369281669) (lf 1116998268757737512) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 138000521404464) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 7231889363602151653384) (lf 16577781975) (lf 16577781975)) (node (lf 126452897726504) (lf 6125057710773940551712) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 79790579942186610048679940) (lf 117656804573256) (lf 7010555475006696325162) (lf 79790579942186610048679940)) (node (lf 11215908654132681342992) (lf 100060390441014) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 1130522264061280282) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7453205258689818394636) (lf 3195173) (lf 3195173))) (node (node (lf 5704458261) (lf 94560953106456) (lf 5704458261) (lf 5704458261)) (node (lf 4362575917) (lf 1026940568519524410) (lf 4362575917) (lf 4362575917)) (node (lf 107598678076771388835266596) (lf 1130511271360757822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 7305631310497920057364) (lf 3375445) (lf 3375445))) (node (node (lf 2214846487) (lf 1026938369496236056) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 126450951569480) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 675614717875765256) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 7969885235038023893014) (lf 3539327) (lf 3539327))) (node (node (lf 126456052375686) (lf 981901273039798312) (lf 126456052375686) (lf 126456052375686)) (node (lf 1744981) (lf 1130507969201946632) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 972878683709308936) (lf 2056411) (lf 2056411)) (node (lf 954857684640038923) (lf 882793494874718240) (lf 954857684640038923) (lf 954857684640038923)))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 972865487422292000) (lf 155653)) (node (lf 26940786663433) (lf 1026938369496236072) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400518164) (lf 1130525561388253192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711431637323710524) (lf 7969849198544423469064) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 9195012228) (lf 126450682888203) (lf 101166479114282) (lf 9195012228)) (node (lf 3959873587) (lf 1026920777309962294) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955625000986) (lf 1130494776672829472) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309863) (lf 7453223273088327909388) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 5100601368) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 126450951569466) (lf 4362592315) (lf 4362592315)) (node (lf 129757741859012) (lf 138001460822078) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359063) (lf 6272640663966070390804) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 119853881704472) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1026937269984591948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 6272586614173472079880) (lf 7449927759) (lf 7449927759)) (node (lf 2684551175) (lf 6272613645666841002010) (lf 2684551175) (lf 2684551175)))) (node (node (node (lf 1138823) (lf 1035927976698888203) (lf 792723701350400036) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 819749695013699628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775721031) (lf 1130514566540247052) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 909801898499457032) (lf 3227907) (lf 3227907))) (node (node (lf 5167521805) (lf 9329000524) (lf 972881985465417790) (lf 5167521805)) (node (lf 12349374612) (lf 1035927976699035702) (lf 12349374612) (lf 12349374612)) (node (lf 6241820749) (lf 1130507971080994852) (lf 6241820749) (lf 6241820749)) (node (lf 3211569) (lf 7010555458514021908492) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 94565113888792) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047702560) (lf 105560230428736) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 855765300040679444) (lf 3424613) (lf 3424613))) (node (node (lf 4362346527) (lf 94565113888808) (lf 4362346527) (lf 4362346527)) (node (lf 12101532535098123534404) (lf 9150548947436481200212) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2056439) (lf 7305631303900850290696) (lf 2056439) (lf 2056439)) (node (lf 125353386082328) (lf 6494001596149522546714) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 2483134469) (lf 125353654517818) (lf 7453250308979743342630) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 9150449846254446313516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976631495) (lf 1130525562193559572) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 1117010364392734806) (lf 882809987549134910) (lf 1302667)) (node (lf 135802102669479) (lf 105558217064506) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967087265) (lf 137999850209318) (lf 14967087265) (lf 14967087265)) (node (lf 3277119) (lf 6124994653782087483412) (lf 3277119) (lf 3277119))) (node (node (lf 6107160603) (lf 136347495383064) (lf 6107160603) (lf 6107160603)) (node (lf 5570650179) (lf 1026926275271098432) (lf 5570650179) (lf 5570650179)) (node (lf 57731273269289) (lf 630578721601978376) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342703) (lf 7969687076654419230742) (lf 3342703) (lf 3342703))) (node (node (lf 11476983971) (lf 125351036928040) (lf 11476983971) (lf 11476983971)) (node (lf 13624688778) (lf 9150621008329054142554) (lf 13624688778) (lf 13624688778)) (node (lf 8121147495) (lf 7010510420318724866056) (lf 8121147495) (lf 8121147495)) (node (lf 105562444922920) (lf 882806692369694746) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 581639) (lf 1026926274868150283) (lf 7969849215037097885734) (lf 581639)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 1130491477735243802) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 7010456379322219577356) (lf 3244315) (lf 3244315))) (node (node (lf 5570256915) (lf 125351439925259) (lf 8781560015069509140550) (lf 5570256915)) (node (lf 33539064422427) (lf 116553870311482) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504007363) (lf 1130514568956166192) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7453178241490100633620) (lf 3457353) (lf 3457353))) (node (node (lf 6241345549) (lf 136347495497752) (lf 6241345549) (lf 6241345549)) (node (lf 55531042086981) (lf 1117009263874179144) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355938164155175485482) (lf 6051207670890045292552) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375485) (lf 6494019608349008805910) (lf 3375485) (lf 3375485))) (node (node (lf 56628540153895) (lf 125351037042728) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 1130480481410842632) (lf 6107619411) (lf 6107619411)) (node (lf 66528440295513) (lf 765686710423339016) (lf 66528440295513) (lf 66528440295513)) (node (lf 136347495235595) (lf 828753601639006240) (lf 136347495235595) (lf 136347495235595))))) (node (node (node (node (lf 155659) (lf 94567328989228) (lf 828753601907441700) (lf 155659)) (node (lf 57727649128485) (lf 1026940568519524392) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510330785941) (lf 1130484879725854732) (lf 121510330785941) (lf 121510330785941)) (node (lf 16779149532) (lf 7305793433487435923464) (lf 16779149532) (lf 16779149532))) (node (node (lf 1138699) (lf 136348502523976) (lf 891806191687614506) (lf 1138699)) (node (lf 1466531) (lf 864791188845625398) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 1130507970812559392) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 6494001588452941152268) (lf 3162411) (lf 3162411))) (node (node (lf 47832446984211) (lf 125351036780568) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115691372703) (lf 954868679756546112) (lf 106115691372703) (lf 106115691372703)) (node (lf 129757741613220) (lf 1130514570432561222) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391835) (lf 7969741118750436147220) (lf 3391835) (lf 3391835))) (node (node (lf 10805829787) (lf 1117019159478976536) (lf 10805829787) (lf 10805829787)) (node (lf 126458200121478) (lf 1035945568885194828) (lf 126458200121478) (lf 126458200121478)) (node (lf 1958065) (lf 7305604282303086018568) (lf 1958065) (lf 1958065)) (node (lf 94560952975371) (lf 7305631313796454940698) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 7453367401470543560740) (lf 1204363)) (node (lf 11476942986) (lf 94563100737580) (lf 11476942986) (lf 11476942986)) (node (lf 65427317907479) (lf 1130485979774369812) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 999873891047030792) (lf 3318163) (lf 3318163))) (node (node (lf 94567463469188) (lf 1026937269984591883) (lf 891820490707484740) (lf 94567463469188)) (node (lf 30239992635415) (lf 1116992771199696950) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 1130525563267301412) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 972878683977744396) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233367) (lf 100060390408216) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691323553) (lf 8412670166292385923136) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 5682227753418909384712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 882786897804951572) (lf 3408231) (lf 3408231))) (node (node (lf 12953329823) (lf 100060390408232) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 1026937270387376212) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 6272631650169745866760) (lf 2056419) (lf 2056419)) (node (lf 126450682494987) (lf 7453232287984164061210) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 13221568645) (lf 9060565050) (lf 828759099599880230) (lf 13221568645)) (node (lf 97318390243469) (lf 1026915279751938092) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 1130493676490096662) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 666609717644263436) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 1026940571136852058) (lf 999903577860980798) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 1026926274868150330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810649) (lf 1130507971483648042) (lf 1810649) (lf 1810649)) (node (lf 3440961) (lf 7305586274501646270484) (lf 3440961) (lf 3440961))) (node (node (lf 50031738740763) (lf 963875879145439256) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 116553870311496) (lf 14161584323) (lf 14161584323)) (node (lf 66527500509225) (lf 6124985639985762959368) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424627) (lf 6493974572352735019030) (lf 3424627) (lf 3424627))) (node (node (lf 55528357437477) (lf 105557948629032) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458639373) (lf 137997837049864) (lf 51132458639373) (lf 51132458639373)) (node (lf 974935) (lf 7969741112153366380552) (lf 974935) (lf 974935)) (node (lf 116553870016523) (lf 101165405372442) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 1630343) (lf 1116998268757737483) (lf 7453376409769309945894) (lf 1630343)) (node (lf 1450033) (lf 981879283881033772) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 1130496975293464602) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 7969687071156861091852) (lf 3440925) (lf 3440925))) (node (node (lf 14161191059) (lf 126450951569419) (lf 8781650087062056714310) (lf 14161191059)) (node (lf 11584834534455804051498) (lf 7114162234) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 59930430972003) (lf 1130534360165761072) (lf 59930430972003) (lf 59930430972003)) (node (lf 3293515) (lf 6051252713483388846100) (lf 3293515) (lf 3293515))) (node (node (lf 10478020867438598586380) (lf 125351037075480) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 116561454579844) (lf 117654858416200) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742765) (lf 828744803935240200) (lf 7315742765) (lf 7315742765)) (node (lf 3473789) (lf 972878684648833046) (lf 3473789) (lf 3473789))) (node (node (lf 88859811120682653817520134) (lf 116553870311464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916691) (lf 720650715021967368) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 7969786148149640167432) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 94561892663303) (lf 792721502327144480) (lf 94561892663303) (lf 94561892663303))))) (node (node (node (node (lf 548883) (lf 100064886734902) (lf 8191102056431446442020) (lf 548883)) (node (lf 1400875) (lf 1035953265466703912) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449862207) (lf 882780300735184904) (lf 7449862207) (lf 7449862207))) (node (node (lf 614411) (lf 116557561364556) (lf 101166881767472) (lf 614411)) (node (lf 12416606373) (lf 8412580088802280210486) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029675162) (lf 1130522264463933472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 7453232280287582666764) (lf 3309867) (lf 3309867))) (node (node (lf 84023517546408279781031942) (lf 819749693805658136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 1035933474257174592) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731273252903) (lf 1130534361642156102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 7305703368091958116372) (lf 3539291) (lf 3539291))) (node (node (lf 10671579287) (lf 864785690750451752) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 1117012562409111628) (lf 40136939708425) (lf 40136939708425)) (node (lf 958547) (lf 693629116385280008) (lf 958547) (lf 958547)) (node (lf 105557411430411) (lf 6272631660065350516762) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 1597587) (lf 9328721978) (lf 8191327236412815376420) (lf 1597587)) (node (lf 59926672416811) (lf 1116987273641410604) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511405016791359471638) (lf 1130494775867523092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567))) (node (node (lf 94567463469188) (lf 1117009263874179083) (lf 108864000032838) (lf 94567463469188)) (node (lf 11437512784544503578662) (lf 963870382929657910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087631) (lf 1130500274633703462) (lf 6376087631) (lf 6376087631)) (node (lf 3359035) (lf 7969876222341210996748) (lf 3359035) (lf 3359035))) (node (node (lf 48929945329673) (lf 100062672109592) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624206496) (lf 8043744292016778559552) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108012517094375590) (lf 6272523563778688778248) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391851) (lf 972858890352525332) (lf 3391851) (lf 3391851))) (node (node (lf 2885984291) (lf 1026920777309929512) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 981902373625217110) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763)) (node (lf 136347495104523) (lf 828755800259641370) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 11074183301) (lf 136348770959418) (lf 891813892429758502) (lf 11074183301)) (node (lf 1062944631225090188) (lf 954857684640301100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 138001058545686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 6272568601973985820684) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 119853881704455) (lf 909834883848290372) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 5100863546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060556402848) (lf 1130522265135022122) (lf 122060556402848) (lf 122060556402848)) (node (lf 3547567) (lf 675621314945531924) (lf 3547567) (lf 3547567))) (node (node (lf 119857371897994) (lf 1116998268757737496) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235342531) (lf 126450682921032) (lf 15235342531) (lf 15235342531)) (node (lf 59930564976683) (lf 7231790284410349322248) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 720658410730946582) (lf 3408249) (lf 3408249))) (node (node (lf 15369281699) (lf 981890277923356712) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 137999447662624) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 6494019600652427411464) (lf 16712130791) (lf 16712130791)) (node (lf 119852807553035) (lf 882790196339834906) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 40133852274697) (lf 5100863499) (lf 972868785957175334) (lf 40133852274697)) (node (lf 35737416572945) (lf 9150620983040286703660) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885015) (lf 1130511268944838682) (lf 16711885015) (lf 16711885015)) (node (lf 3244321) (lf 7010483400919983849484) (lf 3244321) (lf 3244321))) (node (node (lf 7748434236364146507923) (lf 1117019160754192486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 981902372551442490) (lf 4362575931) (lf 4362575931)) (node (lf 57731139018789) (lf 138003608961118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440973) (lf 828750302298767380) (lf 3440973) (lf 3440973))) (node (node (lf 10478164998020239884300) (lf 981901273039798296) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 125358554259588) (lf 1035953265466703944) (lf 125358554259588) (lf 125358554259588)) (node (lf 1941733) (lf 7453160220494521352200) (lf 1941733) (lf 1941733)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707))) (node (node (lf 100066766635142) (lf 126450682921000) (lf 100066766635142) (lf 100066766635142)) (node (lf 14698569923) (lf 1130496974085505032) (lf 14698569923) (lf 14698569923)) (node (lf 136905708208312) (lf 882806691161735176) (lf 136905708208312) (lf 136905708208312)) (node (lf 94567060275244) (lf 7969849211738563002400) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1138821) (lf 954863185889493046) (lf 7969759141945038684196) (lf 1138821)) (node (lf 58827831861283) (lf 1117019159478976552) (lf 58827831861283) (lf 58827831861283)) (node (lf 972894631594852500) (lf 1130500272888872972) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 8191246156226359771144) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 125351037075467) (lf 891809490222497840) (lf 1663115)) (node (lf 12349489316) (lf 100060658991158) (lf 12349489316) (lf 12349489316)) (node (lf 1810525) (lf 1130494776941264932) (lf 1810525) (lf 1810525)) (node (lf 3440941) (lf 7010528436916257636364) (lf 3440941) (lf 3440941))) (node (node (lf 963857191810515078) (lf 94563100622872) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356260897) (lf 963875879145537600) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808136231) (lf 1130534361910591562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 891813891221798932) (lf 3342687) (lf 3342687))) (node (node (lf 14966579351) (lf 963864884028997672) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 136347495776332) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 6493974564656153624584) (lf 811091) (lf 811091)) (node (lf 116557292929048) (lf 7305649328194964455450) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 872488965) (lf 119855827861562) (lf 6494019617145101828134) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 7896071249239915102252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122610110881943) (lf 1130507970007253012) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 6493920523659648335884) (lf 3227913) (lf 3227913))) (node (node (lf 385055) (lf 1035945568885194763) (lf 118759604682840) (lf 385055)) (node (lf 105015777091751) (lf 9150611981338590085174) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070935) (lf 1130512369261789222) (lf 14967070935) (lf 14967070935)) (node (lf 3506491) (lf 909804097522712588) (lf 3506491) (lf 3506491))) (node (node (lf 10330573015638421454856) (lf 116553870163992) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5033730115) (lf 9150548936441364922432) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 7305541231908302716936) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539307) (lf 6125012669280108625942) (lf 3539307) (lf 3539307))) (node (node (lf 11208532131) (lf 4832313384) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 9150621006130030886998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 8781388844198808289288) (lf 958565) (lf 958565)) (node (lf 100064886702120) (lf 828759098794573850) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 1105927) (lf 954868679756480523) (lf 101166210678822) (lf 1105927)) (node (lf 4228259887) (lf 94565114150956) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 1130522263792844822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424537) (lf 6125012663782550487052) (lf 3424537) (lf 3424537))) (node (node (lf 1812127763) (lf 1117012563684425818) (lf 999906876395864132) (lf 1812127763)) (node (lf 136902151184567) (lf 125351037042746) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 138001058758704) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 6272586620770541846548) (lf 3260743) (lf 3260743))) (node (node (lf 2214813709) (lf 119852807815192) (lf 2214813709) (lf 2214813709)) (node (lf 1613893) (lf 981901273039798344) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 8191020976244990836744) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 7969732112650693017622) (lf 3506553) (lf 3506553))) (node (node (lf 1026915284114751620) (lf 5100863528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 138001460928574) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7305676339897124077576) (lf 16577781943) (lf 16577781943)) (node (lf 126450682626059) (lf 6272631663363885400096) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 79791760533807327459983364) (lf 119855827861576) (lf 7969786166841337839658) (lf 79791760533807327459983364)) (node (lf 11215908654132681310224) (lf 100060658876470) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398212635) (lf 1130525562596212762) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 7969714092754625363980) (lf 3162407) (lf 3162407))) (node (node (lf 5704425477) (lf 100059182333976) (lf 5704425477) (lf 5704425477)) (node (lf 532541) (lf 1035947767908483130) (lf 532541) (lf 532541)) (node (lf 107598678076773038304034852) (lf 1130512370872401982) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391829) (lf 7453205263087864905748) (lf 3391829) (lf 3391829))) (node (node (lf 4228128799) (lf 1035945568885194776) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 1117019159478976584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 8781325793804024987656) (lf 7449960551) (lf 7449960551)) (node (lf 9059893259) (lf 891795196571336726) (lf 9059893259) (lf 9059893259))) (node (node (lf 1035927981061849222) (lf 1026937269984591912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (node (lf 958525) (lf 101164197412872) (lf 958525) (lf 958525)) (node (lf 954857688331354156) (lf 7969885240535582031904) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 286725) (lf 1026915282369413164) (lf 999887085186564128) (lf 286725)) (node (lf 57727649128487) (lf 1035945568885194792) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307530437) (lf 74774643277832) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 8191210127429340741640) (lf 2056429) (lf 2056429))) (node (node (lf 9195012228) (lf 126453166161992) (lf 7453340383171314171946) (lf 9195012228)) (node (lf 3959840803) (lf 1035927976698921014) (lf 3959840803) (lf 3959840803)) (node (lf 12765570287955624935450) (lf 1130496975696117792) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326247) (lf 7969732107153134878732) (lf 3326247) (lf 3326247))) (node (node (lf 30238247673875) (lf 116553870016536) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362592311) (lf 1117019159478976570) (lf 4362592311) (lf 4362592311)) (node (lf 129757741858980) (lf 1130534361105285182) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424599) (lf 6494001592850987663380) (lf 3424599) (lf 3424599))) (node (node (lf 4228112407) (lf 1117012562409111576) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 1035944469373550668) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503516619794991923246) (lf 6493947543058389352456) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060024344) (lf 6493974574551758274586) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1204359) (lf 1035927979182309430) (lf 8781442902787499622436) (lf 1204359)) (node (lf 94569476931722) (lf 8043600165833586163756) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 8191327221019652587528) (lf 3252619) (lf 3252619))) (node (node (lf 5167489029) (lf 136348770959436) (lf 999903583229689918) (lf 5167489029)) (node (lf 1499191) (lf 100062672257078) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 1130511269615927332) (lf 761941) (lf 761941)) (node (lf 3244337) (lf 7969786150348663422988) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 1116987273641295896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913386528) (lf 1116998268757835840) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 127008828350631) (lf 138004682096744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 7305793440084505690132) (lf 3457381) (lf 3457381))) (node (node (lf 4362346521) (lf 1116987273641295912) (lf 4362346521) (lf 4362346521)) (node (lf 12101460469257547055112) (lf 8412697198885266473044) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651)) (node (lf 125351036649483) (lf 828753601236353050) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 9463472261) (lf 126450682773515) (lf 8191120071929467584550) (lf 9463472261)) (node (lf 97318390292645) (lf 94563100852268) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631447) (lf 1130534358286712852) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 1117010363385823243) (lf 7969885257028256448574) (lf 1302663)) (node (lf 135802102669463) (lf 954868679756480570) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827033) (lf 1130534359494672422) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 6493929535256949604372) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 105557948629016) (lf 3959644179) (lf 3959644179)) (node (lf 6644392003) (lf 9150611986836148224064) (lf 6644392003) (lf 6644392003)) (node (lf 66527500738633) (lf 5534689829625983565832) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 8191048005539336503318) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 126450682773544) (lf 12013854883) (lf 12013854883)) (node (lf 14631395466) (lf 9150621013826612281444) (lf 14631395466) (lf 14631395466)) (node (lf 8121147479) (lf 7231871349203642138632) (lf 8121147479) (lf 8121147479)) (node (lf 9060286504) (lf 909828290133966874) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 1122439) (lf 1026926277485690944) (lf 8191210143922015158310) (lf 1122439)) (node (lf 4228243495) (lf 8486466138791496826924) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 1130493676758532122) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 7231817308207136849932) (lf 3277083) (lf 3277083))) (node (node (lf 10134659219) (lf 125353654567012) (lf 8191327255104513048646) (lf 10134659219)) (node (lf 34638576115739) (lf 119852807847994) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 1130522265537675312) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7969687075554907602964) (lf 3195211) (lf 3195211))) (node (node (lf 2214764557) (lf 116553870311448) (lf 2214764557) (lf 2214764557)) (node (lf 125908377182403) (lf 981902372551442504) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613)) (node (lf 3391869) (lf 7453250300183650320406) (lf 3391869) (lf 3391869))) (node (node (lf 30239724199971) (lf 126450682888232) (lf 30239724199971) (lf 30239724199971)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466164312) (lf 828759097586614280) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 136348770959400) (lf 7969741125347505913888) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 286731) (lf 1116987273641295883) (lf 7305658340891777351716) (lf 286731)) (node (lf 57727112224777) (lf 1035947767908483112) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 1130485979237498892) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986864223) (lf 7453367386077380771848) (lf 7986864223) (lf 7986864223))) (node (node (lf 106507) (lf 136347495497739) (lf 8781541985277836836906) (lf 106507)) (node (lf 1466515) (lf 7822284278442500816950) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 1130511269347491872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 828753600296828940) (lf 3195179) (lf 3195179))) (node (node (lf 84022336846697872777953286) (lf 126450682626072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935550622) (lf 963875879145504832) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 747678908983590932) (lf 3440987) (lf 3440987))) (node (node (lf 10805829783) (lf 136347495776280) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 1117010363385823308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941681) (lf 7453178234893030866952) (lf 1941681) (lf 1941681)) (node (lf 94567328481304) (lf 7453205266386399789082) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1335435) (lf 105557411708939) (lf 7969876235535350530084) (lf 1335435)) (node (lf 1417261) (lf 981879282807029804) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 1130488178797658132) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 1071931485487693832) (lf 3350935) (lf 3350935))) (node (node (lf 9463480452) (lf 1035944469373550603) (lf 972885284000301124) (lf 9463480452)) (node (lf 34638307581975) (lf 8043735279319965663286) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810645) (lf 137999715991588) (lf 1810645) (lf 1810645)) (node (lf 3408183) (lf 101164465848332) (lf 3408183) (lf 3408183))) (node (node (lf 48929945346057) (lf 100060658843672) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288670369) (lf 8486457142587358347328) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 5903588682303826657288) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457383) (lf 7969885233938512265236) (lf 3457383) (lf 3457383))) (node (node (lf 12886220958) (lf 100060658843688) (lf 12886220958) (lf 12886220958)) (node (lf 50033081294923) (lf 9150611997831264501844) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403)) (node (lf 7113736203) (lf 8191102050933888303130) (lf 7113736203) (lf 7113736203)))) (node (node (node (lf 10000375941) (lf 7114014731) (lf 7969786164642314584102) (lf 10000375941)) (node (lf 792728653582860428) (lf 1035922479140896812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 7969885260326791331908) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1035933474257109050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836769) (lf 1130511270018580522) (lf 14832836769) (lf 14832836769)) (node (lf 3473729) (lf 7453160227091591118868) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897410068490) (lf 1026926274868150296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 117653516157000) (lf 15235326147) (lf 15235326147)) (node (lf 13282128667113555558440) (lf 6493920521460625080328) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506547) (lf 828750302432985110) (lf 3506547) (lf 3506547))) (node (node (lf 10773096719422698307588) (lf 105558217064488) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344827939107644646129676) (lf 137998105485324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974903) (lf 8191102041038283653128) (lf 974903) (lf 974903)) (node (lf 116557561364520) (lf 7969849208440028119066) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 7969885243834116915238) (lf 1122313)) (node (lf 35737416622121) (lf 9150566939844758159404) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426767385) (lf 1130500273828397082) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 6051252709085342334988) (lf 3490077) (lf 3490077))) (node (node (lf 10403111059) (lf 126453166194790) (lf 1071965570348154950) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 136347495530554) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 57731139264581) (lf 138001461477438) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342667) (lf 6125039689778361270292) (lf 3342667) (lf 3342667))) (node (node (lf 10478164998020239933460) (lf 7114162200) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 125357547602052) (lf 1117010363385823304) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693645) (lf 7010438362724686807048) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 101165136936982) (lf 3506557) (lf 3506557))) (node (node (lf 88859811120685952419553286) (lf 117653516156968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698602707) (lf 1130491476527284232) (lf 14698602707) (lf 14698602707)) (node (lf 136905775325369) (lf 792708308187611144) (lf 136905775325369) (lf 136905775325369)) (node (lf 94567328596012) (lf 855785095008075808) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 548899) (lf 864791188308672523) (lf 747687705076613156) (lf 548899)) (node (lf 32438613270563) (lf 125351439925288) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510330671253) (lf 747674511809495052) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652382) (lf 8781532959386884407304) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1155211) (lf 117656804573260) (lf 7969876242132420296752) (lf 1155211)) (node (lf 12416606357) (lf 8486367065097252634678) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029609626) (lf 1130525562998865952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326251) (lf 747674510937079820) (lf 3326251) (lf 3326251))) (node (node (lf 118209782145171) (lf 94561892663320) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284126) (lf 105560230395968) (lf 12819284126) (lf 12819284126)) (node (lf 61029808365607) (lf 1130522267282505802) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244383) (lf 7969786154746709934100) (lf 3244383) (lf 3244383))) (node (node (lf 12819095707) (lf 94562832187432) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 125351439925324) (lf 57730333745223) (lf 57730333745223)) (node (lf 958515) (lf 6051252706886319079432) (lf 958515) (lf 958515)) (node (lf 9060286488) (lf 6493992588950267789338) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1597603) (lf 9328754746) (lf 972867686445547556) (lf 1597603)) (node (lf 24741897609229) (lf 864785691287486508) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 1130496974890811412) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 1117009265149542484) (lf 1071965575314260038) (lf 253969)) (node (lf 11437512784544503578646) (lf 8412697182392592056374) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087583) (lf 138001058676774) (lf 6376087583) (lf 6376087583)) (node (lf 3391803) (lf 882782499758440460) (lf 3391803) (lf 3391803))) (node (node (lf 48930482233353) (lf 105557411708952) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115221553312) (lf 8412679173491640680512) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108016365720617126) (lf 6493884492663606050824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441003) (lf 999880488116797460) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 100062672109608) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 8486529212276024311894) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 7969732104954111623176) (lf 1728691) (lf 1728691)) (node (lf 136348770959384) (lf 7010528444612839030810) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 13221666949) (lf 105562176553024) (lf 909828290939273254) (lf 13221666949)) (node (lf 1062946280693858444) (lf 981879282807177260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061472918) (lf 1130507970141470742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 6493929530858903093260) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 119853881704459) (lf 8191327254005001420868) (lf 1204243)) (node (lf 9076653868811560468630) (lf 116553870278714) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1130525563669954602) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 5903651739295679725588) (lf 3162439) (lf 3162439))) (node (node (lf 119857170497674) (lf 5100863512) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161633475) (lf 7114162248) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 7305577260705321746440) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 6125057705276382412822) (lf 3424633) (lf 3424633))) (node (node (lf 11611185285) (lf 1026926274868150312) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 137999716098084) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 828755799051681800) (lf 16712130775) (lf 16712130775)) (node (lf 119856096297000) (lf 909811794104107034) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 40134926016521) (lf 116557292929096) (lf 999890383721447462) (lf 40134926016521)) (node (lf 91880723694654925561987088) (lf 1116987273641803820) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711885013) (lf 1130512368456482842) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 7231844329804901122060) (lf 3277089) (lf 3277089))) (node (node (lf 1220629) (lf 136347495776263) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 1035945568885194810) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280644) (lf 16845832296) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457357) (lf 7010483405318030360596) (lf 3457357) (lf 3457357))) (node (node (lf 1302559) (lf 116555346771992) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 125351439925320) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 7969669054559328321544) (lf 1941677) (lf 1941677)) (node (lf 3408255) (lf 7969876227838769135638) (lf 3408255) (lf 3408255))) (node (node (lf 126455045701766) (lf 7114162216) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 136905708208312) (lf 891813890416492552) (lf 136905708208312) (lf 136905708208312)) (node (lf 94567328710700) (lf 855771897110446112) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 1204357) (lf 963870385144250422) (lf 765702103586127908) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 136347495776296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990909030104334484) (lf 138001058463756) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 891787499989942280) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 125353654517836) (lf 972874283515314224) (lf 1155085)) (node (lf 12349489300) (lf 954863182198407222) (lf 12349489300) (lf 12349489300)) (node (lf 6241869909) (lf 1130496975964553252) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 7453250294686092181516) (lf 3457325) (lf 3457325))) (node (node (lf 963870385950048390) (lf 954857684640038936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356162593) (lf 981890277923455040) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 1130525566756962392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 972878684514615316) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 981879282806915112) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 8043744303011894837332) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 828750301493461000) (lf 811059) (lf 811059)) (node (lf 116557561364504) (lf 7453223280784909303834) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1409359877) (lf 119852807700491) (lf 828755801064947750) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 8043645201829859950636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804250415303) (lf 1130512368053829652) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681))) (node (node (lf 647199) (lf 1035945571368353878) (lf 130854232637544) (lf 647199)) (node (lf 105015777091735) (lf 1035927976967716918) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038111) (lf 1130514568285077542) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 972854492306014220) (lf 3522875) (lf 3522875))) (node (node (lf 10330573015638421438472) (lf 119852807700504) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 8412697187890150195264) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 7453115184498247565320) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211631) (lf 6272586621870053474326) (lf 3211631) (lf 3211631))) (node (node (lf 11476967587) (lf 5100748840) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1117010363385987158) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 6272640657369000624136) (lf 958549) (lf 958549)) (node (lf 9060171816) (lf 7305703371390492999706) (lf 9060171816) (lf 9060171816)))) (node (node (node (lf 73735) (lf 963875879145439243) (lf 1071957877524906022) (lf 73735)) (node (lf 7449485359) (lf 1116987273641558060) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 6272586616372495335436) (lf 3490073) (lf 3490073))) (node (node (lf 3422740499) (lf 1035953267681312868) (lf 1071964470836527172) (lf 3422740499)) (node (lf 16711688377) (lf 126450682888250) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1130507971886301232) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7010456383720266088468) (lf 3293511) (lf 3293511))) (node (node (lf 4093911067) (lf 125351037042712) (lf 4093911067) (lf 4093911067)) (node (lf 46734412161093) (lf 1026937269984591944) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355938164705535475786) (lf 666607518621007880) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539321) (lf 828753600967917590) (lf 3539321) (lf 3539321))) (node (node (lf 1368103) (lf 116553870278696) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 138002266234954) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7453250292487068925960) (lf 16577650871) (lf 16577650871)) (node (lf 126453166161960) (lf 6493992592248802672672) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 79791760605864921497911300) (lf 119856096297032) (lf 792726999885283370) (lf 79791760605864921497911300)) (node (lf 12953460909) (lf 954863182198292534) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 137999044902938) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 720652913172807692) (lf 3211559) (lf 3211559))) (node (node (lf 14295408787) (lf 3892641816) (lf 14295408787) (lf 14295408787)) (node (lf 499757) (lf 119853881704506) (lf 499757) (lf 499757)) (node (lf 130307497681093) (lf 1130514569895690302) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424597) (lf 7969714097152671875092) (lf 3424597) (lf 3424597))) (node (node (lf 6375612447) (lf 117654858416152) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 136347495776328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 5903651732698609958920) (lf 61030076833871) (lf 61030076833871)) (node (lf 100064886702087) (lf 972859989864153110) (lf 100064886702087) (lf 100064886702087))) (node (node (lf 26940786663461) (lf 1035944469373550632) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632900) (lf 1130512367248523272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 893021) (lf 7231979435594699227144) (lf 893021) (lf 893021)) (node (lf 963864884028997643) (lf 891800694129475616) (lf 963864884028997643) (lf 963864884028997643)))))) (node (node (node (node (node (lf 548869) (lf 1035922479140667403) (lf 6272640672762163413028) (lf 548869)) (node (lf 57727112241161) (lf 117654858416168) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530389) (lf 137997836943368) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 855758702970912776) (lf 2056413) (lf 2056413))) (node (node (lf 9195012228) (lf 9060565064) (lf 7969876238833885413418) (lf 9195012228)) (node (lf 3959840787) (lf 100062672142390) (lf 3959840787) (lf 3959840787)) (node (lf 12765561280206010400794) (lf 1130500274231050272) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457321) (lf 738667311682322444) (lf 3457321) (lf 3457321))) (node (node (lf 30238650343447) (lf 117653515862040) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 136347495776314) (lf 4228341815) (lf 4228341815)) (node (lf 125909249589412) (lf 1130525565414785092) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490135) (lf 7305658332095684329492) (lf 3490135) (lf 3490135))) (node (node (lf 6375596055) (lf 125351439925272) (lf 6375596055) (lf 6375596055)) (node (lf 117661100425350) (lf 116555346772044) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958118) (lf 7010456377123196321800) (lf 1958118) (lf 1958118)) (node (lf 2684551179) (lf 7010483408616565243930) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 1335431) (lf 100064618692662) (lf 101166076461092) (lf 1335431)) (node (lf 11544125578) (lf 864785690750566444) (lf 11544125578) (lf 11544125578)) (node (lf 48934106488855) (lf 137998105378828) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 972852293282758664) (lf 3260675) (lf 3260675))) (node (node (lf 5167751181) (lf 963886877550231636) (lf 104465953521726) (lf 5167751181)) (node (lf 34638307680295) (lf 1116992771199664182) (lf 34638307680295) (lf 34638307680295)) (node (lf 761933) (lf 1130512369127571492) (lf 761933) (lf 761933)) (node (lf 3260721) (lf 792710507210866700) (lf 3260721) (lf 3260721))) (node (node (lf 48929945346069) (lf 100059450884120) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 7896161332227578953792) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 5460866824533992112136) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 7453367392674450538516) (lf 3506533) (lf 3506533))) (node (node (lf 4362346513) (lf 100059450884136) (lf 4362346513) (lf 4362346513)) (node (lf 99135754527523827993837576) (lf 8486484175180238897236) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023635) (lf 720650714149552136) (lf 2023635) (lf 2023635)) (node (lf 125353654517784) (lf 7010510430214329516058) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 10000343173) (lf 126453166161978) (lf 765703203097755686) (lf 10000343173)) (node (lf 97318390292621) (lf 954857684640268332) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 1130488178931875862) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 10604331142) (lf 1117010364661170262) (lf 891817186803892286) (lf 10604331142)) (node (lf 100617327796375) (lf 963875879145439290) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967054497) (lf 1130500274902138922) (lf 14967054497) (lf 14967054497)) (node (lf 3375425) (lf 828744804740546580) (lf 3375425) (lf 3375425))) (node (node (lf 6107127827) (lf 105558217064472) (lf 6107127827) (lf 6107127827)) (node (lf 13356277955) (lf 9150620994035402981440) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 5682263782215928414216) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359091) (lf 693636812966674454) (lf 3359091) (lf 3359091))) (node (node (lf 15235080355) (lf 7114014760) (lf 15235080355) (lf 15235080355)) (node (lf 119860392116362) (lf 1117018059967381604) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147447) (lf 7305658325498614562824) (lf 8121147447) (lf 8121147447)) (node (lf 9328721960) (lf 972878684917268506) (lf 9328721960) (lf 9328721960)))) (node (node (node (lf 1237127) (lf 105560230330379) (lf 7305793449980110340134) (lf 1237127)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 1130494776270176282) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7305604284502109274124) (lf 3375389) (lf 3375389))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 972886378143219782) (lf 10403094675)) (node (lf 34638576050203) (lf 125351037075514) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 1130525564072607792) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 693635713455046676) (lf 3244363) (lf 3244363))) (node (node (lf 4093911053) (lf 117653516156952) (lf 4093911053) (lf 4093911053)) (node (lf 125908377182341) (lf 1026938369496236104) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 6272568599774962565128) (lf 7315742821) (lf 7315742821)) (node (lf 3416479) (lf 7969786155846221561878) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 7114129448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698586323) (lf 1130485978969063432) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 7010555456314998652936) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 819749693805658123) (lf 747685506053357600) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 7453232293481722200100) (lf 548875)) (node (lf 57727649128457) (lf 119853881704488) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510599237829) (lf 1130488178260787212) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986864191) (lf 7969876220142187741192) (lf 7986864191) (lf 7986864191))) (node (node (lf 221195) (lf 136348770959432) (lf 909820590197129258) (lf 221195)) (node (lf 12282388643) (lf 7896071254737473241142) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 1130512368859136032) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 7010510422517748121612) (lf 3244331) (lf 3244331))) (node (node (lf 84023517438318590189256710) (lf 7113867288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886466742) (lf 981890277923422272) (lf 12886466742) (lf 12886466742)) (node (lf 61029942616135) (lf 1130525565549002822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 6494019607249497178132) (lf 3473755) (lf 3473755))) (node (node (lf 12819112095) (lf 819749693805658152) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 1026940568519524428) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973843120) (lf 7969687068957837836296) (lf 15973843120) (lf 15973843120)) (node (lf 100059182202891) (lf 7969714100451206758426) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 1597579) (lf 105562444922938) (lf 882795693897973796) (lf 1597579)) (node (lf 26941055131685) (lf 1035922479140782124) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 1130491477332590612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 94567463469188) (lf 116555346771979) (lf 107764488405060) (lf 94567463469188)) (node (lf 65425170161687) (lf 8412670160794827784246) (lf 65425170161687) (lf 65425170161687)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 7969849200743446724620) (lf 3424567) (lf 3424567))) (node (node (lf 18143619751945) (lf 954863182198259736) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624272048) (lf 954868681233039424) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 6051162634893771505672) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 8191246162823429537812) (lf 3342697) (lf 3342697))) (node (node (lf 1335331) (lf 954863182198259752) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 1117009263874359380) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056371) (lf 828752500516749320) (lf 2056371) (lf 2056371)) (node (lf 9329000472) (lf 8781397861293667696666) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 11074117765) (lf 9329000506) (lf 792724800862027814) (lf 11074117765)) (node (lf 1062946280693907620) (lf 94565114118188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191327264458147414166) (lf 1130496975025029142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 5682272791614206427148) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 1035947767908483083) (lf 8191246189211708604484) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 105560230330426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810593) (lf 1130512369530224682) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 7969669061156398088212) (lf 3506497) (lf 3506497))) (node (node (lf 86871821664394) (lf 1035933474257109016) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624729795) (lf 119852807848008) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084363) (lf 828743704423596040) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 7010483406417541988374) (lf 3252619) (lf 3252619))) (node (node (lf 11611185315) (lf 954868679756480552) (lf 11611185315) (lf 11611185315)) (node (lf 12249124504285601103884) (lf 137998776573974) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986798647) (lf 747672311913824264) (lf 7986798647) (lf 7986798647)) (node (lf 117656804573224) (lf 8191210137324945391642) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 13745036271621) (lf 5100863495) (lf 891803992664358950) (lf 13745036271621)) (node (lf 35737416605737) (lf 1026915280154820652) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384981) (lf 138001058578458) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 6125039685380314759180) (lf 3522845) (lf 3522845))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 999917871512141912) (lf 12013756563)) (node (lf 11584834534455803985946) (lf 116555346772026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 59930162520133) (lf 138001998348358) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375437) (lf 6272613642368306118676) (lf 3375437) (lf 3375437))) (node (node (lf 10478164998020239933452) (lf 136347495530520) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1026937276495052932) (lf 1026940568519524424) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 7231799291609604079624) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 7305766419586253045782) (lf 3539325) (lf 3539325))) (node (node (lf 88859811120685952352403462) (lf 119852807847976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134467) (lf 1130493675550572552) (lf 14430134467) (lf 14430134467)) (node (lf 16712122584) (lf 8781442887394336833544) (lf 16712122584) (lf 16712122584)) (node (lf 864785690750451723) (lf 972878685319921696) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618414134) (lf 6494019616045590200356) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 1117018059967332392) (lf 58827831877675) (lf 58827831877675)) (node (lf 990910679573217476) (lf 1130494775330652172) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652350) (lf 7453376393276635529224) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269899) (lf 119856096297036) (lf 882802290967740464) (lf 1269899)) (node (lf 12013838485) (lf 864791191127326774) (lf 12013838485) (lf 12013838485)) (node (lf 9224362949183415074970) (lf 137999447556128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375405) (lf 6494019602851450667020) (lf 3375405) (lf 3375405))) (node (node (lf 118209782210711) (lf 864785690750451736) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 1116998268757803072) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 1130525565817438282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 792714905257377812) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 94563100622888) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1117018059967332428) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 6125039683181291503624) (lf 974947) (lf 974947)) (node (lf 9060319256) (lf 828752501724708890) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364538) (lf 8781623046772594769956) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 864785691555921964) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748119) (lf 1130500273425743892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 385041) (lf 981902375571374166) (lf 972888582535184458) (lf 385041)) (node (lf 101717107957927) (lf 8486484158687564480566) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054863) (lf 1130507971215212582) (lf 6376054863) (lf 6376054863)) (node (lf 3440955) (lf 7969885229540465754124) (lf 3440955) (lf 3440955))) (node (node (lf 10330573015638421454868) (lf 4832313368) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 8486466149786613104704) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7010393326728413020168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 5903651740395191353366) (lf 3457387) (lf 3457387))) (node (node (lf 3422904355) (lf 1116992771199516712) (lf 3422904355) (lf 3422904355)) (node (lf 58829979607107) (lf 9150611998930776129622) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126035161941164210) (lf 8191093033839028895752) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 94567328481320) (lf 7453250302382673575962) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 13221798021) (lf 105558217064459) (lf 972878685722574886) (lf 13221798021)) (node (lf 3288719403) (lf 1026915279751970860) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 1130512368188047382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 828744804203675660) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 119856096428122) (lf 972885278631592004) (lf 1543675923)) (node (lf 12953526455) (lf 117653516124218) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 138000118644778) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 6051225691885624573972) (lf 3211591) (lf 3211591))) (node (node (lf 981871590588432522) (lf 116553870278680) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 136347495530568) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 7453151213295266594824) (lf 61030076801067) (lf 61030076801067)) (node (lf 3449251) (lf 6272631657866327261206) (lf 3449251) (lf 3449251))) (node (node (lf 15369347237) (lf 105560230330408) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 138000118751274) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7010528434717234380808) (lf 16712130743) (lf 16712130743)) (node (lf 125353654517800) (lf 972862188887408666) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 40134926082057) (lf 116557561364552) (lf 828759099868315690) (lf 40134926082057)) (node (lf 11215841098488869093392) (lf 864791188308705334) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354006221012) (lf 1130514567479771162) (lf 136354006221012) (lf 136354006221012)) (node (lf 3178789) (lf 7305631306099873546252) (lf 3178789) (lf 3178789))) (node (node (lf 5704425491) (lf 136348770959466) (lf 5704425491) (lf 5704425491)) (node (lf 499771) (lf 117654858416186) (lf 499771) (lf 499771)) (node (lf 107598678076773038304280612) (lf 138004682702958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490125) (lf 7231844334202947633172) (lf 3490125) (lf 3490125))) (node (node (lf 2214846491) (lf 1117009263874179096) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 1117018059967332424) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676909) (lf 8191029983444245594120) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 882787997316579350) (lf 3441023) (lf 3441023))) (node (node (lf 1035927981061849222) (lf 136347495530536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043744303020015894674) (lf 138001058430984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16711876792) (lf 909828288926007304) (lf 16711876792) (lf 16711876792)) (node (lf 94567328743468) (lf 7305793446681575456800) (lf 94567328743468) (lf 94567328743468))))) (node (node (node (node (lf 1335429) (lf 981884783653765174) (lf 7010555471708161441828) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990910679573102740) (lf 1130507969470382092) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195139) (lf 8781541966586139164680) (lf 3195139) (lf 3195139))) (node (node (lf 24740152582149) (lf 126450682920971) (lf 1071953475720249392) (lf 24740152582149)) (node (lf 101167016476820) (lf 963870381587365942) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241869901) (lf 1130500274499485732) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 7969759128750899150860) (lf 3522861) (lf 3522861))) (node (node (lf 963870386419851398) (lf 981879282806915096) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11806208975238779502624) (lf 1026926274868248640) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 108203214782563847118798886) (lf 1130534362850115672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 101165002719252) (lf 3375461) (lf 3375461))) (node (node (lf 8191210140627843104918) (lf 1026915279751708712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 8486466160781729382484) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 7010483398720960593928) (lf 679987) (lf 679987)) (node (lf 117656804573208) (lf 7969732114849716273178) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 2483101701) (lf 119856096297018) (lf 7010528451209908797478) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 8486367059599694495788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311441649815) (lf 1130514567077117972) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449))) (node (node (lf 647215) (lf 117654858416139) (lf 7305793463174249873470) (lf 647215)) (node (lf 135802505339063) (lf 1116992771199942710) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610177982622) (lf 1130522264866586662) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211583) (lf 5682272796012252938260) (lf 3211583) (lf 3211583))) (node (node (lf 1269787) (lf 125351036928024) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 981890278997311552) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755017) (lf 7969624018563054534664) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 828747003898052630) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 116553870164008) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150612001129799385178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543)) (node (lf 9328607272) (lf 7453277323980437848090) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 188423) (lf 981890277923356683) (lf 7305766428382346068006) (lf 188423)) (node (lf 3154468903) (lf 7896161321232462676012) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 137998776467478) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 6493947545257412608012) (lf 3522841) (lf 3522841))) (node (node (lf 5570224147) (lf 1035953265466703883) (lf 7969903275824812474438) (lf 5570224147)) (node (lf 136352328261814) (lf 7114129466) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 1130511270421233712) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7231817312605183361044) (lf 3342663) (lf 3342663))) (node (node (lf 6241394715) (lf 126450682888216) (lf 6241394715) (lf 6241394715)) (node (lf 55530505183301) (lf 1035944469373550664) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164705535475754) (lf 5682272789415183171592) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3187075) (lf 7969741119849947774998) (lf 3187075) (lf 3187075))) (node (node (lf 30239321546787) (lf 117653516124200) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839167571) (lf 138003608412254) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 7969759126551875895304) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 9060565032) (lf 7969732118148251156512) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 79791760605869319544422404) (lf 125353386082376) (lf 855785095679164458) (lf 79791760605869319544422404)) (node (lf 12886352044) (lf 963870381587251254) (lf 12886352044) (lf 12886352044)) (node (lf 50033349713947) (lf 1130534358689366042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 6272631652368769122316) (lf 3227943) (lf 3227943))) (node (node (lf 14295408773) (lf 105557411561496) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 125351439925306) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130522266477199422) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 720657311219318804) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 1117010363385823256) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 963886874261880908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960527) (lf 6051225685288554807304) (lf 7449960527) (lf 7449960527)) (node (lf 117656804573195) (lf 6051252716781923729434) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 22542605918217) (lf 116555346772008) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632852) (lf 1130514566271811592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 892989) (lf 7305766411889671651336) (lf 892989) (lf 892989)) (node (lf 963864887586111532) (lf 7969903254934091546656) (lf 963864887586111532) (lf 963864887586111532)))))))
set_option maxRecDepth 524288 in
private def p37617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489e8c991f30c42336a900c0470105477604d80c68c43476c8db80690bf20aec8e5830f062a07cc18b80c302ea06740ca801f006a06bc0dd83c7240218846438c6d14d7056c60d462180be48845358621045e08c46094a6b80be32a453591dca4433064635920582b63212900c199018646dc9008c4ea3e701a48f981bb240a47cc8c9922102ea06740cc8195031e0cd418782a5244d488e91180c0a45f1d3c3295227812a47e466d9227009e48b60348082a41309746298c8918de017c06d80d3021a4824915c65324531d3c3235227a426314c912cbf700be09740688c8918de482409480db2447192489d810ca43b48745fb5221812a487e03480c6a43b083c67a521b8182192c13c92198c561aa290bd21518f6061c623521582fe060c62e468b800e0df2004c25d0bf209d48cc86a10012017c031861d189e315c3459143043e156462c5213811e0244635521198d605fc627520f812a463a8ffc75f0c9d47ce8f980690b5e47fc0f9520d80be00fc0678129232b01e406091950c6d482e2148112a413314c679805f07b60302903c069240b0aec0f952038e7e1992535c209045e18840418bfe8c43098c04885f907aa1564535821f0d1a188432280c101a6318c23e8c94a40300c48e480350bf206740cc83c718a2312c6238c5918ba08bc2ac847d14d547fe15d829a994b32945f78393194d47f610b857b138947ee4d1857b134147ce00f8605012a47e48f4c24f015d4776131809119c632a46488d17045e034c1ed9198a32718148c991dd012a47a48d091f3049e47e60e1822aa3e746848f68cf6a3e314341c151ed864e46e615d830ea34347a465791dd198a46840ff91f0a34347a46578cc5036201848c9822d237202d405d8175234232648e88ceb062a0c448f0c2a5062e47828dcccc523ba02548f68ceb23e646e418891f7864e47d68e680c6a373464c8ee824719b2097c0488061033a348c8c680c10c8e189433f919d054a46e28f9d1dd23da33ac8e88c99019e47c660491ef808a44728dcd1b9061d47b68f48caf198a06c48ee8095232608b4302826b049e08ac01891c918fe023c8f691eb01a632648e58cf6a3db477404a822b004e4634063819d1a4547ae12c80610182466432383170c4a0c3c33f82a503cd47a68ee91e7809e479604a80aca35346648c691a8a3c705fc08651e184ea44fc0f351dd9852464c8ed91d1193247840ca91dca3c3464c8ed91b90621477e3b08660a3bb056c63f51db8c0a094412a91d78132475a8ecc25523af06f411551d58ebe1b528e9c7610c8947460c7832b0621464e8c98cf6a39f46543385191a322056c04a8c28a39b16bc2d1806700d20b448c451cb831e0ca418851c9832a45ea8e3c0e50231471632a91c38e7e1a028e0c10d00f246fe327875f0c6d464e8df82d7232646dc66c8311018609fc675822f046232bc8d98c28a37f464c8db8cd9061e0c9c675822f046232bc61491bd812a46ce02780aaa327464c8d98cf705ae0c528d9c311232746cc8c951bb8092020a8c9c5f9100606540c79192a3730c9c67b51b78132089a8dac62b0d0546ce2fc80c3033a06546918c7f08fa0f1468d51b1a286115a8d7c04501051cce3b38732a35b0af408c51ab8d060304315864aa33717e48cd51a98992348a8d3c2bd06520c3a8d2c5f92347025c0a951a182ea17e40bb817918fe31848cfc097233546760da81e6a33703b40ab519984ea465e06086a1232b1d7c321519398fe32648c8c15902b63114614918f809a02aa8c6c5f907ae0f4c8c5cd132286346a8c4c0c50629461e8c18caea30b01a48c1c1bb03e5460616c85f0a2ff01a40dd81f4a2fb012c88e517b8bf2441604b81568d63170488246338c661ac28bcc4710be545de0e281c70b6d45d61ff86ff0bd218c6318875aa2e71b1c1915171829205b231ac7510c6a1dc48b7c5c10c3145468a886b2a2db0a2414e516b8bae0b642f951698bae0b6c2f951678d9e0c8a8b2c1bf006d458e31a86c6a2c31b1c31a877122bf173430c515d86460ad48adc6c722b31dcc35551578b7217a28aac10905691d2e3a585a0a2a719ac37ec7570df91976318865c8e131dcc38451518ee61d42317c62f0d5e0ad237cc6f90e071dcc381514f821210c28a6c4750bdd452e2e68305056545262de845b07be0ff28a3c01d00660daa8a2c05506e5089604c81bd0449450e04d834f078d2e0e4f58b890a8e2e0a8a0c277227f19ec3af86a0a27b1b6c89dc73f0ca944e62dd84fb226f180c39187570ed106fe0df81c10b6d113e2ec844f226b01ac1c4513380d60e1a1fbc0eb07ed44c62d285b108a117d62e985f4a25f1324893512d81ca04021e0c09b0781115622a85a7089d44ae267860aa2531304305512797fe11f4601512588a2113c2ec9120a247026c1a483c0a24301ac1a38388a23f01941c4511d80ca021288dc3ef07e216d488b829aa233180c19087650ece1b2288bc1d903a600da88ac49f076615a4889c4810c061c24888c7730ec5443e2dc85e709ee44363a987218ece1c82885c6030d3a1d143b55109896612241ea8614a20f127c1d98486a20b179c881c61722031d4487fc7730ee143f62dc85c508ca17a20a8c0f102a143ee2d885a703e614ca87cc5b90b8e17a287bc3e907d600da87ac28306020bcc17550f383c608422f2c5b90bc9) (ReplayFast.packedGroup 6 0x4a361eb826d04e6314c637842901b64a5292ec5f9147a28ec912c4b119e5482e12b8259196147ae02f8cd5199e48940c3920aa31f017c5f98cd7199e04a41cc8080922b245492e91eb251a463c15d927f17e2082414c8c9aa31f245492e91eb251a472c9519285236e484c2fc9189061e0c5418b819d231e313465892931982017c12b921b25330f5c1e99298a31f07cc00f81bb223a463c603820919594a368e5928d00d20aec18a81f30186007c05589a2a51b320c9468c66a3d706548f5525d922a472c47c92a524ba06548e483152336007415d911d189a320c0948bf0a4bb17e44ce8991239605244d1925924b94a9648a88f90bf226744c89221254e011c95252a78bf226744c8891511f2488488e92a5829249768e58c6717d2318c15d8129062a0664623522181ce47228c7c20b041e0a645f751418186463a4d1d2a51346302c0ac8c0e934705940ad8c2c923f034c608491593464adc8e586070b5a447400e80470092012c95391c9235a10740698915228207f448f51419862048c625491fa36e45044cc80f91869245647c81fd122a17e448f8049029231924d1d2b7239646dc94389a3003a46b4910914104064ab45f6804f00a62f8c0b28be49347268c92e91ad80ce06648d6525da36e268c8e492b723964a1c910914104064ab45f68be717d2497409192bf85322f9292ec5f9123e052448a522197e632146278203025223e28a0c25900c2161c28691412491268e95b91cb250e4afc12c81dd00c246dc2fc85af0b5a00ac01991eb0332161c1e3850d032a02ac90980f305324ab491085f9133a268c8cb83b524b94afe0ba91eba3d60c52942d285188e05dc62452bd8a6e450c92e52bb821a036c06b8c2c8b07018432486810182160c0f752b784d64a0a955c21f255303048e9868c98274aac6098c18a3d70b5c1884a19898a114a30eca192326469c951861d23d60f541ec927ca3d7464c8d392a31432187406991eb17e602448fe8205180d47ae04c8227045608b48ed8249006206bc95691c923d6023c5f4461d81a6080c30e80990456009c018803523924aa495c808f0f0e04a462352a98bf20f541ed83c71a2e18960ce80c68c3b080c312861d07aa4a2c62c81290afe243a94ec5f919a2450c667462581221e1c0948c4e8c3b080c069806104ba030432186470c3a189431b867f23fa313c0948079121e00142bd81e8a3fb018412e80c10c8e189433f86430c3a1a8494e4a19a34e01848c9825d0c4217e42d585a32552472c9438bed04064adc64891430a6e323c1ec851b0fb6286495c8c8523fa465a95bc06104ba024c1ea80c10c86191c30e86250d4219fc95b8c8525730264113822b045a06bc8f552b780c2097494ed29d23394ad62648d16a56706d428d81eea56301848ce81ed0a36333a957c74f0cfd4ab60fe820317dd4aae11b823119394aa68e5806501064a9e00e8045008e4724952cc11185e058463152a383320af418a52a18ce64a5e3a7863aa4fb17e45ff914317f948ee030820324f9469e310923b00ce066415e91a70232466c6338c8301ca4a360ac8c32a477188491d9293189a4a340bc8187252e320a91dc08b011e02446338cb1032a48ea949c0d117e20194949528d8c423134946805f23264a6c12e85f90182190c323861d0c4a19c432992a11906063c194830f054a4a5421084bf198210942688cbea5434a84094812317e249fc61952a1a51a017c08682a5061e0c5c0d4529f8ab232f294ec2a5061e0c5c13d529b8bf20f541ec9299997a450c65d52978992330294ac05f018248ac089529381a203345f891af182d4a3606a80db25194a463b986b2a51f144428d8d10a51b4724633528b8bf24a2604d83c4a50f034c0688beca50b05e40bf8c62a50718142c75281884a2eca609c22f182549fe023911ca4fb00f403c527b8b5e168c0c791cb05a20c5293cccbd0a36342a8cbd19704ed49de152919ca4eb17e46338c770a36450c63a51118b42180c8888746a4e749bc30c52718b7245bc937c60322221dc2936cc21246e3092934c09324da01840cc923719aa060c93480c12332191c18b8625061e19fc15281eca4db019c06880cd17e649ae8d78c18a4d3066491b8cd50306024c030822d24ce030406880cd17e6496460c526780c2191c312867f03da49961528314a4c7024403081b52492087c33e92618ec21a32914d2290cfd497e0309248a4bb32f45ff924901a2450292dc6430ebe190292cc09524af0114055525587aa0f64685462d8dbe0304316864c8c5719ec341861d0c5618dc36e868aa4a7191c06052518182190c323861d0c4a18dc36c868b8d1601f2927c74f0db1493603080631975492e0d7822aa49306d40f4524799c2491628d833d0705490e04a92418bf20f1291fc5af0b460b4419a830ea47b0cf42148382a46f17e491b523ba2f648e6018822aa46f112c25f52318bf20f541ec922799c6450c67052098ab20cf423e83bea337025c8cd4009812208c40668008a3e7450c6874621a3e6476c8db91930c424824664522581aa036c8e48c6aa413464c8f9862100d202449139231066a0c3c18882a5059205d40ce819518a6322490492250246020c0238c38a46b31d48a18c76a463489c8c991f30c42476c0c79231183948ce03c8003021948c60348231018e026c405855919e1)) (q (ReplayFast.packedGroup 6 0x209c8bd801d25da020c97f53198bce4c5e30187530ece1d92343c7450d0d4c369868af7060e1aca986d30d105217e496b93170fbe30b298bc6b315ee4bb498b92db25d217ec0928c39065a4c64636820f18f94c6641485f90fbd4c5e98b88290bf21f7c5f45317a5ae2bdc3599315904e16bc041931380920a82986c82925ae1acc57b88270bf2318c617919b18924c345f6931181064c3e00e8154a61b049449952d78bf24b1496b4c939926312409a8be6992704b40958bec98b7316c64981291801209e1838826a5af2bdc35992db25d217ec96b8c4725da4c3493f8be8a61b04a46378c63065a31b4104930b85323192976c30712654bae0629200a5af019c0728119031a066c63d86b325b64ba417f92ea95ef1acc96d92e905fe212c96b92ed188e2bdc0728119031a066c63d92eb8c264c2463f4af7a5ae4bb46238c2d15ee31ec0cd884b26162bbc975811ea61703e44a04af7a5da30b42fc8afd09622bdc4a092eb01f22bba975c6070b5a4baa984c58b06654c0e199819718ba4bf630992f58b163182976d19b25ae30e435992db25d217ec16e8b0715be152c62f52d78d662a1c15685cd1096213c2fc8afd25b64ba417f894102122bdc96b833105ba2c1c97680f522ea2bbc07e815518c604ac2378c78a2eb16e41f0846b093a45d2318c6310dfd4bb62d782a12306320c0918c32a5af2a1c4a0810915ee213c2fc87df0d662a1c15681031096168c2d68c6725da07e42948c418992115a359c6b325ed2ace193830e8d671acc425884f15660a64981830f18822502559c6b30b5e0a84559877118764bd44a04ab38b5e0a84359830f12824b4c97e46b395661acc98492f725a62a5c1948c63104e4a8c623893301124b5a984cced0ee21acc981829918764bd449952218b82179a359cab324421acc1878ced0ee20a6461d92f512a11ace35992f6a31316bc96146b3a44217e414c82dd23121dc46388c3b012e4bd44c686b30fbe0cca359c2830c0e0cb417b82ed0d661af43b986d30ea21de487c916f08b24b2625784d2a31348842e6832923120c9c96992c8a60f469c65952c985320a0c2fd8c6d05ee268c176804f01061adc5f4875704061abc1595221956617ec2d7829b05424b249819221064e31946369305841631f2981c5af054217e463892c5812e4b12964c2df05ba0c3c43492c918e14c063ba870b8ece1c2a97ad2f5024a01245fc52ff825e2f9a97ecc71185a0ca4631812f25f74b045f44c4181ea4b2463883291882318c094920117d14bde2d792f719d94b762e385e7056608141904ab385e62acc14182ed0d7a1b4c3bc8317061e17ec676877102060b7c8af92f305e60a0c17686b70eae1abc35987730d8e33b43b892dd22960c8c0fe812319460a6461d52f3895e17e42d185ad130612c4979897c95670c5c1878ced18e2025c3b881030bf224cc16f8ab31a02065c0ab801d01ce30ec97ac125223a2fe2559c5f91572168c2d684af09622acc979c47308a145ce02f8321064609bc1368179043e0434917868e8d574894359877322e517ee2fd92cf138e1aac4eb83030bf631c44dac18f06211aae2fd86ab136a31c41948c6e936b17ec2fc87e10fbf062c0a946ab8fbe040c4e385af0b460bfc18389b50d560b3a978c7570ea91f7e3ef8c38a3f7192c06047df8bf6271c35591cb0ee331c48cd8c548d570c0c18392f113ad17ee4e385fb05fe0c0c18389d7136a0b5c19845fba5ea17ec631919b244247246248c2f003a1f7c4878083024a2fb22fdc90f0ee24bd43ef8c39188204bc09885fb057a311c5f391c9003a020a2fdcc39138e26d418782830b9a0ad435586ad0ee61d9c3a886b505da17ec2f491fa988331040cc919b057a04640728c2c9883311c9108c2a9873314c503d19b18dd1dc697a85f9141e4bcc18b830f121e04ac0918c3918824bec50385cb096218643b887730ea243f416c8a1c988331e49108c40a5f711cc2378a1d13fe16e42e085e907c212743a983ff0df71d9c37d52f3a5ea275c97985af25ef0a749108c6e9873048c637922118714bce97c92f325ee47ea97cc2f7138d4bde2e085b90d661dcc3a885e90256243a97acc711916466c62a87df121e04a40918bf9240230ea979c9c7244a4bc616b89b4a5df0f1c67e52df8456332a96dc31725be4b6a976cc7f0c26132463d52eb88de1062974d2df159d4b9e63f92e58c2631ea971c061233a079c9258c6aa5c30c9c63752df860e0c0c54b52dd85e648948b1c32122c61aca96dc305150d4b668ce830504f54b5e0948be8a5ab33f41ea8d04a5a7065418a52d1873e010403e52cf83164692966c539221d466e0c9919aa597025c964c5f925894b1e04b85f9007a30ec962c0e702a94896141830705d947ee16e8a1c922b09ac2d585a3244a464c31089150a5e47ea961d22105394976635855918ed245613592250c4224549615225922a489492e92c3996a07f41018ca117ee4b06024911ca24f449c5f4525da4ba24548e687b7018d4ade0a584b518f5489692e8311062a24548e682c90b0e09ac19a852909924894952921ca54f29b42588a66a54b031c946c01b223948962fc899d0b4616b422b92251335497648a91b704d617e42d185ad02ea06540cc819d031e161c9098335247e14a41878457054a49746778cf3251a4a4e4ce84b11335) (q (ReplayFast.packedGroup 6 0x4cdc0c5819702ea030c02e9359258e0994617935b192a04a491987190d0646740f3924b19a948ce02e863f0cae48ca617d359258e099499b818b02ea017406780c918224b2c1238c2f190a049406b919d238a04329add359258e099499b817500ba4d6c39f86490d02079c0f6800d0a1a03042c3935d87b646329add359258e4cdc9a9935aa45348a40f6535b8316184c990c58b19314b1e99b8195031605d4061805d0bf24b1c64580cf025201e431b875f0c9e4c829acc18b03fe081c9a59337027e0a140cb817500ba4d44999873f03164d4c64b53578bf20c0c54053559922450c64753538caa4d0a9a8ccad2646335a9a7c61319b14d36642932319014d2e0678c96a68705d4061805d0bf204a4990d32102194cde0ca9343055a4cdc9a4c2071a05473e06091cf03514d0e0c58195233601746248c55019e09949a18333266a080c18e9347060e20b29a3d19b031631240ca8c55063a065c62e933d02ea4d1606086430ebe1a8413d5343a3364d0c60680c30bf205548cd818b1892039c0b28c2aa687466c0cb8c5d267a065462a826503163124067817500ba4d0406086430ebe18dc9658c2b007a04bc03c81ff17a2312a9a0c091011a313c99fc24718194cf62fc83d307ae31648a18c56a66f062c0ca80c300ba17e415692c71916033c09480790c6e1d7c321864f266e097c665933b84564ce60188154a66f06540c58c8b0252033c0cb8d0102ea01742fc92cb1876035c087842919f6450c67e809307a6030299accdd055a3142999c25f036a02443248681018207bc286857d0b0e46346915331a5b62b3a8e9c0170182474c30f532f81ca0a72996c64b043a1a4e38c8692a653327c8eb8cc6a5af4b5c63f5323837a4ca296bc2e719b14aee1e38ce2a4b703948d64c398c9a0e0436fc6c50dbd091e04a8247044d30b692d80c090671914060424b841e083410385470a9620cc1258c2d193632cc14c8c331872319c0b0932298732f448d28c17031605946414c31819e4b3c6414c2d841e081c2a3854b041a20cc12585af0b56181497991b9185a30c42828ca319020a8464e92cb18ca0b9c565830515060b0449f8129189530c68dc8c3900d20a648c19303054a0b04618931d257617ec617812918554aee96b805d00f618dc3af864f25763124615816518194aee2fc92bb021a025c990c0d502a94b5e0ba91a5250930e6034805d193e337464381bb053205ec0678c37007a04bc03d86370ebe193c0f982a50582314406b810c985b083c10385470a960834419824b0bf24c846168c6d0fbf025c3ef4c2d841e08342a3854b040e20cc1259321237209fc9678c65187231c414c81d7185a4b5c181894ca64346e49798c3925ee09fc99682e719460a64990532da5e6327414c9303264f30d40b08c18a5ef331c1738cdca5e702648fc4c398bc230e49798c51193e0a6461b8125126d4bce2f08c39034216e413f92f70532075c565893f25e6170417d85e9264b4bb419252f78b5618142828ada98730b0416f424b8b5e168c14d8cb519b606ec03491832652332412592cf23a231bc1678ced04fe0b9c0c681d71086031a125c5af05364c0c03491831912092c0818c39264a3222125c5af0536168c16782ff25ee09fc125932582b63072419c5af264a01a4993829b19b606ec8c19329199220cc17f91d125ee3224995c15b17a23072419c5af0b460b3c1988ced0206063461c82e71066031a994c099048a08a2993c06905ae4c9c8c18c9ea64f01a42fc85ab0c0a460c0f991ed065a14146518c81005a00c401a81c3193a4c9c0948c4b23360464632819b05ce0f1c6558af908fa32a2993c931060e24fa992ccb5193632cc14c832d1866320c0b2932397a2305a2fdc1250bf5481e0dd920698b7324c62d5321994630ec125931f82c2307a98ec0cf0192321c6408bd1182130c601d803d1862302c5e88c36a62b036c086530d85ce0872985c097018d1a1e048821c8423488410886870eb148862dc9220850b0a1496786b2a5e704cc0968c2aa5870be41378324a2e70bcc18183208eab18141158252850b054c14282d70ea9209e0c3818522de0bb43d6c7750d6b1d9c35a47558d66466c0a985af0b464b0c16745fb825e3122142c6b32336054c2d785a3050a0b3c143c19506210a163598153054a17ec985882712821eb44a882f30eaa0c84135820f04060b644c685b90d6248842bc8753234e1d9c3b886b505da0bbc142828722e51d564a086b32336181c36486cb0da21d9c3ab86d30d6a1d543bc82ed0b2a166430c84af25e626342f4845909a54c2e8cd930b025e04a49658c2aa617466c624812525f74b2c61746b38d6630b493f8be925f631f2984cc652607092c13f52fb8d6630b42fd820d261631ba5e8c095049646ca57bd1d118d91ace6378af718ca4bec3598bd102a617ec16c92d7128225444c6830305e631c415d8c670406081c190922125db4bc436552d7825e04cc63184d118f12bde07a85af03920a82413c94106062542359c0f502a616bc16b829c82a71acc986815325ae30b457b92ed262a04bc5f441538bf2025c413819702a5209e3598af725ae4c3441383072606310c0918932a607068496d92e905fe184c9848c4502464bb2413d19b03424b6c97482ff2606466c413531b8d26005c38c8628a5ff184c63048279856) (ReplayFast.packedGroup 6 0x4dde12c827aa6eb080c9b7c20719d14cae09480cf02ea4caa60ec1eb054a04a4067817515663074650932b993a30c631d874f0ce606a260ec10b265631ba0f5c10b02ea490460e8c6d18de0c9c0f54c1d82ea490409480cf00ba023c98a864f0caa056c3af873f03d618dc3248681193a30c41938c1c993b01740ff803f00f1307660e8bd11941186e9a181750c364dbc1368129019e0684061805d04ca47040ff820726ea089c9bb93150ca6056c3a781eb0d820ccc18482e718322f4464e5377821631f29bad36f0c3606840f5937384fa0cca9b7c61b021609b409480cf02ea01746338cb7262a4dbc3298c1702b21d3c61986c122824dcc658826126cb0b9c184461b821609b409480cf26ca319c65b936f182e0564619914126e632c417393750c3624d29bacc33196a181414c824ea6e708b402e8247049232cc64d825b041200fc13a807926e34a5c352536f8216056c633461b82b230cc13e914084db0c5c13682a5061e186c9b2c2ad26854d4e0618039007602b460f52df818606bc0da92dea6a3131467f5343821631c4061933382b2056c61d8c1f24670134056461b862e09b4152830f060a32da136c3170252033c081810b02ea01740f58c67011e4c5432786550ebe1cfc31b86490c3603041368c9b007e01e41068cc284db033c061805d04da01e401c803b182e2f440558cb30492482a136c10b18ce09b46598bd1102b056c60b461b8bf216bc2d585a325364a646628cc10b0e067416a8cb726ae4b6c1da8cbd228614ca0f5c129019e042c0ba92410c3631b40f58c65264631ac12f91c1040e31f20f5c129019e042c0ba805d03fe06c48e0923304ce1c6463f868303d5186e0ba92410c3604a4067805d011e4c5432786550ebe1cfc31b86490d02205460d8c31007607fc03c52418252033c10182592381205602e812902ea4c5432a873f0d02193c3af8637019e205492091c100f2099c002803f195a07ae0f593098a1a161a920c1ff040e4d42656ccd9264632ba40ac05d025205d498a86550e7e1a443408649011e033c0da825f018207bc286827f0b0e08b410f821d266615f4173819d1a09186e09480cf02ea017430d808f262a193c32a875f0e7e18dc3248681102a080c0ff820718624c0c6564c3182ea4ca40da825f018207bc918850d185f161c67548158252033c0ba805d238201e412c825f04ce001401f932903d6091c286858719b1186e09480cf021605d430d91c104b2097c636824718d5186e085820303fe4c2463641fb81864902085c0c30bf2065c40a810b18623302085c0c30bf24bcc0fd861b26c6042a30dc091011a024c60c85fba4863342085d2f3031606540ba805d0bf6332c64280cf0c36042c060461ba5e609a412d8cd906ff162c663410b985e062c9798c8502160dfa2fdcc2f0316466c2fd861b03f6042c617819502ea0314061805d0bf20554018803301aa0f1c08686550e7e192436d80c104c2098c0fa8cfd1a0a1434294923d19f5186e0c5806d019e4a1c064861b190d4ce6130825719b91b562c58d048c3704fc142818b019e30449219353192107ee979810b185e062c0cb819502ea01746808c9519aa033c048826103f603041bfc6470e9e194c9a141fb832e030c2fc936d1a2e0f1c0198154821730bc40a818b032e06540ba80c5018601742fc82a5267233046808c9525e6033c0948cd5012209848c18cab007e06cc9b2920d00f218dc3af86d50c364db468b9143078e343c01a8337069207ec00b8d070a1a042c1c9837ea6db0f441ea8d0f1a464da62948586a6cb4ce40cb82a5102a33048c18cab041a348299dc5591a2d4ce640a80c30bf24ce4618cc31267632c2618c81526d24a64617818b190604a40ca8cb7186204fc142817500ba024413080c10c86191c3af874f0c6e1b649b28cbd0ab233146618079041e4dae2c58cb2a6d300f49658c32a6cf0174020839f00f54d9640a9299185e030c02e85f922860f1c65d8337069210a41bd839319714a662fc9298a6c70f4c1ed83d7231a161c2949361878a342a9afc26919b14d4e2ac9320a68f4bcc302858f0a52333c6708c8f19f609840689341863a09ea652c0c300ba01b42fc8ca922860f1c6538337069210a4652837aa3e3031406185f919fa450c1e38cfb006a0cdc21491f103f54ce615280c5018617e499c81f2a66f3274906820d19ad460e0629182a30f0a940629186a5ff14a4653820d1a214bf6104820f19594bee1c9837c985f466c0cb8c5d267a065462a8815189a4bcc627826103163124067817500ba024406086470e9e1b64321875f0c6e30bc34592fea58f14340fa468b80ba161c294850d18ae317c1cc868a985f466c6178c51041e317a617d19b032e31740ca92fd18a920560c58197032a466c0ba805d266e30bc6248c5518ba033c132933d102a4d0406086470e9e19fc92581ff18964c8c62781b503de14342c392fea497030c8ce81e72496313a40ad19b032a30bc62a82650316312406793370b5e168c0ee82d500ba0ccc6288203063a20549a34c2f831601b461792c7019e4a1c64352c7985e4cdc09f82850316065c0ba805d258e080c0ff8c8726524ccc39f9352a58f4cdc0c5919b02ea4b1c13291c10bf717ec09492faa6b7030c8ce81e726b3492c64251c180ba48cc38c868303ce004400291c0985f)))) (q (q (ReplayFast.packedGroup 6 0x311c0478c49019e31540ba805d04d60ccc97491c318c215f49ab431f818606bc0da822b189d01be02e80090336067462a810b188e31340c88c49019e01bc132867b0ebe1a8418f827b26690c7e0cd800903223124067810b188e023c626819d18aa09940ba805d0d061c6432580c10cfe1d3c34781df189e06d417382230afe4bd20efc10b0336311c0c88c49048e056c606406f811e09940ba80c30bf2492c341867b0cfe1c643af874f0c961a8436080c106120b9c627822b044e00d411683c704ea316462883d525e900260ba805d0b5e168c08181df0d4e0c7c00482ff04ca0ab416a8583236201bc25b80c90daa06448d4935b182219fc123874f190a1b049b246d5855a0bfc081810b033e269c06d82ad04ca030c02e86d505ce32840f681e70a1a06bc2c3822b269d32860ba86830e32195c08984b10356326a25bc2ad0b0646c406d808f04ca0bfc081810b02ea01749a6819f134e32840d881e70d061c643258657018212dc089534d82ea0ab413285832382040c0368191098a316a9a5c5f907aa0f649aa49a785fe042c0cf8cf319ce0cb464d814914ed01be0ef86a7063e002415681030b5e168c17f82d50b0646c4132805d04d60344971806f2352269c69151a9855a160c8d882ff03220ccc9bc49a7811e09948d48cd505ce269a8d4c175018617e41158227006a08b41e3919907aa345a037c05d04ca0ab42c180d125c646c4047810b02ea030c03786d50c2646a496b9321845a089a971c5870a1a44fc0f651b184ca042c061932b25c619ec3af86a10c2631fc2c58c6d01a209ea2c1c10b040e31f410381ff04060ab4132817500ba023c8d88c8726964d340da82e706121b04361874f0e7e19fc2c181ef261232628d8c1ff04060ab4132819126fa328636a82e726523284196814919353286664932319411b562fc91b11501002635386d52692042c36a8c7103be322c35381030c524e0418f932119da00249a98d050b0e17e42d585a326b214ca9a9c10b18e2023c96f810302ea01742fc826707b64d5c99a938303d21a0c38c864b0dba03049a980c919fa307c23e8247167e4e162ac8ccaa70717e428d8cfb26b3450c67e847d13a54d5e133805d01a24d12004c10b18e2023c96f817501860174196933501a209648e18d0507b646641168227199600241178c1f2366328a8e1c2590b0e14340f4913fa27e09ea36ac10303be18a49c0831f0d4e042c93d8c6326ae470c36a825904be321c642827d236d1b560858c63011e05d4061805d19120c9c64380d10daa32642c3850d04f61a943a7867f03d249249ac4a7f8456321236acc8707b64ae48fe8c84863f077c081810b14fe18a418f8c7124f6318a314c191033a322a18fca7f0d4e077c081831f040e340c93d8c96863f040c0ef8a7f27020c5c35391c319164c8418f825904ce1b5499a431f99164c8415882ab25be036c02e862903d21a0c38c86dd26a633f41e9831ea6a7030c2fc9143078e33ec19b842907ae0e0a314c50d0b0e34142888d02863f2f6c047817500ba192c31480c101a20bec9a9831f002e1b241a183450e931d9c3a485a0a6434b7c0ba805d2642079c34187190cae4c5409684d119fd4c8612c82670daa33728e1c6a703be040c93d830f054a01bc12c82672642321a037c05d01b6470c64883d3011e05d4062806d26b61a0c38c864b0c52195c060931502264a1c03784210852323c98e81b1070e0cdc00b51c382ea030c2fc9143078e323c01a84290456044c642865504be470c8ce53819a0249ec64a4a7f862e1a9c0ef8103021616bc2d182ff055a0b5453f932b26f24df49bfc303134d4df61038d20a6f3023c1568265020605d402e806d0322131462d93150caa1cfc340869126b6080c0ff8c87269a09fc0da82e726ef08b410e5357840e325a995cc7b0322318a53fc2ad26ae0bfc081810b0b4616b4257819f060612c453f84d108a146c606d808f02ea12cc2589295124e01cc53c46a783be040c08580c30bf216bc2d185ad18ce320c93d819105aa32dc66086a7197211f465e9143078e32ec22b8035085208ac65882e7234f0c1453f4cb9860a4d5a353c1df190606446609299020649ec65b85af0b460b540858c67011e05d4061805d0bf21a9c658822b044e00d411683c7197a11f464d827d1966034412d921a993717e4548830715911a9e0ef8c8303223304081927b196e042c63385f90b4616b417386a7159211f42588cbd23622b1a353c10303be320c93d8cb704c2064466092990d4e32cc1968cb48d4f042c633808f02ea030c02e80d1243608b4118822f0c37305c8d98c9a84db184c65b41df84da186c0ef86a719720a945598cb4997309b430d81df0216319c09480cf02ea017498a864f18671d7c60ec67103511a9e30d826d03be04a406781a1020605d402e85ab0b4632cc91f91a70b0e330c299820f1862020403c9367074200e401e8cb9197e30cc1a381eb88260daa0efc19d0252033c0858175018601742fc81eb183a4cac9bc86730cea1d3c39f86230c76194c33f86490d4e4ddc03c820303c2077c6368ce7011e036c060801707a60cdc95d53778252033c0ba805d0002000c08793770406078467380c107a64dee9458ce2a6ef1084062805d26ee4ca4673825f249210a4286838b19c14dde0679376a6f304a406781750351) (q (ReplayFast.packedGroup 6 0x1a2c6658c4f26824dc48c742798c0a00242c3852904da042c979921302ea01746188251248609e466a8cd7199e33440ce820f07a21a2c8cb42798c0a00249798c3104a2490c2c3852904da0684085921302ea017412b8cf5033a18fc13c831d18ea31dc1e8921a99eb00242c3852902164bcc909817500ba01bc6878d1707a2465a13cc2570c0a00249798c3104a2490c2c3852904da0684085921302ea01742fc83330c7e0c74173921b04f22b2456786a50d460ed43a787611a32342c31d868d041e0e6410e800500f930c6004826d03424bcc085891506661a2c31f831d1326083c63e8a7f19ad18fe00485870a5201746808d0319f6066c107839918aa09dc09486a901021c6431f4a7f863a0b9c513426d8012030c2fc93630c0a163c25781a102160024979921302ea0174037826d033e1a2c06085830c861d7c350934119da1dc616091828d174ce412d8cca8b0703048cb86430ebe1a849a08ccb045e328a136c1a1095e002403785870a52042c979921302ea017413691b9062e160c12b93448b0700248dc831703324bcc0ba806d189e04a4618918e84db00242578199034201bc9798335061e0a941368257199109b6085800925e6484c0ba805d0182190c323875f0e9e18dc36c86530d1604a498a8c6e83bf4bcc66b82570182190c3af86a1268209ec6818317237233d2037c009021601b497e921d23060b0415d819e8013042c0ba805d00de077c0cc818d0b0600246338c83196e330494c808f019e0304321875f0d4209b46599341041e330a136c58b04d9002613681df031a01bc061805d001229fc64a80cf0ee2162c673831d238606bc0da822b19a929fe2c1826d0b0e14340ef818d021605d4061805d0bf21dc453f8c63019e341c8f9822b006a06bc1e3857d012631da8f9d21318d606d42be4d078bf20f4c1eb923494ff1dc42c1826d0b0e14340ef818d02ea01742fc808f1a0e29fc8d8857d07a60f5c9aa51b181a2162c6434a7f818606bc0da8a7e9a0f023c3b880090b0609b42c3850d02ea030c02e85f90b56168c067853306ea450c68381af002206d4115929d07a611f406086450c8e1d843a786610cfe053418381ec9a0f15f40f483d30cf61d7c2c586a12682338a3b8c26d0406081c2c58ce88013160c13685870a1a077c0c6819900de00240ba805d0ee2322c96f8d01011e033c33b93490af919de2fc83d307ae33f48a18cfa8b0709b40ef81990b06099412c858b19b9160e13681df033232dc12d936a84db077c0cc826d096f12dc1338269196d12de66282651a0909b62c181df031a0664037810b02ea030c02e826d198a31fc64c8d051a46463404780c10c861d7c33b84b719b208ac11381af037a08b465781ff007e073225bc10b18fe023c0ba805d231a030432287610d1a0b9c0da821d045a4642136c58303be0664037810b0bf209b46608d0118f612dc66a82e71a0e0f541ec91a9a3e6345a683c4b719aa06d40858c7b011e05d4061805d0bf2030432286470ec21d3c34686d90446156468b9143078e343c19b83490a362f3e97d8d06896f042c63d808f02ea0314061805d0bf208ac01a81af037a0f1c6558d1703fe0f542be850d0a360e24687426d8b06077c0cc8bcf096e46a413691b1040607fc99451b187b605d402e808f0182190c3af86a10332184c0618ccb19ba089c1168276a35711f467151a983be0664085861318e112de0ef8199031a2f3c1ed810b02ea024425b8c6718e2318c6368203063a4d5a5e7c3db0b06042c0ba80c300ba17e45e7828518ce46a49098c6b24ba03042ac9143078e191c93a8c75066e0d243a78c730db24bea8d4c10b02ea0314061805d0456091c9918035035e303c632808d03fe15f4286851b071231d25e7c1df031a06645e7861319152f3e25b81df0332184c4d3cccb048e056c60f46d58c26332a25bc3db0b0605d402e808f018219143b086e50d1a077c0c68199018617e41e2808f07b617e418f8613196e4b7c5ed8cfd08fa156457e821f077a0efc17182e90c1a12da18fc5f9063e322a360c55915f9160e0ef818d033201bc08585f9019e03440648c631916325464c8c871822091c9218c85063f3244173855908fa2bf20efc06f0012042c0ba80c300ba311c6268c5d011e0c7c99e81df189e08ac0de8c4b03fe160c63082670d8215f406880c9267e3142360c51118bd160e004810b188e01bc62e80c303be313c1158c4d037a312c0ff933d063e023c0ba805d0b0e1434353857d04b2160a2bed1ab03d1077e004806f18ba4cf4626831f0216311c047817500ba097c2be8c610b0e14340ef81e90d061c6432580c10d4f03442c1c58b18a115f60048c4d04be01bc62e933d063e042c623808f179e05d402e85f903f6316423e855915fa183430982e305d2315493d8c49019e030432287610d1a1b9410f83bd077e12de2b88343068a057c888406f8012066c626806f03bf081c62f406f8012066c626819d18aa064462485af0b460b5403792db19720c7c0858c47011e0994067817500ba077c34187190c9603041da928b18b1077e132830503cd01be004819b189a0c7c0858c47011e067462a82650322312406785af0b460b540ba805d0bf201bc0f4850d096e161c6288c610a36315c8a18c5907aa030432287610d1a077c62782e70ab2088a25bc31f0216) (ReplayFast.packedGroup 6 0x674646863b232606641ba800925e617e42d185ad08ae4bec1318c4f19aa10a42c08bb2a5f718ec0cc806f001247b48c1810b25e6484c0ba805d0182191c3a786531912314c184842919e518ee0fd9183191a01bc085800925e6484c0ba805d19963414645826302b2056c0608c3b183e19145e891410ec2328c116861f0d1a18ea652c10b00124bcc909821d044206cc6578cab0ab2329297ad18f19b148d68c18c8d0012042c06280c30bf24b5c1e3918d069231ca919cc4f181a312c8a08c3583664dda184c05d0252043a0fdc00925e632340fd92d70612336491a8c8524a2002497980c302b248cc61a4309991a07ec96b810b00124bcc909918302ea01748f980c10c8a1d8434682e725ea08741168308a5eb32340048375018a06bc2d585a30a5a07d2184cc8d03f64b5c173810b00124bcc909918302ea01748f980c10c921cfc361837500de03142d585a30a5a07e413f82a5062e0c22977c57122214b5e00492f302164b1e14292bba4ba31fa93ac559077d495617282e12221494600492f3190a042c635924b82b630628f9c26126bd4636323874f0db20cdc01a805d07264b1c1be5187854a07ca8c1cc8d06ea042c1ec83d703be31fc69192430322325e614815b193132362c5806e878b18a4680818f19290b8e8f68cf280df0024085817500ba01bc63682e319ba063c0cc819d0c42321c6288ce70b0e4da409480db0a1a33a4670839907ae10a4087913d07010b8e004806f018617e4171923119d64da467083d1078a338a171c00925e601bc6638261021631b41738bd9242605d402e85f9018219143b086610d1a1b941718ce12286338c613936919d6156457e822304420eec307847b08fe30c60dc81b70ae230be17e9110984f09841738013002a05341db822285c7042c00492f3242601bc663826102ea017406086470e9e1b6406185f919d20e64171837d066e0cf495d42e38a1a143c61742338c26339a037c10b00124bcc9098175018601742fc82330b0e143429482e304b601bc0c68191184e0304323874f0db230c461c8d2118be48f42148d1907060cdc1e34c39841e0e645e74c3182160024979921304b605d402e80c10c8a1d843308c751a1e333c62b82e701b6053423e928b1a15309e06185f9184e343c1e99360984f030c2fc83d707a20f1468b406f85c6096c11980090b0e14a4286806f02164bcc9098175018617e464b8c8f041e0e645e783d1078a32425e7c05d24a10b8e11980090b0e14a4286806f02164bcc909817500ba18a41718c851916325c6478c9504ae06641cc83d7189203042148c3885c701bc31482330012161c294850d02164bcc909817500ba06340c78c550d16340c67d8d01073210a41eb862d070108ce037810b00124bcc909817500ba188434582330c52322c6388bdb1a0a332c680818d055e315406080db0c8a18fc3b0855908fa198434686e5029a0ef41df82e905c6129c3068015068a0d0c613821e846708cc00492f30c421a2c037810b242605d402e8c8d055e0304618864718c63214199874f05ce2b3c36c8559179d0abe1ea82ae9863064403780090c424bcc3458233191a042c909817500ba030432186490ebe1cfc35086c30c264cac66a82e706120a948c18c3119553236085800925e6484c0ba805d1932336496b81911a46463406086430c921d7c39f86a10d860c248c38c31841208bc13a423380124bcc310868b00de042c9098175018601742fc8c31046631fc64c92d7031a06446308d2301b6463406086450c8e1d843a786610db2053423e8d1b22860f1c6898337069210a41bd83931a1108ce02e810b001201bc31092f30d1630c490981750466492c2ac82af0182191c3a786d9179f0abc061805d0bf2184c2bd8bcf032232448a183c7191e0cdc1a4837d072632325e7c0c300ba17e468b9143078e343c19b8349179d0abe2fc934b07b647ca154c2af05524442119d2130d6608cc925cc85246b06448c7c61319a908ce18c8175018617e4173860f0c2608cc8c7868d0ec21914060934b23e70f640c891a8a3e3450c68b518f844209bc4e342338bf22bf41ea847b08fe030432287610d1a088c11081b9036e08b41188233222202c45e64c31a5e6484c0ba8629191631c45ed8d05199634040c6867718aa030406d86450ec2198434686e50c7e156423e83bf06860ef400a814d068a0bec253860d043e0ba4613c233222118fe0ba86770182191c3a786d90bf233f48f89143054a33ec21492948c7700249798ccb0216484c061805d0bf200fc0d98017043e0cdc13cc55925dd01be302806f0b1d09b6094931483bf495468983d11a3502be680819b18a901be13681a102160024979921302ea01742c3852904f208b431f8257045e08c431d81df033a34840378c25015e490c31b8d170ebe4db43b8c643018118ee0048c31033632ac3b88cf283bf068419982790c7e042c0ef820f04de31f468182e71269077e13c863f046208b400485870a52042c979921302ea017431d80af1a22077c61383d12486346231dc2790c7e08c412b80090b0e068408592f3242605d402e86370c761d7c3a786430d4a03049a3934107a2307c67ad24319f930c6094812f189630ac14c8c52815f030c02e808100f20e6401c80af184118fe00485870a5209b4979806d19aa335c0ce819b041e))) (q (ReplayFast.packedGroup 6 0x17ee6218d1a83f70024979806f019205740c88345031e0ef4173818d075e036c18f80b70216484c19e847d1a4630942ac81fb17a232aa1decd01183e11f467a43af987e490c606434599aa306423e85fa863f16b40ae81910b4606341ba8457031e01bc068800925e617e4353831f0b164bdc673834388522bca18fc06f01a205740c880c905d3162c60d8ce7248646aa0aec06f01a2033c0048c8702ba47b4644415d80de033c0648c112486324400492f3190a057464c85590bf2322c17482e715fa0ec457542e980de033c0648c112486324400492f3190a057464c855901a202dc085921319160c7c1738c950336312406d931d03f7017401f81b32636088a0aec06f019e46c2037c009021617e40fd806f18ea450c9b492d680df07ec037810b00124bcc909817500ba05741d7818d031e0644157918b018219143b086610d1a1b948c193690bf2460c8a18ca5191a48cc06d814d05ee0b9c1748bdb1a0233f42ac9275077a00541a18345094e1834977821e991b31846468d04a307315c6678cfb191b036c61ac2e702990ebe6469191033a05740fd85f9230630d48a0914325aa0b9c57e857f199a0ebc5725141a516077a61ad183191a00240fd9191033a0abc0cd815d00de042c979921302ea01742fc80c10c8a1d84330868d0dca450461a91432466036c0a682e72686322a919cc5518b247ce6139274986b33ec1738c34a307323400481fb23220674157819b25e6155c8c1519180124bcc8c88c8d03f60abc8c9826300de47b46645191991a002403781fb2316057408592f3242605d402e80c1232247b40cc919302160024979921302ea017406086450ec21b940ae85f923e648cc8a192350026036c93a8c58a46b48cc8f98c890bf2450c085800925e6484c0ba805d0182191c3a786530c8a1d84372815d18a60c24210923524ea33c291ac0c5066e0e1a919c1fb19dd47ce00492f31991464632287610d1a19849098175018632948a091912666322a8c8c5f905ce30d457e9143231b184c99d5141993234148c882e7045a0534008821c994b4bd4665464d8c9a03020aec1fb00de042c00492f3242605d402e85f902ba063c0c8863f055e18ec8c580c10c8a1d84330868d0dca32346159143187a30c4621c6131a2d30c625082e70ab211f423f8c270442088c1dd8bdf0c1e30c261fcc5d08fa316261ecd2308fa3332615cd130c26343a314cc6107aa3162311d2f3199e4da42ab42af855e09841318cfb26d23412157d2f31996333c9b491f282bb310c0cd815d191a188c1578c988c47002497981fb0aae02fc0a3814900de042c9098175018a01740ac815b0c520f549458c59187e308c6858bd1228232a4116803f03660874347874f0c46194c00b8309066e10841c34629829233341d6c3b5075a2baa2abd29d07aa33620aecc430336067400492f3194a0574154d1f325f90576621819d033632940a481fb00de042c00492f3242605d4061805d0bf2030432186450c8e1d7c3b0874f0ce2198434686e50ca6460c61a914302ba32643148c91184e15641dd8221014e08b40588c1082bb051c2508149033606740fd806f02160024979921302ea01740ae815902b630ac0948309262a0f8c15281a9187a46342a885570ab233f45ee82a8a31b4b6c9a14c3d854a2f846828ccd25b6156c2a982a8985730ac6068bd1246530d6647815902b630f46108bd1228230d4653518382160024979921302ea01bc6428c4f24a22f4499b4ca583f601bc085800925e6484c0ba858726d2323c62b8ccf19f6056c1308c2117a24bfc9068ca69887042c00492f3242601bc0fd918b02ea017431d9183033e46348c98263018219143b0868d0bf205246528c431a1d32960a4810b00124bcc909806f03f6462c0ba805d0c76460c0cf918d2326098c06086470e9e194c36c86450ec21a342fc847d246a450c6488c5902b2056c61f8c2317a245041168ca4a46b051c0ba8c8f18ae12c4184518d80de0024085819f23da07ec9b48ceea307002403781fb2306462e2fc858b26ba343c9b691f0a307002497981fb0c76066431f826105ce042c909817500ba17e406086450ec21a3464691831a1e348c621cc95228605640ad8d17188630942ac9141045a08828c1c63f08fa184c666c5f9231518fe2fc8cfb1a02450c23e8cfc8c774a7423e8cd483f7042c00492f3242605d402e8c8d230607ec63f8c6b246a098c06041fb83f6323400492f30bf218fc31d8afd199a06746658d05231a48262ac8cfc999b17e4995863f0c762bf49048c8d06ea042c2d585a3033e464c2bd852d15f518ee9959209230632340a3863b033a333497d532ba41207ec646837500124bcc2fc85a30b5a06840c78191078a332c682918d18aa115c2148cfd0ab211f45d952fd9996098c6824ccd80124bcc0858175018601742fc819f2326098c6428c4f19aa10a423e830919a219541e3873f066e0d2436d837b07263332904c1fb23063234085800925e6484c0ba805d020606640578ccb1a0a098c06086450ec21b948c6920919f94636085800925e6484c8c1817500ba07ec6468d051996098c06080c5018617e41e3918d069233e231fc1fb191a0dd4085800925e6484c02e85f90b4616b40a4814525fa06840c6818f03220f1462a84571996341421482631766156431f52fd8c76) (q (ReplayFast.packedGroup 6 0x4bcc19e800900ba17e425f842106f60e5c28c51839956051c53f9182a363002402e85f9197648dc62684bf01b6108421c810f025a32fa8d5c05d266a3394628812d022146462628cbea3170cf402e80c10c8e1d3c36c80090bf2462a53fc099001229fa8c1c269011e060402e80c10c8e1d3c36c80090bf233446589191199e48dc8c18c4ea323002402e85f9067a462e28d86a98d520e0a655c14702160bfc00485af0b46336468d809923f2331465581df076a48dc16a8c61055a05245434cab99b202648fc8cc505fe12dc0c0808f001201742fc80c10c8e1d3c36c8cab1a2648dc6309183897e036c156913f88424a52655c33d19560e5c656c4c51a3d32ae004805d0bf20dec354c421097d0d16323874f0cfe336404c91f9198a0bfc25b800900ba32b40ff81b10456079c0138031054a0ab408c8c6082170604047805d0d524bcc9b48ccf17be0d1436c874f0c8e042c06046a98bf2002425f81810b16212c3548bdf246e10e45798cb119a6331c627812d040630c615691c097bf0b8c0398cce85c70dd41e882e29097096c1328cb28d5300242c58181011e017406086470e9e1b6433f834510964c24354484b8bf212fc2108181011e48dc5798cb1054e313a354c05d1976333c67080990456080c0d781e8868b17e400484bf084201741a2833d26120e0a28cc4c519a50d161ba82e380e63342153c0db055a4a520a3d28b028d09b669182e304c60f64047805d036a0a9c28d857d0406339a0a3c34504da348c0048d17028e033c06880c9192a339c61291d1012a34041238cd50ab20b9c42580c68a2b143c58143199982348c2d585a31a1e14dc11cc51b1605051e1a2826d1a46345c1ea81471a0208e466a855906320b8e66082e30c410c661a2826d1a4608e466a808f027e0a9c673820323fa4adc4e342a780121aa41884239811e002402e809923f246dc660822b062a0c441168267035e06f41528317195607fc0f386830cf61c643af864b0d42030413a817719ce474464a4147868a09b469183d5011e01740c08269018219143b086610d1a1b940a392f3186233520a3c34504da348c1ea808f0302017413480c10c8a1d843468cc1028e33542ac82e7036a088a0a3c26d19820d1469183d5011e060402e8269018211ec23f814719ce080c04c82690182191c3a7867f0c861d7c3508bdf04f6465c18c822d045206bc0de857d03ce32ac28c8515054e08e48884147813219143b0861f0c861d7c320826d011e017412382270456309411681af00760e241d88147002d34769838cb49a13026c2fc860d8c1a0f1a682d1931a0909b6945826c99eb01746628d1319d634241018041072601f21c4c03b015109b61a2847d1a360e24668826326ba060c047805d04da030406780d11922338c8e88d1c84db0d1423e8d1b07123344131818300120174323874f0ca619fc6798cfd062a0c441528cf5197a09b43104389868a11f468d935d0306023c1c480d10192338c1238c229a3b184c67e426d8592474461f826d19210e2602e809923f208ac65e8027006a06bc0de8267195207fc2be850d071249e267ac05d233a080c678832719c533ce3098d1a868b17e494483451a2e052404780090b16339c5798d21041e3354679921500ce1efc0634cf384ae083c06885870a1a01745ed8d0f26d233040da92490afa19fc1da874f0d1e088a5edc0d107a230e23dec203227e4672354c32719e51a9e06880c918351a9606883d70a2630e21a2c47d0306023c004805d068a161c2c5850d15e64a2c67e8cd119c6346418880d104ae083c18b827b0d4a1aa43a787190cfe192c92480c1197a0f5c9b48d0a868b11f40a480090b0e1434579834525160dfe004858b15e6338c68c820f06fe1ef4063437f99c61814353434588fa060c047929d068a0dfc66b83d70192096c61c4af3813229fe115802703f51a9e04a8c2304a208c43f646639846094431fc23114fd18ee210811a8c1b00a406343bd845e24521d7d28919f90ba62d585a3062a161c164853283f70264063415d813208ac01a85f9078d042e12d837e80e716ac2d1809923f201be29985868013042c03780d1019200246368c0f2486162c96b400980de034400485f902ba063c0c881fb25160ba418f83af00e6340468b8d2305ce1b02039c3af05d24a2c0ae818f0bf20ef457e80730c264822039c2e90bf20ef4004806f01a207ec18f815d031a31840398af3084a134468f407382ea042c00492f324260ba40ae818d031e0ebc03780d103f60c7c64686630e9e194c63080db00ba17e4210810f00e62b621dec3af001201bc06881fb063e0ba4945815d0322063c0c685f90b4616b41738c551a0a33f42ac83bd08a24a0467f43bd89a205721d7c00900de03440fd831f02ba06440c792f319490c7e9b4858b19c10ba603780c903f64a2c0ae8191031e034431f82e9187a310c0fd815d0322002403780d101920ba461e92f30c76063c31f82e7031a0ebc23e855909a23474096894083f705740c8818f031a01bc064800925e617e42d185ad06ea115c18f81fb194a0ef41738afd15e61a9c2ac860d0bf51a9e691842918c10ef62d685a306ea115c2fc8d0118aa341460f8429248648245d941fb863e05740c8818f00de032406883bd0c1a17ec23e81fb19cd1836306861324863092306d2431851) (ReplayFast.packedGroup 6 0x12fc210806d0b5e168c15384c9098a145c91b82d51892316c65c81a88a2f323c6868135193a056c6538bd1184108862fc8009097e108402e8bcd098a460c110416384fa089a070c58b183a0604047805d0b1612dc06081430bf203841ba914302c6145c173918d15f9145e035800901c5058e0c0808f00ba030432287610dca1a3433081430bf20d1466682e7036a309c1dc883f043a029c11680b11851038625b8143001217e42d585a30a6e30ac070851b119a2bec17380e38c2607ec66a40e18c8a1d8434686610302050c04785f91a462f841a282e7036a2bf40a6821d15f6184406c80e301c208b417e856b0a2e44446228163241e30a2617c1b5184e2bf40a6821d0ab70ee42a9855b0c22129c07180e1185d444e36b8cff8ec21b9260eccc10c2633124e2c32d035918766588247182d0cde66285131a4908861ba837b07020cdc19e923524f2346a0a3cc1f048e332a0a1c009028e08840a180cf01a2032490a8d1122260c4404a91f68287051c004861d183a050c18883150576132419a4143983a18749798143044217e467d8cdd22864da434592d51389307630e8147001201b42648c1d062a0b242628c5b243e05243c84c1d84d6050c30e831f2516088496a922a8c3b050c2fc8147001212fc210813f00da4bec2bc8cff25fa345426484c52546450c91b9285247e316c983861d269648c431480db24820c24152864f061e1d7c18b8c1c8c3b15e4047805d0182190c3af8671001201b418883170c3a06a468852a38b4616b422992a319dd4bf667f81430bf2051c00484bf0b5e168c2648311062a0c9c8e682d1018e112c04a8c8f02b6308267fd2fb0af2050c11085f919f633fc8a192d4a5f7051c1108d050b164bec125cd050b0e002418a831100da16ac2d184c9098a0cd48b48533254601ac62d80c70f121ed42dc824b0d614bee0a382210bf2002425f858b028610840478cb719f6337490a9143246e2bcc905817719fa315466589c5076a036c0da83090caa1cfc3488149044548ae15789c499ff12dc4e2c143028e17e400484bf08420884047805d19f648dc21c8c5519fe036c0bf812d05d30304915810e8287051c2fc8009097e1084110808f00ba050c4e282e91a0a18841ec8cdd26a2485412e839702ee04d4977c0c10c86191c3af874f0c6e1b6403d800706f50ba61ba85f9028e002425f8221011e168c2d6858724a21434264928b098a4b5c22982e919ba4ce46818bdb19f927160a183750442051c047805d0b56168c95b8d050a6e0f648c88d150db21d3c32380c102ee052c68884c91906146c10189c4a56f0dd403752158992322a0a1c3750bf2051c00484bf0442023c02e85a30b5a050c94584c90b1634140ef925104c64b5c06092b7242a33f296bc13f02ee4a1464582c906294ade19e80690842002402e86470e9e1b641c1850d250307d4016921ea4a34bcc2fc84bf0b4616b46659215898a0c541648452828708841ba806f1a0a0f640478009242a01740a391910db21d3c3238143018146461ec83750bf2002425f842100ba464419b833d246a49e41dd8380a46b17e41e0521584c6099c25b831119620c9c04c91f4a3230f642fc8009097e108402e837b07060e5c28d91909a2b09741338cb28443051c0048221019e032488980951a2a1324647920980d6031a8fec2ad236715645434d15828e088406780c9222602540688d1119560b9c004921f24863452889c4c9182134561ba85ab0b4601bc29b84c9192232646418559047134462648c8699571324642824718210eb666c8247185101be2d585a300dd06e6330868d0dca06e2110c5f9251232ac0a3800904420dfc1d68d0b00d61324648815b18462f5604a80c6875b32ac11082e707592ba618e8ace86ff0b9c1ba83d106fe077a110ccab04c206040a3808f001201742fc80c10c8a191c3b0874f0cc21a34372865304422ba40dc8d0b246e316425f80db084210e4087812d1a292ba61108cab04c2023c0c0805d0182191c3a786530c861d7c35082ff028e00242fc84bf08422f345ea91b115d20a9c685923718b12f569b485870b1633842648d11041e4d1a5e6c5f9001212fc210805d1a262f5421c80db021e04b468f4ae9828e32ac130808f0302017406086470e9e19fc32986450ec21a3417382ff0b4646c40da822307662f345ee84c9098a0ccc2f78ae915a62b0c57683050a7e46741018ce897bb017428693750af92f56689923718c10a9e0c0808f054d2f3617f80090b5e168c2c58d1300d648dc06382d518c215461568812844332ac130808f0302017406086470e9e1b6432287610dca1a3433082e7028e12bc00485f923fa06e45ee84bf08420eec110837a87770e5c2628d1484431a340478015067e088c10e84a105fa154488941b985ce09840c0808f08fe11ec61385590776088c42782210ae206cc0dc81b7045a183c17e80a722222f348d98bd4a3fb32ac17391fd06fe346a8feccab04c2023c0c0805d0182191c3a786d90c8a1d843468661028e309c6565183872e347a656c00900ba17e425f842106f60e0c1cb850d0b0e32b2655c5f92512051c004810b1956460c1ec81df0aae47b603581faa30732ac1348181028e023c004805d0bf20304323874f0db2194c8c192f319a214646679237189e12fc06d84210872043c0968cd28a33))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9433f8a690c4609ec67d8cb71a0a450c1018cfd249249d4286833b1077448467c427b828612dc2fc82e715fa4a2c13d929f198909ee157808f02860b9c0a680d50bf220ec004805d0406467492482a504f60464646427b8bf215ec57e830304f529a6157808f00ba186c25b80c10c8e1d3c33f86450ec21a3433086430ebe18dc119837514d22ae41738cb71a0a080c28d92489573168c2d5853701c2050c04785f915fa20fc0a68afb002203642bd821d188a33d4116823100aa02ac6144a698c3612dc1578233011e01745348cb71996341410180990a3615f453fc1af045208b48cb4a698c360abc047805d096e0304323874f0db229a46629191176529a60a1861b0b4616ac1ba8537055e023c02e84b70182191c3a7867f0c861d7c3508233040629a404c919704f608b465c8229054a06bc0f34a6986ea17e466c92b10a360c1c57d461b855e08cc070808f00ba4adc31193390182190c3af86370c3633ec65b8203036a2f748908cf925a2340a30dc08f00ba030432287610d1a198411981430bf20b9c41f814d002208741168231045e186c31dc05d0182191c3a7867f0c861d7c350820325b1188e004862315e6332a311c2af0466023c02e825b0182190c3af86a114fe32c431182032682335c64283a109a2334a157c18102ee4854110423381c2050c00485f904660abc6758621196618ec6498af3198e15649b78a0e8c7718846598ceb0bf216ac2d1860506ea146c29b8bc115f628340ff93290426156410b8ce314d2490c12842af84660bfc070808f001201742bc8ce915e60c542c38cc7054a1434157831f1966092c103825f19ce060c5e642af8012161c18a85ab0b460dd429982bb19b508ce0708143011e017466e8181157233ac13480c10c8a191c3b0874f0cc21a343728653055e3384649823325e647cc663423399ba33ac0c0823319650abe0708cdd0302023c02e8ab919d609a406086470e9e1b6432287610dca30bc9798cc70c760abc1cb8c21098a3392617cceb23221b5255cc0e119ba060455c92f3063e331c31d839919d12ae60708cdd03022f640a1808f001201742fc884b1966030432286470ec21d3c330868d0dca194c61b8ce119262bcc55c8cc725ee30bc6734c3781c233740c08143011e0dd40398cc725ee18ec0a683970726035406c8ce519be30dc02a8cad88260402653c2e7055a2a02649c5f9244d32261018d1c816730a411680b29867089c6654bb38c263302119c233157300242fc84bf0896108421c91aa8dab33741198cea8c77023c02e80e126720304323874f0db219143b086610426050c00485f925ee20ec0a680d50026036c1bd863b18a1188e047805d0182191c3a7867f0c8a1d8433086430ebe1a8431b81431962332c101807d000600140a681e7060209ea28cc37519aa3344627833d23d610a432c86df06f50abe66e861319d509b625b8d15234103860a180090bf209ac070806904da0abc311831f07763414063857f11ad0eee0a180090a310abe1ba8d090b16077a136c0e1001209b40c092d723a21324110426d81c24bcc034826b028600242fc826d055e474418f919307763424063809511ae15642c0cc9102b6308a1ddc009190a031c04a924a855f09b407092f300d209ac0a1808f0012017418f82af0182191c3a786530b02324c28c83ba8b0334146848ab88a3317e464443bb8daa33621a2c6130d8109b607092f30286023c00485f906ea0d1417f8315054a0b242c591930a32036c1dd826d097e4944210826325290eee1ba85a30b5a12bc22b83ba8a330d140708009062a0b249798143011e01746278d0904c631640608c1d19fe19121ddc08f0bf2036c2148bb30b024a521a2c0e125e6050c047800900ba162c15480c10c8a191c3b0874f0dca1b64653834518663084945851907760cf460e8cac868b023c02e80e125e6162c15480c100d2050c00485f919120d12653cccb1a0a342460e8cfc99274bcc0348143001217e436084bf186a3226173883f018d30d6210805d199e112c21c8c4f19a6036c096810e8d8317e46878cd51a46450c17386c11a2d30ce323874f0db219143b086e50cc203849798143011e002402e85f9184212fc210928b06f614640098c349843050c0478d2319aa4a2c68b8c1d867a49d2136c26d19a91466323874f0db24bcc28c8cd0868b184c1a242218302060c68040e181c200241888327239a050c2fc82211a12162c0638cbd2326026446b85591961088607081430b16464c0048311064e47342fc822119de450c67880c70132235c2ac8cc8844303840048311064e47340a185f90b56168c1ba806f232614dc28d82208d6316e43584be180120c4419391d119112f3691480c08a2f097c8ce40e181c2050c00485f90b16341428b8cfb00d6450c55cccfd018e23462fc8099270a235a28bcd05196e17e42d585a306ea146c29b88cd0443234406340e1828600242fc85af0b4606040708221097e162c28b9141228648dc21c82d50c5232e45e6929b055a15fc55c4bcd80da2f3468f84c90c9e324c6198c988a2f17e41ba928903bd08862fc858b26ba348c1ec83d523e230aa070c181011e0174070858b096e0304323874f0db2194c1109191236203840c0808f00ba00240a1858b096e0304323874f0db2194c11091910c861d7c33886370bf2) (ReplayFast.packedGroup 6 0xc261848c608777338c663855919d50a161bf80e1096e0ebc1ba81df00da31fc63b8c67050a024c0368c6d01a2462c972437f80da00241bf83bb00d24da49858c748897264c1818990877703841bf83af109601b400485f918da31dc63a8c6701a2080c1dd84bf089610e46238c79030a0ab409691c0877701b40048af318d6024c63680d1017e31ec683863a86ff0ebc070806d18da31dc12d80930b0e143463e8bdb050b05ec05f84c918c509ee1d989e084f34ce43458cc681c301b414280090bf2162c13d8c711a0a025c0ab803304f2038413dc58b001209ec97991a506fd09ee03680090bf209ec1dd809b22860f1c63a803302ad0eee13d858b075e01b40048c7523da0eb213dc5f9251217e4004827b097e10841ba858b096e168c2d683bb233628621ddc37503be01b402e8c7f18ce31dc1d6851b067a4c8c1c18c650dba06c40ff87190d0607a213dc58b04f60ebe00491a4875b01b4963437f80da0a140048c7f1a124972184c559189d0abe66c851b196109ee03692e68467099465841438a2631f2071d1d50c6d038603680090bf231c466580972472055a05fc185031231748cd8c7a80e333449918ca880db002403680cf01a201c405f86a7190e02548e591f4817f01c403680cf17c101c60718009028603842fc8d09017e341467e8559141e050c03680e301c202fc68280091a1233f42ac85f900e2260a085ccb71a0a17e42d585a30a6e33ec28d8bc0817f17e40a180bf01c701b406880e1019e038c68886d481c701b406480e1019e0eb4655814701c64bcc8c740e380da032430e80cf195603841d680090286042c615806b01c5042e2fc85ab0b460dd428d8537119a038a070c58b00da034400485f9028608cc05f8cdc81b3477c36b40bf85ce270403681430bf201c449e406d8286002407080d9017e042c03691930c4209b41ec929b15e6155c101851880db042c06c80e10286002403685f90af20c4418a8317054a09ec94582af00d20aec19a84c9018e0c2490e87d4855f0bfc05f824b06120abc94c8cc08613338c1e98ce684f715e417f800915e64a2c5ef8cd126d20f4c1258cd48217036407081430bf2042c13d935d04da0c241738afd0afe348c264833319320c7e18e8ac88613036413d85f925aa450c8a0427b8216036413d806926d24a2c1dd8cfb07a233f213dc27b0216036405e80bf0012017403685f9063e0dfc33b8cb71a0233ec10184bf242a132422584390842315462d80db0612193c32a875f0e7e18dc340807924920104286883a86ff0c7c13d810b01c2050c00485f90b5e168c173837f09920ccc30d8ac905aa0c7491b8c8e86ff0dfc2fc814302160b9c13d8cc1040627021bfc0d904f64a64101810b05ce050c2fc89c0863f042c06c85f907a20ebc06c928b06fd0b8e1188a2c84f7036407082e304f60c7a171c0e119ba03640a180090b5e168c1718ce119260f4c67384c9246e0ccc16a861b9972326a171c0d901c209ee1e8937a821703640708143001217e42d785a302164d74136827b07b20f542ab809923f20b8c264914106664d2c8a1923705aa33f41a2c31d19350b8e2fc91a884f717e46828cd91a4602648fc84c9198a0ccc64c8203063a274a136d23119d5042e06c800915e6332c136929d07560f4c0858cd484db4a2c171423395e6331a06cc0e1028608cc06c827b2326188413683451912146602e806d0bf216ac2d189c1141e15ec10b8559257a28321a2c0e101b209ec310826d232608cc0a1808f027e002402e85f90b56168c5798cb10406283c2bd8a0d0a6e0dd494e92692422499c060427b81b208cc0a1800900da17e418a827b00d20aec90e87d5018d09ee06c80e1001208cc13d8257068a0c4418b857905fe023c02e824b19863304107818326890d16119827b04ae002406c833b862a0a941888317055f01743de427b8012036418a82a505fe01749458af319ae09ec9b482c924a2333c1cc851884f708cc00480e101b22bcc66b820f0b0e14349458cd1062a0a942bc82ff011e04fc02e85ab0b4632c4125853324162f34934921681b308cc0708143011e002402e85f9055e09ec979868b018219143b086610d1a1b9419d83450c4603646828cfb228633f4468855924ea005410f822d046202c460f40d98d160abc04785f905ce2bf441f814d0022036406d821d045a08c4117928b0c3648cc30985590d8248dc6854623868a0cec157808f00ba08cc070827b25e61a2c06086450ec21b940a185f90c46341460e83ae8c470d1419d82af011e017411980e104f64bcc34580c10c8e1d3c36c86450ec21b943468661028600242fc82e715fa20fc0a680130022036410e822d046208bc30d86130af61aa4610461b988a30a4657805301550d1619d82af011e017411980e104f64bcc34580c10c8e1d3c3298143001217e466c8ccb1992186c31184bf0689188e66c8143186a0d1230dc27b25e6332c19d8cd9055e023c02e823301c21a2c06086450ec21b940a180090c4632e464d83330992186a311d2f3011e17e415282c1194a313c25f80db227d186e3098c2086770abc047823301c209ec979868b0676186c2c393690a1a33ec61c8d028c3701a41dd433ba5e6161c9b4850d199e30e466b427b855e08cc0a1808f00ba17e430d84b70182190c32286470ebe1d843a786a10cc2)) (q (ReplayFast.packedGroup 6 0x245fc80c50b5e020c9759312808701b406185af0b46162c0218cbd01760b5462c82ad028e01c468c41479a3616ac2d182e7150e15ec2978a848177162c0218d1b076e01b2021c58b008601b406185ab0b4602ec0c88147048e08ac01a81630012092e5f6823982b62f8a0a3c06d017606442d785a3028e0b542c580c505ca46bc2d785a305aa0b9497589a283bf481460c40bb8b5e168c0a382d50b16010c1ba806d018616ac0cf80bb045600d41bf81638a5e447a05dd2f505ce0eb405d41478b16010c1ba806d018606340cd837f028e007c022822b0285051e06280868287050c3608613192d050e23e8c950217056c61240bb8bf22a1c5408559187901c66688071044e080413e80b3a6fe26a2057c2ad01b6099403085f905ce06d454081ef096202cc341406f818a00248d78bf28087023c0368175249a01bc0ef84b7017633f465b8d0519f64b7c19e851b015e315406d810b0ab2332c0a393231946010c00b861f0ec2191436b80c1247a032c1e2410b8b4632dc0378d0519f6146c2d58537066d02be0378d05020606340578c8b08fa042c2ac89a68177168c036806f0b5614dc06185af02c601b403784b70b4616ac29b81df249a023c0ba80c30b5e02ec16a81430322156c11c82132646091c11581af04960abc641815b0c390abe1568c571892312c606851b0196317c100857c84970abc125928f055f17e42ab42398b4616ac29b82af047232ec6588cc305ce156428a455b8b4616ac29b85f9198a318468982ad1a4a144c2abca8502922ada0a1c06d00de0314061814306fe329428cc0b50455058e65e8d1b24f20edc16a8c59055a2a14173830319a2058c54a43b78336310a11cc2ad04720b9c62742af855e0cee17391b285cb00245f982e7067502ee036806f0186066c1bf8143194a02ec11542e185ca0b84307911086ff0024604814b8c26300a036caf300d902ee01380b5803e020a054cc2d015101b62d585a300da02d4119818102fe088467e8cb71996341462a92370ab214dc67d810b0a36052c58140b5817631c40c280bf016a311a05dc18102fe088462a80b5a46e01ba036d213001202d42c5823301760dfc035806d17f233b44e2809e875f00245fc806b013f021c0238045134501b62d785a305aa01b42fc82e7013e32f462c8d1b00c206d406d82ad150e184c2bd8d1703de12fc341842101671c6432b8112813f0b9c2d785a305aa01b42fc809f01662bf41848559055a3312059c2e70676027c2fc80b3097e108421c83af198a313494d8cbf0ab206e402f80db25b61d8465a8acf0ca20cb4087812b19050ebe173806b00c20ab463083090c52314c0dc92db0ec22b3c322832d018231240658087008a30321d6c0b30d82186c309832d19ed02ce23e8c3f055a330204fc2e70bf220444098a81150e0ed423e83090ab20edc06d8cc51a4606d425f8421054e044c32a873f0c4e1a4400b821d0072027c059437f8176162c11985a30b5614dc1bf8cfd196e33ec682851b0ab20cde19b810a86ff168c2c585ab0a6e02ec11985af016a0b54173837f197a316468d9279055a2a121bfc0bb0b1608cc17385af0b4602d416a833b011301940444239855a315c630830904710cee0048bf117ce47f460440bb8b1608cc05a806d001217e45f98ccb19a232c46278cd900ca0f548c784bf08420a9c26480bb19090abe66c8bd70bf216ac2d18ccf0a6e0abc5428ab7157a0b94170847f08f6183c2aa854f222103862d785a305aa00242fc8bf117ce2fe48938ca6816b02d42c580e104650c660ad8c2881c30c64070433782922c0a18cc0670111092e65d850f1985050e17381430ab2184c18c41438b4616ac29b8d131a4611f40a14233a5761aca0a1c5f905ce184c19b8afa81c300242fc85ab0b462fc45fc8bff18120b9c2ac8afd224e48dc29b823917f90106372868d0cc211f40048bf117f22f2c0da82e7184e088c020855b029902ee065926a816b00245f98067254901b6036826104be32da036c2331995010610e8011036a053465e847d19810026070804100120c5415d918901c21464020c3af06fe010405a80bb01c201b4004805d18ce31b41018143013246dc115822d06220c540d791e0828701b402080b501760384004833b18d501061d7800901c20eb4125809b001217e40a1824b06fe01b46338c6d04b20102125c24b001201a498580e10496146600483ad862a0aec0368c6e8497092c1d783ac878f0a1c969832705a10eb606880cf01c201b457b8c628497002412591a501c20024188806d18ce09649708c6c84970ebc1bf80e105fe01b46368c7718ce0eb41e983d5049631ea1d6c20300da31dc04980e10012017406092b90c8e31ac3a7867f24ee0c521bfc0e100da00242d785a306220c541938a0705a1055e02e815701810a161e8936919f5055e02e86470e9e194c8c3810c81c3038403683af18e103862fc928901c1050e0ab8033078d01062fc914300da002402e815d246a00cc1a4917b18e631b463a8c6718d601041c980d1040601f431b875f0cf6050c92440e186fe14641bf84b701c20a141d7806d001231fc1d68c6d18ee31d4633809307aa155c0c280bf246e311a2abc20301a20264036805d0182191c3a7867f0aae311c1568a7f03cd155e0368009246e4b92142c37f050a146697983af0759) (q (ReplayFast.packedGroup 6 0x1b403792c1194606c405d83d119f6021406185870a1a07a433d875f0d4209dc116822f186502ee0048bf92582328c0d8806f01a605dc12c8061011e4c242be408581a605dc0048bf90bf212fc91b93510842315406d812b021e193c3af86a104ee056c1169259183d01be0048bf900ca07f40438049194501b6645817700122fe4032808f1a020f4c03680990a3101b60048bf919ba034c030825900ca340c10291bb0b05010603684c9008201bc2fd407180ca02649608085010501be021804100e202ec03740af846e03348cc40ad8012052a042c01f008a1d541144071808202ec021806d010a01040388ca4810b0edc663406d8082010c4258181011e16bc2d1833300da030c0428cbd19c6346c6488061063a034c6798d1703360b5462c92e9055a29dc173857f19a24c8490d408580da030c0218333008216bc2d180af095e066c16a8085044e01bc12480e119062f4c6438c991892320415681fd26fe02b2070c22d0b5e168c16a861b1096060404780e1063a034c97483b50216313402f921a8217018490d40e18b5e168c16a861b08fe32cc5ec8ceb266a02b418d92db222a0c0c53d40ad8c3611ec23f814725d102162d785a305aa0ccc4258085015a320c6428c9918920ab419d40ad8c3611ec23f8181011e0c7406992e9076a0c2402f80c10c921cfc36180ad0ab215542a78bd719620ab41538a770b964952056c181198a33641569364810b0eec97b933080db010c004806d17fe09cc04c80ad0b0101b6021804100da021405780e1021600248f78bec828f15542a782e114ed042e04c884b0012042c0568bf08217026408580ad0302023c069806107aa0304323874f0db200242fc84bf08420a9c5f39237248a2ff2085c09900123024056c04501590386257884b0302023c2fc84bf084203846418c992696304403080cd01820a9c3238c490e9e48dc36c9245191d038606988150302023c030815b18520f5415380c1181a191c936874f067a146c36c8382815f010405780bba3de0dfa057c0af1932184c64a40af8632184c0854085909632cc643826d19d6184c673833700c2060404785f91836032c06086470e9e1b6425f8421054e314491b924680df026430291d9044d01b60218333008201b4037806517aa010c020833300da181412881df0446010c199884b02c501be0048c0917e62fb42ac82e715d101b642585f90b5e168c1dd8cb3198e4bdc1368ceb10922bf45678613060a06e496d8ce70ec20b5433e923725663382020c0850086010404c822b037a01bc0d7801f109616bc2d1818d0b0e0b54286806d223a06440c6800917e2449c60192ad17ce018465c81e901b60ab4650408595e60102037c0430082026411581bd035e009c00f806d010a00245f88bed250e4ab4030831d238501b6013801f001202145fa40418302010c2d785a30082161c286806d197a3344037818d03220b5462c80af1a2d01be66881b500c2338c648831d01a6470c1028d1880db01042c380c5008616bc2d1806f031a064416a806d017646bc07040bb83220634286884b198e32c466a8c4f00c211f406d82ad19ae32e4650820503d901b6021806d00e20eda036c60504a216bc2d182d5001217e45f98cc719623354627847d055a01b4512406f8082031402185af0b460ccc05d819b05aa051c03782e7235e00245f88bf517da2f9c18e82ad14ed051e02183330b5e168c02085870176066c16a861b0a1a212c0c0808f0c0a094418f82e7028e0874111cc830c7e305a10ec061036a087492481ef040a0ab462f421d836a0184341867f0e321d3c325868f044608741da8231123e030218fc84b198e32c46428c4f19ae018418e80d3055a081497140418086212c0c0808f001201045ff8cbd19a201840da82e704e647bc6688ce30bf218141288c2304620334516821d0d1a1d8432280c109664ad2139c00917fe0ccc64880d5008a002488e8bfe81ab334467186050cc50106021831f09920eb41db807123de0b9c2fc84c90086212c0c0808f00122fc40709127180601840da83d300821d84322867d0d7e030406a861b15920a94139919c81ab019c1738181011e17e418b9365054a046406a814d0cca1cfc348821d04e22702038c2e70086212c0c0808f0bf2181412882e300e208c40668a2d0fd628c423e83b5198203040da932c85c700242fc912705c62f8a1dbc2e70bf21324004860517ea339c23e883f2582093c64f8a2d046a495c60d43ad8992212c0c0800917e6331c6588cd500c20f4c23e91ef00122fcc03284c919aa023c60c80cd0182192439f871709a212e46698421084a108c6278ccf023600cc1c3431f808617e4199831f196232cc64182e585ce0b9218fc0430666212c0b1831f05ce0eb48f780090bf22fb4172c31d159e0b9456443ad8086212c1998163066f00248f78bf4863f00248f78bf282c701840c0808f0c0a09440ef82e7036a051c0b1831f182208c40668a31043a0ed4954431f85ce058c18e8acf05cb0ecc56142af8c92030205dc043066602ec8f7860504a2077c173814702c611f464a863f1849058e2fc8ac9145a0c741188c10828f29ac64340bb801217e45f98bf517da449c173831e80e3181412885f91836309423e8a2d00db4b04609404380da030c021858b046608ac00f8009223a2fa2021c06d0086) (ReplayFast.packedGroup 6 0x1d1439b43c38e8a1cb21ddc7450de90ede3a286e2876b1d1439242e58ee60b921d7c7730e610eb63628742871b1b14397438b8d8a1c6a1c3c7190e810dfe39f8716868b1cfc33a42e38ec20b8a1a1c7610cf10cee3b78602866f1db4301431f8eca180a18ec7630c050c6e3b5860286331da430143098e9a1682172c7470b41005e313801685c7187c00b42e180c2145a154c0db00be478a153c5d522f107ce03481f2850b026c1e141f780d207da0fac06903e907e603481f88453026411442798bf2124a139c5f9092909b62fc8496849717e4248411980ce046208fc067023d0486033812081630254058411d80ce047208dc0670235054604b8150829f025c0a74155812e0552124c5f90931091e035838a80830eac020422b813208aa11cc00924f908ce2e985ee844f0d3c89942238012300a110c009180108760048bfe83bf00245fe41bd80122fea0dcc00917e905ee0048bf282ef00245f8416380122fba0a5c00917d9051e0048be6828700245f2410b80122f8a070c00917d103560048bf88183002460340bf9aae058469e40bb831a019c8e340b58e8a1a72057c04d23c902b6068923a8157019c0c68118815317542f7409f813e056c0ac8e44813f39e40b08efa810f060403082ad2629020e14c8f0880df0254055404b80d60e32021c6110bd1010601c85af0b4601048cd83c68083010c01c8041239a16bc900829c808b1b14376404380da010601c91d1064e0c4406180c5008a00e41938311018a01048d78039064e010c13f4041808200e41938311033a47440048bf1224e012c00485f9141e4c0c5f78201180d012e0048bed04721aca020c039064e0c4406280c323a20104022c2470456007c041800904962fa2020c039064e0c44020827f018a46bc021c6052582094a020c009010d00e601c8041008a01b2020c039259e00e4004804b00720024037804100864bcc13c8039008a024c8cd800917ea4a1c5f38bed00be061418e92cb17ca048c8d2819718060f4c8e740438072002402580390012010c037c04517fd010e01c919b0b5e168c16a80410666011430d813f02a60ed4049884b2336010c0048bf117ea4a1c5f38bed055a061418e80c11352191c956874f0ca64afc023c0d702460432020c041007201bc004804717f1021e5f9858b0ab23022037c04100de00e4023c047245901c6019837080df010403480390012162c604814b012e065c063406d80122fda020c03900820024025c04517f1011e04b85f9261d010601c919b0b5e168c16a8041008b019404b85f92621010e02f80611899010609f8153012e00245ff858b181215645f9822b006245ec0cb814a80730104979804318ee08cc9b48c7500c60f44023806f18da31c4637800917d24bcc6358261242601a4960808318ca007401c8045009608bc0368c0f18e6311c06683c9030a02a2037cc7118c631b418e833300122fa49608c6d25e631ac3028c65049e08bc9828992808f010c02092f30b1608ca021c043008200245fc80690106011c022931f1875010e021804100d216bc9608083008e0a82036c069031a0b0408c404380de0b9c021806d00824bcc00485f90c0a2fd40438071015a2704564826f145a2fdc12781bb013d02b6004912e80e30104197809f003e4bcc03880950c0a027c0dd91e8813f00249b48bfd00d217e42d185ad03e60b042648be7224e300c22b834280e300245fa860504a21324171406f80824bcc034800917e6020c0238045264d010e036804125e601a4302858b010e01bc02180690b5e168c13f922d065a01c2043c009181213240564071803e006c0f982cf031a031a037c069237501b602092f3242601bc0368cfd2506337464580d302ee00245fc92f304f24da41428cfb00c60cf406086470e9e1b642c3850d1a060df41c8917d19f101b6037833300824bcc004807117fe324403680d4810b06ec0ed4071808201bc199807100d2027a038d2f3001217e45f98bf505ca2fb2037c04100d200242d585a300e2162c042806f17f102162c58071008201a400485ab0b4602145ff806f810e01ba042c04100e2162c0428069015e021e043801b0042031c25e8386815f01a42d585a300dd021697982a900d200242fc85ab0c0a30245f983d50ab20b9c57e81b90ec21cf40428bfd0b0a301c28681f5224206ec5fd850317de13cc57f408587aa00242c2850f180d01c602092f3242601a400485f9044201c45fc8cfd1996322c68083d308fa162c68282a90ab2234c1d78cfb183a1b943b086450182032c8d78c1e80e301c468b858b19e501c6020858b06fe4bcc03485ab0b4601b40a1837500df14b405a81f480db01a48d74043a35e094a020c06d0992010463b8093008631c4633884b00de31b40048be90c0a4b040388c6518d6093c0fe822f089501be63880bf18da018463d8d0700122fa40328317258231940fe80af235e303a036c04118ce018463b8093008631c44258c6d0666318c0bd80d300da31fc1ea806e80db034c638831d18ce01843598085076a0d1403682a525c5021604980d302f60184037c0c10c861d7c350934100db081463e40418086010467e806d0342485465b8d0108fa33740048bf92582328c0fe807119ba328c2fc86051996093c117899c80db01040218cfd2506337464580d3196e0964030800917f2)))) (q (q (ReplayFast.packedGroup 6 0x1dbe2ed85b68edb11bc1b54763860e43e488086188e9b0bec562474189ae13da39bc4ad0c151c9625684168def175c2f846f18b8245d2377c3ed04f11b16073814e86e71d041b9455584fa0cd21b9c55506e61ce22aac7410d8a0dce1b98737078e023404781710aaa23c423a876d11591b1639b86f7115a16f43628741066d1b1637b88ad0d8a17fc39b808f011a1bbc38984950e491bbe04780930de21b0437747258eda05c237bc55511e211d41b946f388ea1d12177c2f305dd0dce379880705fa0dca379c8830e4a1bcc36ac5750c150dce441872506e61bdc07a874d11be1b543b788ac8dab105c3b1870f016a1b523b7c56f0b761dcc1b087bd0ee2100a3a6c55511e217bc44187250b461d7a392c4ad0ede22b2379c5550de623c2377c725119d1b663de84028dab15bc04680910da90dce44f84a7113e0dcc3a6835b012602341e686ef075e1fac1b288df0db223aa3f5c6f706e6105402a836d0ae61554478860b0de7168c2f74373913e1bdc02a835b1106024c04688ad06d6128c1a483730e9a0f321b9c08f01261bcc37786fd0e12452436088bb0d3e233a1b4c36900420dca3d5c34906d51da62f785a50a091bde4418769115a1dbc04780930dee1b0446785f90f56182a3edc5b30a111ef623d83368f57220c3b488ad01261dcc0468565113e0d741e686ef075e1b123b9c4a3113d1bde3b488ad0ede1dcc46785f90e1e0f1437b47738aaa23c43b9835b06c2237c3b5c5730ed51dce24e83e10e1a1bf41fe877188d21eaa3b7c49b0de212a4386889f119e1bf41ae83e108021db607c87aa8ed7140c2d285ee8ed312b43a288cf08320f741f2876311761c342e584b10b021da421885a70aaa23c42f9855511e21eac08482d910451da623187aa8e8b12ac1f384188aab15543a987448aab155446f873311d61d9e2b386d88ecb1bec39084f50b360ff23b1c08f01260f741f383e5119e22ec244c4b1091115562aa889e8ebf15cc305471787ce1072177c30305dd15562b984a70e8a1d4c38586f10aaa1c5c049808d0e9a0f341ad875f0c151d860eb82a08ebf023c04985ad0bf2107446786c111591d5e2bc86148eab177422b474f8bba0b3a20dc3e508351d362b488ea8e8b1704441874522ad1d2e18d83c50ac11d1e2d885050a06015c1a5836a8e8b1c5c22c846708c222b445d84ad0e870f9420c473f875e1a5a38bc7170e6f129c44f471781ea023c046873f0bfe05c433392910e7e17fc04780910e6e233c04987090e2e121a39fc73f0e830bdc422473f81ea16e4047808d0e7b0cdc1e381708e6f16e4397872d0d8a15d41e2880705fa0c6a398c4af04f11cbe2b2872d89521c962fc860a8e471bf435b471d89be140a38dc47b0eb6455a38cc6fd07fd1c5e2cf82f110891c462e091568e0f138426f80368e0b0f9c12546c1893a1b0237fd2ed06451bde30586c58aca1b1237ac5650c151bc60478093093612a425688cf0d8222b2376d2910ccd1b9624d860a8dc74c5c2f246d98126024436146d58482072c3ed46d3a5e21cd2368d2f122ad1b1604980910ae6237c47586c389b21582360c3e1090d003603086dd249e46d4929800d03d11afe1a391328d7b01448f24181830205fc35e418183023d040c38fce830306140c081891e891af60c181811ee1038e19e839900fb0df4071807c8d5f064406346a980be10a4301913d022519068ff86408d4f038c03d448f832603b40a74151891e0542352c0ef029d1a860c981188d3f0fb425484bb04951a7607386998316053a078c14f234603c4125469189ce16da347c43f023a44cc15c82c50d1b0d4c1a885b6810f0ab404391c503cd1a2e17388fc8d1318ac1b5468385120a6a340c32704fd19fe0c689c48cfb066c08c467ba2b60c8233cc327061919de2c6860a8ceb1634895466f84fe15d4129466d820203a414d46698842046a332c585075a1a12331c05706d51986315836e8cbf0a4c2db4017a276005a32dd2910639195601a836c8ca706fc0ed464f8852044a325c3470095192615292948c8f002430546278c4e1a3a322c5150675190e89b84f88c7f0d1c1b6463b86761454191462b869a0d2c2db462980f246fc15440bf853202fa313d2af05c10b4e09482a885970b2c2d482d282af01a40ab457d80c215f2311c0611799188612c86a48c3f05fc413461d80c618aa308c1792419113e2278450808716e4021460f81224c32301c3d32479011e0bc80468bf705e49204389811a0e222f5c25f24c517a6004912680fb017403e407980ba01e203fc05d00fd01ee02e807a8103017404044f98b7613e20f3c06103cd087e048821e829b023c0a6437d80c60df21bdc06306f50e0e03183828703018c1c041ef80c207ba0f4c06103d107b603081ec8227017c089410f80be043a088c05f0221043602f810c8773024c1dc44038b7a100a200c5bd08010ffe2de83fe877f024c1df45e78b72179a2d0c5b90bd50ff62de83fc89f716ec27d44f58b7613d227bc5bb09ed160e3ab874a8b031d5c382457f8eae1aba2adc7570cb5155e3ab8722863f1d9c18f45558ece1bc22a7c7670d3114663b386688a2f1d7c3b845158da61b4225bc6d30d791266369869e892f1b4c34444958da619ba249c6d30cbd124638e871088ff1c74383447b8e3a1bfa225c71d0ded0f1e38e866c878b) (q (ReplayFast.packedGroup 6 0x25c37a8af70ff62f5c3058803029215cc3fb880b03b60ecc7d58f9d03fa3efa57bc2f7094a2bdc0a48c018b722ff257bc5c70136025c4018af704e61ffc257845d0ec51c6e17b85c70b72126c38d87fb17ae200c3fb814917ee2ff619d84b724491c6e38d846b0f191c6e24d871b0f1a03e41ff87b507c22fe657b87fe97ef15a44054bd3907223c419387b7005a07cc3f48bd317c22f5c40181490e6e026c04b8573101620143fb83b30a8e3f525f6c4a70942225a581c095013215dc5814bd3978228641738bd297cb1cf45e6c7ed1073025404c827d17991cf616e86f917b61cf440982fd0b8e16e404d8be517c220dc2528bed107e12a434f860b1072159422e8bf297db20d4053809b012a1e4442780f9076639125f2cbd7095a20fc30587bf045a026c04a801b005a15cc427884303b620d40e580a707663a0a5ecc4ad08de1d0a1c3c38723f52f56775815b1c691cf651280950132025c5ea873d17ca2f645e08be117ae1f543e48149014e39725ecc01b065a0ca488e8bd917ed2f9604c802d03e602545f28299251a2f04196832917ee12a45fa80a717fe34cc1018e8897cb2f9401681f3045a02648038bed202e081480e4bed812e02647c988f117d92f9601681f3045a02645f2928d17f236f4106904697f3025404c81ff180634cc478815b1b312f9604c80971f4208047dc4bd9829212a43ea473d97aa289416e86f9005a07cc116821717b20c9c478849b05ea16e44148be517a603d44518571014e1cf25e9c095012e2f4c50c4bd997b22f525f9c6d106312f6610b8bd917cb12a457d4bd9812a025c5f98bd905321ebc25688b1114603e40538e3097ab28941168bdb00362f541968329223a2f945fb8bf317f22f625fbc02d03e6026404b8f3d1f423ec47da8d83055a30025f2c01b223a0ca4196802d03e602645fe8bf717ca301c6018dbd041240ea603c09b012e1eec3c481490faa1a7c136827317ae1f441ee84af08621f32601c1ff03fa374a5f2c02d03e60264803901717ca36ac600c2030f752fde305801b005a08b45fb4bff812a026474b81611e1d2ff6194832d045a02541738bfb17f22fc25fdc235045e3a8a5fcc60b003600b45fbc57303b52fd60a4889697e7025404b8235045e397a5f8ce810462407a5f7c4d909ed2f565128bdb0c162f545e0821701860c545d98a18978302645e08bef02b605847774bef9782025404c8e3902b239c25f6c095013239fc0ad8fda97b7030c04d831500712f565f08bd724fe00b414c81f3012a025c5ea87bb103e052440c80a717de39625eacbe117ae49fc14c8bdb17e2026c04c809717da1f543e487e102922f525f8c6050ced2f6e14c927f17c22f5c07a809b01322f6c1938573113a232c5ef88e497b70ccc17f8095012e2f6c10b87e111462bec0538bd917df396c0ff8d2a97b70a0c17a82eb0d760f1c2b988cb05ea026404b84a1029205c45ed8bd897db02640e58bd915f6085c80b8dab0406401a5f4c31925e21c425f3c56b11452f9680c8f57055a401a5f1c3e107fd2f5e04d809709562f5a5e5cebf1c5e056c7604a7f8ba245523dac3df08be0ffa37cca2510a62f2c0a488db0952214c5128bcb0292236c415809b012e29fc139826d118e12bc1ee83e7116a1ed4218c4a50ba2042422f80f908621be41ff4be18056006c0804bdf842e0ecc8428f65055a410a5eec4d9042e0ecc2b04bdb846e3ec25ecc0950132025c72c8f9304623e525ebc3e704d92f5610b83b31f6d2f2e04c809717aa2f2c5eb829911ee085c7da832917812f5e5e58bd5005a07cc3f280950036026404b87b5223a2f5c72c8f991e723e4c6bf8231064e0ca40948f8497af026404b88f7042e360c0ff8fa097ab20ac407830717a92f4e5e982ad1d7e3cdc0b28e4e97ab025400d8099012e1ed45e68327065a3d0488e8f870252361a5e9c095012e3e0476c81651cb5196e04c809705e231a432d4bcd8aea09425e5c30710552f0604a8099012e39747c181651db52ece183882881c70f440714b0383ae094a57ed26f0c2d247e17a891e95f7052446b4af781361a7c4014af38b660a8250cc095012e281e5038a18957b171c55e4ae99e4205847574a07940e3bd40b08e728c5f18bc3bb4a1994323e1a55ec2b522ae2ae6319875c956f15ac4144a819f9a3fcc0ad8eae94ff026c04b83ed04d929ae1798a6a94f7026404b8fc721020b9c8514a6b8b8e0a0c180915c94d317542f94a258056030c08c47198e320c623dec7bd07f91b8e2dc86e294333b740b28e62940f05640ad8e3e934f058473d49a3873e083427989e2933b4d9c086d1bf021910268bf81bb03e6176c0ed827f0ae61374281832b0512182c2db829d059e1024896405180a201ba49ec9fb13d60d7c4ee491f8ad6085c18e929105d50efe1e8833d0706444c1df48f1865a09fa475c09307a6145a0c4c2650312494a46fc12d0221234e0ca814e91a3172430b48cf831e031a466c0330ee243dc08048bb8bb2138c29748ada21a179a44fc2f90645209e033882689f3136427c489980ae1982441c84b10e20d8444c484b86c60d7443f46a78d4e0dea424ce47025a38ba422d301090520ee2ea84730bdd209e0358454904711c41b54815a2463912408c0d701b638c2403c6c906450ba602f82e88fd7015c01b4773836608d4343477189c6) (ReplayFast.packedGroup 6 0x1ac2608c6f21ce0e7c62f90cc98e3097c92f4c6f8d460e841ce81eb18da1304004806b18be4342636c06b21ca0e848744c698c6a488262fcc450c1523be0148019082a0daa351c1eb11de315c035806518be1a8c1ca839b18ce382a351cc5f18d2318a1a1c3430d4531a662b8c67988a44a2632c237232d318e035806518c338741c78e1298bf315c260806500d638643058e27188a0e447074c5d80321b540374c5983fa187262bc0c500d6019c2d685a30bf2114c25f4c5580ca22a40dc4c53825605e40d448ef80ca01ac70d8e25072a38aa0f5c2ab00d60194014801911de131470d8e2b072207ac70843bd877a05ea454c06900ca00a491a889180820872441c88311220d7c4544be3893a2f8a477c8ef07260e7c03584c521d123be15584c500d6009400c88ef195a433a477c39911de104c86d48efa1b60d06014801906d50cfe6fd83911be50b9670783911c4d0ac61cf90e685570aac032806b1aaa3cbc79883a1098a3cb2155c2ab07320e5c79984c51e690aae0328d5b00ca0aac1ca8d5c855701942628d588027146c1339253249e0e0c0098341067e4a5415882ab0bca0b943a848dd91ba23ba628c4d90ace13da627c4dd0a09237629f854511b931362d885a508a5305e60b8dce8a6b099461845318a6a16942984c4b98960e841cb90b2989742c41cc90ba989331241cf8393216531268558399215d311e6238f8b02c239da623c16502b2399a622c029003215cc1b64c43a2260ee261fc30322dd30f60148284987712ac3054c39986e3524693815b1a8d30de61b8d2d02c235f261bc16502b234aa03ec015000a01f2610c5730a0511fe2b7847e820f019c0328c20820b041c08291d285b7175c16d85f0986b15dc3054c3387be0ff2617c5d705b2301a616c1fd03fe37aa615cf5b1b6a04a47ef4c299ebe04a47f24c2787ca114a612cdf9025635aa610cc21184a353c0338065024635aa612c067184201946ce4c21984204a40978ec698433bcc0928f4c983f0c148af8c1d8642306e28a8778982f07f46f64c139b2e08146cd4c11840e083c7f04c0f9e2e35341038f04981b1ea43ca83790f3d30262bb81d70fb60a6a603c06900ce0a241684c0389ba14ca30ec2590af907a630e81e898033fac1018fe697f345dc0f94bf588fa0532089c17f01b6044a332c3570b6d161612f81ee875b06140894271812615640da82710cca07a2138c271070f087c34a83ad0b0909c613883870b092f9637f85a097bb1bf43654807834a201a5e9c31b078a1572387c3c50e1d2bee08d82d4956f01a49404a7b87ca29a62ee85b6903b15b440e48c189b213d240ec35f0a8a13d240dc3e70992134413c869d0e8920660c781fa8ff70bf43fd480989ba140a3ffc44b0e4d1eae282850300ae1eaa3fdc571014e1fa618d87b587760f3a3bec5dd08991cf614680fd054101c600e80708e3715bc17c81cb04de090a28fc57b0a3d1be60f1905a81ef20e400bc017102600b40f986f50fda28940618095106a029c72b8e8d055a0c5475440178dea289407b801701f61be43ff873d0be61c6c405473d81360254015801b012e11d408087fb0f1a0f7c07c810908623afc7668bcb095e11f4266827310051c6e06185d31012161c18a857b060e42a237cc6f501f6030c04b86f908f2052425f8fc90e36085c25888c08e37026404b8fb28df31bd418386f9042e03ec04d809711ae23045eb84a904e609b445884af07ba10c43d746f98186026418a907e8cb7129407c87b4802f005c37a880f114a029c32d821711ed196e04a80991d31131e2ab86b688ff072c27d442f8ad22f721d8c5d30be1085601681f281ef005c41586f501ee052439e87e881f711cc53440f78dea030c04d8097103e12a4139826d062a169c2f984c70661005e37a8a250136025c2dc86f905ea196c55b8a7b1036129400b881f09521a7c139826d103a12bc1ee85a70b62171422e871b063a0c7c23f90ff0ea610bc30a85e506ea143c2bc852d1049005e40d84a5156e1df417a85b9012a022c04c809702920cec18e84950e121b0440c80a707623974727817102de085407d80f7002e011a53dcbd7103e052439ec095012e398405388188cb72f6c39e87370df228945ed86f505060bd42dc80950036025c2b28a7b0942052419d865b1cc23cfc25b8231046a0bb47dd8f9705fe0ab419884091f4929ee37a873d17ae2bec3d084d117ae2ecc53d846d10f92ece061831495f71bd42c683348e7b1be437a85b90e7a2bec5d98893894e224a5d9c28317a52bee10b856b05060bd404a802b00360264252865b1d3205840808f108e7b22c437c86f50e7a0bd404d8095012e12944518571014e398457d827317662f925e9c307123d1cf637a86f909521cf414185b9042e15ac24d82f5123e0cec32d82ff09322f4c5fa473d8dea12a44518afb0e790c26184847b07f92f9e2b88be697cb12bc9384bd3865e029c135823e95ef0c7c3fac7530b411c6e17a85b90eb60cdc87c8ab68df31fa437c87fb05ee12942dc87f717ee0c7c3a9871a8e7b026c04a802f0036025c7308fc507920dac7e1471b894a0bdc2e38c0122ae052422e8bf88df31fa437a8a2517ae200c04b878d02923cfc08487ff08de3f1c23687f48deb2f6c51282dd0df21cf45f288390fd200b40f98bd30e361edc04d801b005a))) (q (ReplayFast.packedGroup 6 0x2f643cd83a906ba1e5a02dc49d07c20ff201ec075007a016c6228341081e182c03288a90295016e009812300ea1164021801301ea01ac034802900320dac3b6847500b630343d88429085a14c42bc82e58c2a44048ab41b1836231620f2c17901a60ba2056c1651d6901d603a804307320e4c1cb90d70086004c03a8125015a07940048c6685c705940ac8e6a83cb010c1cc839721dd02b625784290c8d01d600980750086049c213806b00ce1e7c22a8c57008e0e54631407580ca010c17283a5188a0194110860a807b004c032803d00ea02b409281271bf102b603a804300ce01946b583971ed501d601e801301ea1344083405b97b21e7a01ec04300ca016c01e833e80b701940368047988a0e94305403d807a01d43c2403d80d6312401e80430732004c035806900520064625905b015a424c3b6858b0a62303201ec06b1892312c268863723fe18e4009803d00860e5c07a806900ce016c3bd842b1fde3dac82b8827008e05e406b90b707a20cf40f282e288573114032806d07f7132c30543f98852043a0f2c1e50a2d010e1fc804300d60fec3708c7b0dc210ac1fc801300861ea409280d101ea01ac034805b104e220c1d0906f21c20964056863709921f3c8744883824a0344035806900b641b486f8259015a18dc26487cf21c9209e014801922461d141b547cf830e23aa3d4c06b00ce31fa370c4d107f110ae1fc804300d6134415843fb80d601940ef867487f3010c009806b07f210ac7fe806b00ca077c1d083fb1ff510ae03580c5004a053c62343fb899631721fcc0c5004a01ac00980430d46311c88284a902ca31bc6228eb1073e3ae2021c06b00ca004c02183f91c320fec6d184cb00ca01ac0ef816518ba34ea1fdc06500d60fe42688e1887f301940358029003210ac1fc83fb06d6382a323c8270f3d10ae032806b01ea10ac3238d3b0d4700648f2464780ca01ac32381611b15191e0628025220910ae22c806b00ce1d1445384bb08a90e960148019095a0daa021c06500d6019c6b8801301ea191c6d181230d46131470d842b00ca01ac2628e1b08b2010c3d884750f3601ac032802900321e5c1b5835d1c15010e03580651c3a01a43d1853f06b61ea41d285310dc20edc2bc90ff0eb2010c30b46a380ca01ac0338d711c321094230845b1c361ec43cd84c10bde169c20c464780ca01ac0338d710992134470d84251c31004e3238c5f0d4601ac032801304e213446d1427180ca09c42688da084e3019426883911b4d07ae0468259019a1932009c64718be01ac0328013067e37d2009cc750c8e1a8c0f5806b00ca132c0098e1d00ca01ac0ef817d0c1601ac032805b004e16342ba8589187a37a41148e1f1c2e09646ed83db0a2209c2009c6a318be191c26581eb18ea01ac03488b70f9e11bc0098c890a2610a445c85890a61004e3518647099607ac44a8c5d02fa019c0328d791a86032c00947cf98be191c03287cf1aa60e446ae47cf98ea191c62f86a303d612bc03380650532220c28983911ade36c421482010f9e11dc63c850711ba01ac03485d90a651f3e23987ce9107317c32380651c261a8c26588b70ae6220a45bc1eb0c16225625780c500d6019c0328029004a16b42d185f9028e48d48bd8457085217a445b4013811a1a8c62f864703d610a444a83d718ea1164032805b180a35740608c8d0c16322c23788c3002616247164c8b80ca384c257847718f20a642838882912b019423984751c26229c1ae88949913019c0328d6f072235e263ac64718be01ac03480651b8e37141c88dce8c8f01ac0348c7519120e7c83786a31916132c3234c8f855a17ea646c025003210440804c8b99120e7c63a86a300d6019c7bd84d11ffa04a403587850406163484d4c8980d6317c63a86a300d2419c0338f7309a23fdc0948c89040e1e123d1c53f0a8a1ea43d188098ae62022644cc5f18ea01ac8684c8782523dda63ac399072607ac1eb800918be1a8c034806700b63ddc8348187085213442658ff902521dec63a8677212d317e35181eb00ce00a400c8c5f06d6104c64383991da610a43b684d10f3e04a477f4c8780ca00a400c836b0826019c6a28d5d08521db423a88c30a961f3a642c3991da5320e10b90f498f301ac03385b10b4a115a62fc6a3099601ac03281df18bd31b66368df5073a42aa636c397071e37ca351c6a30052009400c84ad06d631e40808c6c990317148ab4c79804a0064080806b00ca31e46aa839d1e4931e61cb838f1aa531b603580651ab23cb41c98f288eff12b408046a380ce31b463c8399072e3df40f586a318da002463c839307320e5c64084af104e435c84e8c450efe44ac0949002990301a48394c7f9ef20e847bd4c7ba1320e8484d4c7998da0024035860b188a0ac23bfc3d700b6061c214877f18eb034410182590a2e0ba431b800300f131b60f5806b00ca31b470c80671aea10a40348dcb0d4637ac25788271c4e08143e74c6d80ca31b46228c6f072a03043054c6f80d601940ef860a98db01ac0328c6311df0e541cd8e0a915300a491a91cb00711a8e454867685630ac486683a121a10ac61ce82b085570e4c1cc839721ad07ae15581eb0d4631b41c9839718de23bc26090d498df1a8c63681eb18dd31ce0da857c98df0e5c1cc83930012182c62290d698db07ac3518c6d0012) (q (ReplayFast.packedGroup 6 0x3444235894a9747251422f8b0c8ba32e8c2e8846908be2db248ec91d08ce11ac48c491d948e11b448e4d139a26119c23589609a272d84236897492e3119c236897097432e84233845d16d52e865b08461174134465858461164d343e1b08cde9a1b17642974ba3974625dc2318b628ba3258c22d897e8b0317441f183b3093e12c46818581090119f6229867d0899342e5868a8b0212251240ec4d91039342600987f29a0712c46814d07895e1ec2682c5db0a5d340e1f1914e99f30d8c67c4cd199a20c72680c2df053533f660d861699f30d845ab4cf786be152423f4cbf893e32fa67ac5d90b6e02b627180ac996b32d401b4cf38b8e326a678c05706da33be01a81da8907167c2414c9b89b2159c64d46358b8218d2673c56719cd194e02b86529937151c64d4ced8a9e1b22675c56f0ace29d25f7c1cb17de168215cc5bb0571339e2f28befa21a2fba44fc2f90c8a227a1bfc30506410abe157837f097121162e583e30962211430c460d81361832672c5d72301338e0928f6699c313642af4cdfa26e2302387c4990e51199633283c08abb1c3c2ae4cdd8ab61b2a15cc2b9063131fe315836c94df31fc5374a3d947a072c4e94c558d1a012a2c8c5bb18a9016e1b1805b0b2213ea66dcbdd08053366881915699ab0fbc88b4cd387de16da668c7090905333e2e48b68999b06ec2994ccb89ba141a664c573189d2e1e2b9850a94c32e1c2b8856914c12e1e5c3856b14a5331e00f803506d51dbe26e876e93fb27f429f854113b927f65af854b13f9331605d9124998709bc1904cc180261e525f9c5b917e532fe18e8709220d32f61a48284997732ec2b4856b14b932ee53a85711735307660e86168e1b44cc29945818b021c3265cc5790b1d32de1378210996b176c27285b6996715144e54cb189560f9c20b8745195f0d24656c05506d92fa62dc8be8995717642db4ca9878e459a0d8c0d30361329e8b08322994b015c029841c974f2e9c24f8b84915b159c45688c0994715bc18f44ed89da44422abc5570d95328602b836e993f0f843de476586c61d9264dc1cb221d32662148e48992f128c18d4c9589ae170c966451d89b615ec28e4c938bb60b42648c6cb0ab604f23bec3ed0ef91ef62de87bc991b02740b94c8b8e02124c09e4c89834a4b0a62ec5c318b919961aa8664972b0c6c1e28b9498ff159c63f4b9589b615ec2ae42b98aae0ae2537ca6f0ade15b452d4a6f94de15c45ca4c7f8ad615a452b444b814e0cdc22583cc98f7129c5c44c79894e2c6263ac305064531be135824e98cf15a42b38b9689cf1d943fa435786ae139a631cee91e02056c7264c5f813a095262ec5390bcd31662ec852c98af0d3c1424c5589b2159c625d13709ed2f4e26c856717a531262a5853f14252fde2bd8bf6988b172c2589272987b0694443469d8d3a134a608c3011185222e009888a90ab004c42a4887860a230a3a5c013110d1c9e0d083228d874c948ab459b8ace1b0a2c9c5cd060a185a2c8c47b0e4d15862cd85910b26158438784868b370c743a587090b3530361ab83490a0530162d885a5089930060c9919e97ef12c45fb4bfb8ba614b25fbc37921d510c6258843097eb0fc42db4bf187e204543aa4ae9896242924d3c0f922e918d631a91568a3b0de428e456389b615ec2b148dd86062c02461c6ff21f122e618f8753244122de2e0910e91531d4c2f248a7802621d244ac5bb11291eb63d68616912b159c26c874a8ff7129c3fd47638b9a1d8a441cc1118011be65fd8bf08d53150437c418980c20622323c1870d51021e13280868573159c32342b185ee0ae20f5c06103d50aae15582b0904f060c5fa481b895a206a218c3df086112261f184888c1f0984307460380c6180a3b6c1c50ed91f3e0c6811a89f3159c27c47b1860a457a350c0ed0d410e26064838882bb023c0498c770122057463546498bf2055401991a30782065401c4029804e08ac01280c522f6484c0338065028e038406d806b03be00a42fc83c1043a0f4462a806902ee096444a8223097e10840bf803924f64a1c32483148f5315c45fb4151832e05423d1c51b00f9166e2cd84868c6318c487e479f88ea17ca3cdc35b0e491e5e1f387248ef7153c11f47418a7a072c2b787408d4f4bbc000800f0d4d1db615b81f68eaf06ec0fb474d8b6614ca370c1290a6907a62da82d080fb01f40f44585836a1612351c2f70e99191e1b184f88c732ba47e642e385c6269c7c74537895a1062216c42d093a128c4b4442d894225ca215c5dd0bb6012a1fec5db09ba14b21d2cda71a8605946ae434186c60d844ed433f89520f9c13c42e9832e1b1215cc4a122e109c62db862b015b139401b40758aea09fa023c0e505720462021c56d09e9004e0338043002601d4023839707323df2023c06700ca051c6ba838f008e35ba03ac013008601d41c983990996019c03281470c1631147bb407580ce0194009814700860fec6228c88807b0a24150401380ea1344009827100860e641c9803d1ff21a8c05642718026010c03a803d05d2048c13842e9807a01d4021806505d21ec4239879f098a10a470883911c550ba601e807508b2010c00980f500d601a42f087a305d21e7c6068477085210b4256841d0bca169c2d887510a6e43fc3ab42e980ea116401e87a30b421d641db801301ea) (ReplayFast.packedGroup 6 0x1afc17f831701ba07866428eca81bb00ec02e80cb011a04a40d4897f0ce619c494b922f0a2e01e408781110a96078406e85c70bca2ae415940f1979606848be834502b605942568d4718a613140ca8cbd01e1314e2568f9e979712b40d0841309a60ba40b380cb22fa056c21383450cee0c5c19a925b1796363c0bc81a90ce64a5c9178f430d7e314c6c98d8a98a700ec7a383970532314a7a3c03b00f23ef47cd8203240e3ea27a1c19d084249940884d8f9e86357c1d08f4697972f2c6c781291e853e7e269815108310d160d084ad22fa056c213834498a7363c7e08c531f3d364e7da8397072a364a7dacd8f07323f5a7cdcd8b1f363ef401d8c53841201e2213c64901c1059e0d084ad18a618140b383458cee0cca0b3c34501fa314c30284ad0342104c0ad917d02ce19dc19a88d3062e0b7492d842712c5059e0d084d305fe1594257816702d249c275fccb104d9314e25681a1068a104c269815b22fa0ba4070860a884f109c5e5c1350256357a213c0cb1b1e3d0c01d817902523ed40d4434582ca45f425681430c160d1429b8459084e15940b3816917d10d160d080cb22fa2f640b2815b013a0c5c256840507d6134c0a88d471dca00ec09a807b0c7a0d1462981a9179605d408d442797b205940ad917d034212b481b847522d2134c20c8ec5069605448998ee1203e3afc772842712b140de2ba8a51014e2d5a819c0a71249406e00e901a9e030a0c1764ec58336047a6a6cec51e02353280fcebf0252351a80dc03306d940662bb85028327070c0f940ed81da064a7fdc0851fe70a2416b805305390056006837d001f003c00a857c9fd715d41274fe581ca047252cc199023d295e23584a517e5265e25280f90805208e52c89971046174c7f24823932e3f9452c89971fd6208c52b85491489208e11984dd199220240ec91850a660d1c411913294b3265c52c854314893fae7f58ce514b93fae4cb854114b2176c7f5918114b93f967f28a5c9fd7265c7f2c54b14893f7e27183850a6518562e1857b0c29322e645840298eb0bec63a4fdb8b6a16a42284fd585ae45b27e7c2f7063d3f362dc82f7094e22e27e4c2d70d053f1e02b8e709f1711747c587109f8b146c28890b28c5f1734317915e90672f1c2b68b9a8d0f0cf41e88063012605fc3268833008a49841dc81490d0d3f0e04c8095049a1eda1bdc3d1067a0dea327c1870c9d3b1609781291d893d6e0948f5a9f7f004c43c4fbb85fe18d206fc0df01ae0ffa7dcc28305653ed6950807a9f6744dc0214f9d824a048c6d34f9980d2019c2d985a505a13e5e25286e29eab01a403380651aca3d847a4820d025e3d5414c8ec29f2b0a0c18082b29f2715d413e858e9f1f16dc20382a09f171d4c37d8c329f0f01ac03480670bb63bcc2d982d4980f176c6034f8585ae0b2a7c1c52903e939de0918e7699c3159c67048c18ace2302766c4a91d9907462bb81d09ef303943e748cda28600e2082c0351199017e02f81049eef16e496e4f7380be488a73bc1791ced328e2dd8ca29ee316ec18f4f65893e0c627a8c055228e04027a2c5c508ca17927a0c05506d53cfe146829c8dff1bfc2f34f3d89420f8407c83ff22a60ac278ecf1d1bf204947b54df38556383c6f98e269e7304541684f37a1de43941cc8e249e5f0a3c6cc4f25857e16da790c5a70b5203ca788c4df06ca140a69dcd3b0a153c3e24e8c9e9e132c4c2bd8b149e0304bc0918d689df7149c2db4ef587c21002493c303124d3bce2ed85329d5f40a475790369ddf0f0401c41d189c207442824cd38bba334a774d0351c4e07fc8394edd8456094a76dc2890ee13b3e10b823c9d9b12ec37743a780ee0e9a73fc1b91cfe042a75ad28900713a9611783209d3f0d941f4841c9d3715c42b58aea97eb17645fa4e999d32430237cc6f920f23a6c11b90189ce3026c7384e859d0a41ec752823520413a16742822f046e3a7a742ce850462406a50fc3050606287a758c30305d93abe30990329d4706e401c83bd877a058a74cd0d50c264362534c3ed14d13a5e14c82c51ab1064e0c9811a9d07015c2814e818ae6141273fd1b7122a08c40bd4e7b832a4412738c349006d35667388efd1ab204a47674e7781ae043a739c27d04a939c66d28d75025e3d426d2c123024a3692735c5870b1d399e13e822b049d0ef68db83bc9cc748d401c4e6185a20b340cc811a9cbf386466acd9919a9330e17c8cc29caf16c41364af78b722bda727c2f306060c8a70dc2f3244938661448a689beb0bd49124df3872238626f6c541149937a62ed828f0b6d354e2b981d7189d2a265448d529bcb0c0c53c49b9868e35f2059c9b9016536662ee8bf49afb0a2c1468036851f0a3c6be4441888210dc2db4d7fa1e2432430990ee9afb0a4401b49b9860a0c1c4dc47c580261f1266cc5c119b1355e84890c905ce3f5a6aacb0506062d1a172c5c105c9354e5688307153134ee1b584df0a0934b639e82a1051600da692cdfb2126080c82d4d238bba0fc414885b69a3f0a8c150828905bd347618191a68d4f018c35340eb80aa03ac1b54d1b958a0c1c5464a89860a0c0c54440eb851218aa074c0e901d616da5d1cba32096081c6f24d178506078c8a54d15897a045c22b4ba3840a083c6e0445b9a2a2e8c234845b129534565938b0b08c62522688cd1108ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c16d831110ca0c0c0fa8dc2814301140508550817f0b9c41783051025028601681f701860c54050882911da213c28983071b850286512802d03ee02642c380a1017e08542898825060e211a10acdbd0ab2374205fcdd70ab23822050c02d03ee026c7008d731b92358c1568824808b030c05080450bb60c52022c249042a011408180a10aa2030c05f85b108ae0c548c0809b11b623dc46384291c420ecc45240bf8a6602fc05042498142026c04b84a904da169c2d88533017f1f742f88884808b14342a8809b012a00bc00d8045017e34a46b9821508f22f5c124836f1add092619e83d107220f24621837c842b02fc06184bf01b217640c184c50491060e1f2846f08a502fe050802f003602fc222843b0306036446d821504920db420b4249916a23a42a8802f00360dc44528363111e0e547074215895a1f1c47b4183812e3b3205fc0c3013600ac04b8121097e0b242548e571de50116050809b0132025c0228d831bba359c6f0847d0429011602280a1018600ac05f811901360af46fb40bf814208542a880c3005602fc1d981830242176c15e85f111ed060e0c18215818600ac08c809b012e176c15e82c91de616c412485f111b502fe2a8833d07a2028428680c30056032c05f83b90dce493c957838306fa10841c88121054a0b242c28dc4817f0cf41e8850d018600ac04b8183024202fc34286df06fa0e446c4847d1c21060e19e83d10a1a030c04b842107061b748da80bf0629032e017801b06d902fe15282c90b0a360423e8dcc808b15446bb804504c6095c6bd858b1ad1018e209836e808b026c6b9833d012e357c1eb847d012a34a4286808b008a02fc1dc404583060f5c03186e7008a493c32683830196108c6b084d11ae902fe04d8d73012a34a4017801b042902862a8806301360254045802f0036026404b888511c2289432383bf030202fc6af8d291ace35dc6b9847d07ae0cf405083b9042b0f241b68d6e8143098417386eb0dd2011434992030c9a209c05080110c1d0366061883b097d02fe2e988e107622894323850d012a026404b80bf1a8236446f082e704c2036436b92610ee636dc0b082991ab5036604d8e21067a0f44017801b06fa0e4410a8e10817f174c286809b005e006c04c809707ae10a406c8d8d1bba0b9c13080bf07060ce47068215a29a0dba05fc0970136363404c8ddd012a34f436b92610ee602fc6d940d98a1a025404b86030dae477c06c82151a560b9c06d882681b3180c36d913b0852026404b8d8301b6044c18380d8842b1434301924f07ae0614031808b012e098402f9253019a361410a858b0a61191e286809b012a022c04c80971a6e38046c38dd7077e35b402f8e04877f174c051c4c50bdd017e0bf80db067a0f44214847d0c8e180c1df86d70db6477c67f913b104e0ee408782190436028c052805e91c3174c8c0488591d21f942a4888e81b3026404b8d831ace378430180d9104d1f5e6998dab046e374a3e3c8b511d2026c017801b114a0dc41b183b31c1915463e385510fae23da410c2e71bfd1f7606182bb06291f5e04d8e1711d22294470888f06be382a2a8c5d30be20b6437a802d03e6371c04b8d8b0132376c061802b02320c346b88dff05ce15423e3c7dd1c3e1f5c29e853b0f8d1f5e442802d0fae07d46e381e305b2208270fc8e90a7a1f92470c02f003622941b883b317ae236a442c5f1005a175c2c381f71c3e14446e347dd8fba23842a4888499fb16a414d47ff8ad2129c18f44fb860633f472743cf8ada0f3c3ff84fa9e8718dc03c4cdf8ace337a79ac30715ad1bfe2e386fe8fd315b43f44f318bb60b52797c5cd060e0bdc57e4c0d981a0a1278dd05b1eda0ab48534f1386023bf617991189dcb015468f448d8872089a1aac355091a0f02767c2f51d9d195600f86549dc300d40f94ed985160a6a6e7c5770a0936e6797803695730c1c2e38541182e2ae49104c1783c63ee21a1c343182e36e21a1c343040607fc8114343a02a082482742758c0a093c75141cd841607f46e741b381a2095c0d9803f045e082413a8343039930ee2fc8c3a9da3398c1a480389d972f64256846f00aa105a73ac30705060baa732c16502b2396a566d0a10a2641420f6c26503d92a56566830715291e8e1ec87a29b2743d4180916280870d7c02144338b3e10ca6c7c5bd094a0c7a6b1cd6320d6143c8384d638a2614448714d479a8e05840ac8e749a8f39940b28f88984b30947214bcb979638da642ce471dca056c77e4c539dbe056c77b4c259df2056c7704bcb9db2056c776467382ca05847c84671842a031a1bbc2031d290d1614c833483c3309409a81291ed506a60d4813502523d9a0d4c1a91ad105e60bc81351eb506a60958dea82f336d40958d6282cf036c08740f197b212b4262819b08320fac08d40dd8342056c0b2816717962f6435f80f101ba314c77283971dc10376078816717962f6435f917d068a056c0b284ad08b211d426280dd1dc20e6477340dd82ca03b406e817d02f23b4206ec0ed0d7e056c213816501ba06a476883d71d9506a633b803b0d7e05940658317025206a4339929700f207844bf854b1e6a0f5c79841e186ee19c41078f1281bb03b401d86bf01960c5c06e81e1025206a4339929700f219c41cc820f1e360c9c78946719e6a10a479840dd81da) (ReplayFast.packedGroup 6 0x292051cc0f014635741018f0c8687059475340a3814608146a540a586860f2405283b906860f240528dac885f04cc61b440b860a37921e4c343041608341008dbe877308146d4437b82d21c6a19ec5cb199d0ce62b68a44861b251460f892a84370c0c5424181894a129c5c241458ad232fa0a0c3e5195504861ef845d07fd027e1f080f907fd00260a0809f024200240a2821b061a06043c485470f4e2c0c3d782170f1906061868009028204840c08bd7034a0ce43e6854b10ed0ce609080c3012a025c07c8ed505ce0c44503430d80120504090818117ae006c41b879101f2069488e87bf1a92151c107884307723bc210dc141013e04845e04215a1f2454487a4145830205145e041819faa03da0a2c82f028a2c0c43482170fe10516417814506f6085c434409f861a027c19e8181028b002441c814483030ce400485b903020c6c1e2837b042a0f244658843043623921e4c0090a8e1f543f0842f0f7d0dee00488050a8e1eda19ec09f042a0504004809b012e0dec2a387d50fc21efc19e878886f7026c04b88cb10861e9c472833d829206941d98f8c8437085c19e409f813e15cc581837b04350ebe2b9873686f7026c04b837b1046202c3f683b3029231dc39b437b813602541bd83af014e0f2442783b318461cda1e4c0970292085c3598736875f20d410b88a286f7026404b833d106a05246358736867b026c04a8099012e029c74e8e5d07660524427421b812a026444b8803014e13cc60c8736813f0504015801b02022c0c04f880309e62f0204fc01b005604040a08095012e2f0404f821b067a22c4451884f101603e405381491c610cf622283b310450ce617d82fd05ee2f3441742e385c63212186cbed17ae1294449421b8f421e641d987ae813f026c04a8097013e086c7c681651cd1086e04d8095012e027c7714219907e20d41d9884e842b002444e85470f9106065f387a91045050606181410359051643285470f85050607b8fc9005a20e400d81db01ee3f540a088390136025400d911d0ae6182c01c832b1cfd0506015801b0efd04865eb8be081b30ecc2b4855d0901028e103820f1e0901d616c8bdb00ea182a004c009005e028c41d913281470024051880f114a026447b8095012e029c42982171cba052446d802f012e3b3489940a38aea229405188f700120dd4017801b012e44cc3f2888f223a3b342a488db11d20ecc40482390e6e0daa05fc5bb17a5028e004802f226901167f681291ed1008e0928f1880130114011800881172f5476b405f9cda3dfc0b08eea8047339401187bf0046050402f87bb0f86030c180830d0116028c14c8a188147030c0d6408b8282030c18680230f861eec1808095013219bc19c8fc28047008c06c82150145008e04d8097004612a413940238282008c0618671040e0484189809b0132025c0458fa1208640fc23e883f10c20c0440f408b8282008c0618671040e048451280970626060402e809b012a022c05f8fab1f52396c79d8fa707a60e64064842904c218b41bd40bf8282030c1898207004619c404d80bf20c2417c23e839910f9048606183130132025c8229065017e3eb202fc023018619c40a0809b012a022c0158099012e0ec42f885d5042a048425f8587028a081c81e90591eba41547468fa520a64174287805e828b030c25f83130f861eec3df87d50fa20c04574414185b603da052c207041e08348044083842e214a01dc0c30621002642987e511ee0114106820f040e002400d8099005a0bdc01d81f503e622141fe8579010620e4407856b042e3b3c34b9291075e157c2ce8fc905ae0bac83b82ff0875020e5818099012e09fc4078217202e41dc7d8829917fd00ee02280a50282020c01d80950132025c7d08e89200e058414c8f028107026c04a8097201e3a4c7d581610105050604a80971d223ea4806816105323c1a01dc553008a029404a809700763a2c72d8c1505ce052474788db064e2f5c43688b5094a3bf201dc33d07a2156410d821900ba022c04b80c9007605047d7858b1f4505060a0814523a5029602e809b012a022c04c809720aa3a347d29053207a032401d8141028a0f4419e82190436474a022c099005a011405283c903ea339447b88f310a62c0c40782170b0e102a279c83f042e235a222c217107e0ecc41a440b8816144428790408817423428990488803058473743c9808a0294222826b251a02642b9880919920d6c0e483c904fe0b6c16b828911ee203c429829d0ad6085c76780f502f61a6c305876f0dfa126c20583dd080222d2222d28d1606026467288f70fca214c40782171ba609bc43682d71ba910ee204833087732c0c13f40a5814a0ee41e4cb0300890ee607b827e86e3311c61240a597660292164c7d7059234bc1178d34859308c411a8dac814b011404d80950116026404b82c9251a0dc43c0882b11ee21b4512885307720c046c38dd71a6e38046f38d6d0432085c10d80cd07a20cf40bf80db0d0e02948e94371808a0dc41dfc5870ae6163a1b8c57306e10ee604c80971bb620846c5437189ba174c2999185189d0ce604a80990df10b2604a8099002e15dc12842578b521d32124ce3509e6390210ac09b012e169c050c4a904d9011694680a1008a085467288f2842b028402285510a26085429e8ce50fc90856061802d11d2)) (q (ReplayFast.packedGroup 6 0xe6400a82651c7e01e400591bf010100460008e37040e0124724807b02ea302c62b8e45012601841be80791c7e062495780111c5e10fc89980330d1e38f2008c265055a188c0f3850d002244fc1234079831e066471981291c5d018662b8e450126000471b82070092392403d817504ce39340309367193a01e47208e35000a4484286857d0c3a097c0864061800238dc03081750c6e01fc47540b785e6364a03fc25902ad01ee0008e37040e02e40248e4907ae0f4c36e8e428093000471b8175033606740c88e2f1c7e1b84719403f81a2009e0448d26801705d40cc8195033a38bc40883f91c91001e03f839f073239048908e42800706340c58e2f055238c2000c0010db602da000c08901c6002c7268e2f000e05d4693825b0006033c0008e470222237c89d863d01020e84725400b9c5e001c01381f300923e0c1528e430112349c0948e331c7a062c0c8818f1c6220447248e3f0016193a013c01f223a009c6938e2f025200041fa8e46804f06ec0e18e39000e38cc0c5818f1c6238fc173858b1c7238d471d824d045e2642005c6510cb2498436f800b035e06ec0e18e351c72183c116822f11e238ea005c1f51f0614347218e4b07ae0e640e240039c66063c71f81911c92001c00180490f11000e719818f1c7e062c718800703861a2c71c40019a4e001c06781290002393402481bb1c6a00fc03c863723fe01ec0ba8195004e204408740019a4e04a4067817505a6038c0058001000600fc7b98e3504ba098c086ce3b264638e2005c129000e038c0678175029a01e4005810c829b096c02e800702ea033c0718629232a38c413481951c7d04466938e4706fa109472482491c95001e0038e2f0222349c88e801f0db607ca088c0071c5e38f41ea82c12309001e08882a50112349c003825b025201dc7268e3307aa062c0c881bb22fe20447248f830a1a390c327842907ae196436f8380822307cc00f81bb223a0f5469340079c96349c0ba8c0b049208341078e491c6a38f471d918505820aec15b82a5058638bc71f80071c66062c4788e31102209141548e390ca20b9c8ef8827029a391423c8664809307d47258f831c8607cc152850d02ea01246938399049239241eb86db1c5e10a40e2913d022109260cd819d032238bc0038e328093392c88e917d0092332c124890a87eb349c0ba81bb1c6a00fc1ea83f51c7e063c0cc8195033a38cc71788111c92033c2128079237e043a1facd2703760f540e18e3907ea38cc0c5868b1c610fd60e18e3904c20bfc69381bb07aa024471a803f00ba05d4067919507ea3924725819b000e38ba1fac3d726d2390a1eace35041a392a1bece47109204d40c68e3284b7096c0948e2f033238fc0cd869286ab12b420e42d387b20f6c1ea8e431c921234722425b9c66063c71f81910d250716214838081c70a9405bc1c503e501ee72580079a4e033c71f8175018a030c60580b71c9a038c1068e351c7a06ec8c2917f08920b0c15b82a50a1a148c72185b70732096c72481971c622044169899d0cb244ec72086df0c7a1bac03d83f5000e0df41e8881481c702dc7268d27019e38fc0ba805d1816154c15291851c6a00fc0fc81f3032601e428685270a5238e494b91771c861d3407183d71c8a0d547244553816e393469380cf02ea184471a803f0c5201e47188637032e47fc7248553084210a47218529048d184605b8e4d1a4e033c71f84491c860e6412d80811c9218dc0cb91ff05a638c205bcd27019e38fc05b8e31032e1a4a224c52922fd096e0678175073210a41eb86a704d2096c72681578b1638ea05bc0b702ea349c04784491c86143c1ec8399179e055c10681bb1c6911260d08103027e067c04780b71a4e302c3cc80350376112471a804b041a14ac308917707aa0d54722479981b602dc693815707aa39143cc834f02ea03140048d2718164614152899d1c82015c8908e71051e14946cc913282af036c047817502ad02de0628d27016e098c134825d1c7238fc71d81c3103206640ca8e331c5e38c409493230f3338d401f820d0c520a940f9426780ba099c288857d0a2e00147a1479180d6002406346dd98ae3912013c02d004e1e4429486dc8f23108401a802d004e012c36ec6dd1c851e263098e4c83df07bc8e281128f0304a408c8e2e8eff1314723474d8122098492946f98d1a44ca375c62b0fd51ba60cd811a8dcf144c72541c58376071415046dd8c4a326236dc2c11c790e1e13183868daf024463946b3840a392a34dc0091c951a5e717884918611a4e3098e488d0f0a6c8b6868580a60402338c20f041240d2337c8dd168919363268a93060e2b2a326c30506062a0a10dca95060a086a21ec43d086a16da323ca1f14420c1c5134449888611248bb462d9fde180e6ce812d1e9916760968133026a3b022c2c155033d157e2af8235045e39522afce5104623d622aec1170bba11422a9c1290221035e06b8f728aa32eec2a38a048917151c4f044818902409c82d81ff1bf512062408207040236ba240d00b041a37021bbc377090234d41028d308903081c1078e8a86ef3a9c1bb8d42888b2e8c692443b832e122c8d143a5924e24a21a1c0a3079210ec1d2844504060d0a222c1651d2910ee21d8207041e0594745443b887608140b28d308877059469a43c99106304c6d343b98112) (q (ReplayFast.packedGroup 6 0xc0c38c427786020a0c2e386ad0d921d4c7bb82b3056a0c8c1908e7701a6096432b921904ed1d960d0863a8e9b12f42ae474981ea2f623a1cd51025a3b22398c12b1a891c661918705a5da4882378c11501e51bb637685470a962c42376ccb313a91b9e89a8c4c8dc3134c0c686da85a7052425082d28dbf0c1465346dd87ca1c9236dc1ad09a51b660d092c88daf03e4378469788de1a5c5ec46b3860218ea353c0f301591a761808f008d373bfc7ce8f528a2f145c388442987da10a437746979d9a12ec34e41679e020bac0b391c518e11a4e0cb826c81df03bc0aa45358ada14d204fc49d013d136e2e484da80eb0b7403a468f8ad63b3a0e6c209039905362ec814c8d17476c73f467d84fa3faa33cc5d91fbd18362ba8e7289e712ac382447d87ca3b2a0fdc18f0bf2183401488cf0012346404b8c7d0992348423e91d119d2025430281fb04a224542798cd68cd333ec2fc88cc820b00bc08246658512335232fc5751ccd0c262de83088cb315d476e42b98ada0ae2327c5cb1a05016e2b6805a8c7b049c6d2463785e63ac2318c5f914d117462ee8d14889b11342e8462d8a8a3122314c34706a210720bfc05322c9059e0bf8166819b033463241e98b4e07a2311c9ff0a8e2eaa023c471008e0a9a310c109026d173e2e78c168c3b07d48bf84e10a09184607c8c8a8c1f12b4023457d8b960c0c8b98c1b0c31157e250814919a1154e0d28e4e8a6b128c3b2410d8b7a0432295c5b91171102620487248a4f072c69740438b7614ec26b856d226e010a291c4a501f218c4090451f85fa0c6228bd2ed1c9d01160228df089b7136c28f448d85fa029c253910b0485120e2dd85bd16b911e6272822a889f075c68f444d889a11844b8444d889a11942358b58889b255c22e895888970244955406380aa018a04ec09d0abe394a224c3e708de12ec766869f069210a6247844e8813331426943f988a6039433e40cf819e0b420b1c0c102c608040bb43f5a4fe0f6613f80a487af3f8c7ae81291b810f5616c868287a30b741d2c29b0b5217c20cdc2dd03350e0e0a482f7034a0c0415886ed1e01066e14d85a90be5046623a85f6815311c4054404787ca1d0c20b805506da00cc1a68349068e1134229819b235a0464023803914f50e061448e5e86fb456c159434185061d22176c5671a1d0b4e8b787750d6a1c2c24182ec856f01ac4dc42698b7a1b620cbc14f02aa065c125426584ca09a44f8409d813a157c7ab82371ec50aa600f8031020109a649e826506ba278a133c0550cc109961a0893c84c70a2476d8cb484b715d461d42578e0e4062124c1d71a590916146811c8103182404087db054108c632f85f0845f35f473185b683db347454741e783ce07b46cd81ff1fc107b610481fd1b2d079e7ee8d9504063f620f0c031003a076a0e2c2f717e5070e80982071b6d064618081a50dfd062e6be82a083132bcc28341859fe63f220bac1a506461454253833a82af06945f241378b4204dc32e875a829b138c1c2852c8223429c84182e71f95043e1448fc905ae3f541978331059a014c204410d894a03e438c400b80163a9c743822f1d41038e78e80e31d8e04cc6b540e3825a049c6a740d184fa0cba05ece251c52184c701400380d2000a05cc25f0dad021e0f0862c81030d941b384151a5901fe17e8571089501f62bb850880f70ad4212915e80f30c1c141810908ca2af2030c21705060c1c17a82ea807f37d4183813f0e6218d2013c3051985004617f8cd8801f075407f82a0801b0e9418283071269002e005907d046a408a005c23704624072002d1851faa09fa001c1bb0dd5000600080271c8500060088001000602f400240038112349c001803f001638dc12c82030dce01f47254005800a19a40028067001e0f440068e44801f000c0058e3704b202246938203007e003a006c00123b90016001800b1c6e09640448d27040600fc71780050a1a00347268e4b00fa0f5c030400d8112349c001800b1c6e38bc12c8203007e1e8c1ec800d072e10a403c40059c5e000c0058e3704b202246938203007e017403d8e4d0a360f6400683730afa188c28b800502123d0a03dce2f0006002c71b80891a4e392c28983730c42018672484c900f5012614986ea801701a403f40039c76392c00480b90006002400085132412390a001c0891a4e002c0348e37040e1f640448d27001601ac0348e37040e019c12b80030bb60b440338e2f0112349c00080610f09000e71e800b0006022469380691c6e081c03380811c5e00440008e3f1f0e099404381850a6a1e0402440b9817238da067d17703e901f61cc807c801700240054061938a018205cc001243d021e71781850d2d02060408e2f001200049048e430732033c71984c909a2392422a842912b102060678e3309a2212203dce331a4e01fc03d815680ff1a6c005407b800201a471b85fb191e0a9418a8e3e801b146c359800c801f1b9c006c00d001e0e0a03cc77f1c9101860948e3280931344719402780021e4472540158a4a14ac2db4011804a00ac005c001018d001e2918efa800719e4000c0271c96000471b82070016033c719818d0316063c7178e311c7e0ab40088003010e195c89d8005236a18f4003850d03d9004600580d11c76096c2c58e4c801701ec0008e37040e05d40088e430a26) (ReplayFast.packedGroup 6 0x29ac1be8511095e15e408181dd0f862dca454c8370b722b6c56a8ac1094a225c0d08635114f16e418f911924e21dd413584af0b26134c2bc88a38c12163a44bc63b0c6b15b456941e5906e2a8454e84a5153615b429581218a8e26aa06dc8970b8e20dc43287110c6a33643a987510eba0f6c35a86fb22b2145444e8283244a39d415a82b3011e036c12f88a3110e45cc61e895703ca057c0ac8120914704fc68581491d9a2c3a44ec837158230f449b4897954229e454e85c1094a0714449c56d1535222e17a8ca2910b257403c8b66910717e475a487f82120a0c183887f14fd22065538b1705ee21f40d2896290f70c1c87f929110f6457a43fc6ad0c5e1ad443dc4af10f63c0243ec6df0d5612bc43dc13f067d166e0e4859b0e7a0eac34947bf829212845fe40b9860e0a0c2e087bf21f230443a987510eba1d8c0be86b522b214541ed8e75056645cc06980b890f32d74235895c90ef2b54235893690eb05245b748718b9a0c7c93986ad0eea12bc15982b50c2e077408185790f8521a625284a116b521962058a8b08160c1c560486184de123242ac54116e5213e2328ad6813b027409682c89097136458a484987ca20c2423c4a1094e2d3a421c4a115b120fe20e881907d60fa40ea81cf006d20de17d82f715811fc65b8895b08ca2d92394ccb109e51a9e15482a0892f072c3a0826f0e52125c3f8401380261a9a3eac0130fa905fe009817e8877004c21d4249802609220c5c0130315095e0098256815b004c0564831802633d2040c013010108be009822e84c7004c13146eb80261baa024c0130091205e0098fc68feb004c46747c5802637a2383c0130e0d1e560098e708ccb004c332438180260e023a5c0131af91c8e0098d2c851f004c1474271802609c2082c01302091abe00986ae8c4b004c31246e38026445a368c0132235031e00980c6806f004c01b4621802643da278c01321f513be17d81a5064909ee13d89e682eb0bec0ba44ed8b8a117436844eb85f60bf451a43398ada159c5aa4313857a2962184c5c507be0a0c18984ed09d613c418443138b8a0f7c37185e50ea61bec1a084ef18650ab62a389ba821b0a2437c41078a6a22a2033c46b00cd038e2b78338818b052404f87231e01022e2e387c680d3151c29c89e480cf14d43fa406580de0144026841c80532d8c67c8b76804b0d8c585401983e23412009c2ad00d20b74034801301f63efa009c01300d211d40454013818a009400c80130f2a21d41ef806500520404083402990ea1e5401484cd0c16159441882f7021901960338065004a006408080e2818b0ab403482dd08b2022e2fb806880d7119431040698f8a222c660801300d2205c03588a708d643e43a986fb114e004c0148871094603e404f840310f6212c254875e80d700a4256860b0daa004c03488171a12004c2b9887f19e61d2a034ccc100d6022c009887908ca0ab403480671f0a004c062802505fe18d425784b110f6053c19f406b9982022c035806707ca1774229875508b212bc7dd8067055a01a47c2408b855a01a403388a701163e1423582ad05fe18d425782d70625022e453846b002621e464087530df6022a40cc8190541081e8288df1040e429a0fec1fd054120d60808fd4905f0f84086482b8b8220a625387c6904b0404150471785ba17da0fec5b50a6d079e25587168353338c78a417983ce06a409a812b02f207f46b2481385923a14096809c855b03140d680650f8a204c13f8069055a029414c80a31982019c1e48d4d024620941028f54904f453423a85a70a6d204e01485750e6e209c06281ad1982019c03280250032040440983fb1ab1209e42a81a5198120960338065024604bc6bc482185aa16d4229481f8ade227a40cc5b50839205625782e49027019c032859d102335840938d488fe70be41808ea521e9180e10481fd1b8513b627687bc87af15b426b8fb2862701ac034806703d21d52156c31310aa01a403380650026222c4088cc105f606941eb8f4d0c061fcc40b82ad11851fce009806900ce0b2c7cc82ff102617fc17c87f3180e1a0c0eb88810392325443f4813802601ac03483230d964bc477991570b862202408c0c503590c4e61780c50626215403580690026205c18288110be2174c5668880902301a40338f1a901708246e545439016150c5e2854916f5150e2a1853d16ed202e4f48a170a76286a402c5b30b5216bc2da8bf90a65200e569854515cd1fc629e90f28117129407c812080bf017c04547ed9ff23f4c0ac8f2a80bf017c0b281591cb11fae0e584990d1d1fa60a48b0e8fc3052442247dd967612c45a047db8b7616f45d647d9895a107a3ebc4a306c61fa23eaccd31b711a9e2d886a68fa30c1417d863a88a312a41f685d509761b8422843f7881a0fda3e6c56d22711f261bc8370843f06d412f821e8047008c6f847c78b724c623e1d1311a191a960ca86a48f7f43e488085928f774374844855921a51ede0be81871ea51ebe230846714bd1e9e1f684508f4742f47e2905a8f43129463d443b851e3c920ccc199031a0cc413f42e9a2da0c3a0a8c15105d210ec20c4423884610947b747998b5216cc297479199d629c42b58bc68f1315bc2b6882286fb0df4191467b860219ec68b47858b76337a355c3010d550ac665482b08f03170c2a085e68eff)))) (q (q (ReplayFast.packedGroup 6 0x178e08b85928b0705342ed82c10576063c73181208abb02f426581830dda34342d587110daa29bc27ac5e10b721d4c1698b830c461a8c3ff418f8b62149422b40bd8012160c004828906d2060c0448221018e045c3a691310f860fc400c87d5031e228c343827f0576075474c80bd13463aba0c7c009018e022411083690dda134c36a81a1031e29bc27a8e99017a2fa41cf883689eb0da430085c11d3202f4361820f04c90b1e1f2855d018d060e22c85db09ea0f9436e85850e9a138c33c838503060c441638ed1028113d600484f50b0712f406344f588b213d429c8d130b360a242bc85e30dda176c2dc8009018e045c3a681e508aa16b4294858305aa126c17f883715f9166e19c856916a113d622c814d0b0a13d425e85938012031a2c2c47d097113d629c84590bc61bb42ed800909ea031c08b874d03ca3f6c2d683f10b06133c34382bb0b09160e22c85b909a61b540d0891d14de13ac434831f04e61b2418192c31375153608b80c683d3002406381170e9a115429481e88a73152c2a2846713f513d622c80091a1a16c43a680c689730db436e448b82fe1072212c9750ffe25921bec2cd06fa0b42204c4bb0ef90fbe2b8848c878b03f401b438d84de45ca1c5c1f11de50df6185811a86830394171430981ca0b42169c2fb1b1d0abe1f78830855b039c080427783e63ba210fc4a71489071617e8a4c824311dc21e8c5881bb01ec553812116ee2b840e280dd16e2096c528856f07ce17e425682f70c1640dc5be82171cea1ae405a83c50b36090206ec2f7060e12840a492250d760f1c06e884516d903765ec846f0dba03d406e41c596c6087c5b884a90bf2129417b81c50c161b5481b8cf916ae29445be82171cea1ed435c421f85ee0a0c2dd85cd02920f8491286b70b0613645be412180f62ddc0e28b1715c20bcc2dd8aa7060e173409084590f7e2dc42548273094a087a139c63b0db249ca090c07b16ee071458b8ae105e616ec5538889111a1efc0908b71043f22045b141c58ada2d5a090c4a505e616ec18385cd0f7e1f4488c8f2f063249cc0d181a704ba0f6c37e82af19f230ca03dc12100f6071422c85c7095a087c1398277108e0f9c3a280fd19621a4a13bc2f70b7209dc12d887b01c60c7213bc277060e0ab4257848b18d10ab606d87f084ef0bdc18385b905a612c43df84af0ada036c5a64273860e09dc5b784a104e509de2568697110909ce17b887516de21141698b67095e036a10fc4ad08b22b6c10f827310861a5c427893684e716e41398753055a4882139c635063d087e25682fd14522b7c2ba860b055a16b43cd88ac838b1c443a987510d6a0714183876305ee3c04257887b0292256c03c8b6501b70f9425680da838b2b6c3888753038a096c51481eb094e2b4a0e2c7110ea21c0c3a9872115b22b7c2b384d9126e0ab432784f515ae061e1ad816d88de1b7206dcbd908de102203dc12101b605b443b887900f6059e25384a5169501ee141830708b2171c2dc8167038a2d6c25481870d5a1d4c3ba807b056631748af861716b207745af84af0af222ec2144187830e3f3a0e2c2f70b721efc0c3c56d1695059e17b85b908d611740b38fcf0e5e061a0b3c283060e171c2dc86ad0ea61dd415a82b32442317430b85470af2059c7c984b70f120cea0c3c2f70d6a09dc912416d824205b438887530d6a0bdc73a9225029204fc141875122b2171c18382b303ba1d8c66c83db157a061c25785b906fa071425486ef04e609e411383dd0b4e16c41a0853309ae13645bc41c585ee171c2dc886916b6071444583090ace087c25c838b0d290df617b8b5d10ea1cbc6c7416d8e221d4c37d8adb02da2b520f5c2fd194505b6252893701f2100c1b18ad281bb05b406e817083cb12ec3d34121954216e40f28753024248820f2ca7903ca2a82081c4a71535036e06d81030b8e20dc43285b9095a0e3422c837d050607ac5888425095e0b4c3178b0f0d2e342a212c4ad09a62c2440d856d0f7e2c3a0f5c28308b212b42e3842503d6068426984af18d2186429c85470eea1ddc35a857f1cea3c04159815f114e328c2b385ea884b12b421281a109a612bc0a882d316de13ee1f38ebe884b1aac43e887486fb12b441b8adb158210940d084d3095e0df4569442595b61b7c44b84af0e52210a1c6c8370e221d4c3a886b5113a21ec78087e90e221d4c35a8f010ea221ec44381a504ef05244ad4103906e21945508a791516040c22c85c10b7212b413b8e4f0342134c54d84af06fb15b4253927284ef16e436481e5953615b42538fce8207145c0d2892a81b7036c0f28459106e21944548283020609dc5858d11094a0df42b68b0886fb16e4295853910e22c4a13bc45903d6068413b8b4b0ada129c453427788b207ac0d081a703460a0c2e3845d094a229c2b6856f10e621bc5a68277244a1adc25b86b525e215fc3bc86c91eee3e542c98c3f064209641ed919684ef04fc0a48ecd169d07ae14185c706461c6436f84fb14d61aac1be86c90a72151c1ed84250c3e052435a84b91cea1c549578c7082070a0c2e3845916ba2c4422e84a516ce040c0d081a3114e2d442b888b1244a1adc35d84b70d6a4bc42bf83c70ef21b2413b92211eee3e542c98c3f064205c4288854d07b60e340f548b1827e3b3443a41038506171c38c86df09f6) (q (ReplayFast.packedGroup 6 0x117429c8ba10d262a7c5248ad7094a15e42b58f2e89db001c03d85731992074c0f9854710120d6c29c86b70b46182c24d86930af213b47c58f3519b113b65528a230ad613b2349c6bf0a61151e03d8d530a8e152c03d8cc91012001c11285b922fa26bc4ff8999137e0c1c10b828302f6247c24d875e8cff12a4349454788ce14e403d8cc91012015c2b9800703a607cc35b85a306d60d1c298860b0b16133c19986e7066914e603d8cc91012015c003836b230a19e228fc4590b72117454f8a490e5e2d3210ac217042913b62dc8a9d14462a7c25284ed0a3d01ee03d85470a7221e22a3c5450a8e19fa03dc0070bc201ec3be87550a961c7428687890dba1bb23c4cf930af2336418389c28efb001c2f0854500f51dde00387638bc201ea3aac0071366152c550472f860a0be42518765114d1ca617e8a568dbb001c2f086dc8cff19fc480471d8b82001c2f0807b0a9615140a689fb142a267c48582f50ad6295a36ec07b0a9614e40a686dd05e602e236ec007135615144d946bb801220141c2874a81d303a408046b789ba300c1a3870c8d5745fc16a469587ca137470c40a186ca0282204c69f18ae1022340c3310c4a134a33fc46b08da2772331c4a713d50cfe26f8694845f002437140a189ba0d9c19f4007800e15cc00480a1095a3c441fe822f03a209261e2824887fb00741b383fd0db918b625084a7172108be00380b10ae6028478884ad001208bc316835b0a0616c427083c5083918b62dc863509161fec6f689948917276c2a08b5287fb3c4400485030b6216ac2d2848a845f15cc78880090bb6202466484dd00ae45f4063861922661c341fe81f10b16188419f868b045d18661f2846f0e99123618f87ff0ad6208a050c0a1000e075c05080070ae6098e28585051a7616cc02a87608143001c2b98263014239aa1a4c0a716a50286003834909be30841ad8035004215cc3d5826303ea00cc0c087470b7218b424682cb106a123c2f18635014218642a08a4d0ff62d4a31ac5b90a9614fc4d087fb13e5123600385730bc218d41318349006a07d426f87ab004234ec9608891039209ac246874708ee1adc33a87288c5b09fc00487108693001c13185731cd60d241b5818504fd0d2613580070bc218d41318663069200245c381c917a21b8c0ec848d0d5611dc33f83408303059c29f8180891b16e45d0862d030615045268b530ad61232316c54b0a7e118450243498ae613840fa85a50b6618b416a86811cd5098e00488091992015c35d803306960d240288263258200e4345827f0e230c2c06346bb89ba198a31ac0070e3a1aec2b986b9001202c43aa8cc703ea18d401084df069234ec1c0869789ea00e231ac0070ae61c7435d875506b61adc142869f0e5e1a5c2f187110b7211b423586350c311c462f185b90e222fa43a98a6101f21d8a3aac009000e04542b98503170e137c371472f82ce129429f8ba68e3b001c35d85dd0ae61d1c39784c50eaa44d4890871c8d7713742b980090e8e198c06383850ba10d0607683408d5715cc35d86aa8ec71bec18f840314c11cbe2b987470c46114c61083470cc715cc61086630a091ca614482210a0a3a5c2db4715a3ce0942373c2ff064e32e466c46ab8b661aaa30cc9db13ca279c30c89e08dbb0024285850506ce1c1a35dc0090e0e03948b646b9a58245f428546b78d6e15042a5895e8d6f240429f890c8d57169431646978bba0b5c1448687022a18b234ac4e1078918d62a08b5e81a31fd4068462d8c3a0b42311c4df0dcd046e08d82ce8c3f25ac05389208c3315a41d98b948bd70ecc7ff45e385f60bdc17e8a268abb00d401081da800f001c034c62d00d218b442a89e2829b05344dd40078bb6001c2ae85930616166e14482d71f923fec166426d87ce12ac073c69301ce09b2090cffb02420b422aec009018e0c2c2ae458380123e4c2bc8cd9018e0bfc2aec1ab26e513ee2fc83e70b6d13d6448868a828b05240a2433f8c421f12163c01f058d0b9602a82a0858f075415081e9809a19620a8c57504a90416010810482430a2415e932f0235001e00381e9024212bc2bc84ad00120b9422c815109f64a2431280390b1244a2008c46108da241a003c6ed002207a409084f508b21c443a987210af2336418182ff25e212b414482c701da3cc4441800707d60f9c0aa42c78dda16e419f9289100600e436a82c705f220dc2a5899089eb12b400484d30e5216243fa84b9a51200e4895446588ca11b456b41218022176c09084b90bf24a240448039057601b225cc5db002204840f881e9095a0a242f08009021a14b42d884e3078a107468f901b00050f1607f83c483d300442f084770bb600441b481e90dda02243888221021a37cc27a83398b360ce45ba42c794de3d9451689c115b233dc57c41e98a72060c2a38b6708ba2d720c1c9df08ba2772090c5310f3214bc2d586f8802304842bc80110306002417284af08de0b1a0a6c54513850486008814d08fa11bc25c40bd8b62110c29640118242131400880bd0bb614a409081e908ae16b42c483fa83d30a2421b82c1000e0a7493f806c80230a2405e81830021048605e857903060a2440a81e900220b042948454802315e42ed8009018e045c00882d4817b02f42628289017a176c2f0855d0b06178c167818f02420a7418892eb00d9) (ReplayFast.packedGroup 6 0x5cc06f83ad0c820e22278c5750bc20b7c08344db80d601ec2f082df0aea07a45498567020e09ec3d78af685e304244cd4215a58249fc68f406b80f6171c2f2875d0a2a1d4c2f082df0b7201ac0f484db05f61ffc10a84f1123609bc17844f185f6171c2f2875d0a2a06940ab92c3143d085610a82fb0322055c4c8856b0116126c250861b0ebd136e2f082df00d607a403d85c709b6178c2788917129215ac7cb44f180f6171c2f287530df6178416f806b03d2136c34e856b0bc601ec2e385e50ea61ad47cb84f08d3b28d451c84a501f2100c1ae8a3689b7178416f806b0ae6041a246c46f02da014424680a71d55113e0f184da83d32c0c0eb844f18120a6c12d81e88cdb0d943a5421591fa085447c41e99a3e0ff40f4866c8a870bec0ab4107895a1cdc3f8862280d701ac2f082df00f60c3c32690a680d71f6c03d806b0bc643e43a986b50ace022c34e87210ec620742a1893880d71f6c2e3807b0bca1d4c3908c51020e171c2f287530e4223041ad8c510ace178c0b686b50b722bdc3ff84a1147a079c07a894700d62b0a3edc5750b8e178416f807b0bca1d4c3908c510392347c14d85af0516196402687370cd9041e3ed81cb1472041c51b47f1a2fa01b23edc9cf020e2732311c7370b5a01b493f841c8c3301ec4c3819115fd176668380da870b17641f2846f0709057e74d8a3080d70a0c51b8b1b042e057c035454385f630f212bc73d04ae01f42d9800e84932c0c2bb8f1103a2142c1b38248893f16b424f445189ba188a0c7c5a5031d02f62ec80bc80d301a42a143f788e611420a6c61902990066272801886970d2c1fb46878b721f6a2eac6051db9011e2ea804683230bcc0c8466585121a1a24fc5b10cc9036624f80d88573128c15c42579606095a3f4c0550cd91f467f28f3f02391e6e17d879a8f7f1efc235846712891efe4a4846d16151e9e17d87a68f7b0bf448b47b585fa28823d7c2f714ed1e9e17b89348f370bdc563432588da0c923c4c2fb05ee2b0a3bec2fb05ee2b3a3bbc46d08c225f23aac5750e6d1cbe0d28c748e53437487683931c591c7686d90e9072638aa38ad0c71c0e0e4c861426d850a09b2377c46d08c225e4456897c8ddb003c63f447d8b6e18ac2068f40864b11844a5432187ca2f6423e80fd10610bc619282f1064112362468a36819b023406642f1834a00320afc15f05e11b9e0928f7c8dcb12942508aac886704242198a7e8dbb01ec295469d8d3a057c60846c385ee0bf44c846bb85ee0bec56546b9823a3f941f585368abf0f8c258855e8d4f455c361875304d61464646825489db129c276468585ee1efa334cf69025a37c2331c3c51a3d17162da85a917f21e622e1c1a50fa1164e2ba87150cf910065e58e6508023e022c2c5c30b09152e17e82f7145d123e01a80330042076c41243ed87da1bbc125848f18ae11520cec1990662067422b4541894a31e229fc4a5125d14e62528a8c89e328e45628061165d123656180611645122e14d829d03c21a121fec28b0d4d0dfe66684f084f712942538aa8838b129433140b9894e2c7a03fc4a713e901ee05c854100fe01ec24583fd072a14e42b9800706fe27f435c8f110e6e30ec1e0827b043902e603f859300f60ff41ca85390172122c1fe81c5094e171c24685b907fa071424584a7063e1d4c52680a70ae6257c87e846b0d722da44fe847d0e6e01bc085407f80f601fc1fec0090aea01a40eb81d11b9e2e1c2d984df0ec201541e28d3a8303129c4f9407f80fe14fc2a5807b095a14e42b983fd00de06022c2c5c50b8e2ac20c0c60b134227cc35c80a7021501fe03d818100fd060e053818280ff14fc2a5807b0b7227f44d089f30b0a19a41ae857100fe3c3c3de83ab141a0f7c34f8a048cd30bf44d046358976036a2c9c07b13ce15045bc4585873618d2246c5b922ae12343a945838e2a093a29cc07b00d102e600389ab0a822a8a03dc07b0a7202e222ec26d0e890e561ca8a450ad2293a1cac56b0ae22d5205cc0b90eed038e0718a4b0ad62dd212dc36505160f1205cc45d1aa601ec22e850d04b602e20a6c4bd01b502e62a280070c9a0c3c2ba854b0eaa053437682f301720e54334873684b701ec25685750012096c30592890b2600e40d5862509a611642c14547a1620e646fc445d80f6117429cc007095a15cc7888cc9101200240e9860b03e60f142d18bd90d6d147e3458332870b2f642c2838507f113b62508b8e88bb15142a5899f0eaa2854485856b0b8e0bf42368bf3094e27c21bfc995135624042e38728830703e4000407b80f6354c276807b19920724404835b000e16e422e837f0d763444530851f148e060c4308b4a8a3f16e423087af0ff62dfa1bfc4ed08ba14342e091570eba14541bf84eb0a96185a1bfc0070a3e152c5858a9d148e09bc1bf451f939e26bc05c89be88bb13b403d80070d7614e45d08d1108ce117428f4539800e01ec27686bb1992202429c85790a8e152c4328cd88a8f17048ab875121fe151a35dccc903a6202402b800909ba176435d830f1da216dc1f886ea8c2f0bf417d89928a8f02cc30b451f949215ac28f4539a30a1a4a276c07b199220242b980070b72151c29c84ed153a45f45238b6115aa08941418307042e247c0bd86e48a73354c03d44ed8a8e01ec6648809000e16e40e981f309da))) (q (ReplayFast.packedGroup 6 0x3df23adc44d08ee03742c583690e2f37cc12387990de91c46774854900f62c045e38a711312085c03b8dde8c830ff47e481f307a219042408087217601ec48846a98d5230b46da820320411aa6826880b2021133602a80e8868b288c5288a4d157228a214bc05506dd00169608005068a133438b844d0442177c0028345099a1c5c2268221052e1aa414986f51be60b5c06e46f5a266091c404848e8d53015c37a85df8ae644aa14bc005068a133438b844d04420a5c2b9858909160da42da85a905122fe406e87990db10a5e0028345099a1c5c14b44cd88ee0b742f884cd0b4616a43af848a868b00142ba80d105ba11dc14bc44d044244aa0d4c297040606a214bcf0b024a3d7a002c297068a14d416e8477089a001419985df237a1a4e063819505c5177e0e781d50aea08ac8f28250800b0d1416e844d08ee0a5c7ea80050042015c0ec834181ba44cc6f94005868a09f414b800517a20b7423b844d04420a4c29a8fd50b1a1a4c3b182470e8e177c2db86890e0e37cc35283411ab11a96480895f12c624dc55c892a8d27162c298875b0d2644cc2d28c21091d0d1614b833506620a745e886a50b5217c423b844d05c50a5e14c8053052e0d1432085550202122c01580330e22461439785f7010e11347a88809009637cc35447118e220cc2354c90112be258c354892a8ec71bd436c80dc81a320e4068475b8b161be4298472f8b1a0fec2fc928911211c8e11388908dff25f4258898280b725d44c3898300b625b237accef06dd157e17b855e8db3091c6f9469d80660084080465d8c321eec1c984f08c831f4414483ec8c53134419a42359bb208d46d845599bb238542ac8e0c8c471a2c197461b80aa015c15146199c46378c2ac8e2c8bb30aac63045c7924a118c533453f9222118c504453983f20ee229ac2d70de90dfe2d885a706fd148e4888a09136e148c0848f7a8a4728241bc8a1a8a3b28244db85811421145e14c8629226513c687690e10ab2422a26dd27f258245f440c448d93ee25bc52e80770591119616b86f50e45118693f92c1054504867e4828906160482224c5b309c61394212c3c50539100e4fb83b314210c9619290ac85db16ec17643ed85360a74029912c87bb149416843ad85ee03121c4c35d0ff50c966fc839321610ad660481d70fd20a8a13dc4a716362c2428e8b2083d3129c5294191894e128452a418b894e12845724187894e128458e4157894e2b9a083c771015a1f12081c099012a094a06fc4a909760fb2012c35f0049027e2b48a2a81173a7c40c83670e4501ae0e7818a807f00fc035808b126611b4552408b80d600fc689809f0b8e01ac03d808b12a2179c3a890ff0bb1027e035808b007e1ddc4b0408b807e11b42e3807b04f62c54035c06b011624a403d892d0ad20bec415408b807e11b4035807b1516040c54d82fb01bd01ae04f808b00d6171c01f807b020e179c3a9875d0d6a145448e8c83001a330c47e410783d2027e045803f00f611b42358157013e2b52045c06b0b8e00fc22c807b0b72041c15a82fb0bce1d4c0c383e50602022c24d81910892105a180c56b0ad2246a0c3c5c700f6179c3a982fb0b721ffc0c342b5820e07a603585c700f6245c3de856b1052251a0c8c7ff094225a2083c06b0b8e00fc03d846d020e05b41ca84eb0892211c3e34107807e055c03d810682af00fc236806b0b8e01ec51a85e70ea61ad40308ac0820f027c232406b8bc201ac16f81e880d701ac083819102ae0bec2e3807b0bce1d4c2dc82d30849064603d810700d6171c4a4894d0ace129415a406b807e11642f08191095a171c01f845900f601ac2f387510eba43fc28a87b10db231d2035c1070b8e01ec4a6806b020e00fc1928944856b1e9c3e3410780f6041c2e3827b8bce1d7428a872e820f041c3df803e820f00fc22c85e1020e06460eb8b0303fa095c12d8d00830f259c230895482af159c2b4896a820f00fc236876281bf15a4295409f8b8e179c3a8915905e60a0c18082b502561bfa035c187115900fe035803f12662a5c54381a50a2d00fe035807b0b8e17943ae8515007e2544487809f1246330c1808940813f01ac01f895100f6171c2f287530d6a250470d8149130601e62fc84a90da900fe03d85c70bca1d7428a806b01be00fc03c8301020e3224518407980f6150a01fc06b01be01ec2e385e50ea61bec35a8a41159e01e459784a501f2027c1ff8b3f07ba12a401f407980d62b3c06f8a4100f6171c2f287530d6a178416f848d00f22ce206fc07b0b8e17943a9806b0bc20b7c06f81e90c3213c40c8807b15de14d4575410780f606444e340df80f6171c2f287530df601ac2f082df020e2cbc25280f908060d6c60480de820f15d4083413793ea3d9450740df968614d4591406b80f616e403580df125216843a9813712260be43ff892c826f01ec03580df1252178416f82fb026e07a449841378aea16843a987210ace230457b835b0936188c29f40df84f601ac06f807b0b421d7428a813719120bec3238156826f0bec09b427b80f601ac06f87b5135228842b585e105be09ec5498af70ae6041c29c427b8ad62fba06fc5e105be07a406f41378b421d4c2dc87ff1359037e03d806b09b60bec2d0875b0cba1d4c37d8519045a13c413d8af70ace15a455781a502ae03e42918137027a) (q (ReplayFast.packedGroup 6 0x46f411291ad05e2147c1fd845906662f6414285890d3e037473d819300f630e41cf831306ee15240cd861e86270da450e84031a8e3c9a0c9c3690326016c3dd8265014619cc1bb419386d2064c13280a30336096a178c333015607848de82d7053200145ec82dd01be0da406e8e7b055f0b8c61c839d07421fb2151c22b0b2509de5008469122109c60e9820389ba06ca062c37118720e4c6a38001018a056c76f41b397ea0abc01b419b833604940978f4904063d2a0cdc19b1de2080c776419b9a9a04a41018ec282432654151857113b5031677b83931df102ae05580c5054216cc74040c581560014062846f1ea22e1a062c0ab05ae001406280bb0241031600280ab0666496c09040ab83360ff416e82d7000a02ac22c84d10cbe08a41b4831703e60314052867904ca01a40d940c58cbe08a41b48317066607cc17f80a504ca1b0c0d9807b136e27244888a01050a031434f8a1081570b5c002827105420a3413b80ab09923f6a13bc333235a3f6c25e831484e3066c1fe82dd05ae0c5c28580af01ba08a41388277059308dc00583a1059108de48e823684ef3a1413b427186d2099417882710367384c817909703664222178ce0f212a40b40d9908684e30e8403d82c9134908de5318469124908be48e846708da14ac17a893a833700140b68bd905ae18d416e83850caa01a40fb850b014a014453782290335022e2d885b30b4a137c150913507f10206040808a8337002c4d2819106b1064e7fc8c871c2504de2b985088243114474040f39f920c52039c2651d3100160028073095a136a039c121000a04dc0c982990526066c207840500e615cc117875f1876448c3248039062603ca039c005026e066c20781930d7a1afc6788f9304fa15d436a807304a1066e09b819300ae048414c8005086210642d683e90ebe0db20c9c137024214d416e82d7000a1cf408e84ad0326104c150808b0516197c114805101ba12b453785af0d7e131465e8677100a13cc034853900161b0c29181910a55064e0cd8005026e07f42068121052a03fc256873d0a6a0b7416b86bd197a18341e7837d0ebe19dc06e860d002202940c981f704e201ec1d082c90b8d066e090800503fa03fc25682d70e7a047409b853505ba08841be87370daa01bc1e2834704421d7c33b819b046e064c03d8e8514a226942a48a70833708842c486770a6201a411b4137824214d416e82d7000a066c0e4829903ce12b428b841d083e20fc1bf85ad07d20fac22c87570ebe182c1e0811d044a0374034858909a2131433b865d0e3a1bfc09b80a300ee096e7ce8d78826f148c2c281368337048429a82dd05ae001412d819b08b212b439285a70b5a16c41f4860b01ba11642c491330a5a01a42ec419b800a048429a825b05ba0b5c06e800508622064178850b03350bc6002843110320d0420385f909a2131433b833304f20654362419b800a048416e83410a6a096c2188a6f103203fc03782d725120f3c305819b0b1244cc262867705e246dc034841685e329bc2988193082e01ec24682f10a922f1c4c48abb176e16045df44178e3a002c953865d14b63f3451843598d8614aa0cdc1210862001416e83412512206407f806f0a6a096c16b80350452066c03481f7098a1cbc123853900164a4c38e419b8e7a20641e780ff080e0a5416b853504b60b740568f8f06b216fc1ba801509a21cbc19980a505fe0bc403d819b0bc90d06090800508620b5c29a825b05ba105c1f48340886312b400243a380ae0db209bc5e525e216e453786c30a5604dc67384ec85e30e8c4fb425b85e2096a1e7cea3064e00e2138c35b04e201442df86ef0b8e10c44c4896f0396129c05383ce886301dc2318b8d176e029c29343a39222147450e437d803e00d432a8465082a1d7a178c57309c2142212dc5730a1216cc26f825a8547276c4ca89e9094e0bf429542379d7a427481a8e271efa08dc33882f080bf017c0ff8400826f4be409b41eb894e07aa12dc3c50541066e3ac8751076e456438183a30336096c1af890313de193c4f6425b940610cc485419b93660d7c4d6412188c204847e482a3000a034400b829b06fa096c209819b01ba16bc07f828b084a0d1c2d485b517f21204402801100d242ea1bec00502420a6c2da87250c520df40028121053616d4397872486fb048414d85b50b5e16a47e48bf8824303440908017000a0df402b843119e10df60909185000a12b41be87250b4e16b42d883e90be61d7c38680dd0db2004433b844486fb04848c2850e8243001425680d11faa03f40908cf1045f1d7c1b2822f018104860028fd501fa0a2425681210ebe20242d1917f06f9048606880050a7e1c942d385ad0242043a2aacb8d09622e4a29fc0d11ff6143e39786288863074c1b284248023004429f44258e961092068c0d10aa90c96636832487a30f44288851321690f46829850f20b903de21889e0800b022407b800507a211dc22682210bbe00141e88fc901ba0da407b80051f920ff41e8865f03e611dc22682210e2e162489542f1931e0bc447c427784ee152403d8a708a1702bc30640f78a160da400283d108ee11343208fc907fa07cc32f850b0eb60ccc06e80f71be644cc37a8021052a01bc349475b800a0f447e4875a8a1700142b9850b1d0216cc26f8f4105411d8e8018e270252) (ReplayFast.packedGroup 6 0x234414284af09e6062a0c8c1870316330c0c8415f862615c451d8a3f122e057c51a431396422c6c584815f128d062e189818a88070a242d287070806030c01d8afa884b11f468f43a784fe3a8a0afc379074d027e0af8e9b013d09e62548278883f2e240538a628403001401f41c3838608341008dcc883709bc83c43ed8186026455b911d07d910664c9856b13ad105e31581be8807071c0fa440181320fb6004809507d90fe6180890e87db002c0528fc287d327dc05389a487bb2e5c5df83b3178d08f617c823d19da330a0dfc1bf0d210f5e1d98bae879f319c41943bf894e12845c940138b66004a1cec229044a0ff21c2cbd709ba066427d42b585be0ad21bec1f70eae3b621bbc36307ad0d66007829b039e10921abd27f1dd10d2625084a513f10d1607f884886830bec17b8ad0815b02b47c7419b84d6317a014c19b00510cd62dd8642846b08d45e3433386f213c2198cd4718a60002197c24703250cb625684d1083d0cae1b88399187104966a68ef11b3604947a5432986ca0f12193c26104be418a18ac63106ae1a7a189c303030d0c2e0038af68253165c09442f58ada0cea178c4d70b76173418f833b15fa1ab436484b71f2a1fcc288812885c732c422e41b18a3606c216ec56d0ade28da16bcb7d16ae0ecc5b842b7856e04d40958d6c856f367c0968f4e8557104c8a2425b815600320ffc4a903fd02ae055825b1ab908767038ff5025e3c8a0f6c21d03d909c6138871485171bac14f427184e237f41cc90be84e30e7c1c88dfe81cf0a14073410b851609c4085428ba17e37f41cb90c083330d9c3364045833213440224271873a0e3c6ff42359602085c538421d85ea0be4568420392a60bcc4a141ed94660bcc521419d83da0c1c68e8ac68337066c0ce8bac83ff12ec21441ab9a360c0c1828a7c83432f9c3d487f6833b0d741b08b9683370d7c1b08b888107020c40741998cd2428a0c2d0c11c060e7c86441298b76312a087c2fb0f79042e7018393218903ce09a8ff081d300246bf40d1831e06ca05dcdfb1fe204a47b6406f8b5e008e960927f054100160448004802f008c7b4400580de034405d806f002e042c00240bb80de034403780170b5e0a6c14e85f90b4616b4002920f0406450c31180bb0662067418a40bb8176310200bc06f000a005c7e48fd5030a03cc19a80e90bba0a240eb810f0cca0fb41f88c4103fe033a087c6ed02d903a60378005002e177414481851faa3f2408782d1037606640fa84dd028203a20ccc0171f9200142ee806f0512043c7fd82d0821f00147e485dd051206141f683e502da29ec0df84ff03b503ce00280170bba0a247e4806f03320cac0d580f3021e05b40eb86ec8333005c037833106160874079c6650056031a00bc06f002e0cd419781ab0629005e13e801701e606ac06340f3833203cc0ec800504fa005c0d0827100de0a740ec800504fa005c11a810100663d44368819b0b4a30820d0c06f04fa001400b86d1066216a42d98315033a0684610419984fa03cc8c2800500de005c11a833109160c540cc84bd051503ce002806f04fa0cc414d80f30b6a16a40cc84bd17f20a2e2878fda846b11bc2568680843b12b433b410b8b5e0a7490786230b5e0a74907810b084e08748e8815b029508762d7829b0b461d3c166859b007204540dd917f102e2022101c039043a1a2c8c2804083ff0a2407483ed07b9066e13e80c7226a066a0d0c61b056d066e0cc819d0d5e115a039cf330dce389a037c06f064e220c0394183837a0e4406041218ec2075c2d98dce8117104c7a8407380de01cc265867680e70684039806f065a14d416e82d7000a1af433b860901160a4c14c918503b2074c0eb82032242162c5ec84c108aa1a840ff86a505c6048403d8182824304840cd834483ff0b8c61c839706e1022e2828c4f01150686002853505ae01cc0d0829303a60764101875f1842130426f9135180906862838ccb011501ce0378073034209f467841a185ae0b7406e807300de0a6400282d7230a2f4419685350326031c13e858b097a157489a87c30d420aba039c06f064e0cb429a82dd05ae00140ff82a1051607cc0398bd906d101ce06e841b018e09f433b858b097a08a4058849b0952171403980ef00d229bc0d041ff80de07fc1b484150ced08be0e58a5083ff0a54037832705ba0b5c00280af02da09f42c6860b0b160ff42479129095207cc1e0822914de037403982f1046e0c4c1d0839b046a34e2039c71100e5060e5ab8b6312c6060c52841a1845e09dc02fc05f1871037e61581ff185102ae34d812f02523b4a037c0ab053200145ec806f0652037c0d086050b561eac01c41a181be177c03741939be60aac47785d881bf01bc194888300de06ac8958565099e13440558299000a2f641b491e703420b7416b86d50b12037c94481e1220a0374112819305e20c4c1cd807b074215242ac8bc686270da4189842d045e26244c6897719f21eea189c07708d211b430c8bae85e3071413b807b045d064e0c982f100f615244c48bbf16023cf45d642f19fae3ccc151c1611d79064e1b482651e523acc0b08fd080df02ac0c981d7000a0a4c0ec806f0a3e14d40e98203077d066e217837108020004631851b0691064e0558193039e0a8a0c9c0ab0532001416b8333230a072416e81e10aba))))) (q (q (q (ReplayFast.packedGroup 6 0x12e1ec813300f2012c4ee8901135603dc4ef404b8266001436a84cb10ca04cc2ba83d907fa07dc05782530426022c36a927f014a09ac34e804b228a3f94002830f106e049406f845b084602da0cbc95d12ae257c0f48954816f2a7c05b8ad681bf065c261830d056e037c70143d98eaa04ce1ec808b06d200141f7882705bd049e3a18133024e35b21f7c3d9011600148a284150caa038c0fb83ef13c624044d589cb13b616ec182817487df45f420c43d9800a022c1f782df104e120c1ec89e313ba24044d589cb132a15bc25285c287b30fbc04482a10eda00141ec43ef800a0b7c20185ed011600148a6848302ce038c1f782a903ee0fd600283f48837277448089ab13be0994084845f1ee9106633b80a488071064002840305bd0bc6432895d1256257c4a2891905e224da20cc08b000a0b7c20c848302ce038c1f7800505be49fc20c83fd03ee0f6220cc5ef0b4e1c921f7c901035326ac2e189ca8147028c19781a9024e04cc6b482051ac906a60d48dcb040a37aa197c073024e04cc6bc425b861e09c4268825a8657129448241c38b7616f44fd41978386432a092c005065e0c3c43290c9218240a44d18e028117001416f83ef083217b40458475024a07641498688824b15cc0fc864b22fa001428285b10d7a32f426884cb228e04740cb841b00be049419580aa88370c3c4328a068833001416f857307de1da414c857322fa001435e83af228e0c3c08e872d225605541e48409801a281a201c2a10b5217ba1f7c3ef07f315cc1fd43ef800a1dac16f410b861e042c006821b035606741bc80f908d23cb21e4cd5908b616740d28810824b240448387c91219048e09280ab01460f241078205024635921f6c5d70be50f7600386b0810709fc04c87e510da214c40780830606106a199c02f0096002404d809911ee23cc4638333111d020e04188f6819f45b402981d3019e0e020d0c5db0be100464f48a1b14120fa400881a0876f09bc1f743a983ae1a0a16ec5d7051245b416e81d30d050e5633787e116010dde14485d7053f0a7c8b680fd06ee1a0a11acb01177e0f7411a81491f6d0a3e0da825f0895033e2d885ab09be177414780cf006d09ee2ee827a82d30a440b443858bae1e7a1a2ca1513c6284c5018bf714150c264ec8a1d140227dc17c82b885b703f41a241738bb605ca08dc5d722f20b6c2eb811a853f0a2414f916d05ba073c341429f85120c2414f81e106ef45fc730430985520b760fa83091cc109ee1488f3883d316ec251837683371284484418791fe1d044a7417399260394730416987e21bc20abc099012a094208dc2890056030c01d811a8173001403e816901722c7c100800724421d7428a817312d60694727815682e7001403e816901722c7c100800724421d7428a87530a320a2417d852b0aca29bc15080f502e625aa05cc0b9000a01f40b486ba8173129c002803f000e14ac002803f051201ec05c816900fa17fc2b285fd0ad229bc91082a10ea61d744c380f50a3214540b9c1a509de066c0b940b982d2001403e80b900f62d0c2b486bb0a5505a600281690f1205a4002883702d200140c3879b0402001c3d38f450ea61c8440e877c830f05a417d8186831702bc76e418784021774341807d030e11bc3074187840205a430085ff000e001401287bf09ce1a8a06cc4b101b105a616e81e904020a241db8007000a1704910852b0eb20f0c0b4800f0e7a12840c38079031625a40d28718830f21640c38b230bf20f9c1c2810704f505a600392210eba14543a9854f0e4214ac1d483ed0efe05a40d283950e36240a1f6c9bd1272322451543a9830e28dc4e681cb0e8213dc1d48b2085bb159c10083b7000e0014591896d07da2baa0f4c3b704020b740038005244214ac3ae8541038a12842528515170207a457142dd876e0804002800705ba2c64571877f034a259216ec5c10ade17f42b28289000e0b741fc82a101ea48843a986fb0b8201e4201846b08ce2552201cbe30d4e06944b443f9800e28ac3bf81a512350b7616e8079163a269c4a343ed834a1dfa120c1cb04810f36053871a876f080425383b683d30e3403c81e8876f15b4003852a875313542ed84fa874f029c1d98eba872b129c48d41e9894a07a21c2c46f081101ae00f806a84af075c12b424983ae0922158c2f705610d9e2de87d68627006c1f640d987c6036215ac5750b1d04a609487c6819f0454067426d9ef21ba426941a186f23ada0c8c1f105a906062688ff0826f06744328379043501fe25383cc80fb178409b828900fe2c0c2d9807d0332001415a415f8ad205d209bc07f054207440578658813f1c1c740407f970e08047e4807f0bc23d4468f407f99920804144807f054203fc07e8fc9026e05b4201407f840245f47e482890bc201fc2ed84dd070a448c1d3842480ff08047e485e306ca01ec910875d0a2a01fc0af8459013e14ac0c8826d0e89027e1ca809f08da0c044a8838d1245057e03f807b24421d7428a82011f92178c1b285e102be14ac0c8826d1a3d057e03f807b04023f248be836706b60a240d0809f02be060439e8706830318c453d9123074d057e1ca92210eba14543ac83b702be0e341d480770602248a03fc07b24421d7428a875121fe08047e485e306ca01fc2958419013e393c0d283f880ff060403f86150af6) (ReplayFast.packedGroup 6 0x7de88e806c836f16ac0db41cd807213d4903806c82932c140a481cd0d92153c5cc8a1b000a2d1c179826f0ae2029c11f82171791073650d8005168e0e340a4c14914e506de0eb8e80829305240028d5482932c142ba8005039a08b45a3807917862e640db814904d6160c10982ef13161ad440341f383ae098a0eeceb50c1506de8b986c721fe1b2438586b506060bcc0a482ef0c6e16542cf8599036e1ffc60e9109070d073600282fb168d02b618180ac83570c144d541a997522e4c1ae8b7082470ee414c81228307056c7564153804244740a981a9004200cc01a83ab0f2a060c11c41a9835600e20a9c021223a01b40e68021223a00d40f9817702a626ec0ee81a882a7008488e8035039a07cc0bb85f90b56168c0fb8ab30456224402080d502f6450c11c886505ce14cc289827d02a6085c52641f7839a008488e85f90c0a00cc0178035037208ac102817b1356279c4f08217060e265406a82511cf6189492185e883bb16ac2d181dd040a19e4299872303710736010911d018106ae002830e835329e44dd81e315b906760028a8a8337042453f862f0afe12bc365872709a5063616c8384826f075c03e406180c22da40ce89df00c22da4002819b05fe0c3c0c68b670a7a04dc358837716d9066e56b89df00c22da40c68b670a7a04dc0028b0d0606429a0c6c137000a2c344ef806116d206341d4837d153e078c182830f20a106360028b0d13be01845b48a4905f209bc0c68a9f0cf62b5a0c6c19b000a2c344ef806116d2330c3658ce525e206320cdc005033504de030833d000a2c3401182d916da001c2f3875121fe2da40d4813711a106a60308b69033b15ec5b5419185b2008a0c6c78116d9059e18385ce80c306440308b6702ce15e45b5819716da170403d818d0d62179c0e487530e663384109867d033704dc5864191949201845b389df039606445b681978ba606266728188832301840c68b6680c301842ed800513be2c346a98a4904de33945b6800700fa072410881dd0d6e2022030cd53153e059c2e68b6b0af2292456b8061060e1eb20c6cb6b09b2159c0bcc07b116d059e0b3818d000a00fc5b6416796d6001458689df19ca2db403d92210b821d4c3ae87210a2a06445b38c9b18a229240e48575011225640bc81668323176c0028b0d13be13746a9807d0a5e29240e481dd196d06362e98189804617c20bccad725e631bc8b94167839a13ba09bc30315ad04ce2da85a7032104c658b830315c104ae2b98c0c8253276418189c8824f17744104125800a0b7a08fc0070251042e095812d1b4d03de07b8391073e368a080c2170d1e1cfc67040ef8b7a325a05bc5bb0ae21c842a7831f08fe0f2c121409d861e00e2045c925042e250a03acd590b3a01d431e81311ac101d62ce87311a91012e0bc86a88047001416f80230ba6012c2d5830f0072089c2998ee12469012e03a800505be008c04e808b09ba209c025408b8526174c11886f906fd012e04e8293000a0b7c01185d311320274149800505be008c2e986f90046001416f85d300ea012c04e829306fe16dc2718005016e022c03c81e1050a19fa05bd2c1000a13448f380c50d42042a045c459106e120c4348865067202dc31d808b126e047c495409d813a001416f8075104d0276044800505be008c03a812506d201d404e804b0046001416f81250202134414685b5100a089c33f80ef01be00140588133024e09941984133861e1022093c0771871042e187827104b619342a4810a824b174c0c486b7198e07ca080c04b00ea008c080809c823f1a144ad4101800a219422c828d0b6a2014113867f016e21a4077830f090620dc19c8765140e037c05840ad84de08f204ec2a100eb49fc14c8023000a0b7c04e802d003600ac08081f30466104403a8400813b0a6414a800505be008c2e9804b013a1cf407f80ac81ef3fdc1cc8da0813b1a741fe83fb226616240f98530811706945458b0d16122c3c2c08b148097001416f82330047001402585af00460c3c01c83ab01aa04dc11c404b80960a64149808b000a0b7c04e85ed01ee047602b8c7e81ef11d462a92c1000a049407b80df03c103de00284d102ce120c41b92c10eae047406f80e305e206a413f812281bf132c36a409d8096022c04e836901471d54678409d80960a643ec804b05324b0400282df0116037c432830f0146078403c809d0d42047c0c691e7140d027641b841b0bde027479087df0791028e002804b25820a6406f88370116028c8de811d10ca106c187809d0792049c34c863881470474025829925821d5c002808b01ee01e4432883708360554187809d024e028c5e88638813b25744af853d032d012e0448133000a0b7c23a81fd0116012c099800505be11d412381930caa406c25686d501fe067439b86770f2a16fc2b2858903ee029405886b9095a0b8c9628229061e066c26481ab013a3a143238a808337185c12383450b76066c04e8e8525263cda0cdc00d11fe066c139409d88c602720d5c8f911fa23ec481890917be243a04ec09d1335067614a80ff18fd04ce04580890096091c1b48005024b0c3c138821b03560674326837906c214ec868410b861e02cc13840f7800a1b5404583690996037e123810a809704cc02582a1000a16a416f86d5099617ba05bca8b128a2b0458583ad161d)) (q (ReplayFast.packedGroup 6 0x94e00792c100da0a645ec400f85120a84144800f04a605b410785dd07ca104c31f845284a7083c14485dd022a05b402a911d18fe09462fc9123043301b48d68038841f0a243b08289036e29ec2bb81d702060cfa09ac4710bba17ba085c763021604d2088c3f1052209ec03680148137002404d8099012e044410c90b8826b35e409a8f5283fb2edc1ca8bbe83f716b4768872483e7029402141eb83ae0a6a0d3c2f30d65008e16c84710045058617c856f0a9e0dec7b84113812e02547eb8ebd022605847994113a17610840898f7d0132424416082bd064e025c6ab80951d7a0a9414c9073206a0d5c31387728227025475e80992122025c7eb90bb054a044c3289261034e3ccc0f582bb2192355c1308773053240d20f5c0971fae044c32b91b50132424483982e105320d5a0d3c0971fae025415141a3834600143d341a3817e000449f893906be068c25387851281068e0d180430a9202fa0d1c001127d065e0fe8cc2817f02fc4b040c983ae0f5205fc197017e03242ba857b12be08cc0d185ab07f5068e05f8579019215d40cb857b12be3e4c11983b10ba62fec29783fb02b717e48dc88cc819302fc2bc815b031215cc064415b800a246402181cb128a24dc080c56b04a103262c7800504fd02fe0008005128a24dc17981010aea0624396895b0942032405f4101800a010c000815b123206244a2826f020224da0cbc96300f616e4002894505f648843a987ff12a9010e02181a9032e0cac12980011216244410080070a5615b44814043921a0634000890b032e0cac12980431205065e000890b031a065c2a292210eba14543a890ff0ea6001447f820104a61e1c3c188fd041e30fc3bf917307b6068c0d3825d232e07ac4814197922207ec00288ff0002242c153819703e62432129c00511fe0bcc47e41f383e6129c48141f385f6240c021818c81ef0b641bb40d781ee035a067c0cf09ba0e020d5c4e50715066e24e8ef480d700b403540e581ca09b20a9c5f902a63bba0c6c90103e600144e582fb04a6277423a84ad04b601840c689ab0356066c14189ba831b094c4ee818d03e5096e12989dd095a07cc23a80051396069417d814d0db612bc36f916b1355094e00289cb03e603e4129806107ee278412d89ab070626ea12dc1f304b645aa129c00513960694129425b800a272c0d281f308e60184129c65b0e02145472789ba847b0b6441d8022843b04640fdc2d90152008a0f9c9e913b600144e589e70ad20bec25386dc83bb00040c441d3800e48820c4cadb000a278c588830303122ddc06e85c1000e179c107875d0af214548b98cc304d60ad45254189831206a641d819683130014588830303123394550857505e6278c5b98d170cf618cc1358779197223420c4c0051622278c525838d0d921ad40c48ce5154106266418b74830702ac15e821c82cb330c17c877b0d91056e4ae81cb1231043e16c85d7051245f4036861b0cc1035e7fe8ff90726369a058c4d9066900062b9872d0001027e0028d1e8003027c0fd8001016212b423a84d281630004672857301ae02c4129836b02a6000441d819107f217da06bc00110760622064c95b12c20ecc4aa40b1800220ec2b981890a050206256846f09a5000611e81fb0ae60014040807d00f604dc8de80c1016203247568e7d1a860a6430583f90002126c75e812f1a26043c180852a8193020403e81d30ae608f403d80c1000a00fc1448137237a02c43a3876f03ea08940ec81fb03060a6404682a5047a027c0fd857302b6369c7f390051fd23bfc064825f0ce630040558f530f6e035c1e98c0d2001056e1528005047a05940ad8d5d1e1a3b9c6008ed30bf609fc78b418380f63fc40c18165055a3c7a058c0c1075d0206002823d013e07ec2b981a9095a092426980b108de020416f830f15123aa40ee90a483530efc00281f303da32ec12d845904c609dc4c28ba9035203e41344277997607b413b896312ee0d747874277997607b413b8b3116c6298c500826f034a01dc2778beb0c8909de65d81ed105d098e4b78b93105e2e2212dcc0d0162096c13b826312de2d5c2348b8884ef26145d4846916e1098e1318277046e029c13e89770b7a0e2213ec07708d20f5c69e426392c629445be8b17034a029c1d98e7884b707b41df825b12c62dc45be8b57162e06942f5425b9976096c131896f105e2e4a131c5bd06ba327c3fd8a6c84b725dc20f8a0100ee34fa129ce830a09060e7e581831fe108f6960917d170d077695380a70aa9027e04f85730c4a13040ee409f96064a24129883b000a15cc13f8e6b012a00bc00d8809013e08f41b58695007d094e06184be84a3085c056423d8012203c47b88a5074e236a0fdc573225607ec11e41898b4a0622121c4df0a1108f62b9872d0971017e02f80ff06e108c6819896e843728cc1818a4283430f443d140ff829228241bc89e8813f2024664917d039902060d08fc907aa0204581822681030684040873d01fe027a0d0c21b05b2068416e421b83ae001411381d7237a086c14c81d303b218841aa81d303b2188410d829906ca45f429b840f0ebe0a140e6421b8ae64b0410d42278076020a10dc06d0e6d083e18183dc8413086c1078e2d041240e2107c20f041636ea10dd09f1bde08348124211895a0da2102cb370a7a2cd20fec5570e81) (q (ReplayFast.packedGroup 6 0x108402080130032006e144843f087a14947984019a26605b40479135000a022421080410026006402c82d908560a2400d80c7022e12f43a68f3103ca44c4099852901a20e748a1804d000e022c040804b0702141a040c3a1073611a42ac8bae809b00146bf82370102347c02682c88103072414c808101160cbc04d8d5c8103001423687bf1a260204021401b82da00b404c801b012a002408982c90002076a02cc2d9051200142ba8157018e045c79881f10a4a06cc0ea8151009a347a00cc005011e44d40449133084201042c68019012e0254061827f020606b4056404b830a02446bf4019800a004c0479135011244cc21080410512006470c8d230c62110c2238f31243e19dc0aa84cf033d006689a9133051214942a68f30802700140479135011244cc210804100760aec15e80130b1a162c3128d0d07f644c2009c013032a0014188401380b2023c00c800500760af489a8089226610840208289136a012c14c8013087a0aba025c059011e0064002803b057a44d4044913308420104144804b087a004c16d80ae8097001401d808f003205444da82bd057644d404491330842010416c8289055e0b6c154804b03e501660478019000a00ec15e82bb226a0224899842100820b64144801f136a024c02c82db015e07cc0a8804b80960bfc114881301ea001c4d240f58096204c11b89a50a86264a057c2bb05fe0b64144800508b210f41dc8ccb08f2010c0e181c507f609342b285e3061627644d281a5113d024e0578005011e0064899913505760af404989b5003e0224210804105b2072414c81d503b208a42f182af08b210d421c841d050a092c1fd8565016a001c0458123046a0c244d240b585fe0b640c1808b085a2bda057c005011e00648999135012626d404484210082182400f82bd0576022416c80af04aa08a4304825501720fec045804b10262692057c609011202b614c83fb055d024e00e88d2803300640ca91e5003a053a027c1b309ba076a00cc0af05120b640448005226a44cc210804105760af40498019007605a401b804f1a3d006600c91348127001401d913522661fd4290843d23ca013c02680a500ea010a020c50d06ea0a9411c815b1cc601040bb82bd0372051c12c828701c207bc0d781b5045605ea048c0070cde1524094408f811e44d4899808900da0444144852502821992047c42b226a44cc044806d011e001401d81110512324c223809102fe0a6a048c00505d1023e144874f059a111c00a408d80020f3a045c0050346022c0468977026a25fc2ba898d00021cb44c489850b76159c2af408d931a16f404581a3000a080c2ba872d130a0f840a2896e811700144a9804303462494137830312de15c4118816501162632040c101034501ee002809c807f01ec040808d062e00fc05a808f012202340408317012600fa03dc081011a0c5c01f807b011e0244049c1d30ea61ad4056407b8102023418b803f00f61cd497881d280f702040468317007e03d41b9808f012201ec0e9812d0ea501ee664808100f6024c04891d70256423a096c6b505de210207ac0930122158a046c005011902d60e986d30ecd023604088570002218c100856d000e3f344164081810202d4002808d10b611d43e0812d0fde000407a823310c60dcc107870f0e8103d605a8005025a1fbc2b88856811b02d4002812d0fde0bf4047808d0f2603e425281710cce19ac37e808101261c24360885f0cb60fdc42e40b5816a04b417d8081011e02343c581a502ba1f9c63a86c90a3205bc0b584a1094a03d440086f30ff1057609680b50f16069417d8081011e023416c838507da03ec3fc84590ffa129407c83df07fe454c0b740b5816a05740d2878682bb02d417d8081011e02340ae816f02d6128425280f50fa61bcc3e5415d878e1b3c05a815d18ea1ee205ac2fb011e0234048826f047602d411f85fd02de0f1c36792c2847708ec0d281cb00021e9211dc26f05f60234048823b016a069412d40b5816a1b34961425b84de0bec0468091047602d4366815d004e1e3a0aecce5010104b603c808f0126024412e873b0e7212dc24882610002096c25086c1091204b417d8561112a15a444d412d81020574002885b025a217212dc079000a023c048825a84bb020403c825d04c2000412f4261811e024c46a84a10d82122424288af117e12bc00780da84bf023c04980910ece158c46483730d82174c8a688aa84bb020404980910922000412e856303520dca12ec079000a219c46a88e305f612842dd83370ada2282096c4ad025905362dd82f4815b0bbc4264081800a21ac04088d90002239c04880790fc6203442881cb0ade02b2040c00510d60bec047808d09420204389849502de06943d940818942001404780930d82121424388b3095e0f8c4628081029a06b212dc85f05de20f2120d289050a0fcc13c415d8c920572107c08d01220bf412040e7841e168c2d38ce50292001c8b687370eaa12b42b2854b0aba14ac073862c841f0a2414f41e1805600cc1ac81e082c305849614135800202765ec816d195e003c04e8754825b30d4023409b865e04b4769400f8136003c1078135051217741f28253082e05b2129c0692582030204dc4ad0512094c00783e5000a096c20e82db05322f5c01d809a84b7094c00783e5041e3294144877106d9) (ReplayFast.packedGroup 6 0xfec0098003002a002416c800f003613142c4801c802b0004001801f02da002416c8019001e006c00a801108b2002c144800507f613442b28021005606ec0e0863108820b542f180b480570054010855d001e0044001801300120b64268800b07f6007c0b680190036072422c82890b120a1418a81bf086e0894055865d00b5008600580df001d007e007800b0002037c007800905b20064001847703ce00540088013065a00840558c01003d008600280110006004c00482d9001e116400c80210b421d7428a87530e42068c0158271005a0c0c48b402d808600141c68187129900ae00480430022000c0058015001e0fec2c682d908ee0cb415d91bd06850086001800f00120b6423b84ad004220fc2c383328043002416c8003001e11dc0f384ad083a0fac00d80150022004c144800502aa007c4da87cf0d55007e8de80c48037169c2ee801a803b14c429682c10b62063c00dc35508ed005600482d9013d004600482d9000a0852007c00905b2001410a80030026064a005c003002601bc0ef81bd00160e3c110400b8c0e17e42d6800905b2000c0098005098a1344111814b001611dc20e829901720042005c5a30b5a17445f8845722f6090410c40098d0645b4001801300120c9403684cb07f6014c14480010b121b542458085034205b40b980e680134b0434140038006004c8be800f0bb6002400582c11805002e26e85db051201b43b7916d081a1332004c00f0bb645f4009828903560054036862b0036002414d800b0516078444c4015801e004c00182c11de60d342d580150356176c8be8289000a0e8c00e802d06d1006e8598dfb072e42ec031829c802b176c8be828905b2043c2fa806d0236101422485b68023022c0d287dc801f003c672800100d245f4060800300020a241559145082a039406586550bba002a007c00119ca45f4001828900d203048b682c50c56003c65082a0801f000c8b682c1058a45f467280690182004c1448011001e0f9432982a08023001400884ad01e21b82008c0ed22fa01a4060862b081e1b541d180b9203601443e7805e801718ac1e282668007005400182d922fa004c14480110bb606ac00d80c10c560074150917d000a01541b58413078a026404a80c304fe06b4005810b0f19007631580051aa632b468f401b802600440d5801500060b6414480050012006c6a98d1f00aa451407e840d0d7a1754083401b8012006c02a8011002a45f414480051992451407e840d04fe32bc7518106802300541448011003a104c150401d8022005400182d922fa0a2400c80c105420b6423b85dd01d5004600a800305b245f40098289000a004401d82bf0576007400f844d0442008403e8e8109fa022c8958019021500868be822100d23ba4021826700e5007e3128454803b007c613801c803f001401d82a100aa03f4383834d1959007635e917d09f6448c34b85b706960a82008c013002a000c16c82890036007416a81270b46169400f8f51082a004433b831280231af48be832900d202e4045810b225619d42ba80a50021007e01a8e811959007600d800305120b0c0fa81c7198e103427d85b7224600e200dc03d002b000c16c8299002a169c2d185dd0002006c0518476803714dc1b44015800a005400d850103ae161c13f858e80370a2400a800305b2094c08e40158002004c00d81cf002a406c40b401b80ae06ac0ed40158002032c8be8289039e406c37591e70399000e1448005002a176c64982cf00760a6c37b81f10bb645f403680130512000c00d8071019e113423b85472175006e14480a103c10056144801b059e0b2c67e8057002a0004042401b8512006c2eb82d122fe0f5200dc28905360a248bf917d000a005413f8445008600040028069136a02ea00ad17d00da07ac2ba82110c15004e00f801322fa0d1c2158289000a00bc00e801500761bac1728036802b004c1a38005051210ac00f8021005644d400e917d005e0b54167801b0a4a3e0c00a82d9028202f40188049113203a46a9822708da119c3ce4031868e0014772836a80570d1c8be802f0856043200ec6bf068e45f40178d23003a00ac144913509ba01c4007804f0e7900be002806d226a44cc21080408043004c010802f022a1afa017d17d0d7e111c1288e188043004c35f843f0026007c1a3913509ba0a242d885ab002a45f42158005004245ac26e85ab0b62003c329802d8cc609fc2004021a2d616ac1448005052e226468f401f80260d1c00f84e52269007e018917d068e10ac144801f0d7e111c12885b6803f00c4016801f068e10ac1448005004200bc1b786e30d060b6423b8631087a450c0ad8039112206e40db83bc805f0d1c27d84050826450c2db829d00d6056c0288696804300b41a382890042331c0029135226626d40fd8320804300841a3842b0512021c62d80750b6e0a6420683fc804300b400f834708560a240029135226607c421082d105aa010421d8031005a007c1a3842b051244d489981f110920b441b782d90116127c03e4013802600d40198289005e0d44010834f009600e408383530faa091a025c01306a60d440108033005e00d4144911d009607dc3ea8107048d012e1a78033005e00d414482bf05761a348e488910456038413a829902861fd40ac814a803300040344013811e001489991350112)))) (q (q (ReplayFast.packedGroup 6 0xee0058a628073002c5214037801629d201ac00b160d00ce0058aec8063002c519402f80162bc2016c00b13ed00ae00589a48053002c4ec402780162802012c00b1439008e1f380108043092c0084013804a0084008831701160694580866f0046004c1584023804200442508317160219bc0fe8749056100865808027176e01e40118a1714e21b24137857d095e00841f38bad0f220b4a010c0230d921ad45388279027e0082013cb0100f229c4766813f00461b2435a80219bea0082012c0051689008e50b838d00f229c2010c003157500263cd8001166a2c6c2b680250b76008467289d1151e0c6c18c83c30dfa2ce400483b10466006c22c80231296265c0074009801208142274025894e2c6a010c00b1675007e2a48006803b16ec40f401b86be001a00ac361000d00460058003000a005450881250021005610e80050006001c000801f002a2ad459e8981174a069403b846901f204f466e8c74802b087400f801d000e005400d842d12e60bb44c1401b843a007c0028003000e000403b801b001e2a441b0846901f2265c380849302720424599836908e60224707401b800e087400f80770006006c3728aad034a0d8423486108037069400a83050646145410e8007004211a400d814d1701008600a830506461b2c2ad8007043a007c03b813d027603e4084883b1739007e0028003000e000450589d313f20d244d88043034a0d8423480f919b631d200ec0050006001c00080150a922ad459e8981174a0c140d2846901f201dc6488322803712942538b80802b0bec17b80051591004e07c8bac8023022c003800308c201dc544830f1be1001e00d801107620044009801b08c201b430584ad01f6018405f8003000a001c5898aa3002a2d7a00dc23d002100660e583b6802b069432d8bdd18e9001e002800300321cac0008189031a14f400a844f000e0bec545401580321b240018aa5162a31d40d280be800f00040c480190eea063429e872b000600542bd8591089e234417f8006803320dc00081890b76005419c831e802b126c00c801b000a000c5118865061e1b542d7801480370a9424d8013000a182c432830f00de035200cc019031a00040c4801b032e000c205401b8006067200cc18d03ba1d0424b871f22b2059c0028ac08027004c30286090da9004e0c68019031200142758011003628d45848b15158233940e58013042e2a2c27c84c71ce9006e0c68019031216ec00284eb0aca00745228a4f14520c0c00f8a47094603bc1b182b900360ed410588c0803f00446728a230b9a18242b28475043e09ca00ec18d003206242dd81cb003a0edc5aa401d831a00640c481cb0b7600741db8ad2803b072c080401b803206242dd800509d6159488c833b146a2c543f58ac080331824302875e8027001458a84d909d21824008835b004a011c23a806104661e5c78480d9161d0046001800101b900260088013176a15dc45e81d7026e052400c8257001206640c8835880332e7c2de897b000a2cdc0098bb5002204dc0a480c915620c145c5815f1771004e009856d1715004e0018012802b0b1c88e80d480272ac400885750b761cb45d8868515e900460088a6500022ed40028b3719ca281455880270d92004c2a48060802729940028b3704de00045da81cb05f202dc5c54011829200045da8a65002215443824011940a001459b838d15e9003e007894900022cac0088b2d139e14f4009883b164e01e407b8b29151a07e425881e3021241d47628f608027000451c8b2b00222cb44e787410e3e45640018a8d02ce2b12008c1a9001f2cc4005c003040100261b28242800f072c0e48a23000a2a2c00385af0502102c53c82f30aea1b5424d800904260bac25b814d153500262e4824f04d630742bd8aa4800f001454581cb1446072428682a124fe102c53c80d505e61b540fc81c9054249fc301849b000a2a2c2dd88932231000e00592c10392000c0028ce50012075c0c48079000e03043aa8847001e2c5c5ab802905f61f32007c00900164b0400380c10eaa01e400180bf001e2d3c36b8b4a801f000c05f800b0012075c0c48007258203043aa800500f2211c0e480670ada2c2c17d811e800f002403c80030016075c0c485bb19ca02fc0028007162e2df45b881a505f6159c25081310c7500260008ce50016072400180050312038c00481791096000c0c681d302f21d4c3ae84d90a2a05845274009800a00240c6400b8016003c00883d5000600140008755031201a405c8b1702922d5c5b182fb03d1003e007801185120a8493f83d50d06000c0c6800502c603048dc80d5000e04c2007c00b00f2354c14482a124fe0f54001818d020a1d5414b80b907820b5c0148e0d21a60834815400b8016000c0c6828907ea0a82005c3d50006063400280b9001606242b98cc90c39002e1178009962e2df4528810115c1000e009800300120b64005800f0022005414c84c507f61344265858d0036006400085890aea035c38e801f02fa1ca41ed801d00560994010816d1c3a02e407f402b807e425c81790d1036241a2010c05d04ca0e4c2038065213640c48378eb904b2033200fc0a50412007615d861304e1006e2ed800f0016002400a83fb098a0a6416c8013000a16242ba81ab0a6214b416082bb09c6063c23b83c50172020a00ac00b001e) (q (ReplayFast.packedGroup 4 0xce0ba8066804300c405380328023004401040078232019c8be8dfb009242ec00380f32166132435f800301b501268be8dfb030204642098067025e3c7a003c397000d00fe03b8006802312ac008403781f2019a012c037094e0144030805b0c02000c033805510fe009201bc03700b611bc1718060806f016c0b6846f06ca07fc030403580060152012c4a70065004e00980250492013c0028013004a027401f800b0ada16ec01280790022157c01a4025806e013c253800500960be4000800b029a12641e6802480270124009806a8093004c01b80490b7a01b401a800500960be418f86c9071a0092036c0490946013a009c013008f01e400840138026011c035c00100b1011e002804b002600dc17c8049093a16f418f86c9004a0e3401a4013802600d2020c1a500cd004e024849d0b7a004c0018046802708b4002804b008201a414185cd06060bcc18f831d24e63c4c0d386ad252212d425980d305660a3c87a400b8016004a034c00b0119019e005808a80cb002c10d406380160fa2030c00b077d017e005834080bb002c0f6405b80161e8202cc00b0f21015e0058b8880ab002c555405380162972028c00b1719013e0058b9a809b002c592404b80162d22024c00b175d011e0058abe8083002c47a403f80162ef201ec00b1531) (ReplayFast.packedGroup 3 0xe401980528023008c008400f800a003c009800b0d0e0064017802500be0054034833708f600bc01b819b008d0066001800f0026006402f868700d2009418f86c90d0a008401e4019808e003a009c5750091003e0348027004a0174000800b0d0e003c00c804d00720d8c0e58012803301a402e802500021a1c18f86c9004e002c00c80310043154c03340198676126418f86c9071a008438d400f80ae00ec00c800e804f009c014802b05f200b4031800106ce002a024c1d103ae062c09040138162004a003c0a90002002c003801f005a006c024802b009716ec3fd4049800201ea003c0a9000605b400282df000d))) (q (ReplayFast.packedGroup 2 0xa7412292c1002d00261d280078002001c002800f00060c3c0a98754800f001c0028065000e0014004804d060a00d2004c00b0036012c005400780260164002805d004a002c2dd800f000e0c6c1dd8015001201342e58c45014e49cc257801b00220eac03f4015804a002c020801c80270164002800b0b76) (q (ReplayFast.packedGroup 1 0x240028003011202cc006803f0002193400f8dfa80130014001830f000600248c292c10016081c021400b800e002400192c101f6002c7f280448017) (ReplayFast.packedGroup 0 0x411e80068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37617 : (runProg 6 (evenMask 217) (s37617,get4 s37617 0) p37617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h76 h84 h87 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37617 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4223,(R Z7477 u116 116),(R u1 Z4 1)⟩,⟨Z974,(R Z5155 u84 84),Z974,Z974⟩,⟨Z2161,Z6016,Z2161,Z2161⟩,⟨(R u62 Z3193 62),Z6850,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z166,(R Z4494 u100 100),(R Z7648 u28 28),Z166⟩,⟨Z1235,(R Z5423 u93 93),Z1235,Z1235⟩,⟨(R Z2316 u61 61),Z6296,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3503,Z6950,Z3503,Z3503⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1554,(R Z5575 u93 93),Z1554,Z1554⟩,⟨Z2605,Z6592,Z2605,Z2605⟩,⟨Z3715,Z7081,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z719 7),(R Z4877 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z5709 u102 102),Z1790,Z1790⟩,⟨(R u63 Z2840 63),Z6766,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3966,Z7294,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4348,Z7518,(R u65 Z23 65)⟩,⟨Z1047,Z5209,Z1047,Z1047⟩,⟨Z2189,Z6076,Z2189,Z2189⟩,⟨Z3320,Z6871,Z3320,Z3320⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4539 u102 102) u117 117),(R Z7734 u28 28),(R u14 Z261 14)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5448 u100 100),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6364 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3545,(R Z6980 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z545,(R Z4778 u76 76),Z545,Z545⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5603 u102 102),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2651,(R Z6704 u116 116),Z2651,Z2651⟩,⟨Z3776,Z7141,Z3776,Z3776⟩⟩,⟨⟨Z758,(R Z5068 u84 84),Z758,Z758⟩,⟨Z1838,(R Z5757 u117 117),Z1838,Z1838⟩,⟨(R (R u57 Z2948 57) u61 61),Z6785,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4020 u76 76),Z7320,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4399 u93 93),Z7571,(R u1 Z39 1)⟩,⟨Z1101,(R Z5243 u117 117),Z1101,Z1101⟩,⟨Z2225,Z6156,Z2225,Z2225⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),(R Z4608 u117 117),Z7772,(R u7 Z317 7)⟩,⟨Z1375,(R (R Z5509 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6440,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3609,Z7038,Z3609,Z3609⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1675 1),Z5630,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2675,Z6728,Z2675,Z2675⟩,⟨Z3824,Z7179,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5107 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5828 u117 117),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4139 u84 84),Z7349,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4440,Z7599,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5273 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6232,Z2250,Z2250⟩,⟨Z3443,(R Z6922 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z404 1),Z4676,(R Z7821 u116 116),(R u1 Z404 1)⟩,⟨Z1450,(R (R Z5530 u93 93) u100 100),Z1450,Z1450⟩,⟨(R u121 Z2542 121),Z6508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3652,Z7061,Z3652,Z3652⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1726,(R (R Z5668 u100 100) u117 117),Z1726,Z1726⟩,⟨(R Z2744 u61 61),Z6749,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3868,(R Z7225 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z922,(R (R Z5130 u84 84) u100 100),Z922,Z922⟩,⟨(R u57 Z2089 57),Z5950,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6826,Z3071,Z3071⟩,⟨(R (R Z4176 u84 84) u117 117),Z7412,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4236,Z7490,(R u1 Z10 1)⟩,⟨Z982,(R Z5163 u84 84),Z982,Z982⟩,⟨Z2167,Z6028,Z2167,Z2167⟩,⟨(R u126 Z3207 126),Z6855,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4505 u100 100),(R Z7665 u116 116),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5429 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2321 u61 61),(R Z6312 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3515,Z6959,Z3515,Z3515⟩⟩,⟨⟨Z503,(R (R Z4760 u76 76) u84 84),Z503,Z503⟩,⟨Z1574,(R (R Z5587 u100 100) u102 102),Z1574,Z1574⟩,⟨(R Z2611 u122 122),Z6628,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3733,Z7101,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z725 7),(R Z4892 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5715 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6771,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R (R Z3980 u76 76) u84 84),Z7299,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4356 u117 117),Z7535,(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5223 u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨Z3325,Z6880,Z3325,Z3325⟩⟩,⟨⟨Z270,Z4566,(R Z7740 u28 28),Z270⟩,⟨Z1353,(R Z5454 u102 102),Z1353,Z1353⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6380,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3550,(R Z6992 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z551,(R Z4800 u76 76),Z551,Z551⟩,⟨Z1638,Z5609,Z1638,Z1638⟩,⟨Z2658,Z6714,Z2658,Z2658⟩,⟨Z3783,Z7148,Z3783,Z3783⟩⟩,⟨⟨(R Z783 u48 48),(R Z5089 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1844 u40 40),Z5766,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2957 121),Z6793,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4030 u76 76),Z7325,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4405 u93 93) u117 117),Z7577,(R u65 Z64 65)⟩,⟨Z1108,(R Z5249 u100 100),Z1108,Z1108⟩,⟨Z2232,Z6176,Z2232,Z2232⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),Z4627,(R Z7792 u116 116),(R u7 Z335 7)⟩,⟨Z1384,(R Z5513 u93 93),Z1384,Z1384⟩,⟨(R u112 (R u104 Z2489 104) 112),(R Z6456 u28 28),(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3615,Z7044,Z3615,Z3615⟩⟩,⟨⟨(R u14 Z609 14),(R Z4828 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1692 65),(R Z5648 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2682,Z6733,Z2682,Z2682⟩,⟨Z3835,Z7189,Z3835,Z3835⟩⟩,⟨⟨Z864,(R (R Z5113 u84 84) u93 93),Z864,Z864⟩,⟨Z1931,(R Z5864 u117 117),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6812,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4148 u84 84) u102 102),(R Z7359 u28 28),(R (R Z4148 u84 84) u102 102),(R (R Z4148 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4456 u117 117),(R Z7610 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5287,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2257,Z6245,Z2257,Z2257⟩,⟨Z3452,Z6926,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R Z7830 u116 116),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5537 u93 93) u102 102),Z1464,Z1464⟩,⟨Z2560,(R Z6528 u116 116),Z2560,Z2560⟩,⟨Z3666,Z7067,Z3666,Z3666⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4851 u76 76) u102 102),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5675 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 Z2780 62),Z6753,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3876,(R Z7248 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z940,(R (R Z5136 u84 84) u100 100),Z940,Z940⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6832,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4196,(R Z7432 u116 116),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4313 u93 93),Z7497,(R u1 Z15 1)⟩,⟨(R Z992 u28 28),(R Z5170 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2175,Z6044,Z2175,Z2175⟩,⟨(R u63 Z3230 63),Z6860,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4514 u102 102),(R Z7683 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨Z3522,Z6964,Z3522,Z3522⟩⟩,⟨⟨Z518,(R (R Z4766 u76 76) u84 84),Z518,Z518⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5592 u100 100),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2620,(R Z6648 u116 116),Z2620,Z2620⟩,⟨Z3739,(R Z7108 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5059 u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R Z5727 u102 102),Z1821,Z1821⟩,⟨(R u57 Z2935 57),Z6776,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7305 u116 116),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4374 u93 93) u100 100),(R Z7550 u116 116),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5231 u93 93) u117 117),Z1079,Z1079⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4576 u117 117),(R Z7750 u28 28),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1361,Z5476,Z1361,Z1361⟩,⟨(R u63 Z2413 63),Z6404,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩,⟨⟨Z559,(R Z4807 u76 76),Z559,Z559⟩,⟨(R (R Z1655 u94 94) u128 128),Z5615,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),Z6718,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3801,(R Z7156 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z814 1),(R Z5094 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z5791,Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4042 u76 76),Z7332,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4415 u93 93),(R Z7588 u28 28),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z5256 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,Z6192,Z2238,Z2238⟩,⟨Z3424,Z6903,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),Z4632,(R Z7801 u116 116),(R u7 Z340 7)⟩,⟨Z1391,(R Z5519 u93 93),Z1391,Z1391⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6472,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3619,Z7050,Z3619,Z3619⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4834 u76 76) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5657 u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2723,Z6739,Z2723,Z2723⟩,⟨Z3858,Z7198,Z3858,Z3858⟩⟩,⟨⟨Z897,(R Z5118 u84 84),Z897,Z897⟩,⟨(R u7 Z1990 7),Z5890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6817,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4156 u84 84),Z7373,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4470 u100 100) u102 102),Z7622,Z158⟩,⟨Z1194,Z5301,Z1194,Z1194⟩,⟨Z2271,Z6260,Z2271,Z2271⟩,⟨Z3469,Z6934,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z431 65),Z4703,(R Z7851 u116 116),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),(R Z5549 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2572,(R Z6548 u28 28),Z2572,Z2572⟩,⟨Z3672,Z7071,Z3672,Z3672⟩⟩,⟨⟨(R u14 Z677 14),(R Z4859 u76 76),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1763 u102 102),(R Z5685 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2792 62),Z6757,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3880,Z7262,Z3880,Z3880⟩⟩,⟨⟨Z958,(R (R Z5142 u84 84) u102 102),Z958,Z958⟩,⟨(R u121 Z2125 121),Z5980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6839 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨Z4204,(R (R Z7451 u28 28) u116 116),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4328 u102 102),Z7503,(R u65 Z19 65)⟩,⟨Z1038,(R (R Z5183 u84 84) u117 117),Z1038,Z1038⟩,⟨(R Z2185 u122 122),Z6056,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6865,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4530 u102 102),Z7714,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1328 90),Z5441,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2347,Z6348,Z2347,Z2347⟩,⟨Z3528,(R Z6972 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4772 u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1608,(R Z5598 u102 102),Z1608,Z1608⟩,⟨Z2631,(R Z6668 u116 116),Z2631,Z2631⟩,⟨Z3756,(R Z7128 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R Z5745 u102 102),Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z6781,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4008 u76 76) u102 102),Z7311,(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R Z4388 u93 93),(R Z7566 u116 116),Z35⟩,⟨Z1089,Z5237,Z1089,Z1089⟩,⟨Z2220,(R Z6132 u28 28),Z2220,Z2220⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z306 7),Z4602,(R (R Z7757 u28 28) u116 116),(R u7 Z306 7)⟩,⟨Z1370,(R Z5484 u117 117),Z1370,Z1370⟩,⟨(R Z2423 u48 48),Z6420,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3594,(R Z7020 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5621 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6723,Z2668,Z2668⟩,⟨Z3808,Z7174,Z3808,Z3808⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5102 u84 84) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,(R Z5807 u117 117),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6804 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4131 u84 84),(R Z7341 u116 116),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R Z4428 u102 102),(R Z7594 u28 28),Z87⟩,⟨(R u7 Z1135 7),(R Z5263 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3430,Z6918,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z392 1),Z4643,Z7814,(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R (R Z5524 u93 93) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 Z2512 57),Z6492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4840 u76 76) u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1706,(R Z5663 u100 100),Z1706,Z1706⟩,⟨Z2735,Z6744,Z2735,Z2735⟩,⟨Z3862,Z7204,Z3862,Z3862⟩⟩,⟨⟨(R u90 Z910 90),(R Z5125 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),Z5910,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z6821,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4170 u84 84),Z7398,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R Z4478 u100 100),Z7634,Z162⟩,⟨(R Z1206 u56 56),(R (R Z5419 u93 93) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨Z3489,Z6940,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4751 u76 76) u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u62 Z1515 62),(R Z5560 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2585,Z6572,Z2585,Z2585⟩,⟨Z3707,Z7075,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z710 7),(R Z4870 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R Z5698 u100 100) u117 117),Z1773,Z1773⟩,⟨Z2825,(R Z6762 u116 116),Z2825,Z2825⟩,⟨Z3886,Z7274,Z3886,Z3886⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5149 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4215,(R Z7466 u116 116),Z4215,Z4215⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R Z7484 u116 116),(R u1 Z5 1)⟩,⟨Z976,(R Z5159 u84 84),Z976,Z976⟩,⟨Z2162,Z6020,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6852,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4495 u100 100),(R (R Z7650 u28 28) u116 116),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5425 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u61 61),Z6300,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3505,Z6953,Z3505,Z3505⟩⟩,⟨⟨Z493,(R (R (R Z4757 u76 76) u84 84) u102 102),Z493,Z493⟩,⟨(R u63 Z1557 63),(R (R Z5577 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6596 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3716,Z7095,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4879 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5711 u102 102),Z1791,Z1791⟩,⟨(R u63 Z2842 63),Z6767,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R (R Z3977 u76 76) u84 84),Z7295,(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4351,(R Z7520 u116 116),(R u65 Z24 65)⟩,⟨Z1049,(R Z5210 u100 100),Z1049,Z1049⟩,⟨Z2194,Z6080,Z2194,Z2194⟩,⟨Z3321,(R Z6872 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4540 u102 102) u117 117),(R Z7737 u28 28),(R u14 Z262 14)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5449 u100 100),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2365 62),Z6368,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3546,Z6983,Z3546,Z3546⟩⟩,⟨⟨Z547,(R (R Z4780 u76 76) u117 117),Z547,Z547⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5604 u102 102) u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,⟨Z3778,(R Z7143 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z5069 u84 84) u117 117),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R Z1839 u40 40),Z5759,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2954 121),Z6786,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4026 u76 76),Z7321,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4400 u93 93),Z7572,(R u1 Z41 1)⟩,⟨Z1102,Z5245,Z1102,Z1102⟩,⟨Z2226,Z6160,Z2226,Z2226⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),Z4614,(R Z7774 u116 116),(R u71 Z324 71)⟩,⟨Z1376,(R (R Z5510 u93 93) u102 102),Z1376,Z1376⟩,⟨(R u112 Z2484 112),(R Z6444 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3610,Z7040,Z3610,Z3610⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4824 u76 76) u93 93),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1677 1),(R Z5639 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2676,(R Z6729 u116 116),Z2676,Z2676⟩,⟨Z3825,Z7184,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5109 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z5830,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),Z6809,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4140 u84 84),(R Z7354 u28 28),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4447,Z7601,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,Z6236,Z2251,Z2251⟩,⟨Z3445,Z6923,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z405 1),(R Z4679 u117 117),Z7822,(R u1 Z405 1)⟩,⟨Z1455,(R (R Z5532 u93 93) u102 102),Z1455,Z1455⟩,⟨(R u121 Z2547 121),Z6512,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7062,Z3656,Z3656⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4847 u76 76) u100 100),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1729,(R Z5670 u100 100),Z1729,Z1729⟩,⟨(R Z2745 u61 61),Z6750,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3873,Z7227,Z3873,Z3873⟩⟩,⟨⟨Z926,(R (R Z5132 u84 84) u100 100),Z926,Z926⟩,⟨(R u57 Z2095 57),Z5956,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3079,(R Z6827 u116 116),Z3079,Z3079⟩,⟨(R Z4183 u84 84),(R Z7413 u28 28),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u117 117),(R Z7491 u28 28),(R u1 Z12 1)⟩,⟨Z983,(R Z5166 u84 84),Z983,Z983⟩,⟨Z2169,Z6032,Z2169,Z2169⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6856,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z194,(R Z4506 u100 100),(R Z7671 u116 116),Z194⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5431 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2325,Z6316,Z2325,Z2325⟩,⟨Z3517,Z6960,Z3517,Z3517⟩⟩,⟨⟨Z509,(R (R Z4762 u76 76) u84 84),Z509,Z509⟩,⟨Z1585,(R Z5588 u100 100),Z1585,Z1585⟩,⟨(R (R Z2612 u116 116) u122 122),Z6632,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3735,Z7103,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z733 71),(R Z4896 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5720 u102 102),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6772,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z3983 u76 76),Z7300,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,Z7540,(R u65 Z28 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5224 u93 93) u102 102),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2208,Z6104,Z2208,Z2208⟩,⟨Z3326,(R Z6881 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4567,(R Z7741 u28 28),(R (R Z294 u72 72) u78 78)⟩,⟨Z1355,(R Z5462 u102 102),Z1355,Z1355⟩,⟨(R u126 Z2380 126),Z6392,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,(R Z6997 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z553,(R (R Z4801 u76 76) u100 100),Z553,Z553⟩,⟨Z1640,Z5611,Z1640,Z1640⟩,⟨Z2659,Z6715,Z2659,Z2659⟩,⟨Z3786,(R Z7150 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z5090 u84 84) u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1871,(R Z5775 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6794,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4031 u76 76),Z7326,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4406 u93 93) u117 117),(R Z7578 u28 28),(R u65 Z65 65)⟩,⟨Z1114,(R Z5252 u100 100),Z1114,Z1114⟩,⟨Z2233,Z6180,Z2233,Z2233⟩,⟨Z3388,(R Z6899 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),Z4628,(R Z7794 u116 116),(R u7 Z336 7)⟩,⟨Z1388,(R Z5515 u93 93),Z1388,Z1388⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6460,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3616,Z7046,Z3616,Z3616⟩⟩,⟨⟨Z615,(R Z4829 u76 76),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z5653 u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2686,Z6735,Z2686,Z2686⟩,⟨Z3837,Z7191,Z3837,Z3837⟩⟩,⟨⟨Z877,(R (R Z5115 u84 84) u100 100),Z877,Z877⟩,⟨Z1942,Z5874,Z1942,Z1942⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6814,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4151 u84 84),(R (R Z7360 u28 28) u116 116),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4463,Z7612,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5288 u117 117),Z1182,Z1182⟩,⟨Z2258,Z6248,Z2258,Z2258⟩,⟨Z3454,Z6928,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z422 65),(R Z4695 u117 117),Z7831,(R u65 Z422 65)⟩,⟨(R Z1469 u61 61),(R (R (R Z5538 u93 93) u102 102) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2561,Z6532,Z2561,Z2561⟩,⟨Z3668,Z7068,Z3668,Z3668⟩⟩,⟨⟨(R u14 Z673 14),(R (R Z4853 u76 76) u102 102),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5676 u100 100) u117 117),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 Z2781 62),(R Z6754 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3877,(R Z7253 u28 28),Z3877,Z3877⟩⟩,⟨⟨Z941,(R (R Z5138 u84 84) u102 102),Z941,Z941⟩,⟨(R u121 Z2119 121),Z5969,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6835,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R Z4197 u93 93),(R Z7442 u116 116),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4316 u93 93),Z7498,(R u1 Z16 1)⟩,⟨Z1023,(R Z5178 u84 84),Z1023,Z1023⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨(R u63 Z3231 63),(R Z6861 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4516 u102 102),(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1316 90),Z5437,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2344,Z6336,Z2344,Z2344⟩,⟨Z3524,Z6965,Z3524,Z3524⟩⟩,⟨⟨Z519,(R Z4769 u76 76),Z519,Z519⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5593 u100 100),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2623,Z6652,Z2623,Z2623⟩,⟨Z3741,Z7121,Z3741,Z3741⟩⟩,⟨⟨(R u71 Z742 71),(R Z5060 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5730 u102 102),Z1822,Z1822⟩,⟨(R u57 Z2936 57),(R Z6777 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3999 u76 76),Z7308,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4376 u93 93) u100 100),Z7561,(R u65 Z32 65)⟩,⟨Z1080,(R Z5233 u93 93),Z1080,Z1080⟩,⟨Z2213,Z6120,Z2213,Z2213⟩,⟨Z3339,Z6886,Z3339,Z3339⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4583,(R (R Z7752 u28 28) u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1363 u28 28),(R Z5477 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2415 63),Z6408,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3589,Z7012,Z3589,Z3589⟩⟩,⟨⟨Z561,(R (R Z4809 u76 76) u117 117),Z561,Z561⟩,⟨(R (R Z1656 u94 94) u128 128),Z5617,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),Z6719,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3803,(R Z7168 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z817 1),(R Z5096 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5792 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4043 u76 76),(R Z7333 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4416 u93 93),(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5258 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,(R Z6196 u28 28),Z2239,Z2239⟩,⟨Z3425,Z6905,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R Z4633 u117 117),(R Z7806 u116 116),(R u7 Z342 7)⟩,⟨Z1392,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1392,Z1392⟩,⟨(R (R u112 Z2503 112) u128 128),Z6480,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3620,(R Z7051 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4836 u76 76),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5658 u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2729,Z6740,Z2729,Z2729⟩,⟨Z3859,(R Z7200 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u90 Z899 90),(R Z5119 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1992 7),Z5894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6818,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4159 u84 84),(R Z7375 u116 116),(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4471 u100 100) u102 102),(R Z7628 u116 116),Z159⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨(R u112 Z2274 112),Z6264,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3471,Z6937,Z3471,Z3471⟩⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨(R u62 Z1504 62),(R Z5551 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2576,(R Z6560 u28 28),Z2576,Z2576⟩,⟨Z3674,(R Z7072 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u14 Z678 14),(R Z4860 u76 76),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5693 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6758,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3881,Z7265,Z3881,Z3881⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5143 u84 84) u102 102),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),Z5984,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6840 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,⟨(R Z4206 u100 100),Z7457,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4332,Z7508,(R u65 Z20 65)⟩,⟨Z1041,(R Z5185 u84 84),Z1041,Z1041⟩,⟨(R Z2186 u122 122),Z6060,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,Z6866,Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4531 u102 102),(R Z7716 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5443 u100 100) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2348,Z6352,Z2348,Z2348⟩,⟨Z3530,Z6973,Z3530,Z3530⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4773 u76 76) u102 102),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1609,(R Z5599 u102 102),Z1609,Z1609⟩,⟨Z2632,Z6672,Z2632,Z2632⟩,⟨Z3757,(R Z7130 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z749 71),(R Z5064 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,(R (R Z5748 u102 102) u117 117),Z1832,Z1832⟩,⟨(R u57 Z2945 57),Z6782,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4010 u76 76),Z7313,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4390 u93 93),Z7567,(R u1 Z36 1)⟩,⟨Z1097,Z5238,Z1097,Z1097⟩,⟨Z2222,Z6136,Z2222,Z2222⟩,⟨Z3353,Z6890,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z314 7),Z4603,(R (R Z7764 u28 28) u116 116),(R u7 Z314 7)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨(R u112 Z2428 112),Z6424,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3595,(R Z7025 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4816 u76 76) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1666 1),Z5623,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6724,Z2669,Z2669⟩,⟨Z3809,Z7175,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5809,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6805,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4132 u84 84),(R Z7343 u28 28),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4431,(R (R Z7595 u28 28) u116 116),Z88⟩,⟨(R u7 Z1137 7),(R (R Z5264 u102 102) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z6220,Z2244,Z2244⟩,⟨Z3434,Z6919,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z398 1),Z4644,(R Z7815 u116 116),(R u1 Z398 1)⟩,⟨Z1427,(R (R Z5526 u93 93) u100 100),Z1427,Z1427⟩,⟨(R u57 Z2518 57),(R Z6496 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7056,Z3647,Z3647⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4841 u76 76) u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1712,(R Z5664 u100 100),Z1712,Z1712⟩,⟨Z2738,Z6745,Z2738,Z2738⟩,⟨Z3863,Z7211,Z3863,Z3863⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z5918,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6822,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4171 u84 84),Z7399,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z163,(R Z4482 u100 100),Z7639,Z163⟩,⟨(R Z1207 u56 56),(R (R Z5420 u93 93) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2304,Z6284,Z2304,Z2304⟩,⟨Z3498,Z6942,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4753 u76 76) u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5561 u93 93),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2586,Z6576,Z2586,Z2586⟩,⟨Z3708,Z7076,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z713 7),(R Z4871 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z5700 u100 100),Z1787,Z1787⟩,⟨(R u63 Z2836 63),Z6763,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z3895 u76 76),(R Z7276 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R Z969 u87 87),(R Z5151 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨(R u62 Z3190 62),(R (R Z6846 u28 28) u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩,⟨Z4216,Z7470,Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4232,(R Z7486 u116 116),(R u1 Z6 1)⟩,⟨Z977,(R Z5160 u84 84),Z977,Z977⟩,⟨Z2164,(R Z6021 u116 116),Z2164,Z2164⟩,⟨(R u126 Z3197 126),Z6853,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4496 u100 100),Z7654,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u57 Z1253 57),(R Z5426 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2319 u61 61),Z6304,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3506,Z6955,Z3506,Z3506⟩⟩,⟨⟨Z496,(R (R Z4758 u76 76) u84 84),Z496,Z496⟩,⟨(R u63 Z1560 63),(R Z5579 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6600,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3719,Z7096,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z722 7),(R Z4881 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R Z5712 u102 102),Z1805,Z1805⟩,⟨(R Z2848 u56 56),Z6768,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7296,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4352,Z7521,(R u65 Z25 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5214,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,⟨Z3322,Z6878,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z265 14),(R Z4548 u102 102),(R Z7738 u28 28),(R u14 Z265 14)⟩,⟨Z1341,(R (R Z5450 u100 100) u117 117),Z1341,Z1341⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6372,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3547,Z6988,Z3547,Z3547⟩⟩,⟨⟨Z548,(R Z4782 u76 76),Z548,Z548⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5606 u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2655,(R Z6712 u116 116),Z2655,Z2655⟩,⟨Z3780,Z7145,Z3780,Z3780⟩⟩,⟨⟨(R u14 Z770 14),(R Z5071 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1840 u40 40),Z5762,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4027 u76 76),(R Z7322 u28 28),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4403 u93 93),Z7575,(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5247 u100 100) u102 102),Z1103,Z1103⟩,⟨Z2228,Z6168,Z2228,Z2228⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),Z4615,Z7778,(R u71 Z327 71)⟩,⟨Z1377,(R Z5511 u93 93),Z1377,Z1377⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6448,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3613,Z7042,Z3613,Z3613⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4826 u76 76) u100 100),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1678 1),Z5641,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2680,Z6731,Z2680,Z2680⟩,⟨Z3830,Z7185,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5110 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z5855,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),Z6810,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4142 u84 84) u100 100),(R Z7356 u28 28),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4448,Z7602,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z5280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,Z6240,Z2252,Z2252⟩,⟨Z3446,Z6924,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z415 65),(R Z4680 u117 117),Z7827,(R u65 Z415 65)⟩,⟨Z1459,(R (R Z5534 u93 93) u102 102),Z1459,Z1459⟩,⟨(R u121 Z2548 121),Z6520,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7064,Z3663,Z3663⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4849 u76 76) u102 102),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1746,(R Z5672 u100 100),Z1746,Z1746⟩,⟨Z2772,Z6751,Z2772,Z2772⟩,⟨Z3874,Z7232,Z3874,Z3874⟩⟩,⟨⟨Z928,(R (R Z5133 u84 84) u100 100),Z928,Z928⟩,⟨(R u121 Z2112 121),Z5960,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3092 u64 64),(R Z6829 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R Z4184 u84 84),Z7419,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4247,Z7494,(R u1 Z13 1)⟩,⟨Z986,(R Z5167 u84 84),Z986,Z986⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨(R u63 Z3228 63),Z6857,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4507 u100 100),Z7672,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5433,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2332,Z6320,Z2332,Z2332⟩,⟨Z3519,(R Z6961 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z514,(R (R Z4763 u76 76) u84 84),Z514,Z514⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5589 u100 100),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2613,Z6640,Z2613,Z2613⟩,⟨Z3737,(R Z7105 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4899 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1817 u103 103),(R Z5723 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6773,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z3984 u76 76),Z7301,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4371 u93 93),Z7542,(R u65 Z29 65)⟩,⟨Z1076,(R Z5227 u93 93),Z1076,Z1076⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨Z3328,(R Z6883 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4571,(R Z7744 u28 28),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1358,Z5465,Z1358,Z1358⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6396 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3574,(R (R Z6999 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z555,(R (R Z4802 u76 76) u102 102),Z555,Z555⟩,⟨Z1649,Z5612,Z1649,Z1649⟩,⟨(R Z2660 u116 116),Z6716,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3789,Z7154,Z3789,Z3789⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R (R Z5091 u84 84) u102 102),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨(R u121 Z2959 121),Z6795,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4035 u76 76) u117 117),Z7329,(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4407 u93 93) u117 117),Z7584,(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R Z5253 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),Z4630,Z7799,(R u7 Z337 7)⟩,⟨Z1389,(R Z5516 u93 93),Z1389,Z1389⟩,⟨(R u112 Z2493 112),Z6464,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3617,Z7047,Z3617,Z3617⟩⟩,⟨⟨Z625,(R Z4832 u76 76),Z625,Z625⟩,⟨(R u65 Z1695 65),(R (R Z5654 u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2689 u56 56),Z6737,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3840,(R Z7192 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5116 u84 84) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1949,Z5878,Z1949,Z1949⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6815,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4152 u84 84),Z7366,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4464,Z7614,Z141⟩,⟨Z1187,Z5290,Z1187,Z1187⟩,⟨Z2262,Z6252,Z2262,Z2262⟩,⟨Z3456,Z6932,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z424 65),(R Z4696 u117 117),(R Z7832 u116 116),(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),(R (R Z5540 u93 93) u102 102),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2563,(R Z6536 u28 28),Z2563,Z2563⟩,⟨Z3670,Z7069,Z3670,Z3670⟩⟩,⟨⟨(R u14 Z675 14),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5678 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2789 62),Z6755,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,(R (R Z7255 u28 28) u116 116),Z3878,Z3878⟩⟩,⟨⟨Z942,(R (R Z5139 u84 84) u102 102),Z942,Z942⟩,⟨(R u121 Z2121 121),Z5972,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3107,(R Z6837 u116 116),Z3107,Z3107⟩,⟨(R Z4200 u93 93),(R Z7444 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4319,(R Z7499 u116 116),(R u1 Z17 1)⟩,⟨Z1028,(R (R Z5179 u84 84) u117 117),Z1028,Z1028⟩,⟨Z2180,Z6049,Z2180,Z2180⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6862,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4518 u102 102),Z7708,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 Z1317 90),Z5438,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2345,Z6340,Z2345,Z2345⟩,⟨Z3525,(R Z6969 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z535,(R (R Z4770 u76 76) u93 93),Z535,Z535⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5594 u100 100) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2626,Z6660,Z2626,Z2626⟩,⟨Z3753,Z7124,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5061 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,(R (R Z5739 u102 102) u117 117),Z1826,Z1826⟩,⟨(R u57 Z2937 57),Z6779,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7309,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4380 u93 93) u102 102),(R Z7562 u116 116),(R u65 Z33 65)⟩,⟨Z1082,(R Z5235 u100 100),Z1082,Z1082⟩,⟨Z2217,Z6124,Z2217,Z2217⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z304 7),Z4584,(R Z7753 u28 28),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),Z5482,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2417 63),(R Z6412 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3591,(R Z7014 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z564,(R (R Z4813 u76 76) u93 93),Z564,Z564⟩,⟨(R (R Z1658 u94 94) u128 128),Z5619,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z6720,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3805,(R Z7170 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5098 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z5802,Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6802,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4044 u76 76),Z7334,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4422 u100 100),(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),(R Z5260 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3427,Z6906,Z3427,Z3427⟩⟩,⟨⟨Z387,(R Z4635 u117 117),Z7812,Z387⟩,⟨Z1393,(R (R Z5522 u93 93) u100 100),Z1393,Z1393⟩,⟨Z2507,Z6484,Z2507,Z2507⟩,⟨Z3642,Z7053,Z3642,Z3642⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4838 u76 76) u100 100) u102 102),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,Z6741,Z2731,Z2731⟩,⟨Z3860,Z7202,Z3860,Z3860⟩⟩,⟨⟨(R u90 Z907 90),(R Z5121 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1993 7),Z5898,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z6819 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4160 u84 84),(R Z7386 u116 116),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4474 u100 100),(R Z7630 u116 116),Z160⟩,⟨Z1203,(R Z5308 u117 117),Z1203,Z1203⟩,⟨(R u112 Z2280 112),Z6268,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3472,Z6938,Z3472,Z3472⟩⟩,⟨⟨Z440,(R Z4713 u117 117),Z440,Z440⟩,⟨(R u62 Z1509 62),(R Z5554 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2581,(R (R Z6564 u28 28) u116 116),Z2581,Z2581⟩,⟨Z3675,Z7073,Z3675,Z3675⟩⟩,⟨⟨Z705,(R (R Z4864 u76 76) u117 117),Z705,Z705⟩,⟨Z1765,(R (R Z5694 u100 100) u117 117),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6760,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3882,Z7268,Z3882,Z3882⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5144 u84 84) u102 102) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6841 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,⟨(R Z4208 u100 100),(R Z7459 u116 116),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4336,(R Z7510 u116 116),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5188 u84 84) u117 117),Z1044,Z1044⟩,⟨(R Z2187 u122 122),(R Z6064 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3318,(R Z6867 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z247,(R Z4532 u102 102),(R Z7728 u116 116),Z247⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5444 u100 100),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z6356,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,Z6976,Z3531,Z3531⟩⟩,⟨⟨(R Z543 u76 76),(R Z4774 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1614,(R Z5600 u102 102),Z1614,Z1614⟩,⟨Z2634,Z6692,Z2634,Z2634⟩,⟨Z3763,(R Z7133 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z751 71),(R Z5065 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z5753,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z6783 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4012 u76 76),Z7314,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4391 u93 93),(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨Z1098,Z5239,Z1098,Z1098⟩,⟨Z2223,Z6144,Z2223,Z2223⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z315 7),Z4604,(R (R Z7768 u28 28) u116 116),(R u7 Z315 7)⟩,⟨Z1373,(R Z5499 u117 117),Z1373,Z1373⟩,⟨(R u112 Z2434 112),Z6428,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3596,(R Z7032 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4818 u76 76) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),Z5626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z6725,Z2670,Z2670⟩,⟨Z3820,Z7176,Z3820,Z3820⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5104 u84 84) u93 93) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z5812 u117 117),Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6806,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4134 u84 84) u93 93),Z7346,(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4435,(R Z7596 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5266 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨Z3437,Z6920,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z401 1),Z4674,(R Z7817 u116 116),(R u1 Z401 1)⟩,⟨(R u90 Z1433 90),(R (R Z5527 u93 93) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2535 121),Z6500,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7059,Z3649,Z3649⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4843 u76 76) u100 100),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1723,(R Z5666 u100 100),Z1723,Z1723⟩,⟨(R Z2740 u61 61),(R Z6746 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3864,(R Z7217 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z917,(R (R Z5128 u84 84) u100 100),Z917,Z917⟩,⟨Z2083,Z5930,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6823,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4172 u84 84),Z7400,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4484 u100 100),(R Z7641 u116 116),Z164⟩,⟨(R u120 Z1223 120),(R Z5421 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,(R Z6288 u116 116),Z2310,Z2310⟩,⟨Z3500,(R Z6944 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5562 u93 93) u117 117),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2592,Z6580,Z2592,Z2592⟩,⟨Z3710,Z7078,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4872 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5703 u100 100) u117 117),Z1788,Z1788⟩,⟨Z2837,Z6764,Z2837,Z2837⟩,⟨Z3914,(R Z7288 u116 116),Z3914,Z3914⟩⟩,⟨⟨Z971,(R Z5152 u84 84),Z971,Z971⟩,⟨Z2157,Z6004,Z2157,Z2157⟩,⟨(R u62 Z3191 62),Z6848,(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨Z4219,(R Z7472 u116 116),Z4219,Z4219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4235,Z7489,(R u1 Z7 1)⟩,⟨Z980,(R (R Z5161 u84 84) u117 117),Z980,Z980⟩,⟨Z2166,(R Z6024 u116 116),Z2166,Z2166⟩,⟨(R u126 Z3198 126),(R Z6854 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4498 u100 100) u117 117),Z7663,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u57 Z1254 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2320 u61 61),Z6308,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3512,(R Z6957 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z499,(R (R Z4759 u76 76) u84 84),Z499,Z499⟩,⟨(R u63 Z1566 63),(R (R Z5582 u93 93) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6620,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3722,Z7100,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4890 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5713 u102 102) u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6770,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7298,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4354 u117 117),(R (R Z7529 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5222 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2198,(R Z6096 u116 116),Z2198,Z2198⟩,⟨Z3323,(R Z6879 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z267 14),Z4554,(R (R Z7739 u28 28) u116 116),(R u14 Z267 14)⟩,⟨Z1352,(R Z5452 u100 100),Z1352,Z1352⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6376,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3548,(R Z6990 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z550,(R (R Z4799 u76 76) u93 93),Z550,Z550⟩,⟨Z1637,Z5608,Z1637,Z1637⟩,⟨Z2657,Z6713,Z2657,Z2657⟩,⟨Z3782,Z7146,Z3782,Z3782⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z5088 u84 84) u93 93),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1842,Z5763,Z1842,Z1842⟩,⟨(R u121 Z2956 121),(R Z6791 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4028 u76 76),Z7323,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4404 u93 93),(R Z7576 u116 116),(R u65 Z63 65)⟩,⟨Z1105,(R Z5248 u100 100),Z1105,Z1105⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),Z4616,(R Z7780 u116 116),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨Z1381,(R Z5512 u93 93),Z1381,Z1381⟩,⟨(R u112 Z2487 112),Z6452,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R Z7043 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4827 u76 76) u102 102),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1689 65),Z5645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,Z6732,Z2681,Z2681⟩,⟨Z3833,(R Z7186 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5858 u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z3022 57),Z6811,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4144 u84 84) u100 100),(R Z7358 u28 28),(R (R Z4144 u84 84) u100 100),(R (R Z4144 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4455 u117 117),Z7605,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z6244,Z2256,Z2256⟩,⟨Z3451,Z6925,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R Z7828 u116 116),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5536 u93 93) u102 102),Z1461,Z1461⟩,⟨(R Z2556 u117 117),Z6524,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,(R Z7066 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4850 u76 76) u102 102),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1758,(R Z5674 u100 100),Z1758,Z1758⟩,⟨(R u62 Z2777 62),Z6752,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3875,Z7244,Z3875,Z3875⟩⟩,⟨⟨Z938,(R (R (R Z5134 u84 84) u100 100) u117 117),Z938,Z938⟩,⟨(R u121 Z2115 121),Z5964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6830,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4195,(R Z7421 u116 116),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,Z7495,(R u1 Z14 1)⟩,⟨Z989,(R (R Z5168 u84 84) u117 117),Z989,Z989⟩,⟨Z2173,Z6040,Z2173,Z2173⟩,⟨(R u63 Z3229 63),Z6859,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4508 u100 100),(R Z7676 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5434,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z6324,Z2334,Z2334⟩,⟨Z3521,Z6962,Z3521,Z3521⟩⟩,⟨⟨Z515,(R (R (R Z4764 u76 76) u84 84) u117 117),Z515,Z515⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5590 u100 100),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2619,Z6644,Z2619,Z2619⟩,⟨Z3738,Z7107,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z739 71),(R Z5058 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z5726 u102 102),Z1820,Z1820⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6775,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z3991 u76 76),Z7303,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4372 u93 93),(R Z7544 u116 116),(R u65 Z30 65)⟩,⟨Z1077,(R Z5230 u93 93),Z1077,Z1077⟩,⟨Z2210,Z6112,Z2210,Z2210⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4575 u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z296 u72 72) u102 102)⟩,⟨Z1360,Z5467,Z1360,Z1360⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨Z3575,Z7005,Z3575,Z3575⟩⟩,⟨⟨Z557,(R Z4803 u76 76),Z557,Z557⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5613 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),Z6717,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3800,Z7155,Z3800,Z3800⟩⟩,⟨⟨Z811,(R Z5092 u84 84),Z811,Z811⟩,⟨Z1874,(R Z5784 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2960 121),(R Z6796 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7331,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4408 u93 93) u117 117),(R Z7586 u116 116),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R (R Z5254 u100 100) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2237,Z6188,Z2237,Z2237⟩,⟨Z3422,Z6901,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),Z4631,Z7800,(R u7 Z339 7)⟩,⟨Z1390,(R (R Z5517 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6468,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3618,Z7049,Z3618,Z3618⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4833 u76 76),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5655 u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2722,(R Z6738 u28 28),Z2722,Z2722⟩,⟨Z3854,Z7193,Z3854,Z3854⟩⟩,⟨⟨(R u90 Z895 90),(R Z5117 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1950 u40 40),Z5886,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3033 57),(R Z6816 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4154 u84 84),Z7367,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4469 u100 100) u102 102),(R Z7616 u116 116),Z152⟩,⟨Z1193,(R Z5299 u117 117),Z1193,Z1193⟩,⟨(R u112 Z2269 112),(R Z6256 u28 28),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3458,Z6933,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R Z7849 u116 116),(R u65 Z430 65)⟩,⟨(R Z1471 u61 61),(R (R Z5547 u93 93) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2566,(R Z6544 u28 28),Z2566,Z2566⟩,⟨Z3671,Z7070,Z3671,Z3671⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4857 u76 76) u102 102),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1762 u100 100),(R Z5681 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2790 62),Z6756,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,Z7258,Z3879,Z3879⟩⟩,⟨⟨Z943,(R (R Z5140 u84 84) u102 102),Z943,Z943⟩,⟨(R u121 Z2123 121),Z5976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6838,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨Z4203,(R Z7449 u28 28),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4322 u100 100),Z7501,(R u1 Z18 1)⟩,⟨Z1032,(R Z5181 u84 84),Z1032,Z1032⟩,⟨(R Z2183 u122 122),Z6052,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6863,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4524 u102 102),(R Z7710 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1322 90),(R Z5439 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2346,(R Z6344 u116 116),Z2346,Z2346⟩,⟨Z3527,Z6971,Z3527,Z3527⟩⟩,⟨⟨Z538,(R Z4771 u76 76),Z538,Z538⟩,⟨Z1606,(R Z5596 u100 100),Z1606,Z1606⟩,⟨Z2629,Z6664,Z2629,Z2629⟩,⟨Z3754,(R Z7126 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5062 u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5741 u102 102),Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z6780,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4006 u76 76) u102 102),(R Z7310 u28 28),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4384 u93 93),Z7563,(R u65 Z34 65)⟩,⟨Z1088,(R Z5236 u102 102),Z1088,Z1088⟩,⟨Z2219,Z6128,Z2219,Z2219⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z305 7),Z4590,(R Z7755 u28 28),(R u7 Z305 7)⟩,⟨Z1369,Z5483,Z1369,Z1369⟩,⟨(R u63 Z2418 63),Z6416,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3593,Z7018,Z3593,Z3593⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,Z5620,Z1659,Z1659⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,⟨Z3806,Z7173,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z828 1),(R Z5100 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1888,Z5805,Z1888,Z1888⟩,⟨(R (R u121 Z2964 121) u122 122),Z6803,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4124 u84 84),Z7337,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4427 u102 102),(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5262 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,⟨Z3428,(R Z6907 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),(R Z4636 u117 117),(R Z7813 u116 116),(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),(R (R Z5523 u93 93) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2509 57),(R Z6488 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7054,Z3644,Z3644⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4839 u76 76) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5661 u100 100) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,Z6742,Z2732,Z2732⟩,⟨Z3861,Z7203,Z3861,Z3861⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5123 u84 84) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1995 7),Z5906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6820,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4168 u84 84),(R Z7393 u116 116),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨Z161,(R Z4476 u100 100),(R Z7633 u28 28),Z161⟩,⟨(R Z1205 u56 56),(R Z5418 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6272,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3488,Z6939,Z3488,Z3488⟩⟩,⟨⟨(R u14 Z447 14),(R Z4716 u117 117),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z5555 u93 93) u117 117),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2582,(R Z6568 u28 28),Z2582,Z2582⟩,⟨Z3677,Z7074,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z707 7),(R Z4866 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z5696 u100 100),Z1770,Z1770⟩,⟨(R u126 Z2816 126),Z6761,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,(R Z7270 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5146 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2131,(R Z5992 u28 28),Z2131,Z2131⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6842 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨(R Z4212 u102 102),Z7461,(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,Z7513,(R u65 Z22 65)⟩,⟨Z1046,(R Z5208 u93 93),Z1046,Z1046⟩,⟨(R Z2188 u122 122),Z6068,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3319,Z6868,Z3319,Z3319⟩⟩,⟨⟨Z259,(R Z4535 u102 102),(R Z7732 u116 116),Z259⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5445 u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2356 62),Z6360,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,Z6978,Z3534,Z3534⟩⟩,⟨⟨(R Z544 u76 76),(R Z4776 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1627 u28 28),(R Z5602 u102 102),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2635,Z6700,Z2635,Z2635⟩,⟨Z3775,(R (R Z7135 u28 28) u116 116),Z3775,Z3775⟩⟩,⟨⟨Z754,(R Z5067 u84 84),Z754,Z754⟩,⟨Z1834,Z5756,Z1834,Z1834⟩,⟨(R u57 Z2947 57),Z6784,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4014 u76 76),Z7316,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4392 u93 93),Z7569,(R u1 Z38 1)⟩,⟨Z1100,Z5242,Z1100,Z1100⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z316 7),(R Z4607 u117 117),Z7769,(R u7 Z316 7)⟩,⟨Z1374,(R Z5504 u117 117),Z1374,Z1374⟩,⟨(R (R Z2453 u103 103) u127 127),Z6436,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3608,Z7037,Z3608,Z3608⟩⟩,⟨⟨Z599,(R (R Z4820 u76 76) u93 93),Z599,Z599⟩,⟨(R u1 Z1674 1),(R Z5628 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2674,Z6727,Z2674,Z2674⟩,⟨Z3823,(R Z7178 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5105 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨Z3018,Z6807,Z3018,Z3018⟩,⟨(R (R Z4136 u84 84) u93 93),Z7347,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4439,Z7598,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5268,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,(R Z6228 u116 116),Z2246,Z2246⟩,⟨Z3439,Z6921,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z402 1),Z4675,Z7819,(R u1 Z402 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2541 121),Z6504,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7060,Z3651,Z3651⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4844 u76 76) u100 100),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1724,(R Z5667 u100 100),Z1724,Z1724⟩,⟨(R Z2741 u61 61),Z6748,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3866,Z7223,Z3866,Z3866⟩⟩,⟨⟨Z919,(R (R Z5129 u84 84) u100 100),Z919,Z919⟩,⟨(R u57 Z2086 57),Z5942,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),Z6825,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4174 u84 84) u117 117),Z7407,(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z165,(R Z4490 u100 100),(R Z7643 u28 28),Z165⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5422 u93 93),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3501,Z6947,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4755 u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1553,(R (R Z5573 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2596,Z6588,Z2596,Z2596⟩,⟨Z3713,(R Z7080 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),(R Z4874 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,(R Z5708 u102 102),Z1789,Z1789⟩,⟨(R u63 Z2839 63),Z6765,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3939,Z7293,Z3939,Z3939⟩⟩,⟨⟨Z973,(R (R Z5153 u84 84) u117 117),Z973,Z973⟩,⟨Z2159,Z6008,Z2159,Z2159⟩,⟨(R u62 Z3192 62),Z6849,(R u62 Z3192 62),(R u62 Z3192 62)⟩,⟨Z4220,Z7475,Z4220,Z4220⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37617 ok37617)
