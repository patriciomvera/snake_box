import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s25196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886877550231636) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 7453160222693544607756) (lf 10805813393) (lf 10805813393)) (lf 5436465227) (lf 1080995317913600174)) (node (node (lf 1269899) (lf 1035953269090598940) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1071957876451164182) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 1157561459784024256)) (node (node (lf 945840594210685075) (lf 125359359361120) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515703) (lf 1044953871543894048) (lf 1515703) (lf 1515703)) (lf 15101305051) (lf 3244351)) (node (node (lf 120407060603027) (lf 131956697940058) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 999917876880851032) (lf 125908377182403) (lf 125908377182403)) (lf 15772442819) (lf 3408255))) (node (node (node (lf 1204359) (lf 131955757736022) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1044928581433901068) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 1153054011328954544)) (node (node (lf 647215) (lf 125358553333800) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7674755344256643710998) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571270) (lf 3211535)) (node (node (lf 117108525670533) (lf 1026926280371077174) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356211743) (lf 127555698212902) (lf 35738356211743) (lf 35738356211743)) (lf 6376087583) (lf 3342667)) (node (node (lf 86322065875085) (lf 136355549839480) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909063) (lf 7674755370644922777670) (lf 15503909063) (lf 15503909063)) (lf 131407277777063) (lf 105562176487464))) (node (node (node (lf 4630683653) (lf 1117015861950873696) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 1044926382947483668) (lf 56628540203047) (lf 56628540203047)) (lf 5839167571) (lf 974951)) (node (node (lf 7600842271574581133446) (lf 981884785868357686) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 7305703371390492999706) (lf 132503030833297) (lf 132503030833297)) (lf 15101272279) (lf 3244315)) (node (node (lf 118209782145171) (lf 128658162843712) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926222913568) (lf 936849889374634032) (lf 175926222913568) (lf 175926222913568)) (lf 53332690018337) (lf 3440987)) (node (node (lf 6375596059) (lf 828753600028393480) (lf 6375596059) (lf 6375596059)) (lf 15638143173) (lf 132506789404901) (lf 15302230155))) (node (node (node (lf 1237127) (lf 136355146424440) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 6494001593950499291158) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 1153058410315186360)) (node (node (lf 11879456905) (lf 1008922876307046484) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503480342) (lf 1044931881311010848) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1558297154224275482) (lf 3260711)) (node (node (lf 14564139157) (lf 1026940576169934934) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 999903583229689918) (lf 4765294659) (lf 4765294659)) (lf 141302345441441) (lf 3482023)) (node (node (lf 53328528793629) (lf 5903624713299868942348) (lf 53328528793629) (lf 53328528793629)) (lf 129206509461699) (lf 130857655943338) (lf 131953610252342)))) (node (node (node (node (lf 548869) (lf 1035944471588290644) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 7453178237092054122508) (lf 123705863938193) (lf 123705863938193)) (lf 5302214727) (lf 132507192074449)) (node (node (lf 9887580933094851559428) (lf 116559775957032) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 7674701301061115166742) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215151126) (lf 3318163)) (node (node (lf 1243008891726479364) (lf 1117015864433901664) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 7305703377987562766374) (lf 16711622839) (lf 16711622839)) (lf 15101304989) (lf 3408193)) (node (node (lf 8043492070650799079562) (lf 1035953273654001760) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276495052932) (lf 1071978769453793374) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15369789637) (lf 9060024331))) (node (node (node (lf 1335435) (lf 128657491288154) (lf 1335435) (lf 1335435)) (node (lf 15369347235) (lf 1044931879968833548) (lf 15369347235) (lf 15369347235)) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 1302673) (lf 1117010363385823272) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 7969930271034297679894) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061472918) (lf 3326223)) (node (node (lf 47832446984211) (lf 1026940574022451254) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732417495893667069982) (lf 8191327237512327004198) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 123710025195679) (lf 3293521)) (node (node (lf 720662262378037388) (lf 7453115184498247565320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564253893) (lf 1044953874094030918) (lf 14564253893) (lf 14564253893)) (lf 131407143526599) (lf 15301959720))) (node (node (node (lf 10000375941) (lf 15705341963) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7674755343157132083220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6107619411) (lf 16712130791)) (node (node (lf 3288473613) (lf 128655075672118) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 882806692369694746) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1777879) (lf 3375389)) (node (node (lf 14563860629) (lf 1053959974776651860) (lf 14563860629) (lf 14563860629)) (node (lf 106115691323553) (lf 1071957878195994672) (lf 106115691323553) (lf 106115691323553)) (lf 1585320401457315872) (lf 3318163)) (node (node (lf 10805829787) (lf 936849886690279432) (lf 10805829787) (lf 10805829787)) (lf 15638077577) (lf 16712016103) (lf 16107536395))) (node (node (node (lf 9740061023700435124228) (lf 125354794876956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 7674611229068567592982) (lf 129204361732267) (lf 129204361732267)) (lf 1531270608053633044) (lf 2105565)) (node (node (lf 14027202705) (lf 131955623821396) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 972878685319921696) (lf 101717107859607) (lf 101717107859607)) (lf 122610379350219) (lf 3162411)) (node (node (lf 828750302433935496) (lf 1053965472469090390) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13624713411) (lf 972885284000301124) (lf 13624713411) (lf 13624713411)) (lf 9445746397716005191840) (lf 3375481)) (node (node (lf 53330676293661) (lf 828743704692031500) (lf 53330676293661) (lf 53330676293661)) (lf 1053955576127045770) (lf 7449927759) (lf 963875882433953856)))) (node (node (node (node (lf 286739) (lf 1117009264881107028) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 7453205258689818394636) (lf 15101075617) (lf 15101075617)) (lf 7449731143) (lf 141303419314385)) (node (node (lf 702640716170477700) (lf 1008906378532012072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243495) (lf 8781505945485701529622) (lf 4228243495) (lf 4228243495)) (lf 119311441649815) (lf 3211529)) (node (node (lf 10537312403) (lf 136354744074360) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 1044931881713664038) (lf 16711688377) (lf 16711688377)) (lf 53332690034775) (lf 3547567)) (node (node (lf 18143888187405) (lf 1053968771675111520) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504384708614) (lf 1044953873557159998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 61029808136231) (lf 864776899422322716))) (node (node (node (lf 1597603) (lf 125359358738439) (lf 1597603) (lf 1597603)) (node (lf 15369347205) (lf 7674737324360576057356) (lf 15369347205) (lf 15369347205)) (lf 15101206735) (lf 2023635)) (node (node (lf 1433739) (lf 1035951066443415592) (lf 1433739) (lf 1433739)) (node (lf 1369121227842846736) (lf 8191327228716233981974) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 66526426882133) (lf 3277077)) (node (node (lf 10256777044238822162438) (lf 128658162761782) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 7674737340853250474026) (lf 12819292335) (lf 12819292335)) (lf 1008928926708973774) (lf 3424597)) (node (node (lf 990879889489035404) (lf 1044916486537379848) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15638077639) (lf 8191327257303536304202) (lf 15638077639) (lf 15638077639)) (lf 131407143297191) (lf 105564660097088))) (node (node (node (lf 13221666949) (lf 16107995147) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 7010456384819777716246) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295916739) (lf 16577781943)) (node (node (lf 3288604689) (lf 981890283426496576) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 8781587012478017601562) (lf 3691405331) (lf 3691405331)) (lf 1777877) (lf 3178785)) (node (node (lf 12416376969) (lf 1080987070099095636) (lf 12416376969) (lf 12416376969)) (node (lf 141300197695649) (lf 7969930285327948841008) (lf 141300197695649) (lf 141300197695649)) (lf 123710025179345) (lf 3490145)) (node (node (lf 10671579287) (lf 1071957875511640072) (lf 10671579287) (lf 10671579287)) (lf 1044949476048404616) (lf 16712081641) (lf 954863185621057590))) (node (node (node (lf 1122437) (lf 1035922482765021212) (lf 1122437) (lf 1122437)) (node (lf 11745452195) (lf 7969786155846221561878) (lf 11745452195) (lf 11745452195)) (lf 990910679573217476) (lf 210014640652350)) (node (node (lf 1812111379) (lf 1035945573582946390) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 1044939577892519968) (lf 135802505322663) (lf 135802505322663)) (lf 122610245066907) (lf 3326251)) (node (node (lf 972878685320413320) (lf 131956697907286) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161600707) (lf 999907981276201030) (lf 14161600707) (lf 14161600707)) (lf 6913024035) (lf 3473785)) (node (node (lf 10625756967207516225552) (lf 7453151215494289850380) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5436432397) (lf 132507192090799) (lf 125357211574336)))) (node (node (node (node (lf 1106053) (lf 125358687969366) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 7674593209172499939340) (lf 2886000675) (lf 2886000675)) (lf 14966989007) (lf 1153054011731804368)) (node (node (lf 647185) (lf 125357210992680) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 7453376400973216923670) (lf 11879702695) (lf 11879702695)) (lf 135804653068487) (lf 3326217)) (node (node (lf 1220741) (lf 16108044460) (lf 1220741) (lf 1220741)) (node (lf 12752076954) (lf 909828290939273254) (lf 12752076954) (lf 12752076954)) (lf 53332690001951) (lf 3260743)) (node (node (lf 1279039888305586188) (lf 131956832239718) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14430036163) (lf 7969930296323065118788) (lf 14430036163) (lf 14430036163)) (lf 128108608643271) (lf 128653329661963))) (node (node (node (lf 1409359877) (lf 1035951068658057312) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613411) (lf 8781587004781436207116) (lf 56627600613411) (lf 56627600613411)) (lf 16174948497) (lf 991351)) (node (node (lf 1695879) (lf 16107995176) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 828753601236353050) (lf 132503030849709) (lf 132503030849709)) (lf 123709622509781) (lf 3277079)) (node (node (lf 12282159251) (lf 9150548936441364922432) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 1044949474168406058) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926440472734) (lf 3490135)) (node (node (lf 4228128799) (lf 828747002958528520) (lf 4228128799) (lf 4228128799)) (node (lf 15637995657) (lf 8781650092559614853200) (lf 15637995657) (lf 15637995657)) (lf 8781695141208057757862) (lf 117659287601163))) (node (node (node (lf 188423) (lf 131956831477862) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 7674566193072293806102) (lf 26940786663433) (lf 26940786663433)) (lf 14430134419) (lf 25233924214)) (node (node (lf 10805715085) (lf 128655746760768) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 7674593220167616217120) (lf 34638307581975) (lf 34638307581975)) (lf 2040025) (lf 3326241)) (node (node (lf 12416458901) (lf 1117018066141511764) (lf 12416458901) (lf 12416458901)) (node (lf 1153027620231119008) (lf 891817192172601406) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 141302345490593) (lf 3244399)) (node (node (lf 14966579351) (lf 7674755336560062316552) (lf 14966579351) (lf 14966579351)) (lf 1663051) (lf 131407411765419) (lf 1008906378532012043))) (node (node (node (lf 221195) (lf 1026920781068025884) (lf 221195) (lf 221195)) (node (lf 11879686315) (lf 909828289865531414) (lf 11879686315) (lf 11879686315)) (lf 990910679573102740) (lf 17249018049)) (node (node (lf 14161191059) (lf 125358956707930) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287310998) (lf 1044943975939096608) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 999920078253867162) (lf 3309873)) (node (node (lf 10404368998033136959498) (lf 1026943874973302874) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8338874188302428700867) (lf 127556906319946) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369789603) (lf 3219847)) (node (node (lf 123705863954589) (lf 1044916486805815308) (lf 123705863954589) (lf 123705863954589)) (lf 5436383245) (lf 131407411994799) (lf 128655745875979))))) (node (node (node (node (node (lf 90117) (lf 1008922873824018516) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 7674521151578461880332) (lf 12953329821) (lf 12953329821)) (lf 5436465223) (lf 1080995317645164718)) (node (node (lf 1400971) (lf 128658162548764) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 7231979443291280621590) (lf 3288719403) (lf 3288719403)) (lf 47834326425623) (lf 3187075)) (node (node (lf 1220629) (lf 1035951071141085280) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 828755801064947750) (lf 16711622839) (lf 16711622839)) (lf 14832853205) (lf 3309887)) (node (node (lf 14698127515) (lf 1117018066544164954) (lf 14698127515) (lf 14698127515)) (node (lf 15369674949) (lf 127557845844056) (lf 15369674949) (lf 15369674949)) (lf 15772442787) (lf 3441023))) (node (node (node (lf 1335431) (lf 1117010364392734806) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 7305703363693911605260) (lf 15235080355) (lf 15235080355)) (lf 14966972615) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 1035944469373550632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7969903249436533407766) (lf 16040452267) (lf 16040452267)) (lf 8191327264458147414166) (lf 3244303)) (node (node (lf 14295474325) (lf 1026937275487518774) (lf 14295474325) (lf 14295474325)) (node (lf 4362592311) (lf 1071957877524906022) (lf 4362592311) (lf 4362592311)) (lf 105784551419033653416149022) (lf 3178833)) (node (node (lf 121506572230805) (lf 136355549888632) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044291) (lf 8191291226307494019142) (lf 127008023044291) (lf 127008023044291)) (lf 135805324288199) (lf 116557292929064))) (node (node (node (lf 9463472261) (lf 1117015860944044043) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1044928581970771988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 974935)) (node (node (lf 1187857) (lf 1008906383632629814) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 7674638252865355120666) (lf 132504104607889) (lf 132504104607889)) (lf 136904298930391) (lf 3277083)) (node (node (lf 7896026205551422750854) (lf 131956697727040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 972878686393663536) (lf 106115691389105) (lf 106115691389105)) (lf 53332689952801) (lf 3539291)) (node (node (lf 4228112407) (lf 7305703361494888349704) (lf 4228112407) (lf 4228112407)) (lf 14564237449) (lf 15638257893) (lf 126455380754443))) (node (node (node (lf 1368199) (lf 136355146457208) (lf 1368199) (lf 1368199)) (node (lf 1342097980609806346) (lf 828753600967917590) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 48933972254741) (lf 1153058410315055288)) (node (node (lf 14026940553) (lf 125358554054740) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 855785095008075808) (lf 105015777091751) (lf 105015777091751)) (lf 1558297154224209946) (lf 3309863)) (node (node (lf 12416458889) (lf 8486484176279750525014) (lf 12416458889) (lf 12416458889)) (node (lf 5033730115) (lf 127556101013566) (lf 5033730115) (lf 5033730115)) (lf 141302345375905) (lf 3391859)) (node (node (lf 53330676293663) (lf 6124985642184786214924) (lf 53330676293663) (lf 53330676293663)) (lf 129207314800843) (lf 129207784521898) (lf 1116992772206690358)))) (node (node (node (node (lf 155659) (lf 128657088634964) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 7674539165976971395084) (lf 123708011454621) (lf 123708011454621)) (lf 6375989323) (lf 132507192074417)) (node (node (lf 95118293082253) (lf 123156845821992) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 7969849206241004863510) (lf 3154468903) (lf 3154468903)) (lf 122610110881991) (lf 3350935)) (node (node (lf 10537312403) (lf 126459139424358) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 7674638259462424887334) (lf 1581241) (lf 1581241)) (lf 14832803997) (lf 3440961)) (node (node (lf 1286173) (lf 128658163105888) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 130857454469230) (lf 1630279) (lf 1630279)) (lf 15638241477) (lf 105562176487435))) (node (node (node (lf 1597579) (lf 128657490919435) (lf 1597579) (lf 1597579)) (node (lf 1876131) (lf 972878683977744396) (lf 1876131) (lf 1876131)) (lf 1712209) (lf 679987)) (node (node (lf 1433745) (lf 125358956036136) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8191291199919214952470) (lf 1450033) (lf 1450033)) (lf 9076798001593970114710) (lf 3178773)) (node (node (lf 47832447049751) (lf 1026943872557383734) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 1044953871946547238) (lf 12953575607) (lf 12953575607)) (lf 123710025162959) (lf 3342673)) (node (node (lf 990879889489084564) (lf 7674476113383164837896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15637995717) (lf 1071984267951456326) (lf 15637995717) (lf 15637995717)) (lf 127008828350631) (lf 16107233320))) (node (node (node (lf 1155205) (lf 15705342091) (lf 1155205) (lf 1155205)) (node (lf 127005875298467) (lf 1044949472692011028) (lf 127005875298467) (lf 127005875298467)) (lf 5839151123) (lf 16712130775)) (node (node (lf 2214731785) (lf 131953610555446) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880016) (lf 127555698114586) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 16711885015) (lf 3391773)) (node (node (lf 10805764233) (lf 1080981572540874836) (lf 10805764233) (lf 10805764233)) (node (lf 141300197744817) (lf 7674737344151785357360) (lf 141300197744817) (lf 141300197744817)) (lf 1585320401054597152) (lf 3342687)) (node (node (lf 10805829783) (lf 972878683709308936) (lf 10805829783) (lf 10805829783)) (lf 15638143113) (lf 136905372803301) (lf 136350985674872))) (node (node (node (lf 1188959098322862084) (lf 819749700650844188) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234467) (lf 1044928582104989718) (lf 11611234467) (lf 11611234467)) (lf 1531272257522401300) (lf 2097372)) (node (node (lf 7674638256168252833928) (lf 1117009267364134996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 999900283084193824) (lf 135802102669479) (lf 135802102669479)) (lf 122610379350171) (lf 3195179)) (node (node (lf 972865490509791368) (lf 1080987070233313366) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161584323) (lf 999906881764573252) (lf 14161584323) (lf 14161584323)) (lf 9445746397715736690848) (lf 3408249)) (node (node (lf 53330676293649) (lf 7010429357724455305228) (lf 53330676293649) (lf 53330676293649)) (lf 1053962173398212746) (lf 1648378493358686254) (lf 981890277923356683)))) (node (node (node (node (lf 548883) (lf 981902375571374166) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 7674566187574735667212) (lf 123708011454609) (lf 123708011454609)) (lf 7449862223) (lf 141303419314353)) (node (node (lf 774698310208405636) (lf 125356539822120) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 7453367393773962166294) (lf 7449468967) (lf 7449468967)) (lf 122609976631495) (lf 3227913)) (node (node (lf 117108525670547) (lf 128658296897638) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819194011) (lf 855785095410728998) (lf 12819194011) (lf 12819194011)) (lf 6510338139) (lf 3162439)) (node (node (lf 10477894764999764770828) (lf 1080990369439334496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736550504854511622) (lf 7674737355146901635140) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13208400242012121219110) (lf 954848891969896476))) (node (node (node (lf 7158066364012550996100) (lf 125359359058016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1876101) (lf 8781541968785162420236) (lf 1876101) (lf 1876101)) (lf 16174948559) (lf 1859795)) (node (node (lf 1695883) (lf 1117015860944044072) (lf 1695883) (lf 1695883)) (node (lf 1369129474381430800) (lf 1044953870872805398) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 66526963769431) (lf 3162391)) (node (node (lf 10256777044239291965446) (lf 131956697645110) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 7969885246033140170794) (lf 12819292319) (lf 12819292319)) (lf 8265145767599913156766) (lf 3490133)) (node (node (lf 1302559) (lf 5903633718300100444168) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 8191327260602071187536) (lf 14027382921) (lf 14027382921)) (lf 135805189808295) (lf 105564659515403))) (node (node (node (lf 1613957) (lf 136354743771256) (lf 1613957) (lf 1613957)) (node (lf 1035927981061849222) (lf 6125039690877872898070) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916691) (lf 16577650871)) (node (node (lf 5436088337) (lf 1008911881190768704) (lf 5436088337) (lf 5436088337)) (node (lf 1515669) (lf 6494001599448057430048) (lf 1515669) (lf 1515669)) (lf 16711950553) (lf 3211553)) (node (node (lf 14563860617) (lf 1035953272848695380) (lf 14563860617) (lf 14563860617)) (node (lf 141300197630113) (lf 1044949474571059248) (lf 141300197630113) (lf 141300197630113)) (lf 123710025179297) (lf 3514795)) (node (node (lf 12819095707) (lf 8191210127429340741640) (lf 12819095707) (lf 12819095707)) (lf 1044953874094915720) (lf 1117024664621465828) (lf 963870384875814966))) (node (node (node (lf 1187977) (lf 128654404452380) (lf 1187977) (lf 1187977)) (node (lf 15772016811) (lf 855785094336987158) (lf 15772016811) (lf 15772016811)) (lf 990910679573217428) (lf 210014640521278)) (node (node (lf 1812127763) (lf 131955758039126) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 7453367399271520305184) (lf 135802505322647) (lf 135802505322647)) (lf 122610245001371) (lf 3178801)) (node (node (lf 1269787) (lf 1117018066275729494) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 127556637884486) (lf 15235342531) (lf 15235342531)) (lf 15504023779) (lf 3506553)) (node (node (lf 10625756967207516209168) (lf 7674512144379207122956) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 614469) (lf 132507192058063) (lf 125357210992651)))) (node (node (node (node (lf 1138821) (lf 125358687567883) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 8191102043237306908684) (lf 1368227) (lf 1368227)) (lf 16040730831) (lf 1153054011731804336)) (node (node (lf 385035) (lf 1116998268757737512) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 7969885235038023893014) (lf 12819243183) (lf 12819243183)) (lf 122609976533143) (lf 3195149)) (node (node (lf 14295408773) (lf 136355146727544) (lf 14295408773) (lf 14295408773)) (node (lf 1392794) (lf 936849888703545382) (lf 1392794) (lf 1392794)) (lf 6510338127) (lf 3293511)) (node (node (lf 88521223397525) (lf 1117019166726881382) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503777987) (lf 8781587035567761784900) (lf 15503777987) (lf 15503777987)) (lf 128108608643239) (lf 131951865421852))) (node (node (node (lf 4630585349) (lf 128657893941344) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 8781623033578455236620) (lf 30239724216359) (lf 30239724216359)) (lf 132506252353681) (lf 8121147495)) (node (node (lf 1433759) (lf 864791195556511798) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 7305676349792728727578) (lf 132504104607919) (lf 132504104607919)) (lf 14564384981) (lf 3293463)) (node (node (lf 14429642899) (lf 1026940574693539904) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028272) (lf 1044953872214982698) (lf 175926223028272) (lf 175926223028272)) (lf 1004422578034032798) (lf 3277145)) (node (node (lf 6375612447) (lf 828750301493461000) (lf 6375612447) (lf 6375612447)) (node (lf 14564335813) (lf 1071984268622544976) (lf 14564335813) (lf 14564335813)) (lf 9076843046387410583718) (lf 119858310889483))) (node (node (node (lf 319495) (lf 1117019160485757030) (lf 319495) (lf 319495)) (node (lf 162730942472230) (lf 7969714098252183502870) (lf 162730942472230) (lf 162730942472230)) (lf 14698569923) (lf 206716307161176)) (node (node (lf 11879456909) (lf 131954281644096) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 1044926383752790048) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1794139) (lf 3162407)) (node (node (lf 14563942549) (lf 1080990368634028116) (lf 14563942549) (lf 14563942549)) (node (lf 1153027620231053472) (lf 909831590682116158) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 123709890961569) (lf 3285391)) (node (node (lf 14966841503) (lf 1044953869933281288) (lf 14966841503) (lf 14966841503)) (lf 6107553867) (lf 129207851638955) (lf 125356539822087))) (node (node (node (lf 352267) (lf 1026938373254332444) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 972878684648833046) (lf 11611234445) (lf 11611234445)) (lf 1761367) (lf 17248952545)) (node (node (lf 10403111059) (lf 128657491591258) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685179542) (lf 7674755349754201849888) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 999920078253801626) (lf 3359031)) (node (node (lf 87421711769747) (lf 8486511200076538052698) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 972891881070067792) (lf 1613893) (lf 1613893)) (lf 15772475619) (lf 3416479)) (node (node (lf 12953329823) (lf 8781316788803793485836) (lf 12953329823) (lf 12953329823)) (lf 663565) (lf 1080995317913796814) (lf 131954281340992))))) (node (node (node (node (node (lf 155653) (lf 125358553751636) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 8191029985643268849676) (lf 15100813469) (lf 15100813469)) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 1663115) (lf 131956697432092) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 7305766419586253045782) (lf 3288719399) (lf 3288719399)) (lf 52232641372183) (lf 3195139)) (node (node (lf 46731190509587) (lf 128657894244448) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 828759099599880230) (lf 12953526455) (lf 12953526455)) (lf 14832853149) (lf 3350935)) (node (node (lf 10671579283) (lf 131957100593242) (lf 10671579283) (lf 10671579283)) (node (lf 14295801989) (lf 1071975470918910040) (lf 14295801989) (lf 14295801989)) (lf 8634112179769926238370) (lf 3506559))) (node (node (node (lf 1597575) (lf 1008926169741606923) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 7674638245168773726220) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 974931)) (node (node (lf 1187979) (lf 1117009263874179112) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8191264178321450680342) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061571222) (lf 3260687)) (node (node (lf 1237015) (lf 8265105215404137693238) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 7305766428382346068006) (lf 4228309039) (lf 4228309039)) (lf 123710025195735) (lf 3244369)) (node (node (lf 121506572230797) (lf 5460866824533992112136) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 1044949476047454278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 135805324288167) (lf 117656804573224))) (node (node (node (lf 10000343173) (lf 126459138850827) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1044931880505704468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5704933443) (lf 974903)) (node (node (lf 1140957193) (lf 125356540788790) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 7969786158045244817434) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101272279) (lf 3293467)) (node (node (lf 10805764245) (lf 1117018064799334464) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 999900284157935664) (lf 106115691389089) (lf 106115691389089)) (lf 53332287299617) (lf 3162463)) (node (node (lf 6375596055) (lf 855785093397463048) (lf 6375596055) (lf 6375596055)) (lf 15637979273) (lf 136905372803303) (lf 15704883339))) (node (node (node (lf 1630343) (lf 136355549077624) (lf 1630343) (lf 1630343)) (node (lf 163830319898634) (lf 7010510428015306260502) (lf 163830319898634) (lf 163830319898634)) (lf 1531272257522516036) (lf 1121531562716496056)) (node (node (lf 11879587985) (lf 1035944474071318612) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 891813892027105312) (lf 105015777091735) (lf 105015777091735)) (lf 1558295504352788506) (lf 3326247)) (node (node (lf 14564139169) (lf 1026943874704867414) (lf 14564139169) (lf 14564139169)) (node (lf 5033746499) (lf 1071961177267748926) (lf 5033746499) (lf 5033746499)) (lf 9445746397716005191888) (lf 3473779)) (node (node (lf 35736342732817) (lf 6272559594774731063308) (lf 35736342732817) (lf 35736342732817)) (lf 129207314768067) (lf 1071985919098699946) (lf 1116992771199516683)))) (node (node (node (node (lf 286731) (lf 128657088217099) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 8781343810401557757964) (lf 12953329809) (lf 12953329809)) (lf 7449731147) (lf 141303419363537)) (node (node (lf 95118293049477) (lf 15302230056) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 8191210135125922136086) (lf 4228243499) (lf 4228243499)) (lf 135804653084887) (lf 3514795)) (node (node (lf 1220755) (lf 15705342124) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 7969786164642314584102) (lf 16711688377) (lf 16711688377)) (lf 1008927827197329564) (lf 3506497)) (node (node (lf 18143888236565) (lf 131956697989216) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027664488512300269574) (lf 1044943977952362558) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 127558718603460) (lf 94568469200907))) (node (node (node (lf 1335443) (lf 1117012563415990362) (lf 1335443) (lf 1335443)) (node (lf 1417349) (lf 999900281742016524) (lf 1417349) (lf 1417349)) (lf 6510223377) (lf 1666396739890462770)) (node (node (lf 1695889) (lf 1035947767908483112) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 1044949472826228758) (lf 35737416622121) (lf 35737416622121)) (lf 1777753) (lf 3195157)) (node (node (lf 10256632915856606773254) (lf 8486511180285328752694) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575599) (lf 127555698245674) (lf 12953575599) (lf 12953575599)) (lf 123710025162911) (lf 3375445)) (node (node (lf 990879889489084556) (lf 8190984947447971807240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277897) (lf 8191291228506517274698) (lf 13356277897) (lf 13356277897)) (lf 135805726941383) (lf 136348502523944))) (node (node (node (lf 13221601413) (lf 16107995143) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 5903651740395191353366) (lf 127005875364007) (lf 127005875364007)) (lf 14430150867) (lf 16712130743)) (node (node (lf 3288473609) (lf 1116992774689718326) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863632) (lf 8781532969282489057306) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15101272277) (lf 3440925)) (node (node (lf 12416458903) (lf 1026943874570649684) (lf 12416458903) (lf 12416458903)) (node (lf 141300197744801) (lf 7969885249331675054128) (lf 141300197744801) (lf 141300197744801)) (lf 123710025212113) (lf 3408225)) (node (node (lf 12819112095) (lf 999900281473581064) (lf 12819112095) (lf 12819112095)) (lf 1044953874766020804) (lf 16175145189) (lf 136350985551883))) (node (node (node (lf 9740061023700435124228) (lf 981879287236476956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 828759098526138390) (lf 129204227498147) (lf 129204227498147)) (lf 117112149942421) (lf 7449862207)) (node (node (lf 1204243) (lf 981902378054402134) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 127555698163744) (lf 135802102669463) (lf 135802102669463)) (lf 121510733373595) (lf 3244331)) (node (node (lf 972878684649324680) (lf 1035953272982913110) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235326147) (lf 127556503666756) (lf 15235326147) (lf 15235326147)) (lf 9445746396616225063072) (lf 3424633)) (node (node (lf 10625612834976808796176) (lf 7231790286609372577804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8634058124478159274122) (lf 132507192090855) (lf 1008911878707740736)))) (node (node (node (node (lf 548899) (lf 1008923973335646294) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 8781370831999322030092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14027448523) (lf 132506789224625)) (node (node (lf 774704907278172292) (lf 963875879145439272) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449600047) (lf 7674728322658879438870) (lf 7449600047) (lf 7449600047)) (lf 122609976631447) (lf 3260681)) (node (node (lf 1286293) (lf 131956831780966) (lf 1286293) (lf 1286293)) (node (lf 1556650) (lf 882806693175001126) (lf 1556650) (lf 1556650)) (lf 53332690001999) (lf 3211591)) (node (node (lf 1279039888305635340) (lf 1117024664016584800) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217821735768159698950) (lf 8781541999571487998020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13208400238163494748198) (lf 963856091224653852))) (node (node (node (lf 1089541) (lf 125359358738443) (lf 1089541) (lf 1089541)) (node (lf 125355869618308) (lf 7969930265536739541004) (lf 125355869618308) (lf 125355869618308)) (lf 16175079633) (lf 16510632146)) (node (node (lf 1302663) (lf 126459138850856) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1071984264730230806) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 66526963769429) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 1117018064128245814) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 1044943976610185258) (lf 864796144030826654) (lf 864796144030826654)) (lf 1008928926708973726) (lf 3359063)) (node (node (lf 2214846491) (lf 6493929528659879837704) (lf 2214846491) (lf 2214846491)) (node (lf 15638143175) (lf 1044953874765119568) (lf 15638143175) (lf 15638143175)) (lf 9076870068535266394310) (lf 116559776374868))) (node (node (node (lf 1105927) (lf 136354743648267) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 828750302432985110) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14698602707) (lf 2039929)) (node (node (lf 5436219409) (lf 125357211877440) (lf 5436219409) (lf 5436219409)) (node (lf 1507476) (lf 828753601639006240) (lf 1507476) (lf 1507476)) (lf 1843417) (lf 3244321)) (node (node (lf 14564139159) (lf 128658163007572) (lf 14564139159) (lf 14564139159)) (node (lf 869299194036617376) (lf 1044953872617635888) (lf 869299194036617376) (lf 869299194036617376)) (lf 141302345490641) (lf 3457383)) (node (node (lf 14966579355) (lf 7453367386077380771848) (lf 14966579355) (lf 14966579355)) (lf 1044953874766020744) (lf 131407411962059) (lf 981884783385329718))) (node (node (node (lf 1138699) (lf 131952939335708) (lf 1138699) (lf 1138699)) (node (lf 15771984035) (lf 882806692101259286) (lf 15771984035) (lf 15771984035)) (lf 972894631594852500) (lf 17249018097)) (node (node (lf 10134659219) (lf 1117010366875762774) (lf 10134659219) (lf 10134659219)) (node (lf 855785096552431766) (lf 7674728328156437577760) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410684874907) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 131957100560470) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 972888582535184458) (lf 14161633475) (lf 14161633475)) (lf 15772459235) (lf 3539321)) (node (node (lf 10805829789) (lf 7969660049559096819724) (lf 10805829789) (lf 10805829789)) (lf 5033730061) (lf 132507192058031) (lf 1035933476472012864)))) (node (node (node (node (lf 1204357) (lf 1035945571099918422) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1044926382410612748) (lf 1400995) (lf 1400995)) (lf 13893198023) (lf 1085498367650955440)) (node (node (lf 385055) (lf 963886874261880872) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 8191246163922941165590) (lf 16040468655) (lf 16040468655)) (lf 135804653068439) (lf 3293453)) (node (node (lf 1745045) (lf 136355549380728) (lf 1745045) (lf 1745045)) (node (lf 1564735) (lf 972878685722574886) (lf 1564735) (lf 1564735)) (lf 6510338079) (lf 3342663)) (node (node (lf 88521223397517) (lf 16108044516) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430101703) (lf 8191327254005001420868) (lf 14430101703) (lf 14430101703)) (lf 135805726957799) (lf 1116978478555529244))) (node (node (node (lf 1409392645) (lf 128657893621771) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 6494001592850987663380) (lf 56628003282983) (lf 56628003282983)) (lf 1080987069898670224) (lf 8121147479)) (node (node (lf 1695903) (lf 954863188104085558) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 7674611231267590848538) (lf 106114751766673) (lf 106114751766673)) (lf 136903762043093) (lf 3326231)) (node (node (lf 12282224791) (lf 1026943873228472384) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028256) (lf 855785096081817648) (lf 175926223028256) (lf 175926223028256)) (lf 1843297) (lf 3359067)) (node (node (lf 2080595991) (lf 1044923083607244808) (lf 2080595991) (lf 2080595991)) (lf 15638077637) (lf 9076870068535266164902) (lf 123156845821963))) (node (node (node (lf 581639) (lf 16108044295) (lf 581639) (lf 581639)) (node (lf 162730472685576) (lf 8191075027137100775446) (lf 162730472685576) (lf 162730472685576)) (lf 14698569875) (lf 25233924184)) (node (node (lf 14026940557) (lf 1116998272247857216) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 828759099197227040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 52232909840411) (lf 3211559)) (node (node (lf 12416360585) (lf 131957100544084) (lf 12416360585) (lf 12416360585)) (node (lf 1153027619828400288) (lf 936853188446388286) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 123709890896033) (lf 3309935)) (node (node (lf 1318945) (lf 5534689831825006821388) (lf 1318945) (lf 1318945)) (lf 6107521091) (lf 130857656139978) (lf 125356540485686))) (node (node (node (lf 614411) (lf 1026940572277620764) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 999900282413105174) (lf 11879686285) (lf 11879686285)) (lf 52232775721031) (lf 17248952513)) (node (node (lf 14161207443) (lf 131956026474586) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 8191291205416773091360) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 990912328639266970) (lf 3408183)) (node (node (lf 10671595675) (lf 1035953273251348570) (lf 10671595675) (lf 10671595675)) (node (lf 14295802051) (lf 999913478834339920) (lf 14295802051) (lf 14295802051)) (lf 15504007363) (lf 3359103)) (node (node (lf 15100813471) (lf 828744804203675660) (lf 15100813471) (lf 15100813471)) (lf 565261) (lf 1080995317913796782) (lf 1116998269764829248))))) (node (node (node (node (node (lf 286725) (lf 125358553333771) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 7305604284502109274124) (lf 106113677893777) (lf 106113677893777)) (lf 7449747535) (lf 141303419363561)) (node (node (lf 1946263557) (lf 1117018062383415324) (lf 1946263557) (lf 1946263557)) (node (lf 4228259887) (lf 7453340372176197894166) (lf 4228259887) (lf 4228259887)) (lf 65426780905495) (lf 3285391)) (node (node (lf 46731190509573) (lf 131956429127776) (lf 46731190509573) (lf 46731190509573)) (node (lf 136902151184567) (lf 7231916401692590342182) (lf 136902151184567) (lf 136902151184567)) (lf 15101305045) (lf 3375425)) (node (node (lf 14698111123) (lf 1117024663613931610) (lf 14698111123) (lf 14698111123)) (node (lf 15369543813) (lf 127558248497246) (lf 15369543813) (lf 15369543813)) (lf 15638241507) (lf 3539327))) (node (node (node (lf 1204363) (lf 125358956036107) (lf 1204363) (lf 1204363)) (node (lf 1417379) (lf 8191147079233580695564) (lf 1417379) (lf 1417379)) (lf 16040845519) (lf 974899)) (node (node (lf 1187975) (lf 1008923970718318632) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1044946174291296278) (lf 16040452263) (lf 16040452263)) (lf 9076770979996205891734) (lf 3293455)) (node (node (lf 30238650327059) (lf 1080981570527608886) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 8191210143922015158310) (lf 4228309023) (lf 4228309023)) (lf 123710025195727) (lf 3260753)) (node (node (lf 88521223348365) (lf 7231754255613330292744) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382981) (lf 8781587036667273412678) (lf 14027382981) (lf 14027382981)) (lf 128108608413863) (lf 123154362794024))) (node (node (node (lf 1122437) (lf 15705341959) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952419553286) (lf 1044939577087213588) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5704933395) (lf 7986667575)) (node (node (lf 2214731789) (lf 1035927981396901942) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 855785094605422618) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 16711885015) (lf 3326235)) (node (node (lf 10134659209) (lf 1026938377012428884) (lf 10134659209) (lf 10134659209)) (node (lf 141300197744825) (lf 127555698294832) (lf 141300197744825) (lf 141300197744825)) (lf 1585320401457315920) (lf 3244383)) (node (node (lf 6375858207) (lf 891813890416492552) (lf 6375858207) (lf 6375858207)) (lf 15638143185) (lf 16175145191) (lf 16107536519))) (node (node (node (lf 1122313) (lf 136355548954635) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 7010528442413815775254) (lf 11745468587) (lf 11745468587)) (lf 1531272257522515988) (lf 1153058409375531192)) (node (node (lf 14027071633) (lf 128657088938068) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 936849888300892192) (lf 135802505339063) (lf 135802505339063)) (lf 12765570287405265141786) (lf 3457321)) (node (node (lf 14564139145) (lf 8486511197877514797142) (lf 14564139145) (lf 14564139145)) (node (lf 13356277955) (lf 909834889216999492) (lf 13356277955) (lf 13356277955)) (lf 8302034753247350751392) (lf 3252619)) (node (node (lf 53328528777233) (lf 6493920523659648335884) (lf 53328528777233) (lf 53328528777233)) (lf 981897982089117834) (lf 1957999) (lf 954868683179196480)))) (node (node (node (node (lf 548875) (lf 131955623518292) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 7231844329804901122060) (lf 15100813457) (lf 15100813457)) (lf 6375989319) (lf 132507191877809)) (node (node (lf 6346382602072256233604) (lf 16107536424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1044939577221431318) (lf 7449468971) (lf 7449468971)) (lf 122610110881943) (lf 3178761)) (node (node (lf 14295408787) (lf 16107995308) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 8191147093527231856678) (lf 2039993) (lf 2039993)) (lf 1826911) (lf 3522881)) (node (node (lf 18143888236557) (lf 1117018066946818144) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 1044949475510583358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1892455) (lf 819740903148535836))) (node (node (node (lf 1597587) (lf 1117012562409111563) (lf 1597587) (lf 1597587)) (node (lf 1876141) (lf 127555697999884) (lf 1876141) (lf 1876141)) (lf 1513262256791076880) (lf 2023651)) (node (node (lf 1302667) (lf 125359358738472) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 8781587010278994346006) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 53332287348821) (lf 3227925)) (node (node (lf 10256777031044682629126) (lf 1035953270835429430) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575583) (lf 7305793452179133595690) (lf 12953575583) (lf 12953575583)) (lf 122610245099679) (lf 3391829)) (node (node (lf 990878240020267148) (lf 1044912088490803208) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564335815) (lf 8781587038866296668234) (lf 14564335815) (lf 14564335815)) (lf 135805726941351) (lf 100067101294603))) (node (node (node (lf 1220741) (lf 16107995271) (lf 1220741) (lf 1220741)) (node (lf 819750800901554310) (lf 828747003898052630) (lf 819750800901554310) (lf 819750800901554310)) (lf 14698586323) (lf 16577781975)) (node (node (lf 5435957257) (lf 954868685662224448) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 7453376403172240179226) (lf 3691405347) (lf 3691405347)) (lf 15101272277) (lf 3522845)) (node (node (lf 14563942551) (lf 1053965472334872660) (lf 14563942551) (lf 14563942551)) (node (lf 106115288670369) (lf 1044943977012838448) (lf 106115288670369) (lf 106115288670369)) (lf 123710025212065) (lf 3440993)) (node (node (lf 14966595743) (lf 127555697967112) (lf 14966595743) (lf 14966595743)) (lf 972891882010476680) (lf 16712016101) (lf 864791193073483830))) (node (node (node (lf 1188972292932182022) (lf 125355869569052) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 15772000427) (lf 7674638250666331865110) (lf 15772000427) (lf 15772000427)) (lf 121510330671253) (lf 210014640652382)) (node (node (lf 1543675923) (lf 125358688272470) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1071957877122252832) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066955) (lf 3309867)) (node (node (lf 972878685320429704) (lf 128658163023958) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13624729795) (lf 972886383511928902) (lf 13624729795) (lf 13624729795)) (lf 1859683) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 7305577262904345001996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436432453) (lf 132507192090831) (lf 1008911876090232843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923970718318603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 828753600296828940) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 141303419117745)) (node (node (lf 253969) (lf 1008911876090232872) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 7969876227838769135638) (lf 11879702699) (lf 11879702699)) (lf 118211661586583) (lf 3293449)) (node (node (lf 14295474325) (lf 1117019162968784998) (lf 14295474325) (lf 14295474325)) (node (lf 1556634) (lf 891813892429758502) (lf 1556634) (lf 1556634)) (lf 6510338135) (lf 3227975)) (node (node (lf 1279038238836817932) (lf 128658297356390) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893165251) (lf 7969903274725300846660) (lf 13893165251) (lf 13893165251)) (lf 131407277777123) (lf 125354794778635))) (node (node (node (lf 872488965) (lf 125359359090784) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8191291194421656813580) (lf 1368103) (lf 1368103)) (lf 15101206673) (lf 2023543)) (node (node (lf 1433735) (lf 15705341992) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 7010483408616565243930) (lf 106114751783085) (lf 106114751783085)) (lf 1549291054346977364) (lf 3227927)) (node (node (lf 10671546515) (lf 1026937276158607424) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 7969930282029413957674) (lf 1581121) (lf 1581121)) (lf 1008928926708908190) (lf 3424599)) (node (node (lf 2214846487) (lf 828744803935240200) (lf 2214846487) (lf 2214846487)) (node (lf 14564253833) (lf 8781623070961850581072) (lf 14564253833) (lf 14564253833)) (lf 9076870068535266394278) (lf 116559775957003))) (node (node (node (lf 73735) (lf 136354743804024) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 7010483406417541988374) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430134467) (lf 206716307161176)) (node (node (lf 9731940489) (lf 1035933478955040832) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 7305658338692754096160) (lf 1499191) (lf 1499191)) (lf 16711950553) (lf 3277089)) (node (node (lf 10805747849) (lf 131956697890900) (lf 10805747849) (lf 10805747849)) (node (lf 1153027620231119024) (lf 882809992917844030) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 123710025113761) (lf 3162479)) (node (node (lf 12819095703) (lf 7674728314962298044424) (lf 12819095703) (lf 12819095703)) (lf 1044953874766004360) (lf 131407411962027) (lf 1008906381149601846))) (node (node (node (lf 106507) (lf 1116987276057837596) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 891813891356016662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 990909030104334484) (lf 17249018081)) (node (node (lf 10403094675) (lf 1008926174841929818) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287311014) (lf 8781532972581023940640) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 999920078253867210) (lf 3244337)) (node (node (lf 10404368998033204142090) (lf 1117024663345496150) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235375299) (lf 999910180299456586) (lf 15235375299) (lf 15235375299)) (lf 15369789635) (lf 3187075)) (node (node (lf 106113677910173) (lf 8191020978444014092300) (lf 106113677910173) (lf 106113677910173)) (lf 614413) (lf 131407411994831) (lf 128655746457664)))) (node (node (node (node (lf 1597573) (lf 128657222451211) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 7305676342096147333132) (lf 1859747) (lf 1859747)) (lf 14966972619) (lf 1153054011731607728)) (node (node (lf 647199) (lf 1008922871206674472) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1044943975268007958) (lf 11745452199) (lf 11745452199)) (lf 135804116066455) (lf 3162383)) (node (node (lf 10537312389) (lf 7896071254737473241142) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211759) (lf 999900283486847014) (lf 35738356211759) (lf 35738356211759)) (lf 6376087639) (lf 3195211)) (node (node (lf 121506840682651) (lf 136355147186296) (lf 121506840682651) (lf 121506840682651)) (node (lf 15503843527) (lf 8781623064364780814404) (lf 15503843527) (lf 15503843527)) (lf 131407277777095) (lf 100064618266664))) (node (node (node (lf 4630618117) (lf 131956428824672) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 828753600833699860) (lf 56628540153895) (lf 56628540153895)) (lf 1728595) (lf 8121147447)) (node (node (lf 1695919) (lf 963870387358842934) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 7969759136447480545306) (lf 132504104607917) (lf 132504104607917)) (lf 14564384981) (lf 3195163)) (node (node (lf 14429905047) (lf 1035953271506518080) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047604256) (lf 891813893100847152) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 53332690018385) (lf 3391835)) (node (node (lf 4228112411) (lf 6494001586253917896712) (lf 4228112411) (lf 4228112411)) (lf 14027366537) (lf 9076870067985174806694) (lf 15302230027))) (node (node (node (lf 1122439) (lf 16108044299) (lf 1122439) (lf 1122439)) (node (lf 162730942472200) (lf 1044923084546768918) (lf 162730942472200) (lf 162730942472200)) (lf 8043744303020015894674) (lf 1153058410315186392)) (node (node (lf 10805715081) (lf 981901278542774356) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 7305703374689027883040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1558297154224275530) (lf 3227943)) (node (node (lf 14563844233) (lf 1117024663211278420) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 972881985465417790) (lf 1597507) (lf 1597507)) (lf 123709622460577) (lf 3342703)) (node (node (lf 35736342749213) (lf 5682263784414951669772) (lf 35736342749213) (lf 35736342749213)) (lf 12175256455500754599946) (lf 130857656139946) (lf 1035927978913873974))) (node (node (node (lf 1155211) (lf 1026943870812553244) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 127555698081814) (lf 96768634470540) (lf 96768634470540)) (lf 52232775720983) (lf 17248821441)) (node (node (lf 14161240211) (lf 1117012565899018330) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 8781587015776552484896) (lf 12953526455) (lf 12953526455)) (lf 999919527894007962) (lf 3424567)) (node (node (lf 10537361555) (lf 128658163056730) (lf 10537361555) (lf 10537361555)) (node (lf 15369543875) (lf 127557308973136) (lf 15369543875) (lf 15369543875)) (lf 15504007331) (lf 3383707)) (node (node (lf 123708011454623) (lf 7231799293808627335180) (lf 123708011454623) (lf 123708011454623)) (lf 1695823) (lf 8855513644349823500462) (lf 1116998268757737483))))))
set_option maxRecDepth 524288 in
private def p25196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e388870e8d9f1c4436747518ea61d42399c7530e651d2e3b087548e0b1c143af47498e0a1d2a395c7050e551cee3a4875c8daf1d6c39d46858eb61b5a00bc779002d18b63b2862c802f1a1400b4c3580b630d2677c0f318a301646284c8780c6321a112c0830449301633a8c0487cf02141f3409580fe0252049c07f0125093e031824e87d302141f4425780c6095a129c06304a50946031825084ab018c12a4277810609da0a1c0610285024603f8090811f01fc0474bc181022f020c4c081031133b636a81ec99d716040194ce98d0219aa32fc4c70c96197a62fc28701a2317a673c0ab0c0532560df805b05b232521d2c0650749339629b853919c7115427e47038e921c0a670c14705a91c86382872099bf00bc1c44cdd8396030209cc1390201336e10d823499b30e8425346a585461812051c6a50145335e0748417018133560748cd388320302358c75b0d61334603d8c58999f1c4c347468980ae01f43448cb8999b1afc38a4ccb88f614ea664cc8b03e1331e1b283de8db71b6c0514c35851630d2662c0e90d3d330e38a871f8ef21c7a34fc083052e0302036c05701461a7c3bb868f00da001c61b42c18582030262dc05719851c5e0518c5b025d1a8e051869f0d461ddc3b3868f0e2e330e035800907190fb604283ec97af2f5c2174cc180c60a640604cbd837e01e465e4cb580ae32d265fc53d085d1b8e16c86e2997b03cc65dc2d918b132e6200805706ca0e3a65bc057071d32d6004806a8d531aa40514cb380ae04ba658c54317a932be3498724995b1a7c0514c37986e09123b1c77b0ec618b2655c615059532a634986f6994f30c40374ca58196096414286e299470c0417c4c5f86720ad261fc543085d1b8e02b8c5f0e921b8c1218011000e30fa62fc0570d2e1aec62f46db8db6091a650c615059131160518c4503e1327e35b86c0989b005c0518c4d0d091bbe3a486ee993b0a743024c9b8c162f6238ec7050e391a8635080a297ab028c2178bd50d3d32666448340992f0dfc5e646c384361b0a64ac0f30259324e224851109c130b60318c2c84c701ec1314c919902096c647c6e70ee1323618082d499171adc36a469d8dde1d2434e4c5580fe036c13e8c5499131db43854c878532093a373c7610dcd321618582d48d1b1a343994c2d853230b2641cbff0a91320631c865898ff1e0439fc77b0e7d1db63b7876c8d4f1a9c0514c7d82060b5239cc7390ea61e12397c77b0e5d31ee08a82d498f30c2c1ac477f8c86145c339477d8efe1df46114c778836030263ac4270a6d31ce02d86a50dc2028c2f482488dd31ddc3744c718aa2129a637c2190b22092236fc7670dbd319636a86938ece1a4a62cc0590146316c09a43eb810a0faa34dc7790d3530ce61982b098ab012c04746eb8ef21baa36dcc590dbd1a2e02d8c648d131c74051868b0d511a0e36d86e30d061a24347871b18a931b635180a298ab31540364c6b81460e3c3518c698ece1c5a633c6e30e921c6a632c2190489318e1b2848507293186079868698bf01a4002812c98af315c0514c5d810a105406046878d0e028a35bc7670d6d316e35b8c598ece1a8a343c6870d49315e35382b30df31a2437c4c5580120e3a359c7770d65314e0348c31814630c434746c3854a018c171824e8d731d6c36146878d0e1ae40964c3b98761b6a628c1bd0259313e3bb86da8d7f1de435f47138eee1c4a626c7790d41312e36881ee989307b4623c0a3188b30c43684c4381520b12620c6b90eb61b8261fc12d00d230f63598c3b8eee1a3a356c7790d5930e634486e2986f1b8c05186890d4d30d610c82429867028c3798c318eee1a7a617c063054a30b610d824e9857018c152821b04a12f1e31c8671178e195a5e4c6391791088e11186349853172432f468d8d1a1dca613c13f05f5309608a816a984718e43394c218c9a0c0c33143078c9a19e41838662983f04fc2534c1d97d200ca60dc21d009608d260cc6450ce5305e08a8c0e8df71dfc37d4c15817e14e2609c1db066930460818c0f861e0b52606c44d097e142c08b847298170c2c604c11d05a9132e32584cb0cf20c3433147318ede1cc2603c04f04691cf63bf873c980b174432f47358efe1cd2601c2c3057603022c2c02d005e1612112c225054609da600c6570a8e2ffe3b6876f0e9d2ff6322832305b92fee10e831a97f30c5c18d8083043a0a8413b4bf78936124c08044a986de12a25fac6770ccd2fce05480ad0a6d000600480050002100c240838d025e2fc638c8bef8eb61ae22ccc5990b4618d25f6c1cf0a6d2fae05980b900652fa610f863497cf1864310829d17cb109c0604be38c5e18cc2524be1839e14ca5efc6790ccd0db6324866486d70dac1b686348e8b1ddc3a24bdd814e02d410a4bdb817608525ecc0e5069e0b2a5ebc71317ab1ddc3914bd3821a089c0194bcf853a180a254c085083a0f9a251c4a90c62128a2b1c5630aba19aa2aac5550a9a19aa29ac08506d22f3a298c535017a14c25e8c1cf0aae106429b4bcf882a0f9a5e6c233045600ca5e5c63103a2074c17c4431886210dc0604bc98cb219c45e3c769178b1dfc3be4bc38cee0c2426b8662978303fc0c449518c6618c42dd85b5054e093a4a5c94b12a212c44b5494b896612d44a5465b8c7e196a5dfc45108a600ca5dec44909bd) (q (ReplayFast.packedGroup 6 0x38de031806105f538d62b985ba9c671a5438c8c5a9c6317642ed85b49a7f06e469f4e2f987a04ca716c2850ef51a0e34182449c570a4c1224ae18b4e375a56dcae104b22b6a714c0ad01561812713c36907cd389614480c918d9388e111824e9c4313740bc4e1f837a03cc09a4e1d80b207143534e1b86ee18d270cc4f30951385e1458248892f03f424b81429c2b070c09a4e1384321bc613186f11c231c142f547318e621c2a707c6351c1b10842ea837707d1382e031825100520302704c6530c69381e0e68db49bf715cc6fd4e0586fe0e1c0194cdf803a337a701c04d0129380611f8b209bff192433c86609a4f349c0344dfd8e6a12226fdc5c30b192a562638de094070214040850509f527fe54a8a0307de27fa54ac3f107ea2a526fcc029049d130e2618de09bef08441ae4df584220d626f9c5e70ce11f1604280830f8937c66b085488f8b1f0467f87c49bdf13342384ded80fe020c15f827e8973193c66c43dd8a0e12e46bf43db87b60f746264de3816602bc04280811bc614e427d4deb8886119a2cbc5970c6937a668585e09bcf1ccc3b9865a9bcb144c2704de3810a0204671468d8d1a119a6f0c64b0cc5377e05880a50591377614f822104a1376e14c8dd69bb301ec14186a69baf086c1284dd58a7202a421e4cc388120d941ca8cc307bd374e2a985389ba303941a782c49b9f10341b28591072937362c883929b9703cc38b4dc980fa102c3a94dc78522071c6364dc581ca07340604dc38c2a0d3c1634dc181ca073c060477d8efa1da2313c0610c4d359622a8d649b7f36d40608081063536f61f883ef13d936ee579838c9b7331fc27045e587ce1792313c06509450b8607380d913e50b6e16d862705c136de2d882569b6b020c15080c09b6703bc07989de8e2f016438b4db180a600ca6d7c57d1b5b194431a42cd83a203ec0a142c7859a02ac1634dab86560c526d4c427179d369e2578b5e9b4b2f143374bf589ae2fd26d1c23f1625368622084af08cd367e2208d9e8f0b1d443c24d9f895e1dfc23387310f053676283866a982301e403b8c109b371d0c3678c119822065a6ccc2a10669365e21386029b2b19d43354d938cee19aa6c8c5130a91363e281844f08e521163b58c808f871f0c4224d8d84de362e0c1831a89cf147c2734d898b9a16326c3c183035d1f0e11787c29b0b194c17c4d838cf610d42b64d8186460b7a6bfc44d08e535f6329813f05f135ee3b68c809af309bc18d4d778eda19626b5cd6b08cd35d633d866a9ae715d42ee4d7183060c5a6b7c51309c535b66aa874e9ad71ccc3b986569ad30c7418b4d678a0a35960c184f89ac719f43354d618e9a1d3c397876d08ce189432b4d5f8af215dc01942c185720b02644cc89067907e610481f90181357613785de9ab709bc18a4d59843a09da6abc07900ee06560f481949927324c3a08d558eda195a6a9c419087603026a8c67f0cd5353e22184e49a9b016c38d8c69187231b400682448c5b01fc06c80c08b27164c3a5862c9a9701340484d1781ce345a6a4c38f199e01a26a3c4230392124c5e084f1041214ca6a2c1cf01ce334a6a1c059090a1d7c5f881349a8306440444d3f850e0ce41944d3d8af6177269dc28706721a9c38183289a7314240d84d3780760e3c579cccf00d5284650883f915e534d614d834319552f062788bc08ad713542b3c56b0cd2159a681c0891a0607ba699cbdf17ea0852698c1c305b204b2697c58b07120f0428184729a5b050c24781708d3b0a2c10c869c986f0a2c10c82d9186d33ae0ed85388b5b160c67545a98b5216b431a4d2b80fe06ba694c50b0cd50dce1b983710c69349e61d8244997b012465e4d25853603941a482c49a1b036c6864cab81d232aa691c423074907b60c781ec9a4310143a94cd78516335a670c15119c1347e2ba858c9a3b0a741624d1b853a182c1644cdd80c2337268cc0430121345e2ab82149a1b012c6864d1580920242689c2d70669344619780c09a1f0a6c0ed8cd49a1b09f40494be583b62f92685c6030c0215ec2f14d0986c20e32683c5ef0181341607a81429a071a6c3694d01884e33d25f2c2a917c933fe2ba85e298cb15140378c6503dd1aae09686ab021133f62a281ee99f704bc620824899f32fa411a4c8b8a8211fc0f78c8b025d1aae35986aa99ef121409a4c4b8ea6312a67ac2a90c0533ce0978c9f02e933c61b383a499af086465b4cc788f6163c1d24cbd834e03640484cb78dd2098a659c361071d32b621a8620994b03640494c738d2601ba637c0dd0125318e37782628d3b022434e8262987f0aa419a4c37986a1b745e9c6eb04c51dee02d8c368db7016c36d4779852631ca344c4090d111a0e02e86828eef04645e9476f880a30fa3b3c07d198d1d961488cbc8ec30174637475f8816318a3aec06519ad1d6e0db8cb28eaf06dc6524755880632da034c05700d101ae02b806a80df015c037424380b6090a0bac07902e905e603c8178872301741c8438f80ba0e3a044c07701110e3602e838c872b01741ca439380ba0e4a0bbc07902ed092602d8248848b016c122424780b6091a09ac059026904be02c812e82630164098413380b204ca096c05902590f7e03e83de84cb01ec13247378ede1cda37fc76f0dfd1b2e3bd86ca8d5f1d9c35747538eee32b2388c7770ead) (ReplayFast.packedGroup 6 0x1ab438a4f7b88ae2f327bcc30305a919be32185170cdd0c4626c831117bd3dde702858c9b330c6c6cc83169eeb107c1f44f738ae63daa7b8c2a7049d3dbe1d083d49edb08747ae4f6b87423c627b4c26106353d9e0b981a8994b06ac65281ae9cbf04fc72f4f658ae636b26f2c4431bc93d8e2bc85771ec516fe32785370926109c2df4d2b810200a47a7445187061142229c41f1eb51146285812305aa11e423b8d2b08a2114c1198bcd02ca029c04981b08633020404183189ec700cc0bf8f4e9ec302b42994d2b810234aa48fc63f0c7a247a7afc0bf015a0b227aec29704ed3d6e1b483e898c301646304f598a16045c2688478945b2ddc5b583f514593d5e0ed83169eab13641b64e4d895e39327a9c5e70c353c3e2898f0e9ea30c8c3bf4f159e2a03dc18d4f4f86360c5c150827692cb147c4b24f4d8ae617042c64f4b86620c527a4c503089e014c02784769e8f144c3a087831ade3cbe61181731ad13c262f382ab0c3d128678484a08cdf19bc79785469e8b07742b34f438cea17443334f41896a24aa78ac31b1e2a062279fc4350ad53cf62e88f3b89b2199a79cc1e90681327664e86209e6f194417d4ee98a2e3ba279ac4f50c6917162e286609e670c7418a4f318c9e0e842504f2f8856179c30c4f2d8c76196204ac04b01293cae2f386449c370dd470d4f298b8216e430e8eaf18593c9e25884b512c93c9607482c49e4710d430c4f2186560c5a78fc04b01213c76191833c9e3711740c384f89c9b145c7268da09e33193c2da4f1786de10741f44f1586660c524b4c4b112d13c4e18a81d303113c4605e83349adb35b42a44f0f8a2e2582786c6391aa93c2e0f483231dcd3c2631985b49933326432b4f07827e3b0a322c645064619c20fac1f501813c160be81ac86ef0ddc1b4858c9af735ec3c14f0388b200ca780c6330c5e128277fc2f91dfb074407d81889df71dac32c4ef982e60c5a77bc64b098e12825a2c0e905952d0619982f895bb2d0456e854316893bd60198ef388b218d24b3c51f12cd3bc62898e629ddf2f147664eed896a11aa775cd0502dd2ffe5ff865c8efb1df432b4ee98efe1e142a447318e623682773cc890cb53b960e480c09dc70afc74f4ee1860a0bd276fc2a30c393b76151861a9db708fc6484ed98392085276bc2a30c0134be0298d2e9a07031c6814d2d83b234b2645c1bb191531960678c649dab033c7544e9d88423a72719c0cf1c65389603b8e249da7035415a4dc780b6371a75fc0cb03dd375620c8dd49a8707146a14689819e1a22739c0e51d7d388602d8e729ba707047104dcd882237326e2c29b1b8935060e78dd2994303a4650403d807a3502273c44909cd32b633d8cac9da30a34131476f81a61dba3b3c4090ecd1d8614787608ebf01743af4def8a0e37ba751c5031d453a9e0298ea69ca307547284ecf83aa3a32741c3dd1d05326e14e8c9a9c8f19f47234db7854e36da766c323183130fe0ed8c3e9acb14146b24d17839e345a261c67709853b2e08a8c8c978307545e042258bae08921f5c3eb07d2113c1b484769d9316443414ec780f201f421f844f09ca2092751c1831d453b1610d824e9d8713242514ec185320952351c6a30006003c6dd4ebf869e085275ec21b04a53aee06686829d731a3c0354eb7987a01aa6a4c3610721341668281708bff108415185d90bfd1a0e6a486829d6b109c0ed85369c2f086470b4eb38a0e11ca758c0e901ca159a757c6510ae616d2756c31b04f22fe2755c65309360bea754c545085d346606b8d189d4f09e42c58ea5843a08d2751c44f09f13a862bf80329b4b18e46d24e9f8cfa187a74ec5d907d1394620f8e509d3719d418786609d3314246ba45fd83ae0cd22fdc5fb017e17f274bc29904a1327e64f81789d2b01e407981bd18993a4e749880309662002749c4b509622052715c5911c553a4622184649d1f154426d85329d1b13cc0c44e8b8aa214e2744c1b701a21c5a381c6bb0e0634fa743c34306693a165f883949d07018403284a3017202d46c785369d030c8c3e94e7f9af61c2a73ec30f10451c363a8870c869b0d343354e7b80c205b273cc1c51cef12140974e758aa205aa047c0a7003209ec0474e7380f6086400b4e7180c205aa737c2d90ead12ae32784aa9cdb019403086330c5e12aa735c63d0cad39a60668259050a1d4c38b868f000a01a2733c48504b21e92732c2190ef51a2e145868a9cc71df46404e61836e07c24ecc0b7014e0b2a4d5c9d907ea26aa6d2c6571b4a1da272fc65305f9397638c8c6917de31b4005812e9cb718cc31784a69cb31e740f487fc9caf181c3354e558e3e1b722dec2910dc516e62de862f0b71394e31c866e9ca313cc29b4dcb837a372a727c5030cd53936397874d0a91352600a80071a91392e0ee81689c930c746cf4e47857e0d72404c8090f45391622084649a6f19341818e3699530d8469b42b199520ac2720c0b9016a019403085391c8214da404c809047e1f423d3c7d7107208fc3d34e43861e1364721806100ca128c0318b8116e229f458f84811c8a1924326881d903a1f4c11f87a49c8b2e040328b7100c229f424084a3180a2082721c0b9016a019403085390a6e192c720c455094d272602f89c89c7f2dc42c88b888f0f1c3c3c34e3d8a0a060c0d54e3b84f20b1271cc5050cd5))) (q (ReplayFast.packedGroup 6 0x6e406986a89bf337e4060504d84b22872825c2a90c011b8612c86e0a09300dc0445047861605ba822c0f3025d410e0798174a083107c2798e26a07f107c713503d84421684128503b89b60622622c287188940e62cd863494a306e45285037890212da81ac36508120e3a819c03700d540c607e8142a05f10547ad502d880e10445184c3793d627744f18c3713c933260db8cc9025940ae58b82d916b140a633b856c99fb034c67e502784420a7c127502585320b2a811c98912a612d44cd5021883a0dbc1d2501f99b60bfc80ec04f05a9406e6a6838f0ef7003c00a877aa033104c2038546a02f0334158c2b100d1144628885489f07192c7c14f0d89663c3280ad01500653cee18786751e751a3622084b10d193f361808fcd1b09405608682d4a02704742688474a023107c1f3500f8af616da238cbbf08e1403622c84a69f2b13547ca500b85fe0b5240dc22f10350d6e15f867d06b540260298fba9b0b0c046c24ff189623fc432e500780c20c5c07d8032a00b16445b94ebb850a3aea801c27304ce0faa800c1a103113ffe02b8c529ffb103c6844ffb880612046844cd381c6017c0ed8cd29ff3020c14f80c09fef10241b2838c9feb03c40da81749d7f15040dd8ebe9fe703ec7674cf7838a33da76bc5d91dad3fbe2ba85de9df703340344ee18d2a01aa41cc0630a2e20e43bf4e9b8af635723bec5170efa367c408483990722c7a740c3110ffa390c3258dfd8a2e1fa240ace45102a152a6bdc06500c23b0c3e94b2983ba05aa225c0ef08961222592ce810fd129f65b2859116b12996031806116520b64558484180c60184770483f819e152a41dc77d05b237f4735483980c20b6453e481586f610ac1e748138622145c28988128fdb0e0c6c447d7896a35b23d3c06300c218bc17d463b938216444e343118c76210469b883f0c7621042e88e9b06221fb43eb883f0c76210460288151c8602dc05a806500c6018432483350f4e0c8c592848514c90c4641f863b06222102419c4851b75200e18e8d5a8c773fbc41c863b1df620cc401883f1fe620ec7fa80b9016a143c29b8d7b1cc611542f38d7309d23fdc70487d69fef0c8c6b187ec9feb01940308ec290071cbc41f883310063fce2ba883a900720546c4837b0706200c7498e449fdf3fbc41f4ff18ed61cbc7224fef80ca018c2e385b90bda20ea7f6c3831bf53fae23d8e93102212bc4204fe98b623e72719c4031c653b4e1448ed2807b031c01e4f918a0a3e425e1c64d17850f6e03e83da8d0f01643434d3b837234ea72ec0591cb93f9e01d806a8dc31b8434a8069000e09126ddce3317de1d6c00980051b75372e03c8dca9fcb011c60e4eb38a8e1e143394c7781ce31da267c4cf1d65322664486589fc70a746e04fe183d2152264ecc9d0c313d9e0818f669833144c60c4fdf809a01440d44fdd9f820b227edc63102013f6606b8092870315dc1c0858c9faf194c2534d398c5e0be2105c20b1a713f5632885ba9fa707340d44fd1806605fc18b4d558ca635527e7c317039a36627e6c21b184d3f2e2f685de9de7193c7794fc98102020c18d4fc7822a06c27ddc0851f753f160bf8111035d338e67184fb1f87106429c4f9183023e42162c0bf05893f0614b829d0bbd3efe18e8bc89f7b014c2c64c438176310a162c0ad05893eee1b480329f7303bc0974fb786ea0f9a7bdce091f2e3dea7dac9cb1686096458e444f8152113a7d9c11502d9361609f8c271b0a3ec615282509f5f0aa43024f93890a372a5f5c50517d53dd622c810097d711740c08beb1eea13f25f5c5051f2613e41f4818117d53eb62c88ca89f5706dc38b4fa985f603f431a4fa7822200ca7d2c04d18dd3e8e0ec816e9f432c242428a609f3f270c24289b49f3b0a9c1284e138526384a734c05b1cd13e6e5ae854515c52d1e4e78b471f330964590417b82f606a27cbc6531de511ce2858bbf0066044c2394c278ca6309a7cac2050acd2ba65af8b4306722ba2351c05d0d4503e607c86348403073c29c41f5840207d27c9c50509ed2ff611f8bfc9f23117427c4f8f853a0b2a6bdcd7b1ca534461968d10857b14246a8408b81160af413f40258032009402f806507120f3a7c6c157079d3e2e05580a9066936fe1998dbe9d4719442db4c2986460cea405c4c11b051e0674c83ea88a3192433b84d31851113e056853a87d711444c5845110160fac4bf8c17133e2fe40b98781181a25ba1f5c50b089e060c75184fd083e048c1f5480b88a2305c4cf895510163e263a0897e9f0f12cc4a3435d8cfa300c1ae43eb8a160faa797c64f0c6a3a862be8ea089c3147c27047398e721222270c76b0ed21cfc5e28f2f09c11df631c877c9e1b1dfc78687829bfb37f43b44d65830635942978d988f0312cc3c04d7f897635fa7c2c5131bca31fc60c468d8d1a19726dcc6430892147c6dc86728623174418845c58cea193418185c4980b192c2638c049f07131c3324f81883e14ca22fc03108bd3d8e1b983a4992f129425384230a6d324e1bd8d88905302b429c445188a2202e0c18bf88f0318f46494451920a1e042288919192e202c3a088288f03305c4308c97182e268a337c74d0f0219ba695c30b18f5325e69582331ec62fe46c4817f192d355622b86348e83144c31c84b51aaa1d043c18f2f1bc93dfe3b68f469efb) (q (ReplayFast.packedGroup 6 0x448605d911f991a3b1288ec2790591446e16b824ea0e31d4c0039070a23342fc4d25117884a0e9288ac1d70285444e143829513ce27ec074841b19814446240812d13ea06dc0b289e0a21f107c4fb510d8386226a885d0ab13f544260728cdc9d0b3a14099510786ca0e3a882c58f220a27cc14f89e500f60a644f382a713f6016414087530da202fc05d866d13ee14e429e855713c20ce40f85105853e279403d829913ce0a9c4fd8059050203542038e119c221aa2881c1c300b20b6467d8c6d18b21b7c008824899f7002c0068cfaa2030a9486389e2a1ff0a0414c829b13c627ac10c82d921fb09246208e1e997f32fc29c50fb868630fa87cc47b090a436287bc5a113f132c62028cb0a1eb43a44f9472988621ca420389f28e530a2429e843113e61ca421750f383b61764844d0890a7543c636189e8a1df163c301860b13f143b602f80e10181439e4f0814b00ae019c061817105d20b944f189eb052206e43a98003195d43964fb90e508fa054c4fa50e593ee1c4c0a580c3071a003c00489e900d60ba4172869313c6371c4f54e8b83720a1c3a9489b80f60a34636414b8296054c44d8155829a27a20a9c15513d1052e0a9814a998b0a1414589e7198a279244bc41b1d15052e0a590e513e6225c4f583b313de104466982a913f543960a8813f00c2100c200840713de27c44fd902121ca19442d882f6913704fc1ff817105da0b944f5889713e627e4201840713de27ec2cf8f62912f278409f813d00c227d487380a5015603a407189e7134a05c419c82e9060a0c244f18259113622542598431112d439e09e806105ae42a44d2817105d2278c87390eb93de43a61d889f8a1cf026405083ff081210444f889fb010a0304151829d13ca279c10c8259048630ee61d806ea1cb0214202840713ee27ec0398be4a1c727a417489e29b630dac6d850e1878a36f286fc0ab015a180a81ec28105060a1414489e513c640f44fd50dd829e27d286dc34313d143660a189dca1af101c4fd50d5877227e2859c5a713f1334e2078cd313ed37665ec89e88eb30d3c4f44711819e01a228cd0c713c6086c06a87110e461d64634873b0822017421785190b1e37746eb89e5054a37644f581c313ba094c830c2e913d11466208875519720e4c83089f10a3242cc4fb46f1851e1bc271dc2971c75417e20f905ea1a70b8c4f450d199de277a732c07b1cc91b6e12386db189e000c83850cf82c627a2866c3c913f1432e12c89f9134a431c864c3c913e5431e14985910822035485e89a513d2059c0b189f513c23aa4394c729218b1cec2f550c38b22104463486df071e005471550c193ea42fe0b389e8a17b035414982591d91334e204840313e227cc0428cd2a17701ec03c89e50626277a619c28500b630ca85cc9e101d606e45f289ea9a4f000c0068d26a16f167c4fc46e38dc62772859c403216e1d64634838f06be0d8485989eca16f0a2420185eaa16742cc4fc50b58dee27a2830c36513e20d844f6800f06be27e414480d50806017435487050bd6163c2c889e320c227dc859d03f09de34ba858cddd13c941863368c2b13d5383619c89ea98b7425c7d74af3882238344fd46f7a15a06d40dd81b913be27dc4f582cd02a211ec24d89a513de1bdc634869318b51bde1668495093a1bdc579906113c52bce166849b062627944f78151134a11ec57989fb187e0cdc1a189e704b20ad2579d0b11b9a002457950b18822164403d829300c2016c1c7871b18d21c7461c86990ec20b5c8578c6d029a32a403589e113da00d40da81bb13be27dc04080fb059a127424a8be906d600ca857c0cb215b05344f050ab8cda27da854c15113d1429e2c8836108220e522cec27d1f49165e2ce8596a14b124c24c822295cf14fc5734a5994b214fc52e48d3919e234c25a88dc9493428c52483f513e5428e1fc83ef13e142862128fe90b6200c41d2509f836e12040994ea988063aa284ec407195d426e0298388995f033c2178caf00d504de09b8100a01f17b480750998e2e3974826c013071920ce58d8ad5163e298c58b89c1080a20ca56dc31b03a60c52514c1fd0acd26be514904d135d26f656d89bca12f175c18d4de38a6e378c06049b1948a26c412c8a40a12b3f042f8861aa1273d5c29c509189d240fa405c2050a12202a847c4410962119a6cec67b1b39360e2668d82a11b0c3c7c1508b80fe020c13f50898a72421e28084fca10b063c0f7504f98d20e3a666c71d209d1d7e3af8ccd1ba5420e087813b097e05b2840d07f04d60c5283fc033030e0c5a83ec575005e09bc6ae8cff063610840c383e6a0f7020c0428cfea0cb0b540279064a0f3108467a4be189e62f8283bc345187d41d666085b6a0e7333c7fb50718d1e01a27dcc1c31f7141be0678fe6a0db18fc644506b9d26208a834c4390c41419e2bd85dea0cb09bc13a823486ef0ddc1f4506381ee3b3a830c2a51c45417e1ba84ef07d9417607c8032a0b73e5c0194fe3884e3f8a7abc1d51ead416602b80cd0506028a60fc653183d1dfe2898e528e731104321877f0a2e12bc39c4fd98a0214240c444718a1611c2021c0431fb131be0258c6e9e6b3cd418d5057884e412a7e5c57b1f95415630585fe8563002406782b088ef142c23b50538bda34f263bc083054631da764c4111d9141460628068a09f) (ReplayFast.packedGroup 6 0x43f614984850b2243f2858c407082210344f989ef13e202143ae50a183860164896913322761a3c34987130d6604cc096847b0016004c85689fb214227bc20187551136163c858513ba25a01aa899c1c300b244b40018009000a04b435e86b71bb61c742c7875513de16c44fd90ad880e0a54636509d80b6279403d868f0ea627a4827c9eb038627740dc90ac996f34d44f58291209e279410c904f13ca32dc347504f852e44ea77dc2591df5314e4f78c5313de0d84201838f18d21c943b74fad86262792146c9ed13de0d84201805d010a44b4008841f051a27ec7d689e1213a017c07090ed19821a7c14d89e313ca27ac2c881b9209e226a84ec085051a27ec4f789ed134a4274629c58f18a54276201912d19513eb64f7840313da44b400890cf01ca26946608fad13c50a3620f89ef13da10ac008829d21da0f44305828d1bb337644f0428d8c16004420f829d21da2694201912d051a163c654428d8806017489685ff1a0227944f5807b03720a3489a4e0da25a383475489ee9c1b38343b789f69c1b27b42a289f9077238344d289fb0076427285cc4990c6938362a281dd225a10ac03282ab07720eac4d280eb13da3f9c34a86852146021485c8be51c1a07c2890c42500220a747e490ec9d6f00447434dc3853619b44f54cb5860a27a2633c0cb00d52f5e2c7838b0bce278c2dc829313d234d46e1827913d6279410c814d077a27744f682d90902092463390a685df104465a81c7038a06ec4f589dd13c20bbc2c78bd685df10441778bd7a25a053c4fa847d0a7e2f5c1c942ef8b22278c1778ec0996b1044147807b1d6e32d4629c59118a532d603d828f0822017489686a90e3a1d4c3478cb49d6f017489686a90e3a1d4c347858f196b32d43aa4da985320b2420f877913e232e438a86eb04f2279414782649a630a3c13147798b1e1de4629cddb13c51de62c785911b5227ea3b2ce5d071914be240909883a342cc4f1409b9872385a008c77913e644b43b289ef2242278c008840513ee07640ed81d513ba27ac4ef82d90136269467781cb97de27e434a8e7681371d944f78eb72242278c3bc89f3002210144fb81db13d607644ee82d9039e27840ea8db30eca27bc20089f106de101c4fd912d0a8a33240e88f17095217b4297911680231de44f981b30396278400889eb03ae074c0ed89dd1b6627dc04d89f508fe04bc35e872b0edd026e698911880231de44f9912d18a634c44d2809b0396278489089e300b606cc148801113ba076465889f683a302a405d833706720b2c4f34011a242278c02d877913e644b404d81b3052231b436f82d904920044343409b8ef227cc896876513de44844f180790136277c0e881d303aa27744f589f7220611fc75bc3b713e934c63bc89f3225a44844f1913300f2000c00589df03a2074c4ee89eb1d6e34c2899c9f90ef21d944f7912113c644cc4fd859f075627b489f828b050a27944f39055149144fe3b289ef075627b43bc89f3225a44844f1805b036644d663686931fcd44ce3bc89f3225a1d944f7912113c6016c0d9829318da1a4c73bcfe7075627b20e5c77913e644b489089e30366072c0e481cd1cee2772896c0cf01a644b2629c76513de314c891d0d5134943466de89f098a7314c89089e30522090411e89eb226e4342629c76513de314c4f6909f875627e2629d12113c6016c0d9803b1fce314c347823f0d661d4c03c800b13be04b40e889dc8ecb1de44f9912113c6016c0d9876513ba075c0e881d9039627ac4ef89f713c20a4403c80d3196132860358009071d1d963bc89f3080644844f181b30eca27840698ca1090a27dc0ed81d51cef27ac4ef8db305220b648914ca18ef227cc3b289e10806034c6dd89a5194243023b2c77913e6100c89089e3219e07240e781cd134a277c4fb89eb019e12143b24ca18ef227cc201912113c6120465089e1219e07240e689a513be27ac067876499431de44f980d319421af43958ea88ef31de44fc4ca1a242278c84f8e7722692f6685489a48ef31de41e489a48ef327e43bc89eb039a075c0e981db13c227746d989f701960ef41d889ed13de00ec75b8e788ef327e489089e3036602ec148877913ba07440ec81cb13be27dc4f0807901962f644f39133227e1b44650513fa242278c02d81b30ea644f62079139876227ba899c33719552f663bc89dd0396278406581d913ee27e489089e30366096419c8bd9194307c42a08c95878e27d25ecc77913ba072c4f080cb03a2277c03c81d913ee44844f1829100b606cc36986d10dd61d4c89c840f13f644cc4f74779a242278c16c81b30ef2325409989df03aa27dc23f848513ea0ebc4f74779a242278c16c89f9036602f405d86bb17de30e489e825913ce27a4650861517b209e44f089e5019601ec10c8e170ef2163c5e789faa27b44844f182d913f206cc05d85bd186a03344f289e7227709e46505137987a01ba629d12113c6016c0d98c5300f2277c0e881d3226d44e604c80a12242278c0d9841313ee07640ed91378dc627aa89ac2d913d544ce050912113c6102c4f8836f1d3a2794898c21904c544be06880cd225b278486789a49cef06cc0eb81d303b627746d98e7713ed43460eb81d321a22772895c5a704a144a633689faa24f1af438e8392a24b10444fd4d499a9227b2891c0790d0d)))) (q (q (ReplayFast.packedGroup 6 0x53403789e10d2e0ce42d1c6f90569166612c8bd8893f127c0a780fb13be01e407e85d70b46279c14c85b30dea42a44d289f90e5216644f7472993c6016c20886a1225a032c4f989e117ae437237ac5b3029e168c4f3829913c6016c07d89df093e01e42eb90f70d4242a44f490af134916ce0a785a313ce0a5c4f2829913c608642eb8bd28b47168c4f1802d01fa27e44f482e904a6169481c45a38b46096486586f51349168e89785a313ee104c2d989a50c0a1bd686a89ee8c0b431c30245b3893e016c07d89df00f2175c65345a38b46101c20890eb13e5168e02d912f093e053c07d89df00f203f42eb802f0d4e1be461c85a313d616cc4d290cf18be2782302d0c913f116ce24f805b01f6277c03c85d718da053c05f802f0b66430c4f745b389360e942c7806c8b4702fc15089e5043238ac2d189ee893f053c05f80ab01f6277c07e85d7005e00840138097038206d40df89f713c227ac5f290cf1b8a0a944fd89a513ce278c12c85a31d9227ba0a7c0fb13be03f4017814f1ad227bc24f81c113ee168e24d83a50b3227e224fc027004200440a780c1093e278417086f513f644244f384070c0a030c2d989e301f6277c03c8c32893f35a44f786f513f6009c0108011029e030406180fb13be06d42d1849f0826101c85889f713e6279c24d8729087237522d1cd6913de22b44f880fb13be01e42eb858f204227e45fb83ab07620ee44fb89ed13e6125c4d2449f81f6277c0da80790bae009c0108011029e030406185b313c6016c354872b1ad227bc45689f1093e163c81089f917ee0ec44fb876f13e5127e2d989e300b603ec4ef80790bae009c0108011029e030406180a30d7235a44f788ad13e2181407e80ed005e39944f2817909b60fb42ed8635093e27e42d183a49ad31bd44fd8605004e0084008814f0182030c2d989e301f6277c2eb8591082235a44f081b5203535a606190cf1d922692456c6f513f6103401380210022053c06080c30b66278c02d80fb13be01e42eb80ed1ad227bc7b48bf7115a27da7b4c6f513f610341ec8027004200440a780c1018616cc4f180fb13be03f42eb80ed1ed242244fb4d698dea27ec2d989e30b2244fa37ac0fb01fa450437a90970c691bd60a791450c06004407d8d6913d645048a189f10c0a009c01080c10186277c2eb80ed05e60c6c19a83371806279c15a86f50d7e374c4fb849d21e5451607d80fd2282450c4f8858f0b5244fc4f751438bb20c6a8a0c14f1ad227ac07e802f1f5e163c2d489ef227e0fa44f8513f8c0a009c0108011029e030406185b313c603ec4ef85d70812406c0da89e1219e1a0c4d24f6980b601e44564605804e0084008814f018235a44f585b313c627e430289ef0772269412c8f688c0b009c0108011029e03046b489eb0b66278c30289fb21963da64f389e905ca0d0c7c546058b66278c0a789f901fa165c7b489e50c06181430586090bb2279c4f989f104b243844d24f6981f63da289ac2e513d1053e0a79134915b070405186b91ba5053e6b489eb0b66278c07d89df01fa44b489989f313f6105c20c841513de27dc27f89f10b22137489f88ad134a033406589e713c2053c4fa847d17ae04ec4b148ad93be44b44f9841513e210644fb84dd082e27ec45683c90b7122b64f1912d13e6105c4f78591115944fe86589e71a6b27a469a89f8a26b0ffc6b489eb0bae44d44f4913b85ca1bda89ac3ff0b66278c02d80fb13be01e42eb80a30d4e1ae439d913513f644ec20e89ef0b2217aa89dc0fb13be01e42eb83ff0b66278c02d80a30d7244d44fd8c6d18d203b44f88dd313ee108c4f78591220d44d6076842708422fc44fb51338042009c00880c3225a030420d89f2a1ef03ec2098411081a27dc4f789f117ee40826b4c0fb1ad116ce83091328b5716ac2d986348baf44d44fd85d721ee175c140802d04a144d62eb8281005a093c14a89eb21a6175a899c02d049d2fc66e989f08c0304d45f88ff68baf0a040108027005a00444f18293050a0a2c4fd89e713ca44cc2eb8277058218022ebc9e30516279414889eb062600bc0138021003a44cc14989fb005a00442eb913513ee43cc22c8ef5093a0402879d0f308ba14ea89ac9e30516279414989fb0bb227c414889eb0626277c14289e70022009c140913321da26940108dc513c2028407684dd1ba61b0436386930e420f7c0048c66a267278c14989fb084227c421289ef06ca109c4fb828b13ca0a444f580a101da0c4c4ef84dd1ba61b1c39083de998b0a4c4fd8011083633126e1c09d038e1bdc17289ea8e9314fc20287490952136c3ae85228e8b269429f8405225a27e41d589ed1fce1d7434787450a46136c254475d838a06ec4ee815513c1125e02b8405225a44d2110c497214a27dc4fd822113ca0a3c03d8407225a0eac1dc89ed134a015c85184a908aa088c24f89dd038a44d224bd02103a327c40e889f8849306ec65841d1875636f2014c5e7042e163c2bf802905ae194412585b713c60ee41498249134a313c34783b113e644b473b4029805a00a400881d1028627cc24d875d1b8627da0e8c02d002207444ee8143092e193c5f441d18b1e0744899913b00f608744f2513b85260164203912d042e004463686df04920b644f489eb05363a1a899c029004607140db81c313ee27844f584231b89) (q (ReplayFast.packedGroup 6 0x740168e2918b63bd4879831a8bcb279c24f85ab13f605cc03689ef0042009c00883ff081203044f891431c510ede4f3849f0262278c03689ef029e2774010802700220edc4f585e507fe100c66980c105c226943ab89e08bcb279c1db89eb225e16ac4fd814f13ba06f403c806d13de175c0768021004e004462c847b090a12044fb89f5084e2f9444b8d41217e03aa1dbc49f225e04c44f183b700da27bc0a789dd0042009c00883ff080603044f980e305c2269473789e0893f44bc2d589fb0262278c0a781731fb627740de806d13de03b400880bf05520a8c4f589e505b2127c1db8179081e100c26d89f713e614ec63a845918e116ae09889e3029e27740de806d13de175c2c884110e021b744f3912f0c0a17944d282d90b5627aa36ec701017e01b44f7813113c616440a789dd037a03b40088297053627944f5821921fe0b6487e847b09021d842f289f713ea1b7489686bf13e63a3c0bc470180da27bc09889e30b22053c4ee80ed0042009c0088701018644b406089f3083210544fb875f13e11c0603689ef082204c44f1814f13ba06f403c80590bae1a9c61c870113ce432c3028e2b20e22692380c14f13ba04c44f185e513d20b644f587011d6d22b665c89f08bcb01b42f289ee8e0301b44f784110262278c2c8814f13ba06f403c85d701da0b5c343859980da27bc0a789dd01da00840138011018644b406089f3083210544fb8d4313e104c601681310b3244bc74b89e68b3305cc0988701005a16641db470180da27bc0a78021004e00441ff8411081e27ec4fb82a70182040422e86f588b2113a098c02d02620a94869824e8263053c0b98fdb005a27e4098912d225e27cc4f38c8705320f2465582f9134a0d3c06589e08263163c4fc859b0b4204c403689ef13f6179620883b7829e277403c81bd039703b42eb8686826301b44f789fb0822053c4ee81bd00f201642eb80ed005e00b400882d70b66279c897824f204e1a8435480bf0d7e1c740bc84db0bca0fb44f883651ba60e5466589f6814718cc080406da1aa26940e5858f0262053c4ee85d70042009c05189e305b227ac0368097038a06dc0de89f713c2277c21183131b8a27944f3821904b230ec122406d829e277409880a313c627a416c89eb21aa26941db81cb0b1e0b5c2eb80110b5601b4362ce8713cd01b686a89a5076e072c2c785d7225e0964693806c8b570a6c15089e713ca44bc12c8e64814704c416b802d190e409c12789e713ca0a9489780a313d50ede0e590e913e6101c3624329829e2774010802700220ca20e5c1cb21e90ca668780e913d6330416c89e28397053c4ee842b065227dc0e581bd13be27e41d589ed1c32292212bc3ef1c3227c20e5c02f04ae0e940a790d5134a44b423d89dd01da072c0974329a25a053c4ee81c5080a448c0178257074a11ec0a789dd0bae03b409785ab0e2d095e0a789dd0bae03b41ff8423083a105c4fb89f113e6071403e912d0e2e105c4f9912d029e277402c83ff084627dc0e285d7083a27c403e87530d1e11fc4fa83a9076e27b47f389a4826304c421189f7029e27741ff81c5082e27cc89680ed0bae10744f8807d0d0d04c60988bef0d2a1c044d2832913c6095c4f38069a25e01a212bc02d0022095c14c86f486531c044d2813117de1a5435d8c390bae0ca403489e70132095a380c1310d7a1cac86783b3075a0edc4f089f313ea38344f382572242435a034ce7713f1001e00380688653096477d8007800e090a098c14f13ba1c044f588ad012e027c0e281b704ae27dc4f089e7219e269419489e304b204c45e890f48263053c4ee80ed08f604c25e8c5d7005e00441d2858f048e1b943958cbe86530a9419448ad829e2774076812c8e03053c4ee80ed038604b212bc14f13ba01642eb80ed005e1c0414c829b052e278c4f589e5038601ec12b8c6d225a43d2394cc411c2d1c060a789dd0bae03b401080270022030487680c301ca26944f081b7025a1a1c2d5cbef00063b82194c02700420044060814f13ba00b40e281b7037a27dc4f089df1a8e16ac12840a380f6053c4ee85d701da00b400881c30146279c19489e3053216cc34386f5a16227ec2d882508b670a64016911a865322b437a40a3829e27740e1807b00b2175c076802f0146277c39489f10b66278c16c88ad04ae1c0463683291a7e1004205833713c227cc4fb8d1703022f422d9c5b3115b108c212910a8b67028c4ef80ff0b561ca44f8807b005e00b41d285b308f6103445689fb05ae36da394c0a313be03fc017802d083a1ca44f185ab074a11ec2cc88ad829e27742eb80ed1c2a1ad437582648e53107437ac14f13ba070c2eb80ed005e086416c82570d731bb413142578d6e1b7c09a8cc71c2d028e0a789dd03860c7413080ed014605e426d86b904ae278c61b825922451b1685b89fa8d73108c20e89f709ba27c212bc07b02e6095c85985b3829e27740e185d701da00bc01683a508f631642ccc2d704a5095e0a7802f07fe095c2d88f750749095e4fd840d095227c2051c14f13ba070c03d80590bae1b0435c86b70146127c4f18257054e166212bc3ff029e2774017802d04ae16c42ccc9fb080e43d212bc257074a0b5c23d8e1e893f1b1437782191da1053e0a7849f13f60a744f382a713c6166415489eb225e175c4f48151134a) (ReplayFast.packedGroup 6 0x25c04c89e70c1e029c1ff85550879025e7e48011012e0a7466a40998132027c036801100c601944f189ef0eae39bc12c840905ae27ac4f8806f187e1a5419b809b0d0a36cc4ef81f10a7a04d204bc9e1134a279c04c809f0262278c0a789eb0672082c16b80970a7a33240f8800502f31b543498c66812f0b5c4f089a5012e027c1ff80110a7214dc0bc847b09b636cc4ef8c9f0265082e4d280971d8905e61ff8011041614e20a7c9e1134a04c44f183ff0022025c0a7853902f2082e72889f1081227bc2d890a504a105e60088db3026a277a0a7c1251ce904c604b8099013e028400887571cde27a416b89eb187e0cdc1a381311b66277c09a853d1aa607c468086850b1e1b8209ac09f07fe14e475a847b09b6327c3ad4131802201b404d89f1081227bc0988eb509d619aa098cd53041634045e085a8813739441058ece812f0a9c15489e31cde27aa036c02f00da27bc09889df012e0ffc2078409065227da04bc097026a278204bc14f012e05e44fb83b7219e269404d81cb8e3a1a64037409b80da27bc04d89fb02f227dc0e584270262277c0178ff706530fb44f8414f813627ec2d589e302f227dc0108027026a27848678fe3134a09644f34135812e026c4fd839502f227dc1db81cb029e27742eb80ed1f55026e0e585ab13c6175c03689ef0b223734862871a812f072c2d589e300da27bc0a789dd0bae12ac04b853313f6164488189eb05360a844f389e52196440434589f30dca1c746e790a713e214d44f64097817e072c2d589e302f227dc03689ef029e27740768097225a44bc4f989e706520a7414b813513f6279435d8591013514ce0e585ab13c6053c4ee85d701da0aa415189eb13ca070c16c8cd08957072c2d589e302f227dc09889df029e27742eb80ed09e627c403e84ab0a6627ec15489eb038632ea299c13113be05e44fb84f313e2136c0e585ab13c601b44f78591198512ae05f81cb02f227dc0a789dd01da025c896912f13e6279c19481350d6a1c7c2d941cb8b56278c0bc89f700da27bc0a789dd002211ec24089f5039644b489783b713e6279c05f855106520a7414b853313f627942c88e171caa16ca0e5c06d13de053c4ee848113ea11ec2d589e302f227dc09889df01da008401381cb036e04ac4f090cf0aa616644d284ab13f627c42c883650b7635144f987550e322fbc88889e88b7702fc6a041cb8b56278c03689ef0bca27ac0e5829b05420aa44f389e513f601ec10c8591219638b20e5c47b0b76053c4ee85ab13c6072c4f482d70bca27ac03689ef090227d402c85d7002231b434986050d421b1412c86dc8d4316ac4f1813113be175c7328fac8c0b08fc0379118839711ec0e545e5829e277423d85ab13c60b640e5c1cb029e27742eb80ed0d0e16ee0bc89f70262277c0108027002201f44f8841f09e6113c06041cb82f227dc09889df002202fc0e5807d13e213cc29d41cb829e072c4ee45ab8b5605e44fb829f13ca01ec2eb829913ce44bc0a789dd00b20a944f581c30d521c842d980bf01da004466587168b6704c44ef806d13de136c279876713e116ae09889df01fe00b412782511b5a166c4fc4599884e3502255c41f17c1127e20f83ed89e60f9a1dbc021004e0044061912d018210644f94179805a05e44f183b7054a446c0bc89e3076e0a940a789dd038a01b44f784850262277c2eb80ed07da316403d8fac87db00b424f43b782f2278c01689eb076e0fb489789e70532127e2cc858f04a10fb64f5806d13de03b40a789dd076e071424285d718b20e5489443b782f2278c2d989e7225e0b5c0a789dd038a01b4287813113be03fc0168253049e12ac8824179829e27740bc82d9093e27aa0bcc17913ce01b44f783b713f616441f6814f13ba071424285d701da166467d8c58893f05e44f3806d13de0edc4fd859107da004416b8e8713d10fb603689ef029e27740768297053627944f582d90e5233da1dbc17913ce053c4ee81c500da27bc24285d701da0a748998717072b04c44ef802f076d05e60a789dd038a01b44f784850bae03b48978179134a433c4f0871700f6279409889df00da27bc0a789dd01da0c4c4f582d90e0633da0bcd12f029e27740e2806d13de121409889df0bae00bc12c81790b2227ec1ca83b780f601f44f289f1084217640c383ec872b053c4ee85d7038a01b44f7848501da1c5a0bccd4d0ef60e52098c06d13de053c4ee85d700f218144f3912f026227dc2078f92826318144f3912f0bca0edc2d589fb0262053c0b98fdb00da27bc0bc8409080627c44f98af30b76182476b831a82f3009c30289e7093e0084008912f0bca03040a789dd037a01e40b980590bae03b435086bf02f2040426d86f48dbb059c4d246058b5627ec09889e3029e27740de807900da27bc2eb80ed0042009c008829d2266179406080e913e6100c4f48f930d0e27dc16b82d921f627aa2f2c5ab13f6053c4ee81bd00f201b44f780590bae0ffc21084270d5227c44fb871d0c090ede2d589fb029e27740de807900da27bc02c85d713ce44bc2f286a90e3a0edc210842713e227dc302c365090a0e321dbc1730636053c4ee801102e63f6c2d589fb13ce127c1db813113c60b644f5860513ee009c01080c1225e06f42eb807900b2179435086bf01da38a42ec8bf08c0b009c01080c1005e))) (q (q (ReplayFast.packedGroup 6 0x27ec0a683bd13da0d8414689a5077a27b401d8411071e1c7434c8130829b27e40e38615029a40944f1414d93de27e40e38615077a27b41b0814f13f61044015828d134a015c1c78c691a6a053416589eb13c20a5c065820a829b27bc0e3814f13f610444fc802b1a6a27a44f583c7077a05344fa89ed13ba12041b082d903863a120e3c9f913e60adc4f881c713ca3a9c6de41c793de00ac14689a513e60adc4f88cb90e3630e4201912d06c6071c4f1828b1c2e125c34482d7216a27720e3c36304c2071c0088063053236ac6fc4363856e27c44f789f3038e27e4008836313c60a6470585c705950d8e015828d134a32e438a86eb13f2086415d8d3113f50ade4f789f308060a344d2912d038e00ac4fc805700da00440428cc113c60adc1b1859913ca0b2c15d89e9053627ec4f5904f113631a436f83930ec211ec16b82d921b1166600889d90d3d0d8e0e38011010a33044f189ef00560d8c4fd829d018201844ee84971dae279224bc403051a2694896805713d20d0c4f5904f05b20ede44d86df1c2d0d8e201828d134a44b40158057052627a41a7834313c227ac0dc82ef13ca427444d8c6919410bbe14b911c856f071c00880851982278c4f7802b13f2182c4f482b7057e300c1a18023003201844f5823513ba0b6479482ff0fbd0ade4fc860b13f627cc309866b051a269471d89e505de27dc201912d0056424465489ec838f27bc01589f9017e071c15b82bb059627ec1b189e30b8e376a1b1c3ff04f2384c4f242b7838e0ffc015828d134a0adc4f1875913c2032c24b89f3076e27ec213842106c627dc4f88c6900fa371c86d89ea876f0a344d2829313d209e41a189e5209e0bbc34483b6892f0a344d2875913c2032c1ff80bf017202cc02b806d0022053c66a8415198a27ec4fb89f1037601f46368c691b9e32d487c4363851a26940a78421115a27ca15bc1c7057e00ac1ff80bf13f2376c2d089fb056e27cc6ec828d134a032c65483bd13d90ade14689a51b5227dc17789e5056a409a0e3c02b017e27e468d82c913f618544f982c5056e071c4f142b7851a269414989e9069e0d0c4f089eb03721a244f8841f2155071e6ed8c2d0b82407a015c9f900560aec4fd859913c616444f7859913c627e401582bb13f60a4c1d883ab13e627b40e382b68577182c7c742b78022019434f828d134a00ec4f9912d0b32278c2038a49010a030414d909d00d500ae2cc89e313f20044015860b0c2a0aec4fd89f3052616444f78065075627b40e380c1010a428a0e3c423083a27dc4f8807d092d00ae2cc89e313f20a344d2802b1a360b244fd828105360a5c2c889ef075627b401d89f9051a26941d889f3225a101c84e813198ce04c2015c59913c6163c4fc828d134a015c00882b70b5627cc89681c713de01941d589ed007609e44f2807b0516086424b89f708460304040802b010a277c1d289f1093610041b18e9513b9125e1d589ed051a26943ae8496838f16644f185ab13e6100c3bc81c704f227920e3c9f7225a0a344d2805700f60a2c10c90db13d6071c63186a68b5727e40a789fb0b2244e22ccc58f1bb5088e11182508aa727b4299c21b1b610a3614689f889570a2463643b7a21e27c2146c28d077227ba146c28d13ce40f485489dd079227cc86789e1225a43040e5c403036e12040e5800f21310a367e483b7051a27ea1dbc3c913e600441db90e113e10a361e289ed079227cc86789e10772314c87089f7051a27c21dbc421053a43b20e5c1b709021d9209ac4031965001e4f789e3050a017489683ff00da004486389fb0842109c4f889f700fa0d9409a86a70ea631b461c868f18d227e41c690f908fa0b5c4fa80070796269209ac1bb038a27844ee90cf026a26940e58ff684a7094c21289f904430884895425385c6004470540698022108c034829905c6382a034c42313ce0edc1d2847b093642944ee80690d1e1acc129825105ae0a9409981c313d50ede1b3836f21a10b8e1718ec0865334b44fb42e381d227cc15ac9e905ae0ba417189dd214227aa158c259225e31ca093c9ed085612b403383ef13e20f5c34c86970df21a3c3598259050a44bc0089021075611ec4f6874913ee126c4ee82af13d60ad419b81270562344c09942b1837a095c4ef412780761a3c627869104b20a14897805705420aa44f289fb00f630d420387530562049c71042af93ba070c371420b93ca06e444d414f895627e42cf89ef0b1e0ca407189a5029e279c20d860913d2082c1db89e304b20a144f0912f00de3aec3478697227a313c37c82af13ee091c19b833905ae30fc4f544ab865227e420d860919cd0ede05585a10c050ca64fc8c9513f227a40a789e7065243344d2820b13c244bc256806f0d2e1be41db8e71083600441f6cfc901810ede1548c5f13d50ca620d80110652278c12c90cd1349082e20d8011219e039c4d2820b04b2278c194c2a70b42382a105d12f06520edc4f2868f19ae278c153820a876f433c1cac06f13490ca686789a501ce182420d801101060a8c63b8cdd00ca27744f7816513ea12040378ccf1fee27c42ff85d90b1e40bc6a4420b8b42375a0a7c9f9029e16844f183c9134a0ef44f6803b13d2326c4f08cb718cd053e4fc860908362f3a09ac47d21b904c63ac89e0813706ec6e44099824a05aa04bc9e1134a) (ReplayFast.packedGroup 6 0x49e00380c3051a269400689dd13d6070c01585bd13c500ae01a802a8137001c055828d134a096412789e2806b27ac01a89e3013601e44ef807d13e201ec4f28007015a27e46ee859b0ca218d427a8fb681370b5c00689dd0386001c06180ab051a269402b8c6d18d2049c04d89ed13f22b846eb89ef0b1e04d2093c00701860a344d2805713e60b8407489e11a76279a04dc007014e029403689e905d614ca01ac2d7001a27744f581c3000e030c14689a500ae16f412c89f913ce00a601487530d0e1a3c002806a8053001c00689dd01860a344d2807b001627940968ea717de27b434a8fe6801b00a409f800d024e278a006c007001a03944f08029026227bc24d89f7037603a44f98405092227d42a2828d134a3ac401a80c300ae026c1d088b1125a1f0c11d87528137001c00680e513c203a44f98029026227bc24889f50a8a126c75889f7006a11ec061828d134a015c3a289f1013608f41208890826300d43898007001a03944f080e913e600a423d80c3051a269403684031b9a3fdc1c989fb13e2163c4fc905513ca0a2c35181bb0dee0ca2093cc2d001900d60148007051a2694006803513c60b8c327868f0186029c052806d1fce154a01ac68f000e003407489f3005211ec061828d134a27e44f48fe713da3a9c4f283ab051627bc20186a32276413a006c029001a27bc24d89f7092227d414689a513ce00d44f1800701860ac436a8725024e27cc202853f085d049e014800d13de126c4fb849113ea279c00380c301ce27840dd854103e227a419b833913d60b947c5400d93ce00d44f18285051a269412c802908f6049c3478713189e003410c8245002a0e42006c28d001a001a093c28d134a279c0e88035805204fc015c00701563b12014c06d0022050c871802b13ce00a44f7806d0022050c00380c3015a0a344d28259006a0864075820f00de1a3c29c90e4806b00ac4f38285051a269412c802913de01b400881430296001c0618682805701b40088143005644d44f5402b800e00a44f7806d0022050c0a582d7015a02ac01589e3006a164487789fa806b001c061828d134a03944f081b900ae32a44f689f91d4e0edc4f2402b80da004483081428053054c03680110286052c16b8007018602b414689a5005227cc17080e913c205c44f382e905ca0bb44f189eb1ec6096414281b90b1e1b6a014c06d0022050c00380ad051a00a44fd802b13ce03940b882ed216e3d8a014c0290056279a014c28d134a27d403680110286001c06180ad014e029407289e102e2151417690e71ec60dcc3478029006600d4035402b851a10ac00382ab001b05540754007805644bc00389ef029e00340938423029a27da093c00713de0a344d2802b0262278c12c800d048e27740e189eb0022019412989f31b6a279409382210d1e313c121868a848f049c12989f3000e27bc015813113c60a1414689a504b201b4008814305ae08843478c4f048e090e2c7902119e24342110c28d134a00ac09881d193c60964897806e824f001c4f783a1001a094c4f9800713de0a344d2802b0262278c12c912f03a227740e289f7091627d403789f90756049a0e8c47b04a627cc00389ef051a124424d89f513ee1d140e8400d84a627cc0a7800713de0194015813113c60a1414689a504b244bc008826113ca020c14c89ed007608847ff868f0d2e01f40068c4f0df227c4121841d1b6a03044f582a313f60c8c7694299800e427c4f74261829e00ac09889e3050a0a344d2912f00ae01ec636828d134a00ac09882b113c5088601d8710829f001c4f790f5044227dc015813113c60a14897828d134a09640a782af13d6001c4f78065080e10044fd89f1010a2f92129c00721d50886015813113c60a14897828d134a09640a782af13d6001c4f7806500221014209840b13e627ec4f882a918b9053e00389ef00da00440a58143093627dc2028413029e27ca10cc591029d001e00389f30432053e0a789fa84330a344d2802b0262278c1428259225e3b22003c38b005604c44f18285051a269412c912f002242f4003840313f61a0c2c789f90432279404182a3018201844ee82210f12071a110c1c3044227aa10cc13113c60a344d2802b050a086415886b8844301b400881bd038a06dc4ef89f713c23404303866b033e082e2758188838f015c653413182620a9414f83148263018c015912f051a269402b8011026227cc62e89f100fa071c4f7840906ca053c4f489fb1bae1b0c76282e90512163c4f589dd038631aa0e3c13113e6018c008841707d9053613089e8826327e4015828d134a04c44f784031bae163c2d089fb051214642f541318b4e08842d38011084a382a015c28d134a279c4fc8131029a27cc01589e30532169c129402b829a27cc4f3813100ca0044105802b080e10044fd89f1053a0214060402b838e2794145814d13e644b414689a500ae00ac03d86a70dde44c2015c1c713ca08644f489e7005627e404f904f06860aec37889fa8417071c4f2828b051a26944f4814d13e644b44f381310056015c1ff8423084a27dc4fd820b04c3370c0e289dc841701ec70841c7851a26944f4814d13e644b44f3813100ca015c008869f1c76108c20e8425069e0d0c4fb89f113f627844f5807d052606e4658414d93ce27e41d88131805627e44f781c7029e)) (q (ReplayFast.packedGroup 6 0x2e443abc0d522191d26240912684c30efc1d683c30e921bbc06981b700b2086c8138c2d049e30bc14082a704c21d5c5d48b3b1722100c03d833918ad1d5e06981b700b215140e58b35171a2eac03d8339080e311c7304749836e08dc1e183ad077e086c5258bb5174a03bc24086ef204e30b41278b3916a60a04153807b01a21c5c2088bba8ddf323411bc10d00be086c11b8fc91b6108de11b865105e21242130c759169d08de3a4815707860eb41df821b046e019c02f9027185a093c6178ebd028e254414082a702ba0d5420b829104c22ad45568a9f151e1bbc535840701a601740dc807b17a909865b987570eb209842408b828eb32d4c0e58b548eaf2e3c0e58b9084c30ce444a8939123e09823a4c15702ba2bb2300c4810c011aee2ba86bb05451d1603684211ab91ca610780ea8e43252c4ca8977095e257a38dc98d0a2e25c2388c58304da177a381d137025d06fe0df81bd036e070c55b41bf8e0606d40df8a568e072944526470184de09fa37cc5cf1f051bde0c386f588ba0402378c47f0b751bbe55985451559011602f804520b91bae5c5900516411b960ab816305a91b8e06c8f1e8dc301ec1418c6c8dbf09bc7f746738c82144c33946dd896a37aa36dc42107cd1b1673f833c8d5f194c35746bb8bf234f235cc2291eed1a9635286d48d6b01941ea46af894e1a9e0aa82a50b551a9635b85ba823707a478e410f821e046c01945bd836a16f2148c64f052105e601d81788d47076c44b41cb81a6072a350c0d31d5117fe03d905888eb00b42ff430989a211d210cc43704310a1e18482868d2f100c684468b84f6306a344c0c520651a0e01b90508ccb11f47fe4623831a3fd2309c0631ff107260cd81c88c0f03746a5460580be3f922dfc4550b7d17fe00e8bea8bcb14fc5ae41c789e6071a2ebc04f183916f606390848b7706f482245b383a636d2105c1d501ee068c10545ab8c620bea2d3cd331dd5168e08e8d7e8b3310fc3198c9308c915be28b8eb28aa7145c20e45478a2e3d443c28fe08a6719f416185cd20d114662878d6c89d7320c73544e1854e3b12255c4410c7a12d432b87d70ed61da43b9872f0e6a1d448478e450912112c2a38041036e042406986af19d912861eb8cf107a9125e2e48dfe883b07a420e447582360e1423a44919bba0c52245c64f07421282224c70f1851107676687871e39105e2e48f54829f19f40a743ed8c9e129a1dbc301203a40521d1c50503063292151c5e30bba0a8c30143959f362d7a111c2f905f60a941114391828a0d521b2d027185e0c521b1c4af1dd10d3e2b786231be6177a1a3c4b31cd50ca62d685e285db110431e8d6a85cb0b947e342eb880636ea174c1b703dd0b9628285091d690b8e4eb83f113a90b864ff8a92857703846428e3a856f12a41e782b5882a0f9a0bcc1791d7d01260d68049035506be027804b035d0ac63528faf06290abe07b8188853f2bec1fa8a12839303dc0e481888533117422d8bcc8523132466c428d805a007411a428ba0a63f2c2548e30850f13643268664827b04f45a042618cb2323c12e42578be2341a129c3011af9091e22b83a3094d0916027804702d9090e019810d191909061808c2684430e8471a4219841e15aa0e8c9630a2e25ea0e3c1d51f01055631882f882a73e742ef414f857e0d5a0a6c38308ea18cc6c4414b82fe025a0a1c44909c104c66bb870a824f03cc679411184de3f2a04dc0930351025e00e8111194901b613785e280d30b9c1a38334806b03dc800402b81a212aa014c669036100460e98fd2801b034c69040098bf6180c21085e2800f002400389e3050a0a4c148828b13ce27ec4f589e513f227a41a1860b04f20b1a003c009000e029414689a5002243c44f582872226279c4f982b518590026006800701860a344d2800900d200a401582e1080a101c01a89f713f6278c15789e920ee27aa014c06d13ce0a344d282590052278a015c28d00da001c0758009005643aa014c029001101b6004802b13de001c05680ab002242c44fd89f90b3e182c5e74069801200ac4f7809f001a277400380c3015a0a344d282d70052278c0348407080227ec4f8836f13f2167c1d583a513da11ec7178fe680d300344ee8007051a26944f982e101d227843ab89e6806b00ac4f7828d134a101420389f713f616c4034402b801a2774003828d0806104420789f305c227ec04b89f68053086c00380ab04a227e457085a1224a27ba004c029001243c44f140098012001c061803513ce00ac19b806d0b461a5a036c009013500ae01a89e7001200a400689dd000e0a344d290bb005606f40e281b713be27dc4f082e101361a3c627806d13de42f44fd8c3f05ae30d47d6406d800e00344ee81b713c20b840e289f7037a277c00480ad014e02940368d47024e095c4f6412780a60d9c019821717d2091424c858f19e1026e00380c3051a0e52015c0090056001a01ac009005242ec00689dd000e03944f081b70057030c14681c713490026014800d13ba001c061828d134a015c12c89e713f203a407289f313c206dc85d875318da1a3c6348fe7005627b400480050d0e08fc3aa83ab13dd00ae00380c3051a01ac4d24029801a277400380c3051a269402b89eb038600d44f3802b13c60b6401489f8806b00d414689a5024e096404d821b13c5) (ReplayFast.packedGroup 6 0xf242e381f305ae163c050809d02ae054402c81330ad6093c079812d0999093e56683f9141904ce050809d051e0a24127829f05c2120409942e195820bbc55d429f81e633bc09686b70daa15f41778a1f07f22cba127c29f19de1af435b871d0daa093c2be82ef16650a961ef8634853f2b141778abe849f04d481a8b9683e70b5c2c780a1013a086c31a83df053e0a3c144824f05de2d2c5a881f315850a7e5688bb703e62e9a127cb37157a2cc40f9c0f30259016602282811bae3b1410d805f0e91011611b821b079607cc7d885a10b3630bc17882a500b2143c1dc83c900e6017c02284291b7d07ce0df8125062a0b846ee405984360164248400fa132003c3b24059879608dc0ae80470436017c2d2859b022a18d402c83df06c901661ff804702a206fc11b815704a20f2c1e483b90b1e16942cd821b022a34640f98407024a0a7c0db837501a6057402f805905ae093c05880bb017e1d743af853b1459016602c83cd09de1aa4343871d00260e3c56783f1140d13be03b807d14110f3603c8c6086eb08dc10d83cb0b361694022429f853e2844022c0850c6a0dd4022429f87e20fbc50741f383e62bd457e863508160a7a0f9c1b703e628c48168a37146a12041e6863501e62f0450541f3836e01dc06381f317322e4c208852e83e701dc1fa81f317462e8431a840b89de107c7db43ff87960ee41e48251046e055c0df81510c0216942cd85a1022a34642058bb9176e2e9c57f8b9b147218d424081b706c2031c1fa8765175e0ffc2778fb68817102c26681cb0ad72e7c1fc8a3a899b2e541fc8a3288172bdc1fc8a1487bf02045e5875f055d0f36893812e8797180411b815d079602ec762865102790f2e02383cb19b60f7c11b821b02a20454086807304a2017c7e4803307360f3421986131982346413f43df837e049410d815106ca15ac32880470796336c11b810d04a2017c7e48ea107be1d2403643df9d4200cc1cd83cd0b6a106c82543cb82a237ea128c15f046d090e72d8250846f090c16a86c3037e049411b42e18ad6409a153c4cd0a0e11e20f9c36103e509466aa905a837f33840df86008487323475e41bf837e08de2b582e083e701742088c6a837f07cc10d81bf008e017c3618c2f046e0e6c7e49014846f3f2411b41f384a205440df81f300e6011c02f82a71d8a37ec2d78ca30b620a9c10d8301079a106c2c78fc917ca090c060835f03a61d24685868b07be0f2c52743df87be2a642058a9c87bf103c2048aa487971d8453a871514f21c7c1fa83df09ba28120f9c1f304a3057c0b382d483e706fc0a8821b008e017c0f983b304a2396c2c68cdb07963f3475e43cb8eba3c64307908a84a3054403981bf03e60ecc21984350436011c02f82511e9a336c1e582a50d8630bc1788ceb05aa31ec08e861d0c1e185c11b85b50cd61d24040863309fe143230ed08b027a03021e5c21b04a215ac616824f054e0f2a2b5c65119450f2e0a882511e9a07cc1d981bf008e336c02f908b046e0b86813831484a305440df821b008e3a5c75e8ddd1f620c047658d391a32163413f8cda83e706fc0a8821b008e017c1e68fe90c3a376c616839b1f92090a0dfc21b07920f2c1708ebd04a202ec05f81bf0a7a07cc2b586530a721b943ac8a5d15561514558456b83e6086c1708fb119463af20f9c2e11d7a051c64641bf85c23af4646821b05c209441408ebd1f3a3ec46ee8e9707960ee41e4815102ae051c0ae86af0ad629dc52a805d03e606fc5578a6f14d22a2420880d100f606e462241f394e60ce453641bf81a6100c02e872115222a0c5338a8d072601ec391872707de1d4c3428a87037e07cc07b818b1d9d1c8606981b903e21b64336c72b085d15ae287856b0e4219b453b847d102e295402e824981a60922390c3551552296c54d8ae91516034c0dc805d0fde32c2170c3cb07720f240a8821b00be171c2e48ce106ca32340ab811d05c2143c761856b0e422aa454b874907de2a8a3b3c47d14ed1d6628787590a8229623acc76715510b861b28ce10436011c2e185a5191a04740ab8cdb0b3617242e383cb0792054402f877905c201fc3ae875f0a621d62170c21b02a20f24670836500be0b843a4c0850e920eda3bccecb0ad618d45e0877904f20c6a3bcd08b1d96017c1db87491a320b823b3c54314b519b6544866d155d1d861c78a768ebf18d43abc45d0ead1d7614884571e051d6e102850903551d663908ab08eaf116c019474986ea36ba377c4a308aa14da170c9ff05c228041fc8aa08c03086c248cfb1092105461e28150825b1d24096457d969a2b7c5608a230a8a16f2130c4b1096a229a11bc651043616d42be83b682c706f430041338822449c0994151877e09840b18aad077e05445bf4163846e323437783ad046e09843ab82d51d7a163c10d824f050230bc201805d02c6054452f8aa7151e01f466691068ddf08dc10d83690eb21bbc813824f1d7a02fc83383e88eb30a9c88f4757953e05445b94393880e10ba130c23707860eb41df821b04c21bbc8138c2d049e30bc75e82a707262be40b18b728727163c02c875b08061d643ae8481072631a43af8a43148a1d5c523475f9f722bc40b18b628ebb2c040b18b828eb3100c35e86b70e3a1d6424083928eb7292c5da8b8f177612047dc8411224d1d6602c8b551676))))) (q (q (q (ReplayFast.packedGroup 6 0x45411f82cb00ca018c030805f147a298458489bf161a2c44077803908c6042458386b1077a38cc58543df9cfa03c21a0c4d90992208a128c25109922082128c159001e0944410431f8b160f3a128c63f00ca018402f8ec304a2143c030805f06221f5c08a8b28801f05641ef8489001e1e6c18f81e70c7e12ac0988340895712b4078806100be07741c7431f83ce18fc05b80a700c6018432d8c990eea07a43878311067613541658b0d05b229c2007c48907be05640f3806100be1e6c007831f03ba0ce40b58103095612c46f3908e8957208403280611d86143c731431f82b212240f386c50646079a007c1e70c7e03c4030805f00aa12b426a81650cb60c443b587730d961d440f48d571fc23b9c2a5840506420c7c06a8753001e1a3c16c89b304b201ba244c3df08db0acc4324429987a16ea1efc461079a2f74188815901e2018402f838f03ce12b426c84c907be196c3b48bc508523d443ca44299e16079a1efc79d0a8e208a1e6c4d5086a0bb2007c1e70cb61dcc3a8806500c6018483687d71932152c5298ad706420c7c20780d5090a003a1c7c2d302d50bb6032805f07aa1734012415982b213543f0806500be10d41ea85cd0fb90ace18780f084a30814612415983ce0c44128847b02b212b426c84d10fc61f441a3863d08820acc3b587690ee61cbc39a87511c8a0104176838f09123f8422581e30d550bb628b831082b30564030805f02d6040c15987d100be0184170c11d02d50ace128831101e212bc6d087330ee639ac159425182b2079c188806100be1f4c6bd84c90a1e05ac72181030fc604743e884b51ac23f8408a878e82b30c4407881dd02ca056412887d31af63a0c28787d11c861f8c25a8bff0a910946078815902ca0774188825105670c3c3f1425180ca017c1a384b30ed61dcc39787510a221f546c788150fa1045e032806109923f5a078c0f103ce0b841288311022e0bb44008e930c7a0d1c3b9875105660f343c981e907be3f821e6c06100be06741bac15b05a90ace12880b5014e018402f8151056605ba176c251016a029c26483cb02a20ace08a8214822f02d4053806100be13440a8816f022e0852128c4d502a2047415982e101e2200412883cc8567017c03084d502de07740f382e101e2018c1ba82b305da1f421bac4d506e90b8607882e110220ffe2688375823a0542078c2e103ce0194030805f01e20dd41ff84d502a205bc08181dd0852110c220882d104614947614429867a019402f87090e5e11a41bd83cf086a21921ffcc7b05c20c440f380f106ea018402f8bdd1cb20f2c0b4833d1046040c398437580c6018418e82f506461f8a078c0f1062213540a8810306ea1a341e6c4d502a2017c030816f00ca0f341ff8ec316490ffe592831d0a4a072418b43cd83ba1b140f3437580be0184078831109aa05bc0ee81e700c60bb617a831d0d8903c60f3806100be12d407881dd03d20f2c0b4837502060bb2078c0f1096a14f41e68ecb1c6e18dc1ef87d681e312d429e80f1079a06fc1c78c7b07bf079c032806300c2017c5ee8a5515ca2b544dd8e6719310f3625a806500c2132476181510a1e040c6f840f181e2079c0ee81e906ea0f2e030805f099205ba1bac06100be1e540cec11502d103c625a806100be39ac220876b0e5e119c0818e4b088212d4735876b0e5e119c722804102061dcc3a8847b0a7a02d4053806100be0e3c2a5837520de1a443568169042a062c1fc810901de03c44fe819d149d0e3e0df87d686eb0194030805f136e12144e342b383ce02dc05a82d706460cd403082b314e612045af43658f4a423c3d142e19a6e0b82159c06500c6018415942f18c92198a170c1e705c217242e880b7016a0cd403187e110b21eac1918da285c33e0c05a80a700c2017c26c8fb30b4d0ace8158a8484a3018c61341e78ff6079c3fa806300ca171c2dc85ed0fed079e12881e6852b19ec147c4350c3d079e0f3828f00ca018c375428f84a201840f38063051e0c7417a87cf1c021e82147c295051e1f3a14fc5070ac90a3e0f387a700c2018c2d585e7051e38243f48bc7096612c41888d9d0fcd0a5616b80b7016a0cd40f380631b461e82147c7fd0cea079c2e88bf51d0219820f3c7fb03ce3a640f387fb06220b843fe82b3052a0a3c3f442958622062c28b84ab0fce0d1c3b987510966145c6d28f0d052a062c3c58055053e13ac80c80d303723122170c311180a37f472142b3885618e414f87e7096a300428785170fd2189c73683c7077616343f8429f8c720a7c600850f0a2e1fa425d8626853f12cc60687e883cf1fec0f387e9180a1ff431c829f06220a3c21584c90c4e143c60084b50fce0a9608e8e82851f132402f828e853f017c21a84c1051d079e3fd81e7086a017c26a828f8d6a09462e687f083cf02dc05a8301066a1f3c321847b0f221e2c05c806300aa0c4429c85171c861ff41a38f0d09661dcc5328327064a13ac6d2875103ce406418a875309a21bcc3f387b10566110413c883b161d093e2838d82846f1d5c0f9c275063506fe31e863f0fa5054602f8e7a829b13440a6413381f211b42eb412d898a28a2050c0811dc902764c18513131d01662038413081a2eb2022c237022a346402f8047043608dc0ae83cb077201141408dd71d8a16942cd85a1022a06fc152825100e6) (q (ReplayFast.packedGroup 6 0x47e00584308067002c019411780162efa078c0631ab902e6016845e816b04ec37b40a79e92048c6c683a28123141400581830122359c08f82368123060c0d78d791949019631a8063801616b2030c4bf1b1d017e11680558016362c6b3826b0ead0096005811f1f4d008633d8f228033092c751400f85c6269a005c00b001e0c3400784d9001e04a4721831100162f7c0108517003100862e7800e8033002c00784cb1031003e02a80f10622003c00c87a5096618f432b876b0e5e0084081811d06c9008602a80f10622003c00c87a50966018c005830b00c2017c268816c801f006400580210422003c3d5402180160c2c01080190f460c4402a801900ca018425a802507963b0c0ee8518804b045c012408f861619fc6fa406380160c2c18880190f461e9431e86570ed61cbc63e8da0804b18fc3cf402396de2c742c88b84804312fc15240198016006419588408033006426484ad00160c2c1ff80210cd203c41888023037e0b54081815b06b20c743be88010fa6196c3b587690e5e1bec233846b0c560dec16e88191bf62072011c0190992002c18583ff01e20d043f18311017202d429c8c7d102236843968bc510710066005830b07fe008407880b9016a0194030802303c63b0c72d80190a6e13a43e5806d10c10066078800b06160ffc01181e3022e01940308ec300420c4425a800b061604ac05c80b5014e018c00c8e410a6e193c27488090122285c1fb8b188047002c18581510206017c030816f03ba0ffc078831100ca018c0118117108238dc18e83490c6e2d1c04786570ee61d442a5842b079e162c012408f9022367c411402380160c2c0a8810300be01840b781dd07fe03c418880231022023c4118da10e5e1d342a5842b05da2192047c00b06160ffc01188110fc60544081805f00c205bc0ee80f106220194761850f0a921d343978467087e0a4442d823f011d008e005830b02a2040c02f806102de07741ff80f1062201940118ec30a1e15243a7876d0cb635843e84023837e0774005806500c6018402f8fb516de2c7453d834916be35b416c84850fa5008609a83ff01e20084053800b01720194031805f0032008c335867d06a60d445a38159046a162c21e8375079d056600580210cd60d44078867d045e02e4053843d06ea0092010c00b061605a4010866b02b202d407880b90a720c44031805f03ce09640f58b47078e2b720f5c00b0cfa029c1a582ef0629079e0318ad501960194030805f10660f1c590416983ce00840788311001602e405a805f0a720c2c4dd89cd0a8605a20f3c1e702b6059416a41e781e200840f1805f00160c2c4e541e39fd641aa0b4c1dd0016018402f81e3061605a20f1c1dd02b205844e4805f078e273a0acc00b00c2017c823402180ca01847618021022f002c0318061060a16ac08b408f80c62c72010c0f1017202d429b84550a1e11ec0ac8311001601842648291061639041e5863703ba023c3eb88090fa20084731408f82b2002c03187e310b608fc010834d1625008602f80631382019458b806114c6008418e8327064a0c5c18a8ecf011e2c6450b8ff70812031472e419d8a261f5a0acc00b061604aa078c0f1026b0c2c00540f189aa03c2095c00b00c2017c101819c8253135c078c00b00c2017c108816e81df14046ba40b7937a06444d7400f849e0f32005c0f1060203c400580ef05a608bc094880f070602dc0074129829a1ed2077c0f1061e214c07882d300160564427880509a2363c7418d9d102618fc0f386591dde1da205bcf59054e2f72007c06100be1344170400b801e03bc74c800f022a03c40778159016e18fc00582ab08c2029c030805f0032008c18884b50cae1dcc3a8812b046a1734094809302d600a431083bb1a3e0faa095c1e701e208bc0ac800f016e03bc31f8311096a195c3b987510ed22f1408a846100c2017c094816b09923d4440c412983ba05942a5842b05d903be3e3822f109d02de15980558f9608bc4294041845e0e22005c2b3001e062c0ac81e7017202dc05a806300c2017c02a811501de1eb4020847b0c8e04d40b584ad09aa0c4419a853906463d4439c856f0a2e367c09489d30f0604ac0698b2700721cdc11d800a826b079c0ee8205062204a61918362808301041598159001e03bc05c80b500ca01844118ec31016359429b40ef83ce18fc07781dd040a0c4425a86570eea1c3c191833e81df18fc0f3811500c2017c0b584ad0cae11243ba40418f5603bc0078159016e029c165818b01e2079c032806300c2017c08a8041047e298458489bf147a04a4240803902122c3435884d502ca1a541888ad303d601aa020c0b7014e0b2c2208647031603c40f3805508da12c4128865b09aa05943b587690ee61dd4188872f0e6a1d44387908f08ca01041ef823b026a078c00581eb107d002e005806a83c70c840f1833e826b0104323806500c2017c4e189b51f3e04a460081091efa04d2005c68f0d221ab4084800b089614543a943df80ca018c030805f161226fc7d08ad3019632a42018c0084a30454078830f08c2079c032806300c2017c0b581dd040a0c447f58b4d161a29c424282d90a921c3419f40ef801e02d4032806300c2017c128834107be3b0c72d82b301de216c148811502d608142df40ef84a2003c1a082b30316056405b80a70f5a) (ReplayFast.packedGroup 6 0xc941e5478382ae0f523bfd07b02511df62e68cac8ef702a47b04779821a04640194237846e3d3a399c2cb0b4908de39982368eef0c6c56d82368ecb06bc65241818a0a060404b476181560ae415085a48ebf18cc2ee475d92d2253a3adc22b0c911d664c7888703d22512130c261116622a425788a48c930c9432447578706404a05bc16502ce02da3a7c26f054d0de61bc80328e93177c2f0858107cd0de61db8378865300cc1f2832888830ff40418063088200ca39cc4270545110e26f8bbd0886251a39bc2ab1ea51cd62f6857b1ed51cce05d827715b519860d08d148123060c33080908e633d5c1058d988e5b3e8c77547218306141422d83e509f91c7e05f8f108e2b083c0b7470d9eae28a21bcc3e506f10e5e1b7839705451a7e33486628d3b045c34f4645831236622d3c3ff0b7114be060811f073e0f521aac52f06a90cbe19783168a4300244ce42538656094a236c52d0a5605421a8c57b06a102de05b89b086a33bcc1a8803285e319e417840098012177a234c0e51fb90ff62ef85e1010a018a1f9c27b06350f6e1fc8b1a85bf0fd458c41f18d1a0d620f2c2791ed9001e01c8037000d06fe06581f0833302fc762419584163ab2090c1bf009101560908055045e2322090c0551261041e7a0892280ab015448c81070cf6066431f86590eea1c3c3b48bc5086a11b2083c63f033219643b987510ed61b2c0838055120a04842d38bf902e621cc0f4819507f6152a090c0551232048408e814c8333015446c412180aa2432083c05507d504160c3831a80ab08bc02a869d0c7e19643b5812111062554365872f0e7e12244c5899d01de25fc0cc8105020e211c42487750e1e1da437d8bc5064619147668f1d028630a420982890a4207940c68e891a9e0b7c16783da8333110c4ce8deb08d212b41f983fd09be066421a850f1e891bde1fd831d1df20652090c22f0dee1c3442581208e1b08bc31f86590eea1c3c08d898a8def08bc4414121823a048202ac69d0c7e196402a81150eb614f43ba870f0ed22f140c58e9910ba217c0c183230c8a3b346148985067a104c06882890a42312a02ac22f13161bdc31f8659022a30344aa84b510961dcc3a880551f111bde117863f0d3a19643b48bc512de3d444c5469d845e2502244c4b51e150e162e1869c851f179c14742af819e01aa10cc2190912113a153c31b15b60aba090c2a7044e0e12089c12102260c92225c25916790e4e7e4844a8123280c04840d581aa0e4a379c0c520910bae06582ea8d7b170c7b942218b86088200cc57f00311ae62828d86825b14b40964475805e11d2277c07909dd16fe31985be8d6b0344745400d83760032193c319064d1ac61498ec88d5f0c64803433f86320cfa355c96f028625fa34fcdef070b0e141be84ce80ab141471e8d8703ba02342a4850f00a91a761108f711ee51a360b7911502e203d40b74479870a013c23c468b862a2b6c19a45479e1e151a343c4b5096625220f3c1e704f22b6a330cf571b3104ae09582d48cb7143433542c388720b0a28acf270a2907460e8851312cd19261288d888c8f3c5c81783d28c87061c7a7463d83b6075c251417b845604a4012817a8c6f0cbc18a42218c9e0882316c0d904fd189e2f3877e8c3b037478f4137830a04da309c1fd02d509ae185826b0c25185e18582ec8143028418b426b86160cbc159820d04d5184e33e835706b207ec0a841b18096013c0d8460f876e13da267c117099d180601783528bf308ac11981172025144605d80a90591098613085108bef13047b744cf821e133a2ebc5751f2d054e6ee8152852f09dc14b8ede8b6b0e0c7ac45b38bde389a2d7d1170c3116b632885f5049a16da0b6c0f902d9169e48284b511cd169678f827e8b43145c7f045798af2043a2cdc0ad017a08522bec5851f2d0a961be82a48adf0edc27f456b8062007c11a454792ca25e2297c14505e90b0e16186208a5302a441445258bda186228cc4330872030228acf871299144644e84b3113d13ae1988333018113a633d8eb108761882268c6690c3513361958eff1e4112fe0a082428957040c64644898a0215b42b48529023d11ce1258fd488e304ac646446d8c8a3c24614435188ae0d42235c3e500d9119e159831488bf09bc22f8e9a88c7179c7df445f8bce3efc18a444b845a35e40bf80f080bf060c6b8805f03b63662224c5011aa111061f285dc886319fc6fb43ff8bee17e406042fd9dfa0bf21fbc30118110f7e0558bda801f003c4d583ef07f226a21e6ca2f006e031434e4237851a0622005c00b046d04ce00581328143002c05042438016090a1e5c00b0ebd0ede00587568747002c3ae43758016175a087c00b021d0d9600586b886bb002c2d9435380160eda194c00b06510a66005829886a3002c79742578016095a1a5c00b18b90d260058db08683002c804433f80164202193c00b20fd0c960058d5e8643002c6f1431180163bd2177c00b08e10bb6005901485c7002c7f142e180163f420fac00b03e90b660058fba8583002c7bd42b380163442152c00b08e509ae005835c84a3002c702424f8016381a11dc00b0d3d07e60058dc083d7002c6e241e780160b020f1c00b0c5906fe00581f882d3002c6a9415980162f920a8c00b180504d60058be68257002c3bb412980162f32060c00b0181))) (q (q (ReplayFast.packedGroup 6 0x270402b80e715aa037450b80e9160a030c0b8840906f22c642a881ed08f6123c53185bb1ca22ae20f6c5510d46071c5898ab9067207b20b8c68f0e261a4c03b86b501922c4c581817108f61a8c58f840f0292298a0b8c38d1fee0d7c74e8b18826703a4582828901c6270402b80dd142e00dc03b80e715aa030c633868f02662c7c20981bb0ea504ce06180e301ba285c0738ad5138200dc63386910d3604cc55c818f011104ce348869b0d1e04cc58a80e9160a0a2407189c100ae037450b807701ce2b5406181710ea606dc53183f516323fcc0c586f282e310442068b171c322c62099c0e9160a0a2407189c100ae037450b803700ee039c56a80c3074e2c5c20883bb18ce1a3c38986b50ea62c4c0dd81b5036e2c7c55c8a630173038c073817101f6029405c847b093a12541c6835f06e902e607d80e301ce02a40528d0505e60d241b5821f17d204cc27880b889831c8c76a4497861a125a250c22904621e121f9c4d918410d560dc8752868b173423b8d1e865305fc1f98fc485eb099c13f42d985b2266a177c18706510b66117891682271734089429f84ea0cac6d5900b05fe37740f28354842709ac6ad82a9072507f60088fca80a72d845ac847d16bd010617a856700a607f4305829d1ba20f541eb83670cf60a7c02041fd80a60bd433d85650a02142414f85670c421df42e3821314520c047e48d9903fa062417782b080a70b6433d85650a0214242b3805306890bbe66f82ee868b0b540e4867b0c4217443be8fc906362fec00f85790ef1014e17a867b053e182c758821307aa0f5c68e83670083014c02042f58dca159a16cc2130ace0b6433d85650bce28a4646810d1fb23efc18b42d980aa0b6404181fc85b301542f8868a85771a4c344409b9fbe026a15bc6d30d7e1b5435b80f30b7605d423d84db0a610a2e1f88a2e840f081c06042759b563f2417f90651b5609d42ba8f2120160bfc16080f704a23b2c17a423b861e302211bc58108e10896003806a83ff1de47ed41f5843a0d4a0d8c0cb00dd061607a836b06e9054625384a308aa2fca096c943110a07a44c64029920207a446a401f886a05442e685c71d4a014c02384d5079e0044014856b086a19ec04a8083003e183c30f8257025a445a00fc029051a15ac10e8083003d054621a821d195a008414b822509aa05420b2c185065d05764e684dd137105462f7867b086a1494041815d02a238ec07084e907aa124c85c41518bde05440ff832f03aa159a0aec43505b2128471d823b0576057439440978b8e0a2c32887868053087411b401f854e0c2c1a98c430c89004604b8ea5009e012c35c8e9907d6025c752804b009e419400f81a9062e00441a283011b31007e04b80291d320fac83290031d4a020c00f850b0ba21304488401f82fa14640238053003e06c40fa8f590ba214c40b282b7122214542a38bb3173a0fbc5d841f583ea059436e44c191c623e43a089008053025c752804700a6007c10e80290cf610d414b83d70a4a13042d783d083d710cc1d140299d960fac80180971d4a013c02586b9008e014c00f808303d61ce401481a902fa1e1c28c83d707a2186426491168e7305940fa843307ad07ae04b817ba03a3a9204bce990b9a087404183eb1a3e0dfc04b8c6f087210cc801878f0a32093c0bd40978b9a0fac68f821d01061e3c1f585cd0106087468f825106fe0c4c39c85ef012e19a43108d0d03d600940d440978b9a347c04b82508e73186433480968e63018c2ee40c981921b82207c6b30e261214207904d1cf11c5601d806b20de032c56c46b1817602a416546a78a021cc42b381c91f9d198e11f887087cf386c1f3462d862a0a6c34545c581ca0b2a2d5c41b0c0513164e68aeb163e2e245b880cb0d610de658b840f163d050616a804f0456050416042f584660434192858d045613141bc82f48af311ac4cf457785220b52266c1e90a9513162e190210b9a0e5c88b8d7282270e0c089858c828318cc2bb8653028200ca1c0c62d0b490b1662182c50a7505362e687ed029a0e042bc42878b9e0a1a0a9c21b02a5055610d815488d71604235874e8747095c30c42f586560bd432884cc8523193433a85c50cc6052439c8ca2848704fc14883a3049616aa0aacf9d1bb6187a038c4c5027e0a441d081550b561a9c783863d049614ac12180c100e21c5239ccc2b05f50bbe21283ce854b0a9417746878e7217720d5c6870eb9042e0bf810b03550e5e1cd839680cb045c03246dd873a0f3a135c26f0d15063636e8de5031a3642107cfc90f2a414c1f1826a83ff07fc107479b88920c161378d79060a2b6c0178188854f0b5483282a68f2b171c3c347378ed21dd45e2870f0ce21cdc19d47358b8e1cd20bdc0af02f5017e7e4805e8d7702fc35d430580da1d141f3414f860a0cac0a74793861610c21ffc26f1aba2b6c1ff80088e5307fc05e856703b619fc18c835903fe0542307c43700e61ca22d9c081010a13ea16cc44f1d61088e16c860e8283050411144778aea178c2d98fee822718cc089847685eb36ac7908ddd05e90b264ae84b112e908666ef821905910bd677e82f48f2314e47e184270c3d1e3e1c3837f05c1084e1088f3e841f084c12b41fd83fa083c12b42fd85fa0c5a3c5c27108cd1e262f685c700411e1e2f68fcb20a6409c25485b88f0b) (ReplayFast.packedGroup 6 0x2c6c00b8b1d031633f41fc8a1703420adc55c4017802e0392064c18b01ad005e064814914c6056c56a8b1b02be270420180d300062c5401d906f06c232a434786910d261acc1fc8a17002e198455c401785d6120c24381b700ae034c03c80f319de005c16785710ec6164c37e90ad05b903660698543081e1b4417440d780060fe406acd15142d02961f78b19083e08047d185388113051c4e040159c6600545f78ad50b76072455c404d828a2b52002c6890d2a1a14026847d09022c7c531814515aa15142de8ab907e20012026ce33006e2fbc36b8b19096e151429f8ad5163e127c55c81450b76298a01ec3b3138100e665e8a16806f41cc344403582ae2b5200ac48105d5002e0e484f30171001624f8b18800700f458d801500060014203840308022c8c58b8b190926126470740058492285c01b8b1d01ae270406c8ad5007a2c6c2a28caf000611ec0448b150492285c06c8ad501ae270400a803d163602940028039147e002c58b82eb14c6127424a81848017000c23d8089162a092450b80d915aa036c06b89c1002a030c24d83ab14c62d1c0db87028007022458a8037163a035c4e08249142e036456a803d1636151406d8b0500ae005406180a9014a037c58b840300162c8c14480d5039632bc3918a63000600e435a87531a0a28fc58981b501ea0bcc55c836b06ea13c401a400b807a2c6c06f8b170806092450b8089162a013401b8b1d01ae270406c8ad501b62c1400a80ad01ce319c0d880031f3203ec589844f19d6002c280867b0ad903ee02b86b50981039e01e8b1b01be2c5c2018249142e00dc58e80d71382036456a86990e563b52005c0ad014a113c67a90570b2e13c400540df81ce022601b8b1d01ae27041248a1701b22b5401e8b1b0a8a036c582801506f6022438a86950d321a1439580d507de2c8c58c836f02e2027c0df833706722c4c7c58eab1a46167c1eb40d7807a2c6c06b8a1701be0fe458a40df81be0eb458b40df81ae285c06f8ad5006e2c7400a803d163603ec58a83f116320da481f849f09b62ae40c781b5038e188c0ba8a3f01e604ca0e3c6c70e561a820bbc4810267051c53140fb81ae04cc50b403781f6285c01b8b15026700f41ed4037878602940568015015600dc58b80fb02662b540fc8b051382285c01e8b1b07f22c540bb8693078207b20bbc01501f6285c01e8b1b07e22c641fc8b1506d2127c55c84530816029405680ab006e2c5c0998ad503f22c14201805d1a821234247863514c617540de8e25164504ce50b89c1007a2c6c15d81330d821b541fc8b1502ee07062de83f11572410458c4177807a2c6c29e877b09b60fc458c84f31572063c0da8176826711ec24782eb14c503ee00a803701122c54064c3c11641022606b89c1162e030c01d8b2100d61a3c34c86930e5600f458d87130d2e11ec06c8ad501b62c14201805d01860fbc2178b190a7a071c55c8079036a00ac3708b2301122c0a00ac03d16362c7c064853f163a0054072cb17006f0ed45904015815202ac056803d16362c7c2a18ad503c6285c06f89c1006e0394582853f163a03ec58c83f9002a2c545918289202e0f047cc40fb807a2c6c2a18ad5015202ac05681e304c903260998249142d00560728b0501be270401e8b1b080a02b41fc82e5162a2c0c713801505761bb200ac28306d201741318217002a0d0422e843b019207040e28ab901f6298a21dcc690d260e340f684851a5e0fee0a28a6286bf0f1459042e587f23a741b48b14849300f41fd8b1a83731a3c344413382662c5c58f81b9163200f458d8b1f07de2c5458c807d01b22b5406d8b0500ba00f458d82e516060a0c12442e5809a09ec752858b164106e601e8b1b080a030c21780d915aa035c4e0803d1636030c3928c69001a036c58280d7138200f458d80ad05120a0c5918b030bb20fa41af87550b1e0ac2099c13303722c641b782e5142e036c21d42e5963e04cc0dc8b1906de0b944e080e108772c14144828316463a7458142e5807a2c6c20280c30d1219b434c426587e2285a0f6cf990d0506e601e8b1b07de039a099c03d16362c7c2028133142e035c06c817113822b5401e8b1b0186003602b87250e461a4c006800300d505c601e8b1b018610ba099c03d16360fe4073cb1501c70eac59040dd87f2285a05cc3ef163102262ec905f0b2e38a201ec0c301ba038c50b89c1006e01ac347871302662c8c06e8a1701ce2b5401e8089013e06ec0dc81b5036e2c7c5898ab914c60b947f98b1907ea2c5405c83a7162d0226348869b01c627040738ad501ba285c0448a3f03221bca044c03d163a1a4434d868f0e2604cc59180e31382037450b803701ce2b540748b05018602a40b881ed162e09941de8b150cca2c7c044818b031e2ae407b8e8c84cb1a4434d86931382015c1e986470a6a176458186e10de60de40c784f3157107b61b7868f0dd204cc59180e9160a3a74581828304c905c606e8a17163207b458b83a702e107b601e8b1d0d1e1c4c0998b2301c6270402b80dd142e01dc0738ad501d22c1405484091fee40d435a847b08fa163c5898b1f1a02183421d879082e30fd458a403d81ce2b540998b2303da037450b803d147e0ebc0b8403d8d221a6c01e41ed837606e40db8b1f1626298c24786a282e32c5c34a86850d1e1acc0998b2301c6)) (q (ReplayFast.packedGroup 6 0x2c54005814713821a2434787130cca2c7c7f9803c8027000c0058d15142e003458d8017163a001458a84811a121c7434c868900290036002800d1629001600b8b1d0016000429e800301c62c5c02e80051636181c50b807700262c64204803513821a2406280370d1e1a5423d847d09021a1458f8a630832155c0ec8ad50e5a16f455c8081018213ac1408355162500d600283bf1635004e00b800516360efc4e08369010a002c3038a1701c62c5c0288b1d0d121a3c34a86b30d0a1b5c0098461071204a407a80f714c62ae424085ba8027005c58e800b000214f481b84b714c611f407a8145163e3b3c01f400581c62c5c00b8b1d0016000c20180050e4a1c8c3498d15142e1a244e0814702ae298c56a8481036e004a002c0e3000a00d400b842b00a200e41c4858b07a900fe55c85bd15a900e60718b17002e2c740ab86a115a900d60058003006900160058003000a00d61b48b191a960992002c461162e0d7c4e08017163a00d40028a16806b000c0058d14802f1354000400d81ae002e000853d0316002c50b81a703422b5455c81b5002e2c540068b1b01a607bc36a869320de270401a815f163900d6000800b142e005c58a800d1636069c56a81a1157206d429e818b01a607bc36a869320de2704634803500722c5c0bb8696807312a405c4035802e2c540068b1b0016285c0d38ad503422ae40da80010a7a062c06981ef0daa1a4c83789c10da61afc26d90430265003600b8b150016285c0d38ad503422ae40da8001031614f400689c10076032c0f786d50d2601aa00bc00b142e069c56a81a1157206d40c58001002e0e9c01a83bf138100d629e80cb03de1a147d2859d04f615545828b0306f217fa00bc00b142e069c56a81a1157206d40c580010a7a2c6c06981ef0db21cac00b8b17080610ba00bc017075a270200bc00b142e069c56a81a1157206d4000853d03162c6c06981ef0daa1a4c03381b11a1a0eac5a3400b801627040c586890d221a6c379400b806a00e458d800100162c5400b815f163a062c29e83ad162e100c09981b705d2120400986d08073002c1df8b14802f031c1028ad48017002c06280c7006a2702005c00100162c7400b8a6302be062c29e89c107f22c6c2af8ad505d20aec36a4017802e002e0058a630072022401ecab9000214f434486950d0a16f402640398016298c0c5800103362b541fc8b1b028e27040bc8555163d002e256800b090211fc58b8b1f000204941fc8b1b0766155c0b7400b8002062c01c871900160fe458b8b1b07ea2c6425484db007a2ae40de8126807b062c70c819b163e2b540bc803c8073062c000853d17de1a142dd82e91572066c56a400b86c200fc29e8ffb0cca0e3458d8b1f013e155c6818ad4800304540018d150002002c00ac9c1001b0f24590400b942e01dc000800d082a002c58a800300ae1a24062868f0d261c4c59083c707622c7458b8665163e10f430a86110c122c145918289082231b468481b308f61e42006c00d002a005e0a48b1c802b2c840058b15163200541fa8a16802b2c6400083b1162e10240058b15000600340a389c10076015c03e807f01be062c0d381a115aa2ae40658c6702f206d43478b1f0ea610640ec82810181003658c80010006298c59083c707620f2458e8b1713821204006803701a900360058b1500760fd450b81a703422b5455c842918cd002e00083bd1641000658d8017163a00042a28ad5028a298c58d8017163a00042a28ad5001a2c7c0058b1500de2c5c24080a5078a270400a8e3317de16ec55c84f3163200dc01c40a594c6005c58e806f163600042a2878315a901be58d800b162a000400b8b1d0a8a2b54064800d163e108c052847b040100060058b15163601bc0a28a630002032620180c88003003458f806f002e2c74000847b09022c5c2118200800301bc0068b1f0006029458b8001038606f45898ab903363b64105834c814b003458f81cf00162c540288b1b00060d9c1d6842313823f2406780c10502372c55c80f703363b643c580328003005c58e8b1b0002004c34780a5055e2702052c15700df002c58a835f00dd004e38986b3071a004c097406f96362b540068b1f00162c544e0811501be285c34486950d0a0702006c00b162a005c58e8b1b001a062c0378a63028e270406c8ad503763afc63280a50daa11f43498b170d120eac50b8d0d168d036603783fa814b3afc3428e33019101be58d8017163a002c58a80a500de2702052c00d03162c6c0058b15075a2c5c06c8034801b2c6c00b8b1d00162c540068ad5028a298c052806f80de03260718b1680df033c0e28001081e3ae2006c01700162c5400681dd06be05ba006cb1b002e2c7429f814713821dbc0dd80d30e4a1c9c00686930d0a1a2403781bf142e0ab462a8b048017005c58e8b1b00162c7c06d8ad501ba298c0a389c1019205e206ec0d301ba2ae407980c91915037606b81a101b9036e58d800b163e101400b8b1d0a7e0514531847f01b6071455c81c909b6148c0ab874713821a4c83740db80162c7c00b8b1d1636051453186f117de1a5483780a582ae2702005c0db15aa055c00b80db15aa05145318b1b138241bc34786b300162ae42dd847b0149036e1bd801701b6298c0ec8147079e108c24d853881b72c6c06d80d681bf000c68a40db836e) (ReplayFast.packedGroup 6 0xc746f985e081eb017c07380470f2d03260738083008e032441a40e781ea020c02f879910be19d46ca85010a0620f44068d570d9621242e580e7095e19ba07ac0df0ff1017e60b805f1d32219a02fcc1700be3b2c3f2405f982e210c3e68c1701be1ffc19180f5105e0b5c02f40f580f201f46b78c7f1831039e32f881e81c7134c01f40df8106021626c803e81071f34117885480bb020c16c83031ef20a4404182d9182e020c16c805d07e619a432682271f923de4027830309220bec07a803306e6386c1a482f703ae2f0c23585fb028a051c7e68149010a09e413d8313079e375467181d116ee2dac26283f501bd02161138f79009e3f2478a83b7053e2f0c326830309220bec07a80331c360bdc19883f30cd23f3427b85290e650176042808305b23de402782351d4a017410f8520810b020c14382d881073b2c64087730ea202140418fc901c62454002891310e215d416088f11206039625985a0810b08bc0428fcd12d9038e0718fcd11e1038e042890a818b1d3c646408599023f24113822d010a265c058c26f05de35e2042c14312f9020e14f8083045e24fa041c29f11ad02066f68072805315ac43789010f822354014890f0102046c19e88c5063a07d418a40818e161db44868f2d068e242c39a88ee80e7020c04280b1016637a2030c2bf0702391a016c44d202630341be802d1816168c283850308de01840408073202203142cd8bec818b12ec22684b902d60eb472d868681033bf46bc4073889a12ec79880610b46140c016837d17c63b0c07084a9073a09a430185dc80c300b403080811af101861be802d0b46140c030846f0cd2113418484bb006604ec062816b077e0f141d680730202186425181d504ad03161be844d061200b42d1850300c200cc09d85071816303425d859b1c4e09bc2f1874907020b8c5f140618b0609b4070402d80c20df41c1844d0612303425d83f706320c5c19f8efd018a12e4016864b181601544cf40c59f920314019406181c6047425d863d181a0fdc1ee806101ca3b0c77e8c0b1b31039629b8c0b0e3d038e25d83ad01c607340eb838f02dd038e1d6837d1f92089c2268309181a12ec267810f006604ec841816b02021b8c739831304fd03862ef86db0bc5037e50d89ad04b2289a062c21d1e262fea047c2b3062d00fe186803e805b00b400e8585062100fe33c86670ba2302c01f86790cce023c2e7898c807f00fc33c86671bc214f42e789570e36037a01fc0e10cf20bc46f08307124e3af401f80b8811f19e416a8de101c60844218808f032a0312070c6790cce0bc42e885cf1331023e33c82d5009e199c2e882f11f923784047810d01c2038c68080f081c7084433c86671bc20c1c2b383c903e1037e2578679061a0b540818da10e5e1d342a481dd1c920d6206ec0dd01c612c406f895481c725bc06fc0df000a0b22070c67f04221e4c047829b0431037e0d580dd823a302c646805481b73b2c695805481b341940f2408d8cfa02343c040a181420d6a023d07b008d035e7e4846681ab15fc23940b782c202da069c5b30445033e119875a819716041cb40c98a02364a063c677098603165fa84d7178640a42b483c90e5902e6447822f117102be74c8d5b0ec209aa055c3030aed02961bf8dfa81470ae417a408d802238e41a240898aea1fb2035c5cf21190016077800501123cfa002c22f00d60014162877c80d702940028fc9089e056433d808918f100167e4800508da1df2002c06b1f920014055852d0a56023433d8c9d0b0e0794051862c815714ac0358fc9000a19ec04682b10c3d0016295852d0cf617042b9864f015605a42fa80050c3502ae2e0852d0cf604d431080e10bed02962e6802081470b0429d409f9e4a1862046c54d1ae9022633d8d750aba156c2a780410c3e01ac0f2822f1a4a0c52037c44b138901ae2e685751d3219ec3358501060a163400f847680bb09c47a54057805a190a028c21d009b09dc7ae8edc808f15d40368229046241f41f28032807f08fc000403d9c7618b201dc08d04fd00e64e88259169100de31d89d0806b3af40004027929a08bc4704017802e08847e48140802f3f2400b857304360b041c240179d7a375c0588140802b36b4711400b9f9200541bf800b025100567e4800b008e0036192858c8017423402282210016162400a801707860eb4023803502763b0c01386870019009e09d802f004e00b424f841f1c4e1de437a4035804e00b425f4017808e004e1858012802b00bc013802d008e185c00583c3075a0efc22c802f004e00b409d8073183e3b0c806801503fe075424f82571ae5005609d8459004e00b400a82d3020208bc0ea8297026a19ec22c813b0202075405a83150e3e14da005c00b002b011c009c02f004e00b4176400b89920c0409d8459002e129400a83b3073a347c017802d008a088402380131b12327433d82d3001602d464b40139a3e423400940178c5e163200ac13b1cb61632009c30b001b01544d1400b815e07540518032800b02ac14e90748007015c0658c310005000616a800b000a2c540068001162e0ec4590400d81ae2c6a001c03b18cd00060028b150016000c68a8a1705be000c0058d15142e003458d838b002e2c74000853d002a298c240801306f2155c56a803520c62ae201ac6a50b79005600b8b1d000a)))) (q (q (ReplayFast.packedGroup 6 0x19645e48e630ed21dd437d870f06760a2420983231e3a06ec06885eb0e0a1cec00b807f00b60b6a015c32305ae02d409d82ab005619ec1478bc8805704ec16b832300aa18fc05c890f109a19645e48e63047e1dc43b485e919121d2c5e286fb04de06ec0158bfd05b60d3c35b813482770c8c31f86590eea1c3c19d40b58646163c31f80550cb22f2473187750bce1c3c09d811b0a2e144c43d887d005221a475e8711045a08fc000844105a602d209dc63f0cb21dd438787690df61dc43a58323179217a4731883110fe3c7419d81df00561adc457823f17fa0b6c314813585a239e42ca40618636358c15f827f034a0c2c0304133a04e419a097c1db06ba3662093c0bd015a07aa04dc17f1f161c7c127809a824b0c5418d831d02e63e12091c68d062d018e0bf8062823b0f241df8d1e822b00441a241138b72109c84940ff8bfa1aba069cf1b01a503f60c3856e81f325b411788f081bb24dc11788ce80fb01f44ed409f813e186a036c26f0e8a01b479a83e6802b0c0400a40478662093472f4003808e000a015c047005503560238e6880ff011c70e4019808e1c5a00bc0470d51005600c85c30ae6005c7ea8b73002a163c02289cf01ba106c07e8f5b16f240d438e869901aa01fc3448a2e81ab170c00b8b730b1e005406e841b003203f47ad8b79206a1c645f7857301aa094407c8dac81bb15cc2e180171faa011400c8b7301aa00541ea811d07a1006606e8017802a15cc328839b0b623ea43bf85c31e2e2de400c8b7f002e0ea408940178b86005478b8b7900322dfc32885730b623ea400b80ff06c9005e6fd85c30b1e0eb44e780150b62000416b801707062e0c1b683a10ae6045400285ad04c235645a38b2d1a1a385c5178c4f037104561b6891c81fb15cc2c640198b8615cc08a4015802e170c2b986510b6e3abc00c824d002a03f408ac3a70b1900562b985c30b6e41ec6b98fbd002a0edc25440fd8b862dfc78b811507520eb407e41158b862de4089c3ef16d903f62b985c30b6e0db41eb8863002a094407e816c802f005c35e8114802f044c2b985c301aa2dcc00b8b8301ba163408ec5c307762dfc08e8b7908420dda08ec58f206a1c645f785c31eca03e412880ff80fe0a2a07cc2d701da03f407f8a7f18a22b2a06ec5c30ae60354328907b1a3e094407c82d4802f170c2b98fd5002e01141268b7301aa194416b84ad01ba0f4c1ea907b06fe0e1c00a8251079603b407e80ff056a29fc565816316f1044e2e18017022a15cc328839f073616c40898fa916fe04743bf80dc822b15cc2e186510b6e3abc00c8045073e0e6c0898b7f022a04765c183a91a3e2db41f483ef16f1045625680dd07ae41ec6b98387079612a2089c3af074e2e0c68f80dc8223115c1cc8ef6821f1c7c67540d981b20d5a01ecf8b0079036606c8314820319a433340df81be19aa00ec5130a3e2492009c01d002503d606782330025039e33a8f3c8193389c68f40c792fa11444bc40a78ba23cea046c23f061e00d2041c30b006901f65aa8259165501ee5a183b5167d01e618f85d280eb2624457823f125501a67e483830bf101960c180110635017e0238465088e1114626404d8c72078428e87d6808f011c422808300ea01a4032807b0ed22f14365805f009a1ef46ab878c80bf017c02380a7011a00446068315063a151c611407580ca1f22034c06500f6141c6ba87c880cb017c1378adb00f608b46ad8075044e031c16a80790a160e4c194866b055201a4032407980f6089c02f8d790e7e03240c3802d045e01e403e881b09ce209a064c0c705aa017c1378adb045a35e46ad807501e201940c482a900d2393a063c05f00ea048c235810e811b01d4089407b811a031c3df807d00f21cfc6a787bb0d96013403d878d1aae1ef400287c880f7017c03a807a818f01f403c873f011a353c02f8075045e089c11680b1104d0236403822f0f6d017e023804d066e015403c8c810ed61cfc365884900ea01f442f8005107a35bc6ab882b0f3217340c18d7108ea1e0456582e709410136041805f0ed22f140268851011a011c31c88491ac603ec3df408d8ed61cfc03c807d104e353c063404d845e01343e4407b830201de3908128809b08cc115822f00ea01dc03d867d1ac6023429980cf0b9a024c06480df009a288206fc00501121432064c02f0cfa01d40c38057064e0cbc277832d06960e8a063cc0b100d020e640804680bf1ecc11787f2808f017c06f80470f65017e0238083061e017c3d785770f91017e0238083061e017c03c8323019207740f487bd0986031c3dc85011b721eea064c05f010601e403b8f1d0e12303c36581030325017e02f878d008f0324023808301be01e403e80e702021fbc41280f5004e044436686c90dfe1cf427384e309ca3b1c40b850f0c4a18ac32584bd07ee12943ec81251b0104460418c1101cd03d607a8824820308bc08040f580f201f403b80f51a9d04060238827010619dc073807900fa01dc3358507100e366c6a740f58e861b3c0cb8103181e020a064c0c901cf017c11787968193011c04180df00f201f403b80c90fd6366c6b740c9808e01e403e8d570d921cf46b7822f104d011e06480df01ce011c3f940c98192039c04180f51aae1b245e28101008e2142080c6750cd604443e1864101f709bc6bc8d5b09da) (q (ReplayFast.packedGroup 6 0x16c44080150c7219544a990230cba1da45e2801300ee01fc010899901f6358a00ac8c50026005c00a823f1215005600a80130105005602d88c48027004c0168021002a1e244874015805a004c00a8021121e083c0fe8028805b117c010401580260054020890e802b005400980210f1219442bd8635087e320401685c720a615ec328863509ea3f2c80783170d864192020c0210af61944036402d8ed22f143b5873f00fe151c26f83d91a7a179c7294015805a004e02080210caa08bc7f68dfb002a01140098051009a1a0432d40518456008483d8233014a185a009c021014a08bc022857b01c209cc83d82330456005401980410026037c83d80a51bf6170c11582c7009a03fc04a82ed05a6135430780510c2614ba028c4d51bf6170c83d811d075a1c342d340458466008483d80a5045600cc2e18351002a037c14c80450b5204142ec8187210e044c07e4045804208cc83d80a5045600cc00a80df1bf6170c02085b9075a004c010907b053208bc00b82c7168e0b4c04e4041804241ec2bd85c11e9a3f2c2f690531f7a08741b480330082005404b820f008901062f686de804301046058021045e246404383eb008200846b1850d1f92015a020c021045e015433480410b9a014464088d90c723ccc39b40558042021c04d822b045e01543e28601019d015e02b80ce81371954674404180822462043c0210082001448c4041845e0086486899d004225541fb80868043036c4418021131612d464087730ea21dac3658087029e25040f484cd0dee1b12010cc81004203bc35540218082194c7e48d7501de19ec06d8435004205542be82fd063a0ccc5e48fd90bce3ab414a40419aea015421a80411dc6118c1ad408780aa37b406d80870bce3b8c21984390c3a0acc05180a0810f015433e8bc9063a036200bc087045e005a03bc4b50cba1dcc3a8876b0e7e1cbc0c6406587d6060483d8076802f021c00b80651111005e640876b0e5e026c043888f0b9a1f1400b84b50b32033c017818700ae347c1bd8eed020604e404ec129190a061c09b8d988137005c03f888f0f8a021c0a687411111021e31c87a9002e32043b48bc5111a08b445b8d5b1af20c743388ef10bce01fc0c380f080e3045c3ab4065845e1f140a6888e802f01c40438065113222bc44980171d3202e2043c013010e08cc1158fc90c9202e2043c8af0f26223415f80b880e30c047658065115e02e416a888d116e03bc3a74065845e0194002888e80cb08bc445405f89ee01fa026c37f0aea41ec1158129004a0604070809b0f1d00c62858479054a00c42c18140808f019408a40459ae63fbc1f1827301a6027a016c02d027e0c0412084c9008a05ba016c02d008e0c047e68fc900e1011e026802d027e194c057805f1e6e094c023813d0496166c10a809d099205448958b8280bf0c04016404d9f9a00b60ee80af005a0844099402d815e01340168c0b0051013605780dd02620c2c026805f00ea00d202fc0af009a20dc26480dd02620c2c0fd864f0742056c1f684a3048e16fc095824519b501360ee80af09920374098820d061601340fd808700be041c1d0813b02b7051416a413b8c9e129c04e84a3033216fa083c8a1006a08fc4a9405f8c7e017a043c63f096a017e32b87730ea2152c78f8a2b07e20fe45ba8b6906d2426a026c1070fb6248c43c892b112618e43eb8657009a143c28d85130ed61dcc03f872f0ea211542a58f31125e00d411c823d1e3e28ac043842d07f2017a098c05b124103760ee8337026502be0ee8205181a080c76580dd00aa02bc09d40dd84063b2c1028055181a07740ad81070c7e04c406e415b84063b2c02a81dd0cba1dd438780dd867a0c74401890f00220c52057c0dd0c72067449e409d895a12e41d086ee80c3244404e8945133e09bc03089a0813b027444389111d960cdc109899e813b056c0c580af131e027420e89350602057c0bd877682bf056c057809d066e263c20e89350602062c3ac8857191a11c411683f7020600c44ac8e4d12e6090c6c240af83160cdc0ad8911133e1d3c64680af1341056e42b899f122205661378d79044e08b417740418a9e158c2ad80411dc5036618580d882932dac5b384dd1591050e331886a81af09cc06b4141843a038209dc09100fd04ce02d86391242015464488031189034e2ba8fbd0cd2347c33e800501a6061c7ab8d990bae14e206fc4e10265029e2e7858c811b0c54345871f05521d2203fc07f182e04ec05380df011a0154109807e8277029c06f808d00aa04ec03f811511f104ee053813b01be023402a413b811a037c03f821311f904d615f8d6304de1c040d2831a81bf34ac03f40a7930608bc0538986818f15d467f8fef01c2029483c8314814f01fc08a8780811b3b2c03fc07f014e22ac43e80df1252031c046897c818f163c24b85c9018e24ec08d8553083a1c1c4b0850f178a131c795848a81bf02ac4c0407f814e01fc4c140a7845e23f403f80a711fd00862e38cad004217cc0f3407f80fe25fc03f822f11f501fe06f822f026a01fc47e4135845e3f2447e8575045e00146c480cf01120dec640877511be1c3c7f888ed0bae230443688d1023623da06fc2a7016a016c1808928816b0c2c153407f8cfa037a02dc2d700aa005c46a8d5b04de00ae7c5803d0b49005e01583230c7e) (ReplayFast.packedGroup 6 0xb400b80091a5200cc7658013024a004400d4033805a0082004c0451f9200ec3358009007a01340f980430092010418b831b00660a8409040498076010c0f980610ab20122026c02d17f100f6026803d00aa002a004c03b005a0fac028800900aa00f402d84270ebd0146801831a801300ec01683eb008607cc00480498092042c01940098076002401e81cf19c9002601683eb00a200ec02181f300ca06bc17080331f160c6c00480410bb6382484940658182073418b405183ee081a021c04300a2016a01ec0450076017201bc0f7207500d62e685750072382483d858d06fe033c0238317063600d47c5871f007a04bc02b80611d3a134201ac67d006a00dc047406389b614da030c4f900fd017627d807e80b713f403f405789fe01fa02ac3e300fd01461f2807e809b149c03f404b89e601fa023c18700fd01160c1807e8087116c03f404188ba01fa01dc50500fd00e622a807e806f02cc09340358cfa0b0a018c575014d00be01281e9002900b6117800680530014003c00700c1009e0038910804b001c43b4021800e23aa00dc0071239005e0038908802b001c46e4013800e2332007c00711e9002e0058007045e267a005c007123500267c8807e800f00240108007045e41ec005822b0a12003c0a58250801f001c0048021045e011c2da8575002632043b5873f001e02b415183d9002a05cc0c1807f1a9e23a200ac0210012004c2ba8655000e08bc83d8047001e002c21b90df041202a468f822b057a142400a8153002e1d940d68d9905a60094021805d000200e40658079006e1644256825900f5003e0048021000e08bc83d8047001608cc28480931f8a04a439080c704e6003c08f85631e09003e0108009000e08bc83d80470016142411980931f8a04a4065866b001e1d940d685611f19003e0108007001208bc83d80470016142411980931f8a04a439080c704e6004c2ba817d01820f843438f948017001c0108009045e011c00d807f0016003c25a8906801f001c010800920f6006c03f800b095a00c40078c8080370024003822f00c9002e0038021001219743b5872f001637ac2da800f804e1da45e2876d001e3d1a005c0070042002432e8769178a16d4005801b004e003e1ec86271ae5002e08182d5001208cc0098007004208bc023865d0ed61cbc00a857502a6005c0058e9107b20dec6b986bb21be16ac04983f507de289450c8a3504b2059c007401b800e00242da80271efe3202005c10309b6001c0108009045e011c2ba801319021dac39f8d4f02e6002c00d81a90096024c05480ad05aa0c5c1518d9905ce0f9a00dc2d506023f3a00ac02100121954003822f20f6011c2ba8013058e3d7c28884691f820af415180c121da34341ec80e900ca12a403f80c900f212b4640876b0e5e1cfc00a8deb1ece353a00ac0210012001c1178047058e0af47af857500ca004c1518c810eda302c03f83d91e8e009a005cd2b000d0026004800b121d00260058009000e008400a801b003f0244008808c803700840038fc91ac61414146856b002218dc0708315063618cc317832d033e0694302851901d6095c74f40158016001c00a8d6300220c5418d834303460b5200ac00b000e0044004862c801700240038021001604d4109400b804209bc003818b0026005c32a85d300e632043b886e70016022c00a803b1af200d403183fe802b09bc155827d04b6097c6ad8343079a2cb2005c0210012084c00340099d96001e004822f004241ec119822b002a1a7400588e9000e15d41608c810ed61cbc18082d50206423c47940158042001c13a800b0042002483d80070aea0b041178c810ee61d4446d88f310ea039448340099f92002c00380130042243c6ad826f066208dc004400b800e002c010801501de031200ac00b000e08b4117802119021dac39f8013002a01fc18083f71f9a3234086850d0a8e14c42218b871f920f6472b8730802b002c113822d00423f24058400b8016006c0148007002a008200dc02104ea001a00ad07b04560d4c01780cf0ad5002e0108007000a15ac077801f01c218cc317858319f2006c1a94007800e0c2c00b8021002600541178007001600b475e8001047e232a01ac0bf01ad00b62ba907b019e19f42e68533024e42540b280c08017001c00a802120f603d400a822f00262452003c007002a08bc0108013122a001404488c710e2235c481848911c9001e00a822f005a008483d80131d7a005c005823f000215d479687750e1e1dc4373825d000e019c16987690df621d401a84d511b60c8c78e82db03ba026201acf2d0eea1c3c46d811b120d001e119822b00e2033400082d3055608bc32a80051b12033c2e68e0301da28745208007044a1a443568109016e06445958f1d11a5002e01682ab002e004c01080151d7a08ac119822f0aea41ec46580051b1202242e6837b06fe380c176886b118622f47f880b7096a22fc005807c805b005c00a822f1db6232c00a822f002e3b6c6488f2d0eea1c3c0098005028622ec79c88c2802b0054010802d1006016c09881331cc621e449981dd03d2143c79f892a805b00540108081005a3cb43b48bc5006a056403f88030ce500d600a80210102004c1858035025601d42c0879a805b0084009892f00b600b44c48449016900b6009892f00b6302c29e8013125e))) (q (q (ReplayFast.packedGroup 5 0x1a7a007c009001600842c7800d0046003c5af8a7308fe2d82007c005000e09540008293204200fc009871f066a0e9467881b303a607341b880570292003c5c38b7715d60ee4206800302b9003e007801c80472a045c4847f17090086002803f000e163c12a8001001a004c53e85fd021e00b2004c0050b1e002426c8005000e0034009803f1e86180c4b585ab0e3e109c0154009800a001c00680130042002c01f8f43004617f44b5800916c22d7c29f8b6307622d72010c00500421364011c005000e163c12a8001001a004c01f8f43021e25ac53e842316c608041d88394804300142c78013001240840058f4312d600840118b81170e15141d88b7c804715042a18b8307622dea010c005007e001c006802316ca00845774023800a3d0c01f80070b1e0954000800d00460ee41d88059004e00ae5b085e516bd009e002803f000e3e2c19a82cb0366073456e8a5501aa26ea011c007001a2d8c5768021839a0cd2005c4d90009002600280070b1e0954000800d00261bac71f85d112d629f426c8005000200fc0118541066a0734572859115dd001e0028013017602fc010800b185e0a841548001010a039c26c8417182e0f7c0138009000e3bac015802f0dd6008c71f802d079225ac2a08ae6805f00141d2837120420ee4080805e805b00040118e3f08fe1d9a015c0050016021405d80210542366401382d50232040c023823b082e039c15483fd01f200a600680131322367c4ae4027800a021416a8119182e192c01c806b005633e2005c005001a004c00d800b07be2b8c18a82d5043a099c07384d9082e301c5af86f9004202ec006801300122d842a0896b08fe11f45398b59059a40c48108056804b105c002400f801e08fc0144021800a02ec00d82d51b32305c01b401b810a001200bc2870009003600284d9000a0b54027831d062a087418b80f71f92005c12885cf0019005e002831d062a41947a1899c802b055c6074013800a005c5fa801307920b540ab80148027001433b866b000a135c00984c30036001c0b7401b800a303c00b84d700261574353401781c6001200ac00509a6004c33b86a70ad9004e5e18004801f147c28988a68017305c002400785aa051c0a282cd024500160028069000d002605d8c14800b00b400d80270f8a008400280170012002c012800f0a2e03d400a802f083a393425580128053147c07c401f84ea0cac6d5829f05fe402c0f2865107220be2005c0090036002c0038575006a007c7e48025002e144c07a8015083a0b04009401f800a009a008c0690476001a004c009005a00a400d40099a5600b41f580090d023b2c016801e8013) (ReplayFast.packedGroup 4 0x74c16a8adb17f6040c0868779022203e4014800520ca09440184001800a039c00280250006000407c800d001208ec26c8b5f095e256a004c0250006004c4c94001800a0024003802504aa0004009806b00ea001460284c71f06132c006800b00de0f2400a8394801700345a285c50729002600280250006002403588b4801300140098025000622c400680f9047613646d388a280070014003858f04aa00040068013000611ec2658a951f06301433480091826002c6cb8b6514fa0a4c1ce83ab0762126c031832116ae2d7453980c3080e372c563804b07de2d6a005c58f001a02f40d981d503b2073c3588603158e29cc5718b3d16ca29f407980d1050a0ec400c840716b900260028003098e132c3258007022200242fe8fc9066a0b545f181d317f6013c1884009800a163c0018009098e3e0c035800704aa0004006801316be29f45b083b116ba14fc03a4009800a3014263806b000e180c2fd839d08423c0483285e2800700142c78007001a0024005803f1e86000c301871f084e10940294003800a002c01f8009000e163c12a8001001a004c0109021001e043c211853904022d945ad8cf103662b8c149840d16ae000c5b183b91389003e002858f0012002c0109021007e001c006800f059a17f45638b5b16c2137402b805d0c62)) (q (ReplayFast.packedGroup 1 0xc008800d00260a1c00280ab003e3b2c4b88957025a0d8a001c00500023e0c2e48fcc8003001407380050002000c003823b0036105c7e483351826) (ReplayFast.packedGroup 0 0x2830f000a00040038003002602ac4c64007802e0002001c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25196 : (runProg 6 (evenMask 217) (s25196,get4 s25196 0) p25196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h52 h54 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u56 := (R u62 (R u54 (R u38 Z2786 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4554,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z795 76),Z6911,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1981 7),(R Z2875 u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5042 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z7256 u28 28),Z1129,Z1129⟩,Z2198,(R Z3315 u127 127)⟩,⟨⟨(R Z436 u89 89),(R (R Z5292 u22 22) u50 50),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z7484 u52 52),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u126 Z2377 126),Z3609⟩,⟨⟨Z632,(R (R Z5825 u50 50) u56 56),Z632,Z632⟩,⟨Z1746,(R Z7763 u28 28),Z1746,Z1746⟩,(R u121 Z2550 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4610 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z6980 u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),(R Z2930 u118 118)⟩,⟨⟨(R u7 Z316 7),(R (R Z5151 u50 50) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z7278,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2236,Z3384⟩,⟨⟨Z484,(R Z5437 u50 50),Z484,Z484⟩,⟨Z1559,(R (R Z7595 u28 28) u52 52),Z1559,Z1559⟩,(R u63 Z2417 63),Z3670⟩,⟨⟨Z683,(R (R Z5860 u50 50) u56 56),Z683,Z683⟩,⟨(R u100 Z1799 100),Z7818,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2646,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R Z7105 u52 52),Z935,Z935⟩,(R u57 Z2086 57),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z333 71),(R Z5214 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,Z7346,Z1224,Z1224⟩,(R u100 Z2273 100),Z3445⟩,⟨⟨Z535,(R (R Z5639 u50 50) u53 53),Z535,Z535⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7692 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2461,Z3737⟩,⟨⟨(R u7 Z720 7),(R Z6808 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1858 100),Z2693,(R (R Z4232 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4714 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z7216,Z1023,Z1023⟩,Z2136,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z366 71),(R Z5270 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1366 u28 28),(R Z7442 u52 52),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2318 u46 46) u61 61),Z3503⟩,⟨⟨(R u76 Z588 76),(R Z5790 u50 50),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),(R Z7738 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2499,Z3830⟩,⟨⟨Z762,Z6886,Z762,Z762⟩,Z1909,(R (R Z2769 u118 118) u125 125),(R Z4358 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z6926,Z799,Z799⟩,(R u7 Z1990 7),Z2910⟩,⟨⟨(R Z268 u22 22),(R (R Z5063 u22 22) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1139 7),Z7260,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2212,Z3326⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5296 u22 22),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z7581,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2390 126),Z3615⟩,⟨⟨Z647,(R Z5838 u50 50),Z647,Z647⟩,⟨(R Z1763 u102 102),(R Z7767 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u82 Z2596 82),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4634 u53 53),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z897 82),(R Z6990 u52 52),(R u82 Z897 82),(R u82 Z897 82)⟩,Z2024,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),(R Z5163 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z7283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2240,Z3390⟩,⟨⟨Z509,(R Z5482 u50 50),Z509,Z509⟩,⟨(R Z1574 u29 29),Z7627,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2431,Z3694⟩,⟨⟨(R Z699 u94 94),Z6725,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1846 100),(R Z7828 u52 52),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2651,(R (R Z4168 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4679 u50 50) u53 53),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z7158,Z943,Z943⟩,(R u57 Z2095 57),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5218 u22 22) u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R Z7354 u28 28),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u100 (R u76 Z2277 76) 100),Z3451⟩,⟨⟨(R u76 Z576 76),(R Z5757 u53 53),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1640,(R Z7696 u28 28),Z1640,Z1640⟩,(R (R Z2477 u46 46) u64 64),Z3756⟩,⟨⟨(R u71 Z733 71),(R Z6843 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1863 100),(R u100 Z2700 100),(R (R Z4243 u22 22) u56 56)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4915 u50 50) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1053,Z7233,Z1053,Z1053⟩,(R (R Z2161 u46 46) u58 58),(R u126 Z3202 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5274 u22 22) u56 56),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R Z7449 u28 28),Z1375,Z1375⟩,Z2323,Z3517⟩,⟨⟨(R u76 Z593 76),(R Z5798 u53 53),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1692 65),(R Z7744 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2503,Z3858⟩,⟨⟨Z774,(R Z6891 u28 28),Z774,Z774⟩,(R Z1920 u102 102),(R u63 Z2842 63),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4582,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),Z6940,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u7 Z1996 7),Z2921⟩,⟨⟨(R Z295 u102 102),(R Z5095 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1146 7),Z7264,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2224,Z3352⟩,⟨⟨(R u90 Z472 90),(R (R Z5301 u22 22) u50 50),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1439 76),(R Z7586 u52 52),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2402,Z3620⟩,⟨⟨Z663,(R Z5843 u53 53),Z663,Z663⟩,⟨(R Z1789 u36 36),(R Z7792 u52 52),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2632,Z4070⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4649 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z909 82),Z7017,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u100 Z2061 100),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),(R Z5173 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1205 u22 22) u56 56),Z7287,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,Z2245,Z3417⟩,⟨⟨(R Z517 u12 12),(R (R Z5495 u50 50) u53 53),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u93 Z1590 93),Z7668,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2448 u127 127),Z3710⟩,⟨⟨(R Z704 u94 94),(R Z6746 u52 52),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1850 100),Z7837,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2658,(R Z4202 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4683 u50 50) u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z7179,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2117 121),(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),(R Z5239 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),Z7391,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u100 (R u76 Z2283 76) 100),Z3469⟩,⟨⟨(R u76 Z580 76),(R Z5771 u56 56),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1651,Z7723,Z1651,Z1651⟩,Z2485,Z3762⟩,⟨⟨(R u71 Z742 71),(R Z6847 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1867 100),(R u100 Z2709 100),Z4330⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4932 u22 22),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u93 Z1060 93),Z7244,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R Z2183 u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5280 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R Z7459 u52 52),Z1385,Z1385⟩,Z2334,Z3525⟩,⟨⟨(R u76 Z598 76),(R (R Z5804 u50 50) u56 56),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1700 65),(R Z7751 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2522 57),Z3862⟩,⟨⟨(R Z783 u12 12),Z6895,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u38 Z1928 38),Z2855,(R Z4446 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4598 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z6966,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2012 71),(R Z2925 u118 118)⟩,⟨⟨(R u7 Z306 7),(R (R Z5121 u50 50) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z7272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2232,Z3359⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z5307 u22 22) u53 53) u56 56),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7591 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2408,Z3647⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5854 u50 50) u56 56),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1793 100),Z7808,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2642,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z7030,Z921,Z921⟩,(R u100 Z2075 100),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5180 u50 50) u56 56) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R Z7322 u28 28),Z1212,Z1212⟩,Z2269,Z3427⟩,⟨⟨(R u76 Z522 76),Z5623,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1614,(R Z7680 u52 52),Z1614,Z1614⟩,(R Z2452 u127 127),Z3722⟩,⟨⟨(R u7 Z713 7),(R Z6769 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1854 100),Z7847,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2662,(R Z4219 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4698 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z7197,Z976,Z976⟩,(R u121 Z2125 121),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z5243 u22 22) u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z7418,Z1358,Z1358⟩,(R u100 (R u76 Z2288 76) 100),Z3475⟩,⟨⟨(R u76 Z584 76),(R Z5777 u50 50),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1655 u94 94),(R Z7734 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2490,Z3821⟩,⟨⟨(R u71 Z749 71),Z6869,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1871,Z2761,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4960 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1103 82),(R Z7251 u28 28),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2188 u122 122),(R u126 Z3303 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5286 u22 22) u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u89 89),(R Z7472 u52 52),(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R Z2344 u125 125),Z3550⟩,⟨⟨(R Z625 u29 29),(R Z5817 u50 50),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1706,(R (R Z7757 u28 28) u52 52),Z1706,Z1706⟩,(R u121 Z2542 121),Z3868⟩,⟨⟨Z788,(R Z6899 u52 52),Z788,Z788⟩,(R u38 Z1937 38),Z2864,(R Z4455 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z796 76),Z6912,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u7 Z1984 7),(R Z2876 u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5043 u50 50) u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z7257,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2204,Z3318⟩,⟨⟨Z440,(R Z5293 u22 22),Z440,Z440⟩,⟨(R u90 Z1424 90),(R Z7568 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u126 Z2380 126),Z3611⟩,⟨⟨(R u93 Z635 93),(R Z5826 u50 50),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u100 Z1752 100),(R (R Z7764 u28 28) u52 52),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2551 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z6985,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2021 71),(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),(R Z5152 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z7279,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2237,Z3385⟩,⟨⟨(R u90 Z485 90),(R Z5467 u50 50),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1560 63),(R Z7596 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2423,Z3689⟩,⟨⟨Z685,(R (R Z5869 u53 53) u56 56),Z685,Z685⟩,⟨Z1805,Z7824,Z1805,Z1805⟩,Z2647,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4667,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z7116 u52 52),Z938,Z938⟩,(R u57 Z2089 57),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z334,(R Z5215 u22 22),Z334,Z334⟩,⟨Z1228,Z7348,Z1228,Z1228⟩,Z2274,Z3446⟩,⟨⟨Z545,(R (R Z5640 u50 50) u56 56),Z545,Z545⟩,⟨Z1637,(R Z7693 u28 28),Z1637,Z1637⟩,Z2463,Z3741⟩,⟨⟨(R u7 Z722 7),Z6832,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1859 100),(R u100 Z2695 100),(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4716 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z7217 u28 28),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,Z2151,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z367 71),(R (R Z5271 u22 22) u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R Z7444 u28 28),Z1372,Z1372⟩,(R (R Z2319 u46 46) u61 61),Z3505⟩,⟨⟨(R u76 Z589 76),Z5791,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1666 1),(R (R Z7739 u28 28) u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2500,Z3835⟩,⟨⟨Z768,Z6888,Z768,Z768⟩,Z1911,(R (R Z2770 u118 118) u125 125),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4574 u53 53),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z6927,Z800,Z800⟩,(R u7 Z1992 7),Z2911⟩,⟨⟨Z287,(R (R Z5066 u22 22) u84 84),Z287,Z287⟩,⟨(R u7 Z1141 7),Z7261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2220,Z3328⟩,⟨⟨(R u76 Z467 76),(R (R Z5298 u22 22) u50 50),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z7583,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u126 Z2393 126),Z3616⟩,⟨⟨Z652,(R (R Z5839 u50 50) u53 53),Z652,Z652⟩,⟨Z1765,(R (R Z7768 u28 28) u52 52),Z1765,Z1765⟩,(R u82 Z2602 82),Z3923⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4635 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z6997 u28 28),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2030,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5166 u50 50) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z7284,Z1182,Z1182⟩,Z2241,Z3412⟩,⟨⟨Z512,(R Z5488 u50 50),Z512,Z512⟩,⟨(R u93 Z1580 93),(R Z7628 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2432,Z3696⟩,⟨⟨(R Z701 u94 94),Z6726,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1847 100),(R Z7832 u52 52),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2655,(R (R Z4178 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4680 u50 50) u53 53),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z958,(R Z7165 u52 52),Z958,Z958⟩,(R u57 Z2099 57),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5219 u22 22) u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R (R Z7360 u28 28) u52 52),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u76 Z2278 76),Z3452⟩,⟨⟨(R u76 Z577 76),(R Z5758 u56 56),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1641,Z7713,Z1641,Z1641⟩,(R (R Z2480 u46 46) u64 64),Z3757⟩,⟨⟨(R u71 Z736 71),(R Z6844 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1864 100),Z2703,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4922 u22 22),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1054 93),(R Z7236 u52 52),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R Z2162 u46 46) u58 58),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z386,(R Z5275 u22 22),Z386,Z386⟩,⟨Z1376,(R Z7450 u28 28),Z1376,Z1376⟩,Z2325,Z3519⟩,⟨⟨(R u76 Z594 76),(R Z5799 u56 56),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1694 65),(R Z7745 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2505,Z3859⟩,⟨⟨Z778,Z6892,Z778,Z778⟩,(R Z1921 u102 102),(R (R Z2848 u53 53) u56 56),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4590,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,Z6941,Z804,Z804⟩,(R u7 Z1997 7),Z2922⟩,⟨⟨(R Z296 u102 102),(R (R Z5096 u50 50) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),Z7266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2226,Z3353⟩,⟨⟨Z473,(R (R Z5303 u22 22) u53 53),Z473,Z473⟩,⟨(R u93 Z1487 93),(R Z7588 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u63 Z2404 63),Z3642⟩,⟨⟨(R Z673 u30 30),(R Z5844 u56 56),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1790 u36 36),Z7798,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2635 u52 52),Z4082⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4650 u50 50),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z7021,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u100 Z2062 100),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z326 71),(R Z5176 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z7288 u52 52),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,Z2248,Z3422⟩,⟨⟨(R Z518 u12 12),(R (R Z5496 u50 50) u56 56),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1591 93),Z7669,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2449,Z3713⟩,⟨⟨Z705,Z6749,Z705,Z705⟩,⟨(R u100 Z1851 100),Z7843,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2659,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4686 u50 50),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z967 u84 84),Z7189,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2119 121),(R u121 Z3060 121)⟩,⟨⟨(R u7 Z343 7),(R Z5240 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z7412,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u100 Z2285 100),Z3470⟩,⟨⟨(R u76 Z581 76),(R Z5774 u50 50),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1652,(R Z7725 u52 52),Z1652,Z1652⟩,Z2487,Z3763⟩,⟨⟨(R u71 Z745 71),Z6853,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1868 100),(R Z2714 u84 84),Z4334⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4933 u22 22) u53 53),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u93 Z1064 93),(R Z7248 u28 28),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R Z2185 u122 122),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5282 u22 22) u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z7462,Z1386,Z1386⟩,Z2336,Z3545⟩,⟨⟨Z599,(R Z5805 u50 50),Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z7752 u28 28) u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2535 121),Z3863⟩,⟨⟨(R Z784 u12 12),Z6896,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u54 (R u38 Z1930 38) 54),Z2857,(R Z4447 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4599 u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z6968,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u71 Z2013 71),(R Z2926 u118 118)⟩,⟨⟨(R u7 Z309 7),(R Z5125 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z7274,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2233,Z3373⟩,⟨⟨(R u76 Z481 76),(R (R Z5308 u22 22) u53 53),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z7592 u28 28),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u63 Z2409 63),Z3649⟩,⟨⟨Z679,(R Z5855 u50 50),Z679,Z679⟩,⟨(R u100 Z1794 100),Z7811,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2643,(R Z4110 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4658 u53 53),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z7033,Z922,Z922⟩,Z2076,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z330 71),(R Z5209 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,Z7336,Z1217,Z1217⟩,(R u100 Z2270 100),Z3428⟩,⟨⟨(R u76 Z523 76),(R Z5626 u50 50),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7683 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2453 u127 127),Z3729⟩,⟨⟨(R u7 Z714 7),(R Z6783 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1855 100),(R Z7848 u52 52),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2663,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4702,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z7198,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,(R u121 Z2126 121),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z5244 u22 22) u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),(R Z7421 u52 52),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2295,Z3498⟩,⟨⟨(R u76 Z585 76),(R Z5780 u56 56),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1656 u94 94),(R Z7735 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2493,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z6879 u52 52),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u38 Z1873 38),Z2764,(R Z4345 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5023 u50 50),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1108 82),(R Z7253 u28 28),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2189,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5288 u22 22) u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u89 89),Z7474,(R Z1391 u89 89),(R Z1391 u89 89)⟩,(R Z2345 u125 125),Z3572⟩,⟨⟨Z626,Z5818,Z626,Z626⟩,⟨Z1712,(R Z7759 u28 28),Z1712,Z1712⟩,(R u121 Z2544 121),Z3875⟩,⟨⟨(R u76 Z790 76),Z6900,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u54 (R u38 Z1940 38) 54),(R Z2872 u127 127),(R Z4458 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4566 u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z6914,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u7 Z1986 7),(R Z2877 u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5044 u50 50) u56 56),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z7258,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2207,Z3319⟩,⟨⟨Z447,(R (R Z5294 u22 22) u53 53),Z447,Z447⟩,⟨(R u76 Z1426 76),(R Z7578 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u126 Z2384 126),Z3613⟩,⟨⟨(R u93 Z637 93),(R (R Z5832 u53 53) u56 56),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u100 Z1753 100),(R Z7765 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2556,Z3885⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4623,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z6987,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),(R Z5155 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z7280,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2238,Z3386⟩,⟨⟨Z493,Z5474,Z493,Z493⟩,⟨(R u63 Z1571 63),Z7598,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2428,Z3691⟩,⟨⟨Z687,Z6713,Z687,Z687⟩,⟨Z1817,(R Z7825 u52 52),Z1817,Z1817⟩,Z2648,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4675 u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z7126 u52 52),Z940,Z940⟩,(R u57 Z2091 57),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z5216 u22 22) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z7349,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u76 Z2275 76),Z3447⟩,⟨⟨(R u76 Z573 76),(R Z5641 u50 50),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,(R Z7694 u28 28),Z1638,Z1638⟩,Z2472,Z3750⟩,⟨⟨(R u7 Z723 7),(R Z6839 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1860 100),Z2697,(R (R Z4240 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4722 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1047 u22 22) u29 29) u53 53),Z7218,(R (R (R Z1047 u22 22) u29 29) u53 53),(R (R (R Z1047 u22 22) u29 29) u53 53)⟩,(R (R Z2157 u46 46) u58 58),(R Z3121 u122 122)⟩,⟨⟨(R u71 Z368 71),(R Z5272 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R Z7446 u28 28),Z1373,Z1373⟩,(R (R Z2320 u46 46) u61 61),Z3506⟩,⟨⟨(R u76 Z591 76),(R Z5796 u50 50),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1672 1),(R Z7740 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2501,Z3839⟩,⟨⟨Z772,Z6889,Z772,Z772⟩,Z1914,(R Z2771 u125 125),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4575 u53 53),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),Z6931,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u7 Z1993 7),Z2912⟩,⟨⟨Z290,(R (R (R Z5067 u22 22) u50 50) u84 84),Z290,Z290⟩,⟨(R u7 Z1143 7),Z7262,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2221,Z3337⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1433 90),Z7584,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2396 u102 102),Z3618⟩,⟨⟨Z653,(R (R Z5840 u50 50) u56 56),Z653,Z653⟩,⟨(R Z1787 u36 36),(R Z7780 u52 52),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2607 u118 118) u122 122),(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z6998 u28 28),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R u38 Z2045 38),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z322 71),(R Z5167 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R Z7285 u52 52),Z1187,Z1187⟩,Z2242,Z3413⟩,⟨⟨(R Z514 u12 12),Z5489,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1581 93),(R (R Z7650 u28 28) u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2434,Z3707⟩,⟨⟨(R Z702 u94 94),Z6728,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1848 100),Z7834,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2656,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4681 u50 50) u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z7173,Z961,Z961⟩,(R u121 Z2112 121),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z340 7),(R Z5220 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),Z7376,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u100 Z2279 100),Z3454⟩,⟨⟨(R u76 Z578 76),(R Z5768 u50 50),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1642,Z7714,Z1642,Z1642⟩,Z2482,Z3759⟩,⟨⟨(R u71 Z739 71),(R Z6845 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1865 100),(R u100 Z2704 100),(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4929 u22 22),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1056,(R Z7238 u28 28),Z1056,Z1056⟩,Z2171,(R u63 Z3231 63)⟩,⟨⟨Z387,(R Z5277 u22 22),Z387,Z387⟩,⟨Z1377,(R (R Z7451 u28 28) u52 52),Z1377,Z1377⟩,Z2330,Z3521⟩,⟨⟨(R u76 Z596 76),(R Z5802 u50 50),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),(R (R Z7746 u28 28) u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2506,Z3860⟩,⟨⟨(R Z779 u12 12),Z6893,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1923,Z2852,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,Z6945,Z808,Z808⟩,(R u71 Z2007 71),Z2923⟩,⟨⟨(R Z298 u102 102),(R Z5118 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),Z7267,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2228,Z3355⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5304 u22 22) u56 56),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z7589 u28 28),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2406,Z3644⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5850 u56 56),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1791,Z7802,Z1791,Z1791⟩,(R Z2637 u52 52),Z4086⟩⟩,⟨⟨⟨Z35,(R Z4651 u50 50),Z35,Z35⟩,⟨(R (R u82 Z913 82) u84 84),Z7027,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R u100 Z2073 100),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z327 71),(R (R Z5178 u50 50) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z7292 u52 52),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2254,Z3424⟩,⟨⟨Z519,(R Z5497 u50 50),Z519,Z519⟩,⟨(R Z1604 u127 127),(R Z7671 u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2450 u127 127),Z3716⟩,⟨⟨(R u7 Z707 7),Z6753,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1852 100),(R Z7844 u52 52),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2660,(R Z4214 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z4687 u50 50),Z88,Z88⟩,⟨(R Z968 u84 84),(R Z7192 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2121 121),Z3071⟩,⟨⟨(R u7 Z344 7),(R (R Z5241 u22 22) u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z7413 u28 28),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u100 (R u76 Z2286 76) 100),Z3471⟩,⟨⟨(R u76 Z582 76),(R (R Z5775 u50 50) u53 53),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1653 u94 94),(R Z7728 u52 52),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2488,Z3789⟩,⟨⟨(R u71 Z746 71),Z6857,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1869 100),Z2757,Z4338⟩⟩,⟨⟨⟨Z194,(R (R Z4934 u22 22) u56 56),Z194,Z194⟩,⟨(R u93 Z1067 93),(R Z7249 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2186 u122 122),(R u126 Z3301 126)⟩,⟨⟨(R u65 Z415 65),(R Z5283 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u89 89),Z7463,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2339,Z3546⟩,⟨⟨Z621,(R (R Z5811 u53 53) u56 56),Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z7755 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2538 121),Z3864⟩,⟨⟨(R u76 Z785 76),Z6897,(R u76 Z785 76),(R u76 Z785 76)⟩,(R u38 Z1931 38),Z2858,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z6969 u52 52),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u71 Z2016 71),(R Z2927 u118 118)⟩,⟨⟨(R u7 Z314 7),(R Z5148 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z7275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2234,Z3378⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5310 u22 22) u56 56),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1553,(R Z7593 u28 28),Z1553,Z1553⟩,(R u63 Z2411 63),Z3651⟩,⟨⟨Z680,(R (R (R Z5857 u50 50) u53 53) u56 56),Z680,Z680⟩,⟨(R u100 Z1796 100),Z7812,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2644,Z4114⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u53 53),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z7096,Z924,Z924⟩,(R Z2080 u102 102),(R u57 Z3021 57)⟩,⟨⟨(R u71 Z331 71),(R Z5212 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z7338,Z1222,Z1222⟩,Z2271,Z3430⟩,⟨⟨(R u76 Z525 76),(R Z5632 u50 50),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7688 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2454,Z3733⟩,⟨⟨(R u7 Z716 7),(R Z6791 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1856 100),Z2664,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4709 u53 53) u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z7199,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,(R u121 Z2128 121),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z5245 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R Z7434 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2310,Z3500⟩,⟨⟨(R u76 Z586 76),(R (R Z5783 u53 53) u56 56),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1658 u94 94),(R Z7736 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2495,Z3824⟩,⟨⟨Z758,Z6884,Z758,Z758⟩,(R u38 Z1876 38),(R (R Z2766 u118 118) u125 125),(R Z4346 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5030 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1114 82),(R Z7254 u28 28),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2194,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5289 u22 22) u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1393 u89 89),Z7480,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R Z2346 u125 125),Z3574⟩,⟨⟨(R u93 Z628 93),(R Z5823 u50 50),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1740 100),(R Z7760 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2547 121),Z3880⟩,⟨⟨(R u76 Z791 76),(R Z6907 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u54 (R u38 Z1943 38) 54),(R Z2873 u127 127),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4567 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z6925,Z798,Z798⟩,(R u7 Z1987 7),Z2909⟩,⟨⟨(R u38 Z265 38),(R Z5045 u50 50),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u7 Z1137 7),Z7259,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2209,Z3324⟩,⟨⟨Z458,(R (R Z5295 u22 22) u56 56),Z458,Z458⟩,⟨Z1427,Z7580,Z1427,Z1427⟩,(R u126 Z2386 126),Z3614⟩,⟨⟨(R u93 Z644 93),(R Z5835 u56 56),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u100 Z1754 100),(R (R Z7766 u28 28) u52 52),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u82 Z2590 82),Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4627 u50 50),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z6989,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R u71 Z2023 71),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z319 71),(R Z5158 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z7281 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2239,Z3388⟩,⟨⟨Z505,(R Z5478 u56 56),Z505,Z505⟩,⟨(R u63 Z1572 63),Z7602,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2429,Z3692⟩,⟨⟨Z689,Z6723,Z689,Z689⟩,⟨(R u100 Z1845 100),Z7826,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2649,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4677 u50 50) u53 53),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z942,(R Z7143 u52 52),Z942,Z942⟩,(R u57 Z2093 57),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z336 7),(R Z5217 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R Z7353 u28 28),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u100 Z2276 100),Z3449⟩,⟨⟨(R u76 Z574 76),(R Z5755 u50 50),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1639,(R (R Z7695 u28 28) u52 52),Z1639,Z1639⟩,(R (R Z2475 u46 46) u64 64),Z3753⟩,⟨⟨(R u7 Z725 7),(R Z6841 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1861 100),(R u100 Z2698 100),(R (R Z4242 u22 22) u56 56)⟩⟩,⟨⟨⟨Z141,(R Z4723 u56 56),Z141,Z141⟩,⟨(R u93 Z1051 93),Z7229,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2159 u46 46) u58 58),(R Z3123 u122 122)⟩,⟨⟨(R u71 Z369 71),(R (R Z5273 u22 22) u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,(R Z7448 u28 28),Z1374,Z1374⟩,(R Z2321 u61 61),Z3512⟩,⟨⟨(R u76 Z592 76),Z5797,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1689 65),(R Z7742 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2502,Z3854⟩,⟨⟨Z773,Z6890,Z773,Z773⟩,(R Z1919 u102 102),Z2825,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4578 u56 56),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),Z6938,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u7 Z1995 7),Z2914⟩,⟨⟨Z294,(R (R (R Z5070 u22 22) u56 56) u84 84),Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z7263 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2222,Z3351⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5300 u22 22) u50 50) u56 56),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z7585,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2401,Z3619⟩,⟨⟨Z654,(R Z5841 u50 50),Z654,Z654⟩,⟨(R Z1788 u36 36),(R Z7789 u52 52),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2613,Z4062⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4643,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z6999 u28 28) u52 52),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R (R Z2055 u36 36) u56 56),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z5172 u50 50) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u22 22),Z7286,(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2243,Z3415⟩,⟨⟨(R Z515 u12 12),(R Z5494 u50 50),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1582 93),Z7660,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2440,Z3708⟩,⟨⟨(R Z703 u94 94),(R Z6729 u52 52),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1849 100),Z7836,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2657,(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4682 u50 50) u56 56),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z964 u84 84),(R Z7178 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 Z2115 121),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z341 7),(R Z5237 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),Z7377,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u76 Z2281 76),Z3458⟩,⟨⟨(R u76 Z579 76),(R Z5770 u53 53),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1649,(R Z7716 u52 52),Z1649,Z1649⟩,Z2484,Z3760⟩,⟨⟨(R u71 Z740 71),(R (R Z6846 u28 28) u52 52),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1866 100),(R u100 Z2706 100),Z4318⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4931 u22 22) u50 50),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1058 93),Z7243,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2180,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5279 u22 22) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z7452 u28 28),Z1384,Z1384⟩,Z2332,Z3524⟩,⟨⟨(R u76 Z597 76),(R (R Z5803 u50 50) u53 53),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1698 65),(R Z7750 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2507,Z3861⟩,⟨⟨(R Z780 u12 12),Z6894,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u38 Z1925 38),Z2854,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z6961 u28 28),Z811,Z811⟩,(R u71 Z2010 71),Z2924⟩,⟨⟨(R u7 Z304 7),(R Z5120 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z7268,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2230,Z3357⟩,⟨⟨(R u76 Z479 76),(R Z5305 u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z7590 u28 28),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u63 Z2407 63),Z3645⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5853 u50 50) u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1792 100),Z7804,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2640,(R Z4099 u50 50)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4652 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z7028,Z917,Z917⟩,(R u100 Z2074 100),Z3018⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5179 u50 50) u53 53) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z7298,Z1210,Z1210⟩,(R (R Z2264 u12 12) u36 36),Z3425⟩,⟨⟨(R u76 Z520 76),(R Z5611 u50 50),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1606,Z7678,Z1606,Z1606⟩,(R Z2451 u127 127),Z3719⟩,⟨⟨(R u7 Z710 7),(R Z6754 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1853 100),Z7845,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2661,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4688 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z7193,Z969,Z969⟩,(R u121 Z2123 121),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z5242 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z7416,Z1341,Z1341⟩,(R u76 Z2287 76),Z3472⟩,⟨⟨(R u76 Z583 76),(R (R Z5776 u50 50) u56 56),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1654 u94 94),(R Z7733 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2489,Z3818⟩,⟨⟨(R u71 Z748 71),Z6858,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1870 100),Z2758,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4935 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z7250 u28 28),Z1072,Z1072⟩,(R Z2187 u122 122),(R u126 Z3302 126)⟩,⟨⟨(R u65 Z418 65),(R Z5285 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u89 89),Z7467,(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R Z2342 u125 125),Z3547⟩,⟨⟨(R Z623 u29 29),(R Z5814 u56 56),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1704 65),(R Z7756 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2541 121),Z3866⟩,⟨⟨Z787,Z6898,Z787,Z787⟩,(R u54 (R u38 Z1934 38) 54),Z2863,(R Z4454 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4607 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z6975,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u71 Z2018 71),(R Z2928 u118 118)⟩,⟨⟨(R u7 Z315 7),(R Z5150 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z7276 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2235,Z3382⟩,⟨⟨(R u90 Z483 90),Z5434,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1558,(R Z7594 u28 28),Z1558,Z1558⟩,(R u63 Z2413 63),Z3663⟩,⟨⟨Z682,(R (R Z5858 u50 50) u53 53),Z682,Z682⟩,⟨(R u100 Z1797 100),Z7814,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2645,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4662 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z7097 u28 28),Z926,Z926⟩,Z2083,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),(R Z5213 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z7339,Z1223,Z1223⟩,(R u76 Z2272 76),Z3443⟩,⟨⟨(R u76 Z529 76),(R Z5638 u50 50),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7690 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2459,Z3735⟩,⟨⟨(R u7 Z719 7),Z6807,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1857 100),Z2665,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4711 u53 53) u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z7200 u52 52),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,Z2131,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z365 71),(R Z5269 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),Z7437,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2316 u46 46) u61 61),Z3501⟩,⟨⟨(R u76 Z587 76),(R Z5786 u56 56),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R Z7737 u28 28),Z1659,Z1659⟩,Z2498,Z3825⟩,⟨⟨Z761,Z6885,Z761,Z761⟩,(R Z1897 u53 53),(R (R Z2767 u118 118) u125 125),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5036 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z7255 u28 28) u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2196,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z431 65),(R Z5290 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),Z7482,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2347 u125 125),Z3575⟩,⟨⟨(R u93 Z631 93),(R (R Z5824 u50 50) u53 53),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1741 100),(R (R Z7761 u28 28) u52 52),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2548 121),Z3881⟩,⟨⟨Z794,Z6909,Z794,Z794⟩,Z1977,Z2874,Z4463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25196 ok25196)
