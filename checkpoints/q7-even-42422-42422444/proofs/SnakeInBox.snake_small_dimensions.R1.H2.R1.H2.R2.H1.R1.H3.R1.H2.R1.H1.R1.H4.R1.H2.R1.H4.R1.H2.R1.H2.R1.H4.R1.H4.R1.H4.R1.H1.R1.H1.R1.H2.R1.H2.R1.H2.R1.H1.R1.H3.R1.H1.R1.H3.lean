import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18696 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053965465221333016) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 87970057289736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122610245066907) (lf 3473749)) (node (node (lf 95118293082253) (lf 1080958476085461032) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416606357) (lf 909828289194442764) (lf 12416606357) (lf 12416606357)) (lf 61029808365639) (lf 85771235328007)) (node (node (lf 47830836387863) (lf 8486511174787770613804) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243169) (lf 999900282413105174) (lf 12819243169) (lf 12819243169)) (lf 62129856716849) (lf 900814492534374444)) (node (node (lf 14966841503) (lf 9150620990736868098106) (lf 14966841503) (lf 14966841503)) (node (lf 1495254455284219972) (lf 108862657576996) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 3227907) (lf 1117012563415990362))) (node (node (node (lf 1597579) (lf 85767678656540) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 107761266884616) (lf 97318390292621) (lf 97318390292621)) (lf 15101321435) (lf 3440993)) (node (node (lf 1433735) (lf 119852807929896) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 82473304375316) (lf 105015777091751) (lf 105015777091751)) (lf 109412288176133265261609002) (lf 125353386082328)) (node (node (lf 50031738740763) (lf 8486340043499488362550) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 7010483408616565243930) (lf 1613893) (lf 1613893)) (lf 1007715) (lf 981884783385329718)) (node (node (lf 11208532131) (lf 1117019159478976598) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 108862791794726) (lf 16040845519) (lf 16040845519)) (lf 3162391) (lf 1053968763756265483))) (node (node (node (lf 11074183301) (lf 9150404801462079504412) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 5903633720499123699724) (lf 7449468967) (lf 7449468967)) (lf 15101304993) (lf 3506539)) (node (node (lf 11879456909) (lf 1053968763756265512) (lf 11879456909) (lf 11879456909)) (node (lf 33539064487963) (lf 6494019607249497178132) (lf 33539064487963) (lf 33539064487963)) (lf 7315742821) (lf 85770967367708)) (node (node (lf 18143888236557) (lf 8486529194683838267446) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177349128326) (lf 7674728324857902694426) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147447) (lf 1116992772475125814)) (node (node (lf 11611185315) (lf 9150666049822886068324) (lf 11611185315) (lf 11611185315)) (node (lf 712787) (lf 107763951239216) (lf 712787) (lf 712787)) (lf 3162411) (lf 131948911853592))) (node (node (node (lf 109960827576454) (lf 8486529180390187106332) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174686383) (lf 7305631306099873546252) (lf 16174686383) (lf 16174686383)) (lf 15504007363) (lf 3408249)) (node (node (lf 14161191059) (lf 8264979109117012951084) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 7674539171474529533974) (lf 4094124077) (lf 4094124077)) (lf 1957999) (lf 9060401192)) (node (node (lf 990879889489084556) (lf 8412697184591615311930) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7181295691) (lf 7674737335355692335136) (lf 7181295691) (lf 7181295691)) (lf 1007675) (lf 1053952273028038728)) (node (node (lf 1035927981531652230) (lf 81372987424776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12618104422856248672278) (lf 108864402407486) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522875) (lf 1008908577555300376)))) (node (node (node (node (lf 548883) (lf 1053967664244621336) (lf 548883) (lf 548883)) (node (lf 8633913991695749628042) (lf 828753600028393480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 999920078253801626) (lf 3408215)) (node (node (lf 774704907479523466) (lf 1035927976698888232) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12349489300) (lf 7453340366678639755276) (lf 12349489300) (lf 12349489300)) (lf 135805726941351) (lf 85770966892568)) (node (node (lf 84023517438318590189256710) (lf 8855464070661142249516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752126112) (lf 7453367393773962166294) (lf 12752126112) (lf 12752126112)) (lf 132507192107185) (lf 1008900883859898412)) (node (node (lf 10625473221738958618640) (lf 9150639012831959007304) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7449747535) (lf 828759099599880230) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 1035951066443415563))) (node (node (node (lf 7158066364012550996100) (lf 1080949679992406044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 122054918258696) (lf 130304007577765) (lf 130304007577765)) (lf 1008928926708908190) (lf 3391845)) (node (node (lf 1695919) (lf 136347495612456) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 6272586620770541846548) (lf 100617327796375) (lf 100617327796375)) (lf 131407546245291) (lf 128652189450264)) (node (node (lf 102815008792731) (lf 8633977046484216512566) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907571876035) (lf 6493992588950267789338) (lf 125907571876035) (lf 125907571876035)) (lf 811059) (lf 1026920779659116598)) (node (node (lf 11476983971) (lf 8486529214475047567450) (lf 11476983971) (lf 11476983971)) (node (lf 7584096337) (lf 828759099868315690) (lf 7584096337) (lf 7584096337)) (lf 3490073) (lf 1117019159478976523))) (node (node (node (lf 73735) (lf 8633913981795782049820) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 82472767504396) (lf 16040468655) (lf 16040468655)) (lf 6913040483) (lf 3342703)) (node (node (lf 14026940553) (lf 1117021358502264872) (lf 14026940553) (lf 14026940553)) (node (lf 94905178124558541550665770) (lf 7674737328758622568468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 925805) (lf 1026906486007955484)) (node (node (lf 18143888187405) (lf 8634112154473037873206) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 91270202834976) (lf 44535120453641) (lf 44535120453641)) (lf 2040055) (lf 1008908580441292858)) (node (node (lf 15369347237) (lf 792710508485935116) (lf 15369347237) (lf 15369347237)) (node (lf 5839151123) (lf 891820490707484740) (lf 5839151123) (lf 5839151123)) (lf 3440941) (lf 1026915279751708696))) (node (node (node (lf 352267) (lf 8855473069064303984668) (lf 352267) (lf 352267)) (node (lf 1080961229026328720) (lf 7453223273088327909388) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1603340847750594628) (lf 3506553)) (node (node (lf 12013756563) (lf 8855274919476792344620) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 8191075027137100775446) (lf 34638576148527) (lf 34638576148527)) (lf 132507192090799) (lf 123154631229480)) (node (node (lf 6375612447) (lf 9150566947541339553850) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 91270471270436) (lf 58829979607107) (lf 58829979607107)) (lf 208915397443644) (lf 123154362794070)) (node (node (lf 26940786647049) (lf 7231799291609604079624) (lf 26940786647049) (lf 26940786647049)) (node (lf 16644833480) (lf 114362363281476) (lf 16644833480) (lf 16644833480)) (lf 3227975) (lf 1116994970222805016)))) (node (node (node (node (lf 1204357) (lf 1080990361923141656) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 7010528434717234380808) (lf 26941055131661) (lf 26941055131661)) (lf 15101304989) (lf 3440987)) (node (node (lf 1187975) (lf 102260353220648) (lf 1187975) (lf 1187975)) (node (lf 34638307680279) (lf 108861046964236) (lf 34638307680279) (lf 34638307680279)) (lf 1108016365720846502) (lf 94567060045848)) (node (node (lf 819742003734659206) (lf 9150620983040286703660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 7674737329858134196246) (lf 13356277955) (lf 13356277955)) (lf 132507124990128) (lf 1053936877918584839)) (node (node (lf 123705863954589) (lf 1080983764853276758) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449862223) (lf 891813892429758502) (lf 7449862223) (lf 7449862223)) (lf 3293449) (lf 1117015861950873696))) (node (node (node (lf 4630585349) (lf 8486276978811053899804) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 6272559594774731063308) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 193520556703776) (lf 3539301)) (node (node (lf 2214731789) (lf 1080983764853276712) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 6051252713483388846100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407411765419) (lf 85770966990876)) (node (node (lf 120409073868947) (lf 1053942375477067830) (lf 120409073868947) (lf 120409073868947)) (node (lf 125357547602052) (lf 6494019610548032061466) (lf 125357547602052) (lf 125357547602052)) (lf 2023603) (lf 1035927979182309430)) (node (node (lf 15235113123) (lf 9150639022727563657306) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353737) (lf 7453340383171314171946) (lf 132506252353737) (lf 132506252353737)) (lf 3490077) (lf 1117024658312331376))) (node (node (node (lf 1122439) (lf 1080949679992782876) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 6493947545257412608012) (lf 12819226791) (lf 12819226791)) (lf 7181492323) (lf 3482023)) (node (node (lf 1543675923) (lf 8264961094718503436332) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 122055723565076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 892973) (lf 1053928083772227612)) (node (node (lf 10478020865789331144716) (lf 9150639002936354357302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1477224663142137864) (lf 936849888300892192) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16577781943) (lf 1053944576715079738)) (node (node (lf 30239321546787) (lf 792724802137096230) (lf 30239321546787) (lf 30239321546787)) (node (lf 22817685572) (lf 13289062470) (lf 22817685572) (lf 22817685572)) (lf 3408183) (lf 1116987273641295896))) (node (node (node (lf 1400971) (lf 9150666010240467468316) (lf 1400971) (lf 1400971)) (node (lf 1532083) (lf 7453232280287582666764) (lf 1532083) (lf 1532083)) (lf 130307497681061) (lf 3375485)) (node (node (lf 1946361877) (lf 1053936877918928940) (lf 1946361877) (lf 1946361877)) (node (lf 1564831) (lf 90170020102166) (lf 1564831) (lf 1564831)) (lf 16175194287) (lf 126453166161960)) (node (node (lf 10805829787) (lf 8855446063959214129210) (lf 10805829787) (lf 10805829787)) (node (lf 1053962173196812426) (lf 93469494558756) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577847487) (lf 131950455947350)) (node (node (lf 1400875) (lf 5903651732698609958920) (lf 1400875) (lf 1400875)) (node (lf 12765696389844702937114) (lf 122059079008326) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391821) (lf 131948912230424)))) (node (node (node (node (lf 1335431) (lf 1117024657037197336) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 12349145096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53332690034767) (lf 3244383)) (node (node (lf 1302667) (lf 1035930175722176552) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 6124994653782087483412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9076870067985174806694) (lf 9060401176)) (node (node (lf 18143619751945) (lf 837769592020877366) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 6051252716781923729434) (lf 14161600707) (lf 14161600707)) (lf 1007735) (lf 1116987274916986924)) (node (node (lf 15100813457) (lf 1053967664244621398) (lf 15100813457) (lf 15100813457)) (node (lf 13893198023) (lf 7305793449980110340134) (lf 13893198023) (lf 13893198023)) (lf 3326223) (lf 1053967666459263076))) (node (node (node (lf 11074084997) (lf 6863008536317934354460) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 7453151215494289850380) (lf 3288719399) (lf 3288719399)) (lf 15101321425) (lf 3359083)) (node (node (lf 3288604689) (lf 1080987063388209192) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 7305631310497920057364) (lf 16711622839) (lf 16711622839)) (lf 1062978719843958954) (lf 819740903148535836)) (node (node (lf 8043618171440365453450) (lf 8634058111277509328950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 93468823470106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135255098540210) (lf 1053942377691824182)) (node (node (lf 55528357404707) (lf 8855473108646722584676) (lf 55528357404707) (lf 55528357404707)) (node (lf 1008921229322158224) (lf 882806693846089776) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244321) (lf 102258474024984))) (node (node (node (lf 40134926082057) (lf 8855419025868775440412) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 6125039685380314759180) (lf 62125695688745) (lf 62125695688745)) (lf 15772459235) (lf 3473779)) (node (node (lf 82814444134824463330082835) (lf 8855256905078282829868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816351084699) (lf 6272586621870053474326) (lf 102816351084699) (lf 102816351084699)) (lf 16175177957) (lf 1116978478823964700)) (node (node (lf 88521223348365) (lf 1035930175722405946) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027399305) (lf 7305793446681575456800) (lf 14027399305) (lf 14027399305)) (lf 3080313) (lf 1008916276754251848)) (node (node (lf 127005875298467) (lf 7453115184498247565320) (lf 127005875298467) (lf 127005875298467)) (node (lf 22817570836) (lf 13960151120) (lf 22817570836) (lf 22817570836)) (lf 3391803) (lf 1026920777309929496))) (node (node (node (lf 3020038157) (lf 981879282806915112) (lf 3020038157) (lf 3020038157)) (node (lf 12282388643) (lf 93467883945996) (lf 12282388643) (lf 12282388643)) (lf 129757741858980) (lf 3473789)) (node (node (lf 85771907383428) (lf 8486484153190006341676) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819292335) (lf 7453250300183650320406) (lf 12819292335) (lf 12819292335)) (lf 16040911055) (lf 136348770959400)) (node (node (lf 12819095707) (lf 8855464078357723643962) (lf 12819095707) (lf 12819095707)) (node (lf 7315480645) (lf 12349374500) (lf 7315480645) (lf 7315480645)) (lf 16510730430) (lf 1008926172627337306)) (node (node (lf 102816082665643) (lf 7010456377123196321800) (lf 102816082665643) (lf 102816082665643)) (lf 122610379350219) (lf 3178833) (lf 1053962166686400536))))) (node (node (node (node (node (lf 286725) (lf 1080987063388209176) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 6272631650169745866760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 120410684874907) (lf 3490133)) (node (node (lf 6346382602072256233604) (lf 1116987273641295912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12013838485) (lf 936849886958714892) (lf 12013838485) (lf 12013838485)) (lf 13208400242012121219110) (lf 9328459783)) (node (node (lf 47832447000599) (lf 8634085127377715462188) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416589985) (lf 12349259798) (lf 12416589985) (lf 12416589985)) (lf 1657386792662171728) (lf 94567060389932)) (node (node (lf 8191210140627843104918) (lf 8855491099955487916090) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495254455284219916) (lf 6494019617145101828134) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 3482023) (lf 1117012563684425818))) (node (node (node (lf 1335443) (lf 1026906483658653724) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 108860778528776) (lf 130304007577771) (lf 130304007577771)) (lf 123710025195679) (lf 3490145)) (node (node (lf 1695879) (lf 125351037157416) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 5903651739295679725588) (lf 101717107859607) (lf 101717107859607)) (lf 109412288176133265261412394) (lf 126452897726488)) (node (node (lf 50031738707987) (lf 8633913996089433210934) (lf 50031738707987) (lf 50031738707987)) (node (lf 598085) (lf 7305631313796454940698) (lf 598085) (lf 598085)) (lf 1007699) (lf 981884783653765174)) (node (node (lf 11476967587) (lf 1117021358502264918) (lf 11476967587) (lf 11476967587)) (node (lf 1712209) (lf 111061815083046) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 1053968765970890854))) (node (node (node (lf 13221666949) (lf 8043618171436002656284) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 7231799293808627335180) (lf 11879702699) (lf 11879702699)) (lf 15101206689) (lf 3539307)) (node (node (lf 14026940557) (lf 1080990361923141672) (lf 14026940557) (lf 14026940557)) (node (lf 33539064422427) (lf 999900282278887444) (lf 33539064422427) (lf 33539064422427)) (lf 893035) (lf 85771235803164)) (node (node (lf 33537319477275) (lf 8634103147273783115830) (lf 33537319477275) (lf 33537319477275)) (node (lf 1646665) (lf 7674737332057157451802) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 102263910219834)) (node (node (lf 125905692565667) (lf 9150639029324633423974) (lf 125905692565667) (lf 125905692565667)) (node (lf 745555) (lf 7674737344151785357360) (lf 745555) (lf 745555)) (lf 3244331) (lf 136347495235608))) (node (node (node (lf 1138699) (lf 8634103132980131954716) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 7453205258689818394636) (lf 11879686289) (lf 11879686289)) (lf 15504007331) (lf 3424633)) (node (node (lf 10403111059) (lf 8412553061706957799468) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 84672461881366) (lf 4094124061) (lf 4094124061)) (lf 62129856929895) (lf 9328836648)) (node (node (lf 990878240020267148) (lf 8486484160886587736122) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107521091) (lf 108862389141536) (lf 6107521091) (lf 6107521091)) (lf 1007725) (lf 1080973870792310856)) (node (node (lf 26940786663461) (lf 5682272789415183171592) (lf 26940786663461) (lf 26940786663461)) (node (lf 16711950537) (lf 8191246189211708604484) (lf 16711950537) (lf 16711950537)) (lf 3350935) (lf 1026922976333217816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080989262411497496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 7305658325498614562824) (lf 1417261) (lf 1417261)) (lf 990912328639266970) (lf 3424599)) (node (node (lf 774704907278172292) (lf 1053942375476805672) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11946721428) (lf 7305793435686459179020) (lf 11946721428) (lf 11946721428)) (lf 131407143297191) (lf 85771235328024)) (node (node (lf 86871553228934) (lf 9150611975841031946284) (lf 86871553228934) (lf 86871553228934)) (node (lf 12349472928) (lf 7674728322658879438870) (lf 12349472928) (lf 12349472928)) (lf 132507191877809) (lf 1026915282369413164)) (node (node (lf 87046200935750735069642768) (lf 1026940568519524438) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5302214727) (lf 7305703377987562766374) (lf 5302214727) (lf 5302214727)) (lf 3211529) (lf 1053965467167572064))) (node (node (node (lf 872488965) (lf 1116978477548240924) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 130851011411976) (lf 130304007577741) (lf 130304007577741)) (lf 1843297) (lf 3424613)) (node (node (lf 7600842271574581133446) (lf 1026940568519524392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 7010456383720266088468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 130307900137643) (lf 131950455947288)) (node (node (lf 120407194837147) (lf 981884780365398070) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571875973) (lf 7010501423015074758682) (lf 125907571875973) (lf 125907571875973)) (lf 13651140118577370775602) (lf 1026920779927552054)) (node (node (lf 12013854883) (lf 8855464095949909688410) (lf 12013854883) (lf 12013854883)) (node (lf 101553901350691461298454544) (lf 7305703380186586021930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3522841) (lf 1117019160754192486))) (node (node (node (lf 188423) (lf 8855274910680699322396) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 6051225687487578062860) (lf 11745452199) (lf 11745452199)) (lf 7181475939) (lf 3408241)) (node (node (lf 11879587985) (lf 1117024657037197352) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665754) (lf 108861583835156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584194605) (lf 1026906486276390940)) (node (node (lf 33537319477269) (lf 8855473083357955145782) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535120437257) (lf 96767761055776) (lf 44535120437257) (lf 44535120437257)) (lf 16712130743) (lf 1026922978950807610)) (node (node (lf 125905692565637) (lf 101165137092630) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 936856486981271620) (lf 14698569923) (lf 14698569923)) (lf 3457325) (lf 1035922479140667416))) (node (node (node (lf 614411) (lf 9150620974244193681436) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 90169349013516) (lf 1466419) (lf 1466419)) (lf 1603340847750594596) (lf 3539321)) (node (node (lf 14161240211) (lf 9150422824656682041388) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 87970996813846) (lf 1564859) (lf 1564859)) (lf 16175194343) (lf 125353386082344)) (node (node (lf 2080595991) (lf 8412724206189379584058) (lf 2080595991) (lf 2080595991)) (node (lf 981897982089117834) (lf 6494019616045590200356) (lf 981897982089117834) (lf 981897982089117834)) (lf 1941725) (lf 125353386082390)) (node (node (lf 1333091880732508196) (lf 7674521149379438624776) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16644833480) (lf 122058944790596) (lf 16644833480) (lf 16644833480)) (lf 3260743) (lf 119852807929880)))) (node (node (node (node (lf 1335429) (lf 1117019159478976536) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 96766150443016) (lf 24741897609229) (lf 24741897609229)) (lf 123160135155868) (lf 3473755)) (node (node (lf 1302673) (lf 981886979388424232) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 111060070252556) (lf 34638307581975) (lf 34638307581975)) (lf 1071983720075411622) (lf 100064618266648)) (node (node (lf 18143619768341) (lf 8855491092258906521644) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 108861718052886) (lf 14161584323) (lf 14161584323)) (lf 1085498367919390896) (lf 1053936877918584843)) (node (node (lf 15100813471) (lf 1117012562409111638) (lf 15100813471) (lf 15100813471)) (node (lf 14027448523) (lf 999900283486847014) (lf 14027448523) (lf 14027448523)) (lf 3162383) (lf 1117015862219309152))) (node (node (node (lf 4630683653) (lf 8633850931400998748188) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 7010429357724455305228) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101321437) (lf 3359079)) (node (node (lf 2214731785) (lf 1117012562409111592) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 6272613642368306118676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1071986469458690250) (lf 85771235426332)) (node (node (lf 6862900449933387776138) (lf 1080963973643943990) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 7010528444612839030810) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 1053942375476805639)) (node (node (lf 8338730055520019054755) (lf 9150666044325327929434) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085524113) (lf 7674737340853250474026) (lf 123709085524113) (lf 123709085524113)) (lf 3522845) (lf 1026906483658555416))) (node (node (node (lf 1237127) (lf 1116978477548617756) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 7010456379322219577356) (lf 16040452263) (lf 16040452263)) (lf 7181459523) (lf 3359091)) (node (node (lf 1812111379) (lf 8412535047308448284716) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 5903651740395191353366) (lf 105015911276715) (lf 105015911276715)) (lf 16175177963) (lf 1053928084040663068)) (node (node (lf 10478020867438799912972) (lf 9150666024534118629430) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490512069) (lf 999900283084193824) (lf 13490512069) (lf 13490512069)) (lf 25233924214) (lf 1080966174479351866)) (node (node (lf 30239724216359) (lf 101166479269930) (lf 30239724216359) (lf 30239724216359)) (node (lf 22817685524) (lf 936859785516154954) (lf 22817685524) (lf 22817685524)) (lf 3473719) (lf 837769590141796376))) (node (node (node (lf 1663115) (lf 819749693805658152) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 91268860657676) (lf 1466531) (lf 1466531)) (lf 125909316706469) (lf 3391869)) (node (node (lf 10182728842672787832836) (lf 1080958476085805100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819325111) (lf 6494001593950499291158) (lf 12819325111) (lf 12819325111)) (lf 16040943847) (lf 128652189450280)) (node (node (lf 12819112095) (lf 9150593969139103825978) (lf 12819112095) (lf 12819112095)) (node (lf 8634058124478159274122) (lf 7010555471708161441828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577716415) (lf 136348502523990)) (node (node (lf 58827831877675) (lf 6051225685288554807304) (lf 58827831877675) (lf 58827831877675)) (lf 12765696388194831515674) (lf 3457357) (lf 136347495612440)))) (node (node (node (node (lf 1597575) (lf 774704900767809564) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 104462731952136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53332690034719) (lf 3318163)) (node (node (lf 1433739) (lf 1053944574500093992) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 6272568606372032331796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1925227) (lf 119855827861528)) (node (node (lf 1261025489527685140) (lf 8043618185729653817398) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235342531) (lf 6125039693076896153626) (lf 15235342531) (lf 15235342531)) (lf 974947) (lf 837769595309211702)) (node (node (lf 1008894837821505680) (lf 1080989262411497558) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972619) (lf 7674728331454972461094) (lf 14966972619) (lf 14966972619)) (lf 3358995) (lf 1080989264223535204))) (node (node (node (lf 10000375941) (lf 8412535038512355262492) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 7674512144379207122956) (lf 7449485359) (lf 7449485359)) (lf 15101321377) (lf 3391851)) (node (node (lf 5436088337) (lf 1035953265466703912) (lf 5436088337) (lf 5436088337)) (node (lf 2039993) (lf 7453205263087864905748) (lf 2039993) (lf 2039993)) (lf 1071985919098699946) (lf 819740903416971292)) (node (node (lf 8043618172539877081226) (lf 8855419040162426601526) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007083520195) (lf 8781415875692177211418) (lf 127007083520195) (lf 127007083520195)) (lf 2023543) (lf 1080963975187660854)) (node (node (lf 55528357437477) (lf 9150621013826612281444) (lf 55528357437477) (lf 55528357437477)) (node (lf 1080978823360086160) (lf 891813893100847152) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3309863) (lf 123151745089560))) (node (node (node (lf 79790579942186610048679940) (lf 9150566931048665137180) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695672361) (lf 6272613637970259607564) (lf 62125695672361) (lf 62125695672361)) (lf 15369789635) (lf 3506547)) (node (node (lf 10134659219) (lf 9150404810258172526636) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 6493947550754970746902) (lf 104466155454634) (lf 104466155454634)) (lf 16175177901) (lf 100064886702120)) (node (node (lf 121506840682645) (lf 1053944574500323386) (lf 121506840682645) (lf 121506840682645)) (node (lf 936859236700815496) (lf 7674728328156437577760) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712122552) (lf 1026930675263766600)) (node (node (lf 819750800901554310) (lf 7674476113383164837896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834326425623) (lf 14899675230) (lf 47834326425623) (lf 47834326425623)) (lf 3440955) (lf 1053942375476805656))) (node (node (node (lf 1946263557) (lf 1008900880973791272) (lf 1946263557) (lf 1946263557)) (node (lf 12282388627) (lf 828759097855049740) (lf 12282388627) (lf 12282388627)) (lf 125909249589412) (lf 3506557)) (node (node (lf 1237015) (lf 8634058105779951190060) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 828759098526138390) (lf 12819292319) (lf 12819292319)) (lf 16040911023) (lf 819749699241558060)) (node (node (lf 14966579355) (lf 9150611983537613340730) (lf 14966579355) (lf 14966579355)) (node (lf 5033730061) (lf 7305793448880598712356) (lf 5033730061) (lf 5033730061)) (lf 16510599358) (lf 1026940571136852058)) (node (node (lf 129204227498147) (lf 6272613635771236352008) (lf 129204227498147) (lf 129204227498147)) (lf 122610379350171) (lf 3375445) (lf 1080983764853276696))))) (node (node (node (node (node (lf 548869) (lf 1117015860944044056) (lf 548869) (lf 548869)) (node (lf 8633913991695816810634) (lf 90169080578056) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 999920078253867210) (lf 3539285)) (node (node (lf 702640716170477700) (lf 837769590141796392) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416491669) (lf 12349177868) (lf 12416491669) (lf 12416491669)) (lf 131407143526567) (lf 123154362793995)) (node (node (lf 47832447049751) (lf 8855446056262632734764) (lf 47832447049751) (lf 47832447049751)) (node (lf 12752191664) (lf 7305766419586253045782) (lf 12752191664) (lf 12752191664)) (lf 1657386792662171696) (lf 981879286095626284)) (node (node (lf 1318945) (lf 9150639005135377612858) (lf 1318945) (lf 1318945)) (node (lf 1495254454881517580) (lf 7453250308979743342630) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3514795) (lf 1026943869403299936))) (node (node (node (lf 1597587) (lf 1035913683047612444) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 7674755336560062316552) (lf 130303739125925) (lf 130303739125925)) (lf 15101321423) (lf 3514795)) (node (node (lf 1433759) (lf 126450683002920) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 6051225691885624573972) (lf 105015642841255) (lf 105015642841255)) (lf 109412288167125515646877738) (lf 126450682494987)) (node (node (lf 85232590957989897410068490) (lf 8855274924974350483510) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 827461) (lf 6125057707475405668378) (lf 827461) (lf 827461)) (lf 1007667) (lf 1008906381149601846)) (node (node (lf 12013838499) (lf 1117024657037197398) (lf 12013838499) (lf 12013838499)) (node (lf 6510223433) (lf 122056931524646) (lf 6510223433) (lf 6510223433)) (lf 3277079) (lf 1080990361923141643))) (node (node (node (lf 13221798021) (lf 8412553052910864777244) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 7453160222693544607756) (lf 11879702695) (lf 11879702695)) (lf 1013431976714698912) (lf 3244399)) (node (node (lf 10805715081) (lf 1117019159478976552) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 7453367392674450538516) (lf 34638576050203) (lf 34638576050203)) (lf 7315742765) (lf 981870490002604060)) (node (node (lf 15944730714125) (lf 8855464076158700388406) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 6272631663363885400096) (lf 44535120453701) (lf 44535120453701)) (lf 7986798647) (lf 981886982677020730)) (node (node (lf 15369281699) (lf 9150666050922397696102) (lf 15369281699) (lf 15369281699)) (node (lf 680003) (lf 108863462883376) (lf 680003) (lf 680003)) (lf 3260715) (lf 819749693805658136))) (node (node (node (lf 106507) (lf 8855464061865049227292) (lf 106507) (lf 106507)) (node (lf 16174686381) (lf 6272631652368769122316) (lf 16174686381) (lf 16174686381)) (lf 15772442819) (lf 3449251)) (node (node (lf 12013723795) (lf 8486340038001930223660) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 6272613643467817746454) (lf 4094009373) (lf 4094009373)) (lf 13503516619794991923246) (lf 119856096297000)) (node (node (lf 990879889489035404) (lf 8634058113476532584506) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7181262915) (lf 6272640672762163413028) (lf 7181262915) (lf 7181262915)) (lf 1007677) (lf 1117002667811340360)) (node (node (lf 22542605918217) (lf 6272568599774962565128) (lf 22542605918217) (lf 22542605918217)) (node (lf 2031840) (lf 108864805060676) (lf 2031840) (lf 2031840)) (lf 3547567) (lf 1035930175722176536)))) (node (node (node (node (lf 1106053) (lf 1117018059967332376) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 91268592222216) (lf 26941055131685) (lf 26941055131685)) (lf 15101305051) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 1080963973643681832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 107761535320076) (lf 12349374612) (lf 12349374612)) (lf 135805189808295) (lf 9060024344)) (node (node (lf 100065692762246) (lf 8634112148975479734316) (lf 100065692762246) (lf 100065692762246)) (node (lf 4765294659) (lf 8191237156723686408214) (lf 4765294659) (lf 4765294659)) (lf 132507057660081) (lf 1035922479140667399)) (node (node (lf 10625756950164884619280) (lf 1035947767908483158) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449731147) (lf 7453277330577507614758) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 1053965467436007520))) (node (node (node (lf 1409359877) (lf 6715389547731715719196) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 5534689831825006821388) (lf 130303739076749) (lf 130303739076749)) (lf 193520556818512) (lf 3457381)) (node (node (lf 1187857) (lf 1035947767908483112) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 7305604288900155785236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407411962059) (lf 136348502523928)) (node (node (lf 102814874558611) (lf 1026920777310191670) (lf 102814874558611) (lf 102814874558611)) (node (lf 109964384813188) (lf 6272640667264605274138) (lf 109964384813188) (lf 109964384813188)) (lf 2023651) (lf 1035927978913873974)) (node (node (lf 15235080355) (lf 9150612001129799385178) (lf 15235080355) (lf 15235080355)) (node (lf 123709085573321) (lf 96768432144426) (lf 123709085573321) (lf 123709085573321)) (lf 3277083) (lf 1080992562758418538))) (node (node (node (lf 319495) (lf 9150422815860589019164) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 6125012663782550487052) (lf 12819226795) (lf 12819226795)) (lf 6778806339) (lf 3441009)) (node (node (lf 14027071633) (lf 6863008545114027376684) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 7674755343157132083220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 893029) (lf 1035913683047514123)) (node (node (lf 10478020867438799962132) (lf 9150620988537844842550) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1477224663142154308) (lf 891813892027105312) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2023655) (lf 1035930175722176523)) (node (node (lf 15369281669) (lf 101165405528090) (lf 15369281669) (lf 15369281669)) (node (lf 14698569875) (lf 1071964475802632260) (lf 14698569875) (lf 14698569875)) (lf 3522861) (lf 1053936877918584856))) (node (node (node (lf 1155211) (lf 8855491083462813499420) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 6272640659568023879692) (lf 3959873587) (lf 3959873587)) (lf 13134568224772871192612) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 981879282807259180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 6272631657866327261206) (lf 1564855) (lf 1564855)) (lf 132507192058063) (lf 125353654517800)) (node (node (lf 4228112407) (lf 8486511182484352008250) (lf 4228112407) (lf 4228112407)) (node (lf 1053955576127045770) (lf 7010528450110397169700) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1933532) (lf 126450683002891)) (node (node (lf 1333088032240467976) (lf 8191029983444245594120) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12765696389844703002698) (lf 8191291226307494019142) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408201) (lf 123151745466392)))) (node (node (node (node (lf 1597573) (lf 1080992560946429976) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 891813890416492552) (lf 33538124898317) (lf 33538124898317)) (lf 1826911) (lf 3490139)) (node (node (lf 1433745) (lf 1008908577555300392) (lf 1433745) (lf 1433745)) (node (lf 11437260579116744491030) (lf 5682272796012252938260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1108012517094375590) (lf 102263641554968)) (node (node (lf 13745439023113) (lf 9150638997438796218412) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 7674755344256643710998) (lf 15235326147) (lf 15235326147)) (lf 132507124760752) (lf 1053936880133685292)) (node (node (lf 123705863938193) (lf 1026943867054456918) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966989007) (lf 12349390886) (lf 14966989007) (lf 14966989007)) (lf 3211535) (lf 1035953265466703883))) (node (node (node (lf 9463472261) (lf 8855211860285916020764) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 7231790286609372577804) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123710025212113) (lf 3408231)) (node (node (lf 3288473609) (lf 1026943867054456872) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 828750302298767380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1071986469458690218) (lf 774704906874748956)) (node (node (lf 8043492070650799079562) (lf 1116992771199778870) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687899719) (lf 7453250302382673575962) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 1053942377423388726)) (node (node (lf 1351717) (lf 8486529217773582450784) (lf 1351717) (lf 1351717)) (node (lf 132505178546321) (lf 111062083518506) (lf 132505178546321) (lf 132505178546321)) (lf 3178785) (lf 1080949679992307736))) (node (node (node (lf 1368199) (lf 8412697168098940895260) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 7305604284502109274124) (lf 16040583343) (lf 16040583343)) (lf 7181459491) (lf 3391859)) (node (node (lf 1812127763) (lf 8486322023603420708908) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 6051225692985136201750) (lf 105015911276699) (lf 105015911276699)) (lf 15906726117) (lf 1080949681804935196)) (node (node (lf 88521223397525) (lf 981886979388653626) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490512009) (lf 12349341728) (lf 13490512009) (lf 13490512009)) (lf 25233924214) (lf 1116994971498381370)) (node (node (lf 56628540153895) (lf 6272523563778688778248) (lf 56628540153895) (lf 56628540153895)) (node (lf 186922480205844) (lf 13557497930) (lf 186922480205844) (lf 186922480205844)) (lf 3522871) (lf 100061329932312))) (node (node (node (lf 1155085) (lf 837764092583575592) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 6494019602851450667020) (lf 1466515) (lf 1466515)) (lf 130307497435301) (lf 3416479)) (node (node (lf 10537312403) (lf 1116987273641639980) (lf 10537312403) (lf 10537312403)) (node (lf 12819325103) (lf 828753600967917590) (lf 12819325103) (lf 12819325103)) (lf 16040943823) (lf 131950724382760)) (node (node (lf 14966595743) (lf 8486529196882861523002) (lf 14966595743) (lf 14966595743)) (node (lf 5436432453) (lf 96768029491236) (lf 5436432453) (lf 5436432453)) (lf 16040845503) (lf 136348770959446)) (node (node (lf 90067113590792198824411146) (lf 6125012661583527231496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 104576584825607806998102042) (lf 3490125) (lf 1026940568519524376)))) (node (node (node (node (lf 1204363) (lf 819740897712603164) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 7453367386077380771848) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 52232909938719) (lf 3375457)) (node (node (lf 1695883) (lf 1080966172666970152) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503480342) (lf 828744804740546580) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 61030076604459) (lf 123154362794008)) (node (node (lf 1269787) (lf 8264979114614571089974) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 6272613645666841002010) (lf 14161633475) (lf 14161633475)) (lf 974931) (lf 837769595577647158)) (node (node (lf 2617548835) (lf 1117018059967332438) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 107763280150566) (lf 16040714443) (lf 16040714443)) (lf 3195157) (lf 1117018060974129252))) (node (node (node (lf 11074117765) (lf 8633895967397272535068) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 81373255860236) (lf 3154468903) (lf 3154468903)) (lf 123710025113761) (lf 3441003)) (node (node (lf 9731940489) (lf 1080989262411497512) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 8191075026037589147668) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 837755301926486044)) (node (node (lf 1286173) (lf 9150566945342316298294) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 909828290133966874) (lf 127007486189767) (lf 127007486189767)) (lf 8121147495) (lf 1080963975456096310)) (node (node (lf 55528088969221) (lf 8855491123045232099428) (lf 55528088969221) (lf 55528088969221)) (node (lf 1080987069898670224) (lf 12349472816) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3408169) (lf 125351036780568))) (node (node (node (lf 79791760533807327459983364) (lf 8412724189696705167388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695639569) (lf 828750301761896460) (lf 62125695639569) (lf 62125695639569)) (lf 15369789603) (lf 3252619)) (node (node (lf 10403094675) (lf 837764094462738476) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 7010456384819777716246) (lf 104466155454618) (lf 104466155454618)) (lf 15906676909) (lf 102263909990440)) (node (node (lf 720662262378037388) (lf 1080966172667199546) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 8191237162221244547104) (lf 1663051) (lf 1663051)) (lf 1007723) (lf 1035937874518523976)) (node (node (lf 1035923583015338118) (lf 828743704423596040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232641372183) (lf 15973417070) (lf 52232641372183) (lf 52232641372183)) (lf 3473723) (lf 1080963973643681816))) (node (node (node (lf 3020005381) (lf 1035922479140667432) (lf 3020005381) (lf 3020005381)) (node (lf 12550824099) (lf 7010555458514021908492) (lf 12550824099) (lf 12550824099)) (lf 1062975421309026468) (lf 3383707)) (node (node (lf 30238247673875) (lf 8855419034664868462636) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819308721) (lf 96767089967126) (lf 12819308721) (lf 12819308721)) (lf 8855513644349823500462) (lf 819749699509993516)) (node (node (lf 12819095703) (lf 8634112156672061128762) (lf 12819095703) (lf 12819095703)) (node (lf 7315529797) (lf 7674728330355460833316) (lf 7315529797) (lf 7315529797)) (lf 15973728446) (lf 1035947767908483083)) (node (node (lf 129205167038635) (lf 828750301493461000) (lf 129205167038635) (lf 129205167038635)) (lf 121510733373595) (lf 3391829) (lf 1117012562409111576))))) (node (node (node (node (node (lf 286739) (lf 1035953265466703896) (lf 286739) (lf 286739)) (node (lf 8633913990596238000266) (lf 6272640657369000624136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 999920078253867162) (lf 3359063)) (node (node (lf 774698310208405636) (lf 1026920777309929512) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12349489316) (lf 1071957875780075532) (lf 12349489316) (lf 12349489316)) (lf 127008828350631) (lf 126452897726475)) (node (node (lf 84022336846697872777953286) (lf 8634103141776224976940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752191648) (lf 7305793441184017317910) (lf 12752191648) (lf 12752191648)) (lf 1657386792527724592) (lf 1008900883591462956)) (node (node (lf 53328528777241) (lf 9150666026733141884986) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436465223) (lf 93469628776486) (lf 5436465223) (lf 5436465223)) (lf 3547567) (lf 1035951068658057312))) (node (node (node (lf 1597603) (lf 1053928081825529884) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 114358336749576) (lf 97318390243469) (lf 97318390243469)) (lf 15101321375) (lf 3375461)) (node (node (lf 1695903) (lf 131948912230440) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 6125012668180596998164) (lf 105015642841239) (lf 105015642841239)) (lf 131407546245323) (lf 128651921014808)) (node (node (lf 87421711769747) (lf 9150422830154240180278) (lf 87421711769747) (lf 87421711769747)) (node (lf 6778560517) (lf 6272631660065350516762) (lf 6778560517) (lf 6778560517)) (lf 811091) (lf 1008906381418037302)) (node (node (lf 15235063971) (lf 8412724223781565628506) (lf 15235063971) (lf 15235063971)) (node (lf 7583965257) (lf 130853024677926) (lf 7583965257) (lf 7583965257)) (lf 3293463) (lf 1080990363735162982))) (node (node (node (lf 1105927) (lf 8486340029205837201436) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 7674521151578461880332) (lf 12819243183) (lf 12819243183)) (lf 1859683) (lf 3285391)) (node (node (lf 11879456905) (lf 1080992560946429992) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 7674728321559367811092) (lf 32439015923739) (lf 32439015923739)) (lf 7584194661) (lf 1008892087498440732)) (node (node (lf 33537051025429) (lf 9150611981338590085174) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 90170691190816) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 1008908580172857402)) (node (node (lf 11611185285) (lf 9150666053121420951658) (lf 11611185285) (lf 11611185285)) (node (lf 6107619411) (lf 891817192172601406) (lf 6107619411) (lf 6107619411)) (lf 3391789) (lf 1008900880973791256))) (node (node (node (lf 221195) (lf 9150611967044938924060) (lf 221195) (lf 221195)) (node (lf 16174686353) (lf 7010501415318493364236) (lf 16174686353) (lf 16174686353)) (lf 8634112179769926238370) (lf 3473785)) (node (node (lf 14161207443) (lf 8633913990591875072044) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 828750302432985110) (lf 1564735) (lf 1564735)) (lf 16175194347) (lf 123154362794024)) (node (node (lf 2214846487) (lf 8855419042361449857082) (lf 2214846487) (lf 2214846487)) (node (lf 7181393995) (lf 7305658340891777351716) (lf 7181393995) (lf 7181393995)) (lf 892989) (lf 119855827861590)) (node (node (lf 26940786663433) (lf 828744803935240200) (lf 26940786663433) (lf 26940786663433)) (node (lf 2031816) (lf 8191291225207982391364) (lf 2031816) (lf 2031816)) (lf 3162439) (lf 1080966172666970136)))) (node (node (node (node (lf 1138821) (lf 1053968763756265496) (lf 1138821) (lf 1138821)) (node (lf 33538393350187) (lf 6494019600652427411464) (lf 33538393350187) (lf 33538393350187)) (lf 14832853149) (lf 3391835)) (node (node (lf 1187979) (lf 1116992771199516712) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 7674737324360576057356) (lf 1499191) (lf 1499191)) (lf 1108016365720846534) (lf 9328459800)) (node (node (lf 100066162565254) (lf 8855473077860397006892) (lf 100066162565254) (lf 100066162565254)) (node (lf 5033746499) (lf 107762206408726) (lf 5033746499) (lf 5033746499)) (lf 132507124990160) (lf 1035922479140667403)) (node (node (lf 10805829789) (lf 1053962166686400598) (lf 10805829789) (lf 10805829789)) (node (lf 6375989319) (lf 96768163708966) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 1080987064931844192))) (node (node (node (lf 2483101701) (lf 8412490002516081475612) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 6051198665889813790732) (lf 792728653582860428) (lf 792728653582860428)) (lf 193520556818464) (lf 3506533)) (node (node (lf 1140957193) (lf 1053962166686400552) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 7674539170375017906196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131407411962027) (lf 136348770959384)) (node (node (lf 120409073885339) (lf 1035927976699150390) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026930679425286276) (lf 7674593216869081333786) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2023635) (lf 1035927976698888203)) (node (node (lf 12013887651) (lf 9150621008329054142554) (lf 12013887651) (lf 12013887651)) (node (lf 132505178595529) (lf 12349423658) (lf 132505178595529) (lf 132505178595529)) (lf 3440925) (lf 1117021359777448042))) (node (node (node (lf 581639) (lf 1026906483659030556) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 6272586616372495335436) (lf 16040452267) (lf 16040452267)) (lf 6778806307) (lf 3457393)) (node (node (lf 14027202705) (lf 8043600165833586163756) (lf 14027202705) (lf 14027202705)) (node (lf 94905178115550791936065562) (lf 114359142055956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7315693613) (lf 1035913685531148316)) (node (node (lf 10478020867438799962124) (lf 8855491097756464660534) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1477224663142154248) (lf 909828290536620064) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2023607) (lf 1053944576446644282)) (node (node (lf 1026915284114751620) (lf 909811795379175450) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860928987282) (lf 936857586492899398) (lf 119860928987282) (lf 119860928987282)) (lf 3359031) (lf 1080958476085461016))) (node (node (node (lf 1269899) (lf 9150638988642703196188) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 7231871351402665394188) (lf 1499315) (lf 1499315)) (lf 1603340847750348836) (lf 3219847)) (node (node (lf 1220629) (lf 1035922479141011500) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 7453223278585886048278) (lf 1564847) (lf 1564847)) (lf 16175194319) (lf 126450682626059)) (node (node (lf 6375596055) (lf 8634085135074296856634) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173398212746) (lf 7453250307880231714852) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577847519) (lf 128652189450326)) (node (node (lf 1333091880732491784) (lf 82472499068936) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12765696389844703002650) (lf 114362497499206) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457353) (lf 125351037157400)))) (node (node (node (node (lf 1204359) (lf 1117021358502264856) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 999900281473581064) (lf 26941055082509) (lf 26941055082509)) (lf 53332690034775) (lf 3539291)) (node (node (lf 1695889) (lf 1026922976333217832) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 5903633724897170210836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1108016365720617126) (lf 109960223064088)) (node (node (lf 18143619768329) (lf 9150666019036560490540) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 114359276273686) (lf 13624729795) (lf 13624729795)) (lf 132506990543024) (lf 1080958477897957420)) (node (node (lf 15100813469) (lf 1035953265466703958) (lf 15100813469) (lf 15100813469)) (node (lf 16040730831) (lf 104464745218086) (lf 16040730831) (lf 16040730831)) (lf 3244303) (lf 1035953267949748324))) (node (node (node (lf 10000343173) (lf 9150359765465805717532) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 7305577262904345001996) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123710025212065) (lf 3457383)) (node (node (lf 5435957257) (lf 1035951066443415592) (lf 5435957257) (lf 5435957257)) (node (lf 1515703) (lf 7010483405318030360596) (lf 1515703) (lf 1515703)) (lf 1071986469458493610) (lf 774704907143184412)) (node (node (lf 8043618172539944263818) (lf 8412697182392592056374) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98530627489893313900199942) (lf 7674611231267590848538) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 1053942375476805643)) (node (node (lf 55528088969251) (lf 9150612004428334268512) (lf 55528088969251) (lf 55528088969251)) (node (lf 132506252353681) (lf 855785096081817648) (lf 132506252353681) (lf 132506252353681)) (lf 3211553) (lf 1116978477548142616))) (node (node (node (lf 1630343) (lf 8634058096983858167836) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 6051252709085342334988) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 3424627)) (node (node (lf 5570224147) (lf 8633895976193365557292) (lf 5570224147) (lf 5570224147)) (node (lf 105015911211163) (lf 6125012669280108625942) (lf 105015911211163) (lf 105015911211163)) (lf 15906726061) (lf 1116978478555529244)) (node (node (lf 121506572230805) (lf 1026922976333447226) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495625) (lf 104464342564896) (lf 13490495625) (lf 13490495625)) (lf 25233924214) (lf 109960223178824)) (node (node (lf 88858040197222780681601030) (lf 7231754255613330292744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 186922480205844) (lf 1071967774337515594) (lf 186922480205844) (lf 186922480205844)) (lf 3359035) (lf 1008906378532012056))) (node (node (node (lf 24740957921293) (lf 94563771711528) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856883) (lf 7453250294686092181516) (lf 12550856883) (lf 12550856883)) (lf 129757741859012) (lf 3441021)) (node (node (lf 10537312389) (lf 8265123224305089069100) (lf 10537312389) (lf 10537312389)) (node (lf 12819325087) (lf 91269531746326) (lf 12819325087) (lf 12819325087)) (lf 16040943791) (lf 136348502523944)) (node (node (lf 10671579287) (lf 8634103149472806371386) (lf 10671579287) (lf 10671579287)) (node (lf 5436432397) (lf 882806693040783396) (lf 5436432397) (lf 5436432397)) (lf 16510730462) (lf 1008926172358901850)) (node (node (lf 90068884532267569981440010) (lf 6272586614173472079880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122610379350227) (lf 3539277) (lf 1035947767908483096)))) (node (node (node (node (lf 1335435) (lf 837755296490520604) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 7674728314962298044424) (lf 97318390292645) (lf 97318390292645)) (lf 105784551419033653416149022) (lf 3408225)) (node (node (lf 1302663) (lf 1116994970222805032) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 8191029990041315360788) (lf 101717107957927) (lf 101717107957927)) (lf 109412288176133265261609034) (lf 123154631229464)) (node (node (lf 50031738724379) (lf 8412553067204515938358) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 6493974574551758274586) (lf 15235375299) (lf 15235375299)) (lf 974899) (lf 900819990092513334)) (node (node (lf 2886000675) (lf 1080990361923141718) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 7674737338654227218470) (lf 14966972615) (lf 14966972615)) (lf 3227925) (lf 1117018061242564708))) (node (node (node (lf 13221601413) (lf 8855256896282189807644) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 5682272791614206427148) (lf 4228243495) (lf 4228243495)) (lf 15101305041) (lf 3457387)) (node (node (lf 10805715085) (lf 1117018059967332392) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 87970862596116) (lf 34638710399003) (lf 34638710399003)) (lf 7584194667) (lf 900805696441352220)) (node (node (lf 18143888236565) (lf 8412724203990356328502) (lf 18143888236565) (lf 18143888236565)) (node (lf 927851487757353094) (lf 7674701303260138422298) (lf 927851487757353094) (lf 927851487757353094)) (lf 8121147479) (lf 1116992772206690358)) (node (node (lf 55528357404677) (lf 9150639028225121796196) (lf 55528357404677) (lf 55528357404677)) (node (lf 1728595) (lf 7305766433879904206896) (lf 1728595) (lf 1728595)) (lf 3457321) (lf 126450682626072))) (node (node (node (lf 79174032212100) (lf 9150593952646429409308) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702701) (lf 7010483400919983849484) (lf 11879702701) (lf 11879702701)) (lf 15772475619) (lf 3375481)) (node (node (lf 12013707411) (lf 8043618180232095678508) (lf 12013707411) (lf 12013707411)) (node (lf 102816283967642) (lf 7453178242589612261398) (lf 102816283967642) (lf 102816283967642)) (lf 1080994218402152620) (lf 109960223064104)) (node (node (lf 990879889489084564) (lf 1116994970223034426) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6107553867) (lf 107762877497376) (lf 6107553867) (lf 6107553867)) (lf 1007707) (lf 1035937872303685643)) (node (node (lf 1035927981061849222) (lf 8191020976244990836744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248672326) (lf 7674737351848366751806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3506491) (lf 1116992771199516696))) (node (node (node (lf 3020136461) (lf 1053936877918584872) (lf 3020136461) (lf 3020136461)) (node (lf 12416606373) (lf 96766418878476) (lf 12416606373) (lf 12416606373)) (lf 129757741613220) (lf 9059893259)) (node (node (lf 30238650343447) (lf 9150566939844758159404) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819308705) (lf 891813891356016662) (lf 12819308705) (lf 12819308705)) (lf 1974385) (lf 837764098019508268)) (node (node (lf 14966579351) (lf 8855473085556978401338) (lf 14966579351) (lf 14966579351)) (node (lf 5436383245) (lf 7674737337554715590692) (lf 5436383245) (lf 5436383245)) (lf 3195139) (lf 1053962168901124186)) (node (node (lf 129204361715875) (lf 8191075019440519381000) (lf 129204361715875) (lf 129204361715875)) (lf 122610245066955) (lf 3424597) (lf 1026943867054456856))))))
set_option maxRecDepth 524288 in
private def p18696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x320e22584a099030f0c1f94c7f80d60e34083435380da02fc055431186220d4c19f459b890618dc2cd403f807e021263ec45f096531ee20881648b2b165402e450b8492142c1cb84fc98f310045fd4c77839e09cc144467b89aa19ea63ac133026e03ac2024c7382fa042a638c4670a7131be036816298db07dc1ad406186b2018218dc31b063214e218ac315065931ae3158611067131a6277857698cf09bc1434c658076021a631c4f50aed318625c86d298b700340424c59801e3052617c45908ed30ae269867d89ce12da1cac50d0ad9091e123818107290c3618683368cf7116425c467981b6042a33bcc5b03151876306861d085908b6116856c8ceb0d0c1dd46738bae196a338c03b011519b60d281ce8b6f16dc0c54665830210a232ec27105bd195e1d885168cab183419c465182fa043a324c42b07d5162e0618086862b0c541898538818b031401b8c14894b15a4311842c87d317d42b442b386460f42155c34307d1056601d81590ca9075e15585310565034e069858a80b7059c0eb40498092016a02ec04900b9128e2ae84a289431574252449f8aba12821fac55d093d0fc62af83f487db157c1f843398abe0fb2027c04f06710cde02783368213012c08442c98ac20b221f9c55f07e50fbe2af83ee85a3158416842cf8ac20b3a166c56105990b2e2b082ca8c57199432b460b8cca182a312c6650c5517c633a86708bcb19d42f845c78cea171a005c65d0015167e32e859e820f19b408345e18bca17822e6c5e50b9916ce2f285b28b5717942d546238c4a188a30ac6250c29180e31286028beb18942fa45b18c4a16c231fc6510c7d18de32886368be719442f945ef8ca217ba316c6510c59160633e858081b319f406c46398cfa18e2319c67d0c65178e2f186488ad319ec2b446718ce615a232dc6710ad1196633c85688ca719dc2b4452b8cb614aa2cdc6590a551606329852a81b3166c06c400b8b02002a60fc24d09ce0bac104424580aa0912337c55f0cdd30660388c2e981701c4615436b80e60daa045c06d0115021e036808683b701540ed436d80e60db21b8c07306e1077e02a81de83bb01540ee41e180aa0782104c071041108060388200840701c4101420580e20812604c0711811081e03882068223014c088406180a20182041c06d0105022603680888217014c0854bfb80de2fea09ac06f026904ce0378132827301bc09c41898b72062255dc0db021b014c08645cb8ca2172a531c0b518b1043e029810e8cab02fc042c06d0109186e30d8141027e28e230dca63028a2aea21ec43d183116b601a80bd182904960338124868311042b641f780ae0d02092c1250b5a07da2f3c4d704651716273857c8b5b17142d645c38072307a2ddc06f02f60e522dac355091d169e0d081ce8b4301c460545998072305a1cac0cf072a02aa2cac5b50b110dbe039836e811b02342f3810886e701cc1b940038526000a2c9c58d0b8516462cc808c83af012408b8108820f164c046402f8cea1954295400780920794017805a80070124083861b0b76075c00380030b41041e02485910b4e041a2bfc00b011a16542bf4c5f80a605fc085458b805a0124059813f00ba162c079466f878e105c1f7464780aa19ba0fac06903e9176633a85d88b8b191c2e24c53850a08d2113c06d0182089c6294c5d836a0a2a122c24503b515562aa85690cc219d433945bf8ca216fa02fc093013e017a627c3c30aad16162c286028cdf0914627460f8cea183a331c6650cc517f633a85fc8b3b065c184458b8b3a19bc2c545c18cda170262dc5b90b1b19742c64c59809a079c62c45d78cfa175a62cc02d00b530362958569181a194a62bc52b18ae189a629c03d0105165e2cb808c8bd319742f4410780b60004083405f806e017a2d1c65d0b45179e2d1865d0b2d16d633685e68b2b19bc2ca40b9817206240468c530b6904de03781368b43041c02d85a10cda16222dbc0f30b6e19bc2ce4c578cfa194a62ac07118a918ee33a863a98ab0934102413b80de038c09d4c538cda164a628c05504a2313e0d081da8c9f14142c1c5830c9d3136037813a8bab13ac2bc45878b0e17520d6c1ab035a14e22abc3d30c06155c2c2c5850cd1312e29e85529893047c0a64c478a860cd41ef4c4584de0a22621c1a50051188621783c10c4231062ff83d28b9f19f42e74c3f82060a6232bc6570a5516be2d785ff8cca17fa61ec5490af116a62c285a89877185431285de987317ec306c67d0c1930de2088160986b0f7c619c5fb0c0f19f4303426184ce09840554c31804600942334c2f8362093c1014c2d8a8e040c1f04c2b849a0802614c553085a309e33186650c4130961e083d098470b7416f8071034609341014c2185d60b7260fc051018e017a608c3171821307604b80a703350cfe02b833e8b4b191c2d241a78ad218ac3328676834b06940d38538983703841e74c19872a05d42144c17818a3056028805e9827036c07c4c1180e60e641b5443782ea066c21b856c981f07340e28028981b19f43384c0b849e0812604c1a90401301e2af84c306ce128a602c55508d6300e33086298cea18a2600c55f06ce0fca5ffc3ad076602aa5fec53f0aad2fee075813497f314cc2978495091e094c0ed4bf78a82155a5fac55f082e0f1c1f64bf383aa07aa1a6c3350699) (ReplayFast.packedGroup 6 0x14e2366c17701c60442343c22b0182021a321c44908d519061e083d28bef037409945f58b5e05422efc4d30ad916c6312863c8a4f136428b44a38a6a11f221ac6030ad1100e2fe862908d2149c1e843f783920a2a1f8c27105150fa62ff85da8707116425942d3832e0c1a168c5b10ad10b366138552843b3104308414f8cc2154a095c66307a614742a9406988ba116c014406587060b3409586130b96019403484bd029e1e8426a84d70f2a0874387414f8256184c31f872f097a0b4c3c4814f0efa1034210806b00d2128c27082d10aee14bc20242cd85a61e240a7877d081a108409586130c7e0e0c39787a505a210142978577192a138416687a087070b4c3c4814f0efa0d4e206856c829f0fc42b6814f0ace04ac309863f0c22198c1a9879519261e842fb8c9486a7053c2b383e90256184c31f86110cc60b4c3c4806b00d213543d084a10a36177c643414f87e2053c3d2812b0c2618fc1c187a1097e324c3ca856d09ba0d4c38743f187d2053c3d2855f0256184c2f9861505a61e2403580650ad6104436684c9070a0c8419287950ad20b4c3c482e50e1e321c0e4852d08f90fa60a787a50abe04ac309863f0c1a0b4c3c484e1059a1e8426483e908221b3432d82e30e9a0bac64f43e98256184c31f814f0f4a138416687a1070615b464a84a909ae14c42b882db0e1e0b843a64383829e1e94264856d06a6135c38743538256184c2e5806500d2086c12d86ee859b01ac03484bf0945053e09586130c7e0b341a9814f05a61e2421284270256184c31f872f0d0e018c21a82610a250d4e09586130c7e184416685770a76152464487a8859b01a427084e7180e1e820a7c12b0ebe184a095c2d30f12019c1f883f702560efc297857709ce1e840a78c010ef9053e1fb82d30f120fc4095852f0aee139c27783e90d0e018c035806500d20f2c0a7836d0811053e1e6852f0aee13bc278857b080605e41f680ab02660edc16b844506a629da095c3f705a61e241f883e90d0e018c033806b029e1b34640877d080e0b3409583ed0af90b36173814f0d9a0b4c3c483f107d2019c0348407025e1d341c1876d05990fb627884ef015606441db8444832b13c4055414f85a61e241f483f107ee0e0c0a782d30f120fa42b64191832a0644055438387ee0b4c3c483f107d215b41f684db0efa1c3c20382e105ca1d3409786cc829f019c0358065097a1cbc32186410b6617d41c1814f07460614222476d85a61e241f483f70bba1d7e31f856d0e5f12f464243f180ce01ac20a84210efa1db41e383f087ef1e94169878907d201ac032806907da1df421084c905a21024202852f0eda15ec2bb84e107ee1e84251863d0c82198c2fa8383074e1d7c1f18bfd0f510fde0bc825505a61e24343806300d6019403484f5015615b42548a7701860d4c22242d18f4a0b4c3c4842105a21cbc1fb85768e5f132403580650a7615243d485530cc217941c283250f2a13542b642d18f4a132403580690f420b44270839d094613f431e82550cc615ec2fbc53b0bbf15242a987a885a31324033806b00d215dc2be853b0a920b9c3d485df0bc2154c330863b094214a416845df8cd6154a1fbc4a70ad90fb6033806b19010fa6033806b081a0fb2169c2d319420fa42ef86150bee1b342b380650b62019c1fb45f780ce01ac20783ec87d30fa43ca82d30ace17dc397806700d2132426184d10f4a1e84387845909ce15e425a82e703fa273a352c26506110fde0a781870d490fa626682d38bee15b464c85f700ce01ac16986410bea18541f483ed99021df21f4c06b00ca103c36682e5191a0e0c38787a50746099428b42d399320fa43d0872f00ce01ac03484a30942138422385290aee15e420a82e705a61df41f686170bc20b461688c9685a7019c0358069081e0fdc1fd83f90d9a14e459a82e305a61d3264cc3e90f421574397806b00d219cc32d86390946138464c8578994317dc2b643e98bee0fa42b64c9980ce01a417382cd192d273e166874c87d31cbc033806b19321d34175857b0af2105427387a519461b3464f8ca10efa0fec1fc89cf07d23232650c06700d632841f64ca380ce01ac207877d1902328664685f30c25327e172870f03fa327613882da993317dc033806b00ca326417082e30e1e1b34207877d1902184c2f98c8d07061e941d184e7193709942894c998ac21cbc03380690ce60b3417385790cb2139c2f98c8d0f4917de0358065097a17dc3d28c8509b219043ca85f5064a0e12648c24f0346080a2fbc4bd0e5e32442fb8c8d80d6019464645f7897a01ac03485f30bee1e5426e84d50e1e1e842ae84a309c215e432c82e1192f0bac3a645f78bee173425e806500d2324c3d084d70e1e087464ac4d70e1e0b843a6827105d615e425482da992701ac0348c82992312f403580650c8217d4646421d843a06ec3774c8f8aa6198c31e472f8e5e12f42a487a90a7601ac03285530cc2179431d8c850f4a32361d483828e5f1db42a487a90a9e14ec29880670e5e1df43378c890c211cbe397876d191a1d34610812f0d9a0f042a986610bfa0f4c07886a4991b09b42b6806700d2103c36682e3059e322e2ed8c898cc6154a643c06700d601a42bb8579082a108417382ed05d61df43b6872f0e9a0f1c13682d118760fc2642c06b00d2136426987950f42)) (q (ReplayFast.packedGroup 6 0x1aa404d801f03b601cc036806300e215b426c876f13e61ba45b58b2116de29945b28b4515da08e435d86810d660d841b2807900fa059c06a81d10afd296e3c686a90136007c0ed820b011e01c417e82690ada13644f986e90f262c8435d46e980da01c40dd86b30dd21a3c0c3807f14b527ce365877995c228c23bac20b0136023c3ba46a98416026c04786a90eeb177c13487748d53082c0f982c5058e1aa43b747758ef227c42a087750d7527c62688b1e8ef301cc038806f0816102429984bb0aea0c223b7c07300de1de4205853715c20a2a354c073001e01c400f81cf0cf61aa439c8a5f02061dba3c6c20b011e01cc0078071003e01bc54b81f313e629442ed81cf050a19ec60a86a90da61e340c38ad3154604544f849f38416026c047806d001e007c03782690ada134c26c86d30de6073c4f98798952f026c105808f00e601b4038806f149e2b6459a8a97164e085c5988269072a0ddc59b4a9780e201bc58e828514622aa4089868a94a301b40378213041a2942533ca6704222dca391cc9905760ef409582e10ac215b425e8ae10e462ca451881f3152e1ce4595c5410aa92a5e105809b011e01cc0078071003e19ec26981cf04d22a5a594c4bd164b2c9435d472385760ef42b684bd15661c8c592c541163d2ace039806f08421022518c071195628c40a08145156528c6655806d00e228c409f8a5a964301b40388a6502822d1258fc2e10ac2155254bc06d00e201bc08f807f0bb629441068a4e93e701fc0dd8a4a8eff322c16447798efe1b4a095c06d00de04ac393c411032e0582095c09b003e076c1708561041601b403784d113e615ac207812b02ba061417f8a2d0e4e15a432986230cc610bc2a984150a7615ea393c07300e21c9c3bc8add0f1928b6039800f00e2007c652412b8ac204aa4f9c4d105c21584036806f02c604ae07785690ca6180c095479396da2bb41498b648f070d9c19c4775823e1c8a36cca95145a050454b46af8a8e30fa1decc990132023c3aa83bd13e61b6408f87830eea10343c98ae10d5e066c0788187157d1dd63aa8c99077a27cc36c811f0f061d04039806f0812102c3ba8415077e1abc58dc547020603c41f08c3307a52b8600e800f01f127ce3a0809b003e27cc0ed8adb00da01c4037856b15c21c641198303050a0572570c40f0f0601cc036800f00e2007c037820b050a073c0ae867b05fe1ebc56ec1f306ce2b745d849f395aa1c644f9856b081e1e0c1e18ae115f203bc14583d10a6a0c84192847d0f3d2be61e183d295c31344170856108692b7657c8293170927ce036806f02c2065c1f247b1889607cc1b384a08bb701b4038806f14962c9c1088b28877b176c36c8741013a026c047806d00e2007c03781db13e61c6456a8adb0ad6104465382330f261ec41de82fd07522cfc597829315c12b6e036806f050a058a56ac06d00e201bc1178235060627d62b5816093e71be4047800f13e6305456e49f393ea01bc56d89f293eb082c039806d001e01c400f806f050a073c0b1867b081e1ebc3c181f306ce2cd24f9c20b00e601b40078071003e01bc4f98285039e057433d82ff0f5e07cc59945db80e6003c038801f00de176c10589f515aa0a140e7867b0f5e07cc59982ff19552b564fa85db0136007c0ed89f38df2023c036800f00e201bc3578c1515ba292c5958ad5164e27cc10882fd05fe045c58f4add80e601c403781bb0f3e19ec3d781f313f327dc0f28b2c93eb176c3a0809b011e01cc0078071003e01bc4fc81db0df22b6c0dd879f0cf630543d789e303e62cb22edc2e30e8209b438c89f50bb52b6e592829315a927d638c87410136023c036800f00e2007c03786af13f208bc1818c1503b61be44f18b1b13ea045c56b49e38526278c0f28ad493f3026c00f81db0e8201b4037828513f20c0c553caa705262a545698149147d27e637c808f001e3054357806f0eea040c56b89e303ce2b6a2edc08f00da003c038806f0596176c31286af13f208cc11784bd09ba135c0da879f156e1eba4fcc2fd06062b7460a8b21022e27e2553c06d00de2c6c5538149149932be2c18502995b136c11945dd898a07cc167849f0c7e1772327c64f0cb132ae036807100de293c58e8149155132a60e48234994f15ac036807104ca08ca643c56105c2321a3bfc11f0efd161e2a0826d0b0d19f603980710cf9329633d84b9039e14d414547178e2e1eb426587148e2f12fc2628716956f112c2354aab8cc61562519c06d00de28cc5554a5f8a82161a519ca33156e051452f4aab95562c82335c22904d1161e14c85530b0e19aa651c3d30c0619a45fb4ca180e601c426284cf0e7219ec3954c9f8b0a0f4a64cc01d01320442620cc410ca5325e21a83d0992b154c3308c938c5217c4290846a95572aac0a48a52946704fc0a08a32991b092c0d481dc990f13140f9865b0bae0b220d7c1af036214e2642c1a103b92a261ba837f1511309e0bc82d7026505ce0b980aa8197032c0ba80aa9807090c10f8a778346080251ac02501f1273e26386428f5311bc3d2cc030aa51e86225846c8f2b0c94191875a8f130ddc1ba8a348efb14143b6c5830ccd1d7e2ff863c8b2b165419b429d86d612ea14ac2950a3e0a723a6c6230ad1164e12881da811b012c04641f58b2607d2397c19f03e91c3e23086ef8aa2) (ReplayFast.packedGroup 6 0x6fe19283d0825704ac1708561037e0d8c2a085530cc217c425e84cb098a133c3cd867d0f310d8e65082c98be20b163308558845f117c27984ba83a307cc5d741bf80e601c433d82e10ac206fc65087390cb617c40f986390cc2154c28d853b0a3e127c64384e105ce15e20dfc07300e219ec170856117ee19842f884c503a104ae00586fd045e15040dc870902560f0c1b1840f0e0904ae039806d0aa6198433485fd0c460b241e8818508620dfc1ba8a808017326415d83bd001606fc09586fd058a08ba1b1c07300de0efc1e1840b0e0908be35b82e30a8215842aa807300e208ba162c6fd0a8215840dc87090aa6198433485fd0c1e188c164818505fe10bc2188415058a0da41b185f0858b01cc036806f02c610241624369859201cc036856b02b6103c51687050e2a0f0c60083d1057e2a221b1c4bd0ada056c51684c30e290b26036806f02c2057420782c581de2be4382422f899a130c385867b0e2904ae0368071045e095c17e82c9058a0d8c2b0872b098e04ac35d82e30aaa17c429d864b0a0a13842bc42c5845e0b2404d801f03b60c0c17e825706ca04ac2a08561058a12f426b82410a821584039806d00de1b2c36985530896198433386290b0611a4283837f1512155415f86a8858b1504039806d00e208d40da82850aa6198431482c50d96131c2358ab7088e31821b2c06d00e20d8e26e8ca88593026c00f81db06060bf41af806d00e21cf41b182c909ba314a164c35f05fa0c0c1b1806d00e21e6c14282c904690d8e036806f02ba1b54162ca3114660b1434042c986be0c0c2b0806d00de12f42b584d702c21eb436a844b05c61964316832508d108be0368071046608bc25e856b09ae13740da856115b60b2428d85410e561aec23582e3034d0b262b085530cc218a41648ab704821b2a164c5610da609061718554837f0aec1de871d0a82053c00586ff037e326415d83bd0e3a04ac35e8541013601b4038801f00de18a40ed86dd0aa6199c2df8583048206d4164823304ae0bf418181eb14661a0414986d9027e0514520435f80da01c41328cac859312f426b84dd0ea22adc3a5424182561af4039806d00e208bc11a825705fa0c0c13284bd09ae28c434087530ea2186c24e8504837f002c37f8ae102572b54142806d00e201bc0ae8163060602662b5823280170aec1de8c990136007c005871d03b602640dc874917ee04ac33041b980da01bc393412b8bfa1504039806d00de2fdc334862302561d141e18c4f07a203bc0ae818505fe10c41ba837f151229141498a70825701b4037840f02c603bc3208742813301f436e854100e601c435e82e517ee19842f8855d0ea219ec3a581bb192901f60398071098a133c3a8867b0e9501e62068ab280ef2ac40a08a2e80c70d7c1b1857e80170aec1de8c99025601e42ed800b00c61acc3bc86b3001e0c0c17f8c1706ca047c37186e480c701cc038867b0136007c0ed8099011e01b4031828500ee01f418182ff03360d9420681d1037201fc2ec89d503ce29b20dcc07300e21aec56e86c480fb01c451886bb0d161b0c0818a9b13ca046457240638ce6026c00f81db00e2018c03b8b8700da01c40f2871713ca275417e8303142227ec14981410d7501de0478c5880c701c40378b388017176c03c8c9905760ef4095809b003e076c105808f001e01c403781cf00fa002c37686cb0e561b3c60a86e30ef6047c4fc400b80e201cc2b584b70416007c00781cf0136076c036806300de0b2435986db0d061bcc36781bf03721a3c37186e5023e293c56c8b2d166a01dc07f80fd06d2002c59d8241071a165a367c07100de2c9c59082ff0f250b2603881bb16e101f62ed807919320aec1de812b05921ba4105801f001e073c04d81db05c201c4037872303762c9c5b68b6505fa0bfc590807d0d7613ac0ea86ce8e471cac2a0826d0efd1ba6105801f001e073c04d81db011e01c4037867303761b2c3958c150dc61dec08f89e316591b8e04c808f081a2b840cd8a308ce701c45b842c98416007c00781cf0136076c17085610132023c03886b30db61bb413684cf0ce60b2416782e7023e1e4c372840d03361ba2354ca3f149a0a4c529468180da01bc5538a328bb701e415d83bd03e615ac039807103a212dc27989f106c3150429e873083a30b842b087390a8213442aa407999320aec1de82e10ac2082c039800f00e2007c03c830305fe305c1b0836503e629440e885da86cb026c00f81db00e201bc56c8b2d16622ccc4fb82930d010d860078c1705fe0c0c095809b003e076c038836106ca1aa43718717140e07a45c146e380e601bc35986db0d1e047c372840b08121b8c1df841516351c5e0f281e3141d1aa604d801f03b601c45b28b6b0f26280c340c1e70db50d961b0856d001e0c0c00f820b00da01c40e784d906ca01fc53c45d980da01c453a814515810d9603886b30daa096c5d6436185fe0c0c1708561041601cc036800f00e2007c0f982c506c2299c0e8c1cf0cf61ce42a081d086c3084c1068a7c83a315b425e855480f3326415d83bd02560b841058073001e01c400f87230f1a1aa403c81b5039e0a1433d8a310d761b4c5fb826d098a19842e385d904320b2412b82e7061101e63c686a904161dd403c87170ef22c9203ec07116d62c84359825b0da901e652d878d0eea))) (q (q (ReplayFast.packedGroup 6 0xe1558497008e0464059809f0122015c02a8053002e003409e8149027e0fac5cf8b11151e2d0c0b380830266082c15e8003044e08845bf8bb3000e067411e81f48007005c04f8133057a014c02b8b1100aa2e7c5e1823f14c6079c001858917be1704613872f17650fae023813d092e0d2c0a4805706860fac39e8a8a847f015c00b8239047e08f45df8c2717550aae1a180a301220ee42868343087e0aaa286c497008e04640778c7b0d12015c023850d02922a42286c13d07d7024462d43bb83921a821a2ca21068a289a155c0a301220fac1dd404980a601444f4834513d5011e05a8047009102363b68502809301441918a20808f015c02a804717420aac024808d072b10fc2b6408d8146012404883430771012615580490696011c02b8bcf15920a145bf81e500a6015c588868d022e2d842b6844101190aae024834b008e0d0c02b805316262fbc0cd8b63022e028404880570d1a079c0f28bc517021434335419b88861b12024c047016a015c5f2404786920d1c155838f016a0d0c051809100aa014c0238be9161e2e741dc83bb02de0f74221843f16be045c33f8049072a2f020adc5850ab102d61a1873c811b027c048815b0335012605a81e70472041c046858900020122197c0a301220cbc1dd416d82da000a1f5c00d0e16162a155c3eb00a20aac33b8439145119de155867706861b2c1a280510e7a288238bc37714391b2e15586ca8dff28941bd89da8cef0aac24bc05100ae288a155c3eb092e0aac37f834706960c8402b867708722fc233bc05700aa014c00b800d0e3a2fb45cf8b11087603e45b08285027a02cc08b81670cee2dfa37fc3eb0e8210e41a180570036003438b832d0dfe2f2a38bc49707d60aac3a0843908761d0c38b80b30686015c02a8053002e003407c8285027a1cf43a48349160e2e643a28b7a8e9302cc02a805316162e6c5be874582ce19da3a1c34300ae006c006832d16b20d245ad474186862fac39ec01b001a0cb233bc677000d1c5e1a1801b001a0cb402b80530e7a0d245f18b0708761c5a39ec73d17ce2c2c21d811716b51cf621c8443161a045c5ae470b89b615b2367ca21068a1b3a24bc4970686028c048870b06922b3c568843907711cc62a985810cbd1cae1a186c485571b0c21582aa8e4f112c260846a8e47115c23c46e38dc6283224bc0571595124e24b852d09251c765e7834717951c6638c8b23028a298238cc149027e295238bc11716b10fae1a186c307d50cbe00d800d09b20cba36ac54d0da91c56051801b09a60db2385c05113c11c26029805113dd1c1626c84768d03133c34046f180a6014437840fd81fe03f42bf46ff86920d2c5e445db898e176a37ec4dd0ad91ace2a582b90d651be602b805500a2282c5b381e917151bd6392878703aa1b9a369c68d0da61a4a378c6ed0de2277402980510de7044c4f346f180a61bb402889fc8ddb1bb408b811915391bb655a811515cd1ba608b8b528dcb014c02889ed13fe044c4ef46e383c6284a36ec11702322a8236dc29316ad1b5602b805509d6125a369c1d50d451b3e3628a268d97014451346c58122028c1dc46c38576186a35ec1e717491aee207856c8d6f015c029805115fe285408b8b4c8d670154029826f05611a3e02b80550bd7115c24a458f80ae014450a81e71775075e02a805305da075a002c58f0bd60d2419b800500b91a2e0bb810a8c9b153c2bc4639835a076a18fc31f0a7118960b08c7b01ba3132256c39d095a0c7c1b645258322085225bc63f0c25127627583618a9a15da194c44b08d108562088444833f153c176857a824b15ac0b08c6502bd027622b84768137138c22883f480fb0ca4195802880e7040c581401f8016007c2ad8549003f026c00f81db001e0d7c00580730e7a1bd406a87a680e7003c1af800b00e601b4038812500fa027433d84d709721bb41198235096e111c2638257036a1384282819f08d50276378809d01361bcc27e84e317b901f61b0800f06be002c04e809b00e601c403e8baf17aa154c3308629042a13f43d1849d17b90856039806d00e219ec26b84b90f2e08d422384c7036a11aa03ec09b003e076c007835f00160274039807101aa01f427e867b042a131c395407d8136007c0ed80d500fa2f7210ac07d00e601b4038867b09ae1cac119823504ae06d428289cf033f1894326407d80e601c427084e300fa1ce2092c09b003e076c00587ab0e821be406ac1d5172901f626b84b6801f003c31c87550d16002c38e854119321a3c17385530a821bfc03e807100de198432f85cf042a17c42af85250aba274c4e589cd052e08f40cf816b01aa049210ac7530dfe026c047806d00e21b74134825b14f608545d4468f801e1a2c3a9800b0e3a1bfc64c809b011e007c36e825b03b609a457d8b8905262eda345c00b001e18e43aa871d0dfe01f45fb86610d1617c40368071175e0854542468b8aba0ef43a84683887615ea2eac0f10c8107462a685d4825711e429a8286801f002c09586390e3201cc038800f0cf607443d7400f8df21c64010800f003e1e7c19881cf064a06ec5bb4681837611ba33ec0ef07a519ce26187b08cb319645238375148519661bb837b161518e6005861b8a92156a2edc74d085d176620a859789c215f21dec4d30cf90e3629583698c060f421b1c4d90ad9) (ReplayFast.packedGroup 6 0x64c0c28577073a110463a8409127209261e180f107a616bc2c540cb8492032a54dc2f105de02aa54bc2ef0af209242ce4a9183320c2211bc421088908d626184c9138d082611b823504be082205ec0bd010d12262448538951f065c63d41c388ba070c23c49fd82e231324eec16502c203d4547470f84de1c3a379c1f304311bb637689fd0de62772547c06f00512a3626c84788d9f1b3c1004a8b83020b72544c24304012a16138828895030b842aa4a7d82f2313253ac99306ce268a536c265046d299e18e836a94cb0ac463982ac94c709440ee40e78562039c29c474184da1d02274c4b909d2080222dc4790a6a116c22e828b01ea00a213dc27304ea00a213cc27904f600a2511c9ef07ba288a36fc0030dbd057650c8bbd03ce2e52093c12702b929860e4823694b70f044aa40df81be038429c4a55832202ac04080b694a713242aa4a5187960db232dc3c30cb51c060018700949f112c1fa4a4d85d60b6a4fdc3c30782264233ec3c11141196e4fd865a8cab0f042a381030caa0f8408e860902be17f433e4a47882215b2521cc57139d04a617b812905b92906212857c87db10441f68576896f12dc6004a3f84c20c2a05ac461016904be09782dc8eeb150422584c10ee927ae20a89ea946718344f14a318aa61de43304a2f993e1562516c6290bfa2adc51683d28cab151c08186548f3f075457b46558f3e0fba313c6550c4d152e08e815e8573152c15c855a945b03bc62e44cf899e12fc26284c112112896225849e834f15740d38328944311442a284e3143b0754241479f8f3e0f821b9c39d063e0dca3a6c027079d19be261874c8c170f1c20b860b0cdd11be192819d0d1e11ba50ac3250f2509f6013827c84a7094c31c416d878205b21a5c45706952846054824f1415283e29f8930941710a42be4a078a9a15e23b6c76d0a0d187630e833894070e6c1b749ff875208f612d823c93f718341f749f981ee073414549f7878e105c616432b865611ea4f9c39b06d927c61918c2493db03bc05f49eb89c215da4f4c4ef075e143a4f3c1a30f59279622b847a870b0e1410984a093c70f0c1f740bf82be058c05f808693bf0f0c60046ef88ae1bba0b6c55902da19820adc15b07a91a5e001869684fb008c1e7827c93b71144271849e93ab090c060826893a7021c0b249cd80de31ba4e5c0a9012e09a23a4c7490f55241e17583068f63157c2ae89388f5b090c10144af85b612bc29c47ab85d615ea13ec27d08ba14e23d0c4c30f411e9e26184d112291e9613b82f305b91e8e13b82f305b51dee2af877a8f43132426889128c1718443058c2c8f3f182c30844cf899e132c2638906899f26f42678912807700ec06080828f370b7c16e824d04051e6626d8c9a8f2f13043d283288f270ca41b4c3690c5d1e361e183c1132519ae192866a8eff13341928c968ef70f0c64b4779864a100a3bac1bb18091dbe1d885148e971d2c31747658c66197a3b0c4490a7a30120a6c11d02991d562a485768ea700f4045431f863a0c7a3a8c3b10a1d1d3626684d1120d1d2e30183d88e9314c4610474587260db21dcc3b90af51d0e1e183c113151d061e186c48e7b069c2354731859a10ba397c0030ec91cae0018760859f30ec167471d8a7e1552365c63f0d951b3e0118c4c8d97130464146c58aba114429e87308d7f153422b84988d430f5c347c6030c5d1a2e2a684988cff047c640463d8a7a323c04d42d189422aac31e415385a2054a325c63b0c96140a33bcc1b0a7119ae1e18c8118720f42315c0f1189d1896315863d0941177629482ce8b83000c35f45b78a9215ea05bc4110c4901261ce8048800b02dc00245a385c217722c5c2e3189116261e08b1a81a70464069458589821e82071c0e30d15026e25f809a870713541c1450d82f631e2257c4af1831125e1258c0887d70ea421643b98a620b6a1d2c58517f90e7e0cb82148697156c248848f04a20a841cf831108f60d1e0d081da868b0bb4326432f8376133c321432d8342077a15ec4c708d10aae29a8494847f116426a8478847b141c3b68558847314dc158422784e20b72105c39d049e12c427e41f58992130c26689bc83370c94405418b8aa2115c2474109864a20ba05ac46300510126258836c808f10443854007899a11a2001c0070092000c1a1872b008d012600380030686012405a8347087e014c2b6832f161d02d6003870880930d0c0018007008f1cf40298049068e0d2458540078006062c1a38349016a2fa41a1819b0686028c04883b9008e062c08a8003068e02d40688343085610e45af80b30212001a0c5c003008e07d408980b5068601441a283a3031507d605a800303ea0d0c02886ce83eb02d40018051068a1a6421c83dd145106761e183d083170144513819b140105be2a6868e800f059c06880070b4616e40c58149151904262158167016602440068109000e168c2dc818b027a0212003c00717d505b62fe83d08213028c048832f072a0ee2003c16f07ba0422001c05717a20d0c02384970006066c1818007022a0bfc003805700aa2e845f78bc517c208e405b81e702d9001e02b80531625000e0018006805b02440068086800f015c5b14003800e0e9424b834b0006011c08c80b3005a0d0c0ce80d102ce16da0cec05700a6006c006832d160d001e155805717dd)) (q (ReplayFast.packedGroup 6 0xf8e1e1844b064a001c1b3862687bf30941e08c3487b70f1c3c1439981ba03842034141946e2ae40a08aac835f06bc1004347835e302a015c02b00b90b2e13682ca82ff05fc087424b97220a4c5e34061819201820d4c1a90496076a18bc3470072025460a41f787320c5c0fb439187220e24216433f89aa0cfa026c04b009a0a6a1e4c40d0842101a1dbc2570a0d0e9620b842e8717131c64a851b0a321cf21c3c39b06d50d3e1ba8502869b0adc622434b856e319a035c44b0c5a18fc035846a8693192c1fa4205835a077a0d8c205040206c4259433f88b212d219ac4e70a210ca627384b4862b17f42f6430f882a10ba160c0530dca0b0455e8117153d0b0608a811915d1034606883c907c10ace58086e9142d0a462b0855d0e9d098e05180a109ae136c27e40d781ae03441e9425f8146028425384fc846709b414b423180ae01545c883dd1725085608a81131401078e13585808013002437341bd80a62a82004c009042900061ee8000836f1304314863b0c8601ae03581b503e208c2004c1b70f0e14f40a781b70f0e0024048800d0c76078c26d8265037a1384273878b08a2130c24f83f503e20d9c11882330eee08b4207808483c7002431481b70f0e028c048805500360034383832f0f0a136404381c30dea29cc03f86c70ada103c3bb836b17460d9c3c584e7070506f626d82650a2106de36a800882df17f46124009842a06f439280030eb21e3c0b78785098e097c270805700a215042a986670b06141428183a306b60c8434e87a9001206da0dec26300aa014c1378551056e0ac20dbc257036a078c37c40098f1e097c27084c70a82154c33385830a061414330863b04c61a141c3800909e61e2c1ba80fc8013096412e85410aa6197c2e786610c52131c3d48469036e06f40f18529089a002414d416f82de098e148879100aa014c35987250dea1a741318af68523097c3c3853d0aa6199c31b84e103861bd4241865f0b9e1c94294829b0d3a1c94131c1030ed1097e10a805504be1e1c29e85530cc2197c2e783450e4a1bd41318291052e09b43a382eb172d0a463c784e30f160d1439280a3013e0b9c2bc8a0b0afa14b43b4829109ae15b41fc84b285231e3c050809100ae015402982690e0e096c5c58af313a212041ed8291005d098e1a286f500aa2e9a12fc05500ae124a10ac6c30f21070e15b81d681fb1304527406b89822892031c4c10651016e26e81c28013012c07e400580d6018a000c117000a0d242d2805b001200042ca414d8072310a046c26304be02aa027c14d009e054449c808d12a20b0441e8411042a1054498853f078e322430883ef023a0aca160c14d009e054449c808d12a21f6c507862a8567057c0778237874a0f4a0a8c40d046d023602787db029a15241f1892912620f04160808d088a08543d585b7081a0acc41e892305ce0bc449c85fb0c0a03c408f8137064618342eb85b319020544165837704d62abc5a080430629023604683e3125224c41e0858b0c1216f43ed814d0e721cd420a8427084a311c055894911160164445854905760c1c18585750696095c131894303de06ec46b42c1809e02340a682c1088a10842138425061e0aec483430f8e721cd449182e305c220f452a88d6858315242088433107a1eac1718922811b0b0427d8949011a24c42108939078e10541f189290b16182462342c1811a24c42108939078e10540548549187a09441f189290b161824623894909261244230833e811b15242bb82550b6d013e1d18931009e0ec449482c109d6252419189f10c0217bc1a6404f809e253c26483a309c20cd41f18951061e25240468c4a861f153427d830e866b13844a784c912620e8c49489f1195e1802187caab0e721cd41d98bff084e0bd654d857a8583013c55587390e6a0edc21c8a9b0af9013e02784390ea904062f184e4809f253c264893115560e8c3ed87370e66254429f85530cc2199c32f860f0b06181c281850704760cd42bc8577082a108421389390f620f1c1ef83e107de0ce42f8838b061e040416084e50c8a178c2f48591009e02b433a42c18c0e0f7c39c8735188e1204494858117fe0b0417a8922866b0e8c4a78951099224c429f85530cce160c281865f0c0e198430785310a9a252419a8415084215cc49c87b1078e0f7c1f785f1090204742c082dd0582248a19ac57d15561ce439a833507662a6a19ac54d12920e8c4a889310a7e1f6c2a986670bde24a419a834e95570e8c3ed8425072e0eb42bb875506c224a4498853b12a2252419a85530cce17bc1a7c34f00b2222a554c54d09f615e23b6c76d0aa5142e285857c954f127427581d1048e14422c5c5fd056505360a6843b0b1615ea551c199153505362c589310a9225440cb883d0a9a25242988441029a105421089390f620f1c625856d0cc212f430785f107de0b8c08e82dd12450536498854912a21f6c0cb883d032606642a689490a7614c42978441030a1ce439a857d032a312c330856d097a2a8c10584050f6215540a682e51246235c3a48225026a03741454aa38a6212f416d8923153b15842d7c2e30be1065627781948b17065c41e87db0332061439c873505d62a6c49184250b1614bc498814d85c603c412486411272181420684070b6605322c5c197107a0bac49187350e72066454d84250fb6) (ReplayFast.packedGroup 6 0xd5c02880ed05ae06842a8831b063a1c3a18dc02906da03ac22f853881db0c5c13c829f0072305404a8c850aa2032404785ad06ae0684028831b09161224076802907960dca076c357007230540648095190a0c6c245831704f20a7c14285ad0aa203b41b943ab961e2c5c1bf8a4886e7111c1b982d68637014401c8c15011e0254642831704f20a7c142831b0aa216d218dc5330df10b5e32c86850756291213cc27902af0c5c13783170072305404a8c850aa2023c02882af02ae02d406e828882af00e460a8317012a32142a88093011e16640d08539051203ac01b80f90796055c16b87a3189909e618b8039182a025464285510b5a166413c848504de0a2406f80f9186e0f9213cc279062e00e460a8095190a15441ab8c450636118424743ab86fe2c5218dc3170072305404a8c850aa2032404b808f0b5a068401b845f162e19641b68b0906fe291213cc3170072305404a8c850aa2023c0d08051090e0cec13c80370511042e1c485010755036e06d805f02150a8e1518316831715440c58457063600da2f3ca130a02289a199ca2314510b560fe85e681db0f3407640e982f20b54074403780a200dc19947178a5e14b4203856b0969072e0a385f0833f01fc52440cb833e0bb415b80ca80b713740e5805b00f91c56192874b000d1c1e298853509210fd626684d1121507ee1e3811f07e906ce0fd81b28c2313cc63e425188a20d3a0e5c47700d2072c23f42398c22094411c46f981da02d234fc561059112b655f821515d505f6256840481cb03940be465b89e60a72262c69f0815125e22f849682e713343bc40cd819a05ca235c54f08d50a9626282a48873029432d422184422752057c45f087100ae057802a84bf1c5412f432989a60ca20b8c4db14d905560aa817082ef1354617413b82ee04ea367c53d14a50536028814c89d3134c274468f89821e4a237c4cd08dd196e1778a10847b132c11e45b7899627fa16bc2d70126025453e86cf01ba16da11cc52f047115a612881e081e711240794339878615a43bd86150cb60ce22cfc5830c4d11a622481bf0d1e001a1d0c5370a5e1eac2008c2084671514119418984ce13641d040f388d23092068c3c10a7e154c39886610cbe19a42fe86070c46190461283e101a210b40198167022602ee07980bb0b3e0622313c4c90c4d07660ec81b28deb09b435746f38efa154a374c3c315f20fbc2a5c0ef0a95194e0788556876f159c1db830a872f0b94265865282e70e5c0b944698d1e11a224bc4f318fa12ec26b84968dcf153c53246e583aa040c14d46e389822852217c2e318810fd61b384b707e9052e30a860f0ad2187c0a5842e8db7032c2bd45d789aa175a36ac56104da00ba363c261061108de1e0823689f3153421284f90aed032e1838305019615e2359c2e505c623aa34fc133027205ec202469d8e2e287a342c6591611004e009802301f119d607b80f5016919762a6857a87270e4c1b5465b86ea0de4252464b808200f40b1464581ba04d20b8c0dd02e204d2251c4a30515190e1e683cb181d049626d81248023008c00881ce8c4f0ea4281461d89ce15e2003c325000d0cae22b832a859b03c462042118c3a10b428e82cc841b084453f8a6b041a29e2308c52f0a6e0aba2f7c27501ea0fda2f6c4bf13b5095626e847c842f138419f41bf878206fa109c55f0cb505ce12a8172842308445d6821316e9084610b821116e1178e22283e4800302cc00044b1848612c22ebc45908f91236243848d0a71122624284888b7b15dc29684b28963087c134417d82fa04421fec051018e02aa105c24f073a12c4105836d06de009c1fe870b040516de04081648b4b15742d245b3808203e22d2c55f0ac225922cac789158d162e2c58acd06f628ea2c5c37f06ea28e22a4c325137514662128c688a1b2de45ca81e51431139616f817905b5018603081e8895f2bac36d8b48843b0f0c10e833881d303a40994499875210c2241c3c301e20f4a235c2b705da0aba155c5310a6a123a03bc0771549051652b8b19028a2ac20a0c719028101c629882aa80df01c4037865c888f153422f848288070cc41ad435f86be003a1efcc5708d1069e26081a687430ed428b434f8a8a28720bac17502e21d2216cc2d90a1a12ba1a2c4e3069e026a0adc32502b50ac619280628357094462881db03560a1a156c1bb0e4d039e15680e705620bec085433381be00a2152c2e10de5053e1a287ff064a053c40287ed184a180431683c107420d143ff854d0f2611a440084470a3613cc235848f082a0ccc1ef414f868a1ffc19283a10fda14fc201814e835b14e424c81ad0549127e2b08240890713cc24742a584a20a940ed43a1868a13343ff4345868a12043e386c3100a002434f83a11006120c26484570a9a0adc3eb8bf70cce160c28284e1092215e40d482fd05d60cfc5d687e103e620021a2c6c3100a002434f83a11006120c26484570a9a2ef41a287d717ee199c2c1850509c21244122864704e60a1a241c0090d3e0e8440187bb04b61f1c240c4dd03921c8a1d0c4eb09b22a9c287434585da067c1a28307060a032e1d080ca88d713cc3aa444d82f62a2a21cc54d09e61242119c1d5046507a60f486e3140907a60f481e703ca2dd20f4cb6903d22e3a207c53f082e30a205ec40d082204d201ac0350179)))) (q (q (q (ReplayFast.packedGroup 6 0xfac4f586268037040c16b400180020f9200bc26d03a60ba414b40018002005c38583b10f320994048800d0032104404280990882307c352401780020ec402b805500a2006c00b800d00a6103420880f9088210cc02f802d03160d6c190806108e60d34033807305121bc403886a301aa1a4a039c27f0a7214ec2a986610bfa0674612876680cf1cfc3568773020601ca030c05500a22a34286852d05fa15ea016c01b002e014c00083b100be10cc220800d082203e4051840d06d600b404f80bd0ad600640e7833106960a2c1f885310a6a025c054829100c2019c06486910e06050416040c985ca06ec164879c80c31b5c35a86c90d721dd4368405380020d8c1d8805700a2006c00684028003000415b81d70003000439f80530d72018439480838ab205cc3304061832e10440508091001a00642b684dd09aa09a437d808704060c2c54782850419014e000805300c21cfc34980c90e52072404140c980c2000402986930e7e03242b684d70e6a112c07887148193103439083c301e2056a041c4dd0ada1c8c206872d0e4214f43154061856e075c03081b500a604f40008017001a1cec39f81c90e5203e4542871b05c60e2a030c13d002e003407c828c80a7014c050809104d200042b6840d00c20adc39d86fb0d261c8426582e50abe0f0c166406188820c2a029c0530142024413480830002018415b800101e21a4a030c0a1012209a4030808380aa01440ae4061856e061425e800d012204f404180a104d21cec37d825b05ca01fc4e4815280a712f4050809104d2000418482ed05d61cfc37d871b05ca1a7a000c0c900021ab45fb86610cce160c2fe869907821aac051809f0122006c00b800d00a6105407f8061081a02f4208843f07a20dac34480f9010a0c840a040618d3201542b68445097a0e8c283825704b606fc03083bb0d2103fe05180a1002e003400c82ff032e11042bd865d0afa03e42b6853109fa098c14584d5039d014e30785fd0d320f0407f81070d3610342b684bd00a6111417f857b0cba15f4297815680a7015c02a805300a20e8c28386bd0665041e1f7811d0e921a5408f86890822065c37440ff8c1e17f421d8433084215b434d84bd0abe2be41f786e903961a22064c0c9082a10ec21980ff0a822fdc330865f0bfa183c3038421020e1d9c24186e90d81041e08183c107c103fe20a87730b121b5c32a84210f01032600080c90a822fdc33086630bfa03fc3b8810707460e5411e870302e613743b54107813e005c006839f01f21b0407884830aae1d9c1df8523081a101c1cb84450ada04cc38182ff193a08941f840ff8206015c02a805300a22bdc19981e703ca2bf45788303050a2bac08c81bc819300043b9810300aa014c38480c915ed036e0788a988193014c0f381e515fa02840488053060609a4039839504522bc2039c09f0122014c00b800d073e111436b80f9017a03c404286d88003014c00080db019201cc3b940db8142024402a8051087610cc185856d04d208a428640c997ee0d0c02980730cd216a433085fd0856015c02980db021603fc0648aff0526041a07fc0ff160205a408d410b80a6014407780f10dda065c36040c98856014c0288017001a032456181a10565041e35b81070602163a06dc05700aa014c0288af5172228245c980ff022a03261c7816680030a3c02a80530d561ab434c8bf70cc2199c2c1823100021b4c0854001819215343d586a705221a5425f8001032e16bc34440018d32015c029805100020e8c1db80da84631ab43558bf70cc210ec21982310bfa027c00b84210192241c34d86a705221a546268af9097e16bc077815f0d1108c602a80d50d4506860cb80f88283015c029814107ba0b5a0c5c05100ae0ec41ad801b001a149c198411980a60144089811913dd059e57c841f0c3217a41868337078a0f520abc25f0809052625f8c0c828b1334518410b84622bd2083c05700aa014c1258b0481fb150437940fb898228b2064c05700aa117c279868a818b0b841718836815b2a6c36d4097897a025c33740a9812e0dac1ce80a9040212d204ec5350a6214dc24a8253055501160228c76812f12cc25c824f035d023e07580be80ef11740d0847880032f6c5e8838f0001018e03185b101f900065e88b5517b22c0c0008a1880cf01dc0a28149027e292a02fc40d079d012e2e682a480730ffc1cd8a66806f00e40d083570552031418b8c15012a3214141828506aa170c2a880c901f60abc04e85a7015a025c047805f0b5a0d641a1818b0856055c01b82b909c2123c230836d0636012c5dc837f14f5012e1c4823b021617e4025806702ce0b545a7406798fe041c0338b3c86372f4c5e5837b15050b5652e837716a100de2a8805108be0b54014831b006d0ae606480fb055206841ab8039182a02546428285062e15440c580c505060d54157809d0b4e16b404b808f00be014415c8485005200dc179831b94aa28d215cc48f08c20db45eb8bcd06f62a1a0c5c03905520c5c60a8095190a0a142a8855b07c902762a8808f06b202740c5856b0aea156c2f142a9869a0c5a151c9bd13360f6c4d5429f86ce19aa13cc367043903b6078842e81b7132438e40298a720f341e580288193032418b82a90546036c14440c9862e0ae418b8279053e00e460a8095190a032404b808f0b5a) (ReplayFast.packedGroup 6 0x7b205cc3a90992189c24c83eb0a0e0e4411d8169017103ee1e180fa883f2be40ce80ef0642128a07dc5530cc2112c2ae802f04d603ea1fbc1d514e509560e4825484c3115c13043b9877232442be4255984a190419080ef04aa14d41fb436586ca07242f783f70a6a09cc03e8254881710ec1b0440384da1b921a2c3450f2d0ffe0a2886287db05144bb43e989c6189a106c9f90419075e03c81d6832710340c9429f85d60a7a1a3c531068d0c4e1898c1a854f09bc23540e5854e03921a4c4bf06910f8e1f182e505c221221f1c8e705c620ca0f1c44b0782078c07d43478a6e0d1c1e443dd8b4a0b2216cc54d193a089c32e82d90af10bde17b844d0cb90c6e142807d13c9058644282e110e5037e18d881f05ca21d206ec19708222a3c06e8160811f15ac29c80df011d00de0d8803687ab190442842b385ce0acc1f043cd879a211417288e2879b0b84171882e87970f0436a866086572be44c543198632212c170883486330b8c17288e884c31534014424b838a09820ebc42109f20d8427d824a835b009c18c81ac839b0734195409d813a0cec0eb43c585d619721dec50b06110eee1d683b30462055c2138aa903610ede29f854112650ebe29b85310c721c1a1cbc45110c10e5622885a2824b024c178818f024a05ec18485090af90e3e228836705750e362b0855d11350e2e0de851486f70dec2aa438986aa15521bdc51d0a8214f41bd42638aea098a0e5c24f0a320bc411481ca86f71dfc4a043558a7a0d521bbc53504e609d41b9c07d0e090da61b4883105c623921b4c2e505c2211a1acc95707b6258217dc3250719064e0c982fa85970a1c14480110b6506ae17782dd0a2a0bf40de81ab059509861398260819b0b341828517019a0c2a1abc33d08510aee13682ba86ab14fc2a0892e866f01fc19b417d881a14b40be4347884203a42bd433781e228f219ac8d905c22492199c5610aba260a198c26d05710c7620684c486370b8c170881a82fb14cc210817d00e50c5e19f867b09ea0daa071c54f05e61e8c64680e2861f037c07c408d811a2a4217cc2f909e21932186c19d184a2282180c4dd14c100de01b847a85f7108c2224183886611040c142f58bfa0f6213dc54f05f609ea176c3c10efd073e0138015039d0ba626280dd081500de01b835a85bb0ebc1da80aa85ab0cec1e7848c859f005451a42cd8ad61442165c4ed067a124a163c0dd027109de1e082cc81c709dc16e80e305690b0606e80f880d7130403542b983e60ae2033c4e709a6019c30e42bd8d4a139c2e2843d0f310aee0f986248153047c1e380a885730d9c1e3811f059e0fca054c4b70ce5019e05480668567105432e42ab882a0b9c32e40b58a9a02d429c400980120aa637f837506fe276214fc2ed001e08c214bc427052313f42be428f94fa313413dc4270af500360068162818713d4061419185f22aa2022c27f0089030e12581910156030c63d4267814e13f2131c42704a62a440ca426180260a2a129c26704a5097e09a864500220fc2129c1bd032a290202fc42100bd02260608088815b06ec2374001800202b2014c0010051016e000805a819b0004066424f80021b6a126c0010c85092e0008524816b000405a4247800219d211ec0010d8d01a60008068811b0004046423180022a6a114c001154506560008194841b000422d420b800227720f3c00107d9075e000827a83a7000452a41cb800228fa03ec00100f906460008190838700042dd41bd80020982055c001015506c60008bfe835b00045fc41a78c6a0d3a0d0c63b0c69062e311849882db10841e48a510811059e19280f282cb11242a18a4282bb31d4204415b864a051428d851d06d20af20abc0010a9a13e417a415387821b8a0a5c1a30651051e298853504e6187460583288287120c07885f48283047c24183e9059504ae20b812b15f218842fd8143146504ae0a3814b13c5012e025872681ff10941cf4033806603fa025c04b0c6102a612681b101520d1a091c325034d019e615806706510486225836707860c9414f81bf071a180416386ca8233000426984e70a1e01841de85bd0966091c296861c82170f0434740cb8002153c065410784da1b1207fc121024615fa031c367064a0f8c4f5806281ab15040a240c980461d3205ec447015e304424b40a98a5e299c01c8c62814730440d640a1874610541cf409f8a9a13cc2bc409985c2025e29e855481230b8c3674085895215f2039c4210aed01c627b857880cf11941c3406189a60cd202fc7ab0a5e0bac32e857d07721d24206820b0809015e314800680a70c3c2e2405189e60d82006c9fd02c9002634e89d68003000415d861b0001000e0e484dd025500061f280010dee000c370868d17fa19842fe8091001a10fc22185d5037e190435886eb01de1bf44e940038002015c028800300120d6c190816d0dc100661b3863c8013000437b40038dbe0006000872f0002014c00181c30e3e15045fb86610bfa017c00480610b8210442b6801909ae137439587950f2e1d6a030c5d50ead017e000864880ab0dd41bf8a92803312f4001800103861c7c2a0805700aa1c0402f876317ee096c33386f30c6e138400c84d50e56288435f875c80330284048826900aa01440068019039e07a202fc00309b2134c3ad87750e55014e0008696805b)) (q (ReplayFast.packedGroup 6 0xac43fa41eb8aa619842fe81eb01e2162c1ec41eb828a2152018c1b506c6104c1d3818909b227a411883550cae1d44030825704c615ec2a9852d0cc2199c38285fd0b7e0c84018819d184a1faa018c5fd054a00c40f5819d119e075447c42a58bfa171c1f1819d10ae0a9442143e381e20bd2087c10f07c90f1608f8ae2863f120c0788601080e18b4243410f85120a2c0da810f002204dc239810d039e0cdc18f84f501e2117219bc46d10190c7e3a983cf02720cb40da83370a7605341e28214826f0d54223846508f603cc07884f4821f0a2c19681b50ea60c7c08782db018a016427680a7026e0e5614b833705731edc40987e90fbe1ff41ca87d0852f031428f82b90a86151449a40a7814a029c178829685b70d543d085a50aa6198432f85fd0c1e173c20182db08720f8c1b387fa88731444241836710d9100e1aa85530cce160c31b86610bfa169421e84390aaa0da451084e30a1e1f144168483119d0c7e14581c509aa15b404a84e109ee29dc18b867b004a0d7418f810d027215c429d8753065a06d42018391066e036c4c38871077a047c0788a9487231edc3f487df0ffa12fc3e8433781b60cdc46d891111d620dc47a888303aa040c08f8ad6866f0cdc4158853109a21ac420825b04da075408181eb07220a6a06dc8b3127a26bc4c9885b03aa040c06d451389a2132448b440386aa142c2a986610cce197c2fe860f0b06173c20182db85b61fec3f3867f0f69100e282825708820c2216dc3550a220b6c241885085b70f1c16d83f3023e20a441f840310d114464c885d510b1143e282825b0871025626a833f14ee300c60580950afa10dc184450b8a16134426487ce8a17154c33085fd09a2132447985d5106914262b1856711ca1b3c474410f8ca205fc087443981be0e242af85611125052e21c8a7680cf019c0d8852d029513a62a38120892b251440581031335121608f8142844f09c41138645014e113414844079382125427443d788e612121c9c2cf00260e4a1cac26d023e0e521b6c78d07ad0ba6174836d13e6029c2fb8406800f148400342b985722602283c98110d626844d7894d06622442280c1bf1341125624a89be897326fc4bd8867128e26b4485833113390ae643589a1135e0ae448844b3897212cc27b8a76855f153c21f82ae89fb05f403c8028800f148c003846a89eb2164237886489e31fa44c0897b06a22132256c01309590e164e283bd122e26cc4e383d906ce11443008aef0be618fc1c2446d8fbe1fa41368322865311b42c2844913850c8e3ef88130fe6151417dc44907820bea08cc81306462032030c11900ce0184296832884cf1e3464b410f821e15f40528266860f0c1c4ce44ed938e254c4d2891710e226cc198898683f7138c0fd44e9937e26b44dd8af90ebe17b2269c5610aba2612266c5a118aa15e2265c9110646242a262c9b7135a2674406860b128d01c61008c0b00e105ee53e8c4d02f615f2260c83706a224420bcc13702f205ec2bd44bf80fe047c3544387870e0c5c605820109ee15f21c3c56f070e12ca233c54f0dce30c4073439388ce19da0d8c4d309ce06c403385130a5a2a2419441b180ce0e4c0d8432b8c820caa25dc1bf133d018626984e700c2143c54480270725019e27380670aed0b6e24583d2810b021416d44b7842a1f22256c79b0c8a080e052820309c9001e19286a1000d0a4e1498009022b045416b44a392d219544af448b909603c43f343bd8916206210ac3bd042a278224ac97b03e6242a249c00d010e024c626448d899213344e041b18a5a06c2176c2ed1345066e0cd83d88917254c08189a48363134c27484b281ff08c40d880fe890f1c9c4e789c28153205c3db87f30ffa1fa440680a90fa112163c68c4088f7111c232847993f628ba079c19b01e50f8e1f188150d9e203a079c7f1102203cc40544658aa6119433085650abe1584649896088e7157c2b0896888d7157c2b0896088cb154c2aa86610c520f344e7836888bb270419189c488b72be44d74447899213342688908888714d429884f50aee0e6c25d439589c60e52062c0c50d66213221fcc5f0af50f2e08b8af681fb20a4415881d099203f21dec6dd09590d3e3de81450f850a4e2c585951589085610a89ee848b1f0c1a7888e831b08c41de40b393de0a4c506405d848a164c184404380860c3a018c03110fe114443e4031910621dc43a887306aa0f2c2a9402b816606342dc858d005601740188a6e887b0f8c1ee4305901211bc3fc42b78c8e3144182418d81660632005c2b700de002a217c7c31152006c44744298bce28aa1e2c2ff0d050e9e36183e6869f040c45443078206251a14ac65102fe15ea0c2c6330bf5016608d805882830a1c14480411825046e361886f060e0adc46489511346151c40b810307ca03c42ea85890c0217ec30284150c6e173c2d5811b030a05044e181d505360a54294831585ce165c1a741418f5e0eec1e2865d02a226141738140860f1b0c4d1886f102e0c5407885d512a217ec30281030b9e16ac08d8185060e0b9c37a890713090c563d780ca80b31b0c40b89891192016443789c71312205c1d3831482830b8c0a089b08847209c171889a872316fc2e9435181e20c8e2248714862b0c8c0788351062a0f6211dc54f00e507b62ae82c882d3020c48f40d381a6) (ReplayFast.packedGroup 6 0x231417d88a88097012c1d340d99046154c33085fd114617543de40c5938a0bec4d240b18ac2031204ac4c9093d001e00084d7033a001a03dc473109a25a44af897b12e6261c20b84c702560f5c2ed813f042501ce20b80d0809b0f0c52d40078002025400383a7003e01cc24684f101d200160028017929a21041a887de800b004c3c6847308da037c136832502e60f7c1e885d10892113c2fd804d002e21ac4d089af0c1a0b8c08f80f10b12050c08182491902036420e807b01620012074c013117e219c4dd899d128e20340ea826d0baa0c1c2fd85cf0535001e04a800106aa051400340c7914e059c4614007818e158400f83a700e6001c062c83b05c60312003c01f018e0e9c0398006808b158445d8823012222f2003c561008a0d542a9865f0b9e19842fe826d0ac2001c07082e30906201c367880a81c3218442786e50f65031e1aa80e1018d039644c8469112103861aa8144818f258442283c30ca61f8a062c9410d9e2512054c145123d025600081c9047d02261d4840e80e70af4273804b85de0bc416e8798808b26a442a8091135500ee4b0895713ee1f8a009c013126a150c4a640138a8a151c4d04007812a1ef2000c3e5001e001c29880130396001c1a38089000205b4039813704e6081c06285370a62081427680590212012c01d4013800e0d1c044800102da01cc09b85370a62081413a8281021a02a406d80130077018c48a4013826e0fd412281f70c5e180c24140018112003c1d3800704e614dc1a380730a62081403884430026093c00080e504520ecc18580450076031c141850d033d004e2398275027209ac140810d01b6004c19180df08de06ec26040df918a0d444154089800e0d1c039808906aa09ac2a986610cbe17f40a285a5019b0cac06683c30b02037c241880908a2201a06fc39710c503363fa80f110a902564558483104502261aa8007068e01cc13581470111011613a85310a6e0a3402281cf029a31b2044c4470112025402b85530aca0da433084490ec200bc0dd83c3078223b204ac447079a11ac2aa4089888e037c02b407387ca02540628089000e0d1c1d3800f06ee13b429b80730ea614c413f824f01d2039414181b5040a0e5402c4095801e001c1d3834701120ddc16d4089800e003c13a83a704e601f40bb407387ca001c13a83a704e6003c03e853508fa12f411f83770a6e14c4102826b068e029c2d2811101120a0416d811b018a05b427680db052e01cc15c83c308a214ac0878603090607da044c007047e0e9c0078377068e14dc2988205051a03bc1678371011101de0e282668093135403b81de806313242688880800f0f940188007059500c60038031050e010416080f9009203841e4404980620b1c1d3800f000e0a1c0e282b701de2aec167804906e2022426c856d031203344f48231030606f2044c7a105b603140b684ed00b20a5c044404988b2135404a84b300920c5a021c4c5135a25ec08f8866800f001c1f2401384362032005cb4715e2045c5024007808600c4077800b074e001c0c982cf002606c433785a5072614ec126816d026e0a94300862d048a23ac47a8915024223fa152c32506d909160dd8245065109362a986610bfa05141954137818a12e2087c8db122223ac36a86351441012e15c81bb04b60c7c025884c800f00c4021810f058e2aec0778671026e067c003833709961e341e986010c5a086c3408245865e1522087c421081a0e6408741378062010c0778137000e111c2ac86610bfa091416483cd0376190457c88ec848b001c22380df0591086e43389ad12f60c1c1e2419f848a220c0cf882a8087010c1f24073818a141a021c031050a2aec00583a7008601cc26c83630312064c1d882c70a4e27a409982fd030501ce00981df059e0e9c07787a1014e17dc039837105b6031408d84ed052e05b4044c08903ee20da044c089122223ac47a88ff08a207ea044c78d057203142d2825b011207cc10d86010baa116c49a8a750549086e2e5807f043505b6062824c80e7108420682e902da1024297839d00e5010e00982cf08b213542eb8353070e010a126c24d11050aee0a288b484cf01a41b9424d9166232441588a9111e0cc444f41f788e6216c429884d10d6210443783c306ce150c15240899302249c4b4898503aa0d9c03f8b8d011229c202bc5530aaa1984290805708d500c6018828880cf096c3794031803e00c41d3806707ca064e210840d076211140c9819905fe06542be41eb87f215da0cec35307c904ce0ca81bd0599019e00f80310516019c00883e5021f0d4c26f810f084212ac25380730afa1c5c1788132821f1034210831d02ba14bc178857a80cf007c018828b049a0f941d38421081a0d4c1e4840508ea13540fb80a7026600943a281510b320d6a018c28b021e00c40ce806681b7036c3fe4067802204340e7832d036a019c05480db018a11bc25c419d80620d8c20983a7031213644f4823108e603143a8806104c61e9c2bd852d0e0a0c841334109916624f44d7896911fe26c40ea81f3170d00c61d38031039e0f940da83b10ea6019c1b8866f0b4a0d542a986610c5217f40f583c30212120c1828727100e1f643e4838f0fc504261e185530cc217f40ce86290cde04241ff8727108a21841c7883a854b114415d41eb8aa6198431481eb060a))) (q (q (ReplayFast.packedGroup 6 0xd9c1d4834880470ccc595401789a22362000c0010046005c275835f0095005e0118001002e00bc01f80430902046c171885310ce054c437403f802e00bc01180010902010c26980450246123401f404585da26fa021c54d09ae13cc0458610805f011400b8023000211cc3c6805900d60b8c42d885f10a6210402e841704da151c240886f0086112c347802f0a560c9c304861f0c0618541f089f7074a10b41e989e301ae05ac05d406b8002008c00b80450902010c02e854d08e601ac03182ec80d71e3437189b080bb153426b84f30c2201442bc839b0cc90166240807a808b000402280790842055c1d383b300d5011600b878d0002008c03a84810a9a011402c809105c60174031885a81231b8c4bd40719192223c45484e911650116000802300ea005c3c6804500ba1b8c02c405d800215340bc802300ea13e41b78481002e26fc43389ad023e0d9c14a880d060e2b7a022c78d09a608d44c289690dc625ec26e81c9086a107a00bc0010046120402281f5002e0edc19985530aaa198432f805d05c605144bc40178002008c240804503ea005c048815b00e1024604a81ed012102562a085550ac215741f6408b83d615b2022c001008a008a00bc001074e005c03c83bb00d5005e011800100ea13e41b7854d02f216942408295011602541db80170aa6198432f85fd00ba120c288409582b6025417188551076218c42787b306ce09b40818a5f057e2b7a04ac91f108a1f8c3a180f11945022e2d281f5059101d62a6845f09ae13cc028861106a6281c01c80a280e301c4171885d1076213c3d983a90a8209b40818c290556297a038c96b123e21143f18bf7030e062c334404588be135c27984b5035202ba011c001074e003c011849d03a213ac0c081aa807f219c4ce82771019009e0e6809c80470f940008023001e0e9c1dd806b007e009c02c800f00d61e343718136804f000400783a7077601ac01f854d02f20a5427c802308ae0734013804504960dbc045830f09f619740ed84270bd60e44055819906120ff4188829280d710840a8819902ad00fe011803f00d60f340ad831880d7133c1ee405d90ca21440f1886c807f008c00084f9001e0e9c2a68457039a1e8401384e109f6011432e8295061e109c055803f03320c64184825707fa1bcc10a853f0a821f52022c027074e115c1dd84f90a9a15d411484450ad6092c23b8593062217aa01fc00f004e13ec27084f906de1e841d381cd08ae16942a684cd0cba0a54125830f084e076c05581990612095c1fe82150c9e1fec3f387cf0fba2b7440a402788ae13e42a68579092208a4125805c8047000400383e4802f0edc0a2880a800b13cc22f8004800f1534279857900a2117c00783a709f208a42108007004e0cec02e868a800f117c2a6865b00e207fc0d78023079d001619e839b092e1a2a000c001000e007c00284db04ca00fc02584e1002e134c04a804501d2004c035893502a62542035c26d00ea01ac08486010a0101d64d189c3078201d204ac01309a622fc447889f04da037a03ac1d50892166a022c10d12f5005e00f8001000a099402584e1007e136c0038045002e0d542a9866700ea0244261806b0ac2090441d40918106250a03ac35504da154c33086670cbe17f431b85cf00ea01ac0708251100e17544cb407586aa154c33085fd07fe05144cc85d51011005e1aa801f04ca012c270803f09b6005c0b440458002001401f8355028a036201fc26509b60e9c0e48189060200fc23f40178aa6199c31b83ed00d609444ba400587ca0244009800709a6011400080a7046a016404a807501d20014210840d02ba0d7400b826d018a026c4d085490215026e04d81a1144101d604a823509a613740e4824b06a608243c680750026033422880b1021e24d2066c86b102626bc1718484816309b40ea84510b361b5427185d1077a0a6a04ac981124e21344af89870fd228840c285d481230f940008007008a02441aa80ed022202540a280b0812b154c33086670cbe17f431b85cf019a1084090812b012a12ec4dc412b82e62182090c451062a08ca066c5530cc217f432f826d0ac20514066411183ea15841aa824107fd03b60008007008a0d5426e81c906a603b408885530cc217f412a841f125504460e484dd0aa6198433385fd0c6e095420f898d1442264207ccbf70eca2882076c1c909ba0d542a986610bfa107c12a898e81230d5404881f501da03e448c88390fa60f0432940f98aa61984333863701f205cc4ba40f988a22884245871512f103b64bb897d02ce256a048c35509ba07241a985530cc217f412a841f12a901160038045113e20ac1718110808b001c000809106aa154c333858301da04840fa80f9008904861aa85530cc217f409584c3093e095441040ed913a225444d83e911310246003838d01da2214446881d01222222076c001000e0d5407680e5028a0112072c0e5112d03b609584c3071a13741a981210272041c41280ed0f7d04e61e1867c82570e3421188c10d9e231a090c81f0f720134329411b92be26140a9897a8223004c26988c9118a223c44f88a91196114413683c10291043e420895303f624f2086c981124e2614084c44b036e069a025c4db074e1e6402583b50d4a10dc2be40f98aa6199c2c186610c7615842f88a9d084620941a2882881bf) (ReplayFast.packedGroup 6 0x1fd201ac995136a1b943ff403386aa154c32f860702d20514018c03b12d500560078003002a0d542a9865f0c0e0aec1a78145115627dc45140158106221a007c003074e000452381b9001e010c1dd84f9073e109c0e9800709be13ac1c5400f8002291c25e8411032e000c0078015008e135c0538023005f02dc116822b0b5a07a42b4859c802b0004001800f002a0e9c0dc83550822291c0cb802f076204942ef839f082a109411e82e70aa6198432f86290bfa183c2e780310dd200cc02782b1126d00ce136823305321fdc081898c80631ba445782b1115500be0008003001e291c25e802f01de11e2017c411032e2a3c0af8035027608540794023818e22f200ac3a703720d5452384bd0822065c00a83b1024a177c1cf83ed0aa610542128661047a18a4307857300460d64156803e8047225c0318892802b25e44ae816712fd003e00081b9148e065c1d384ff001e135c05380b7010208ac2ce82ef01fd003e001800106aa291c25e800f0ac200541bd82e100330514469401586aa00545fb86610bfa10440cb815b065603bc547815f006a04ec25b401585c2015a007c355015213fc07284df17ee19842fe800f11c606fc46e400f89fe06e41aa84bd032e096c033876d09c20e8c1cf817f084a109c00785ad002a2a5c0f080ab01822e3c57e8b4b0852075408b87e4802b109429685730b3a088434380150539003e0cb80dd02f627d2001c3a70002000c2a6848108ae0734007802f017a009c3d085a50a7206b400b801f09c200642ac86610cbe183c31d8607004600c42a0833507b900c63d08a8111fa244c4ef80310aa9008e4b3892512e21f9c4fb895c80330e9c00184570002153424081cd001e009c29c81ad002e007c27080bd06e20efc26685a5005e1e8400c8023006615641ee866705c2160c31388d0806714e41df854117ee155403386610cce183c31d85830c4e240c47b8c0100630b0c6034023804624742db88cc804715045fb80670cce167c470401f8a9a0d842bc848f03020d5a00cc5a50032007c2a0816107b9007e2a985550cc20b84307887910fe30041b382c31769006643a889511362214449854107520d9c1ee876d041e2ed200bc539148e023c1e74003874e000400f80030bde016a001c00300b2000400f813d002e00bc3d080190062243c4a582e1004500c629e803105c20cd4489874111f900c63d085a50aa9006600f802f027a005c00c897e805f0e9c0c4836309b20ddc4f4820d13f204cc03b8087031e03d409340198a7a260c4b3897106ce154c330860f17ea257200bc5a509fe1e8400c802f002e019403a890d0e1a235447c890106ce15041368bf707860ea410886610cbe155c2c0876d08321794307845308aa096412e83810066277a00bc4ff0f4201f401888d111ae005c46740318a7a09b45fb81d501f21984333865f0cd223ec48187130e2217f42c185cf0c462be414d8499022602e2017c06b013221cc43c874110fd0066017807b09fe1e8400c80f90062096c47340199236006449140318a7a03e43b683a912dd00be44d8899112a224c00bc451005d000e02c8001003e0e9c1a184d50092000c0308031009a158400b805d01162364487807111f9022e2b082e100fa2cac4a5407d85c2158404b405d874e0d0c26a80610062013400b805c80e314f45fb85550cc2197c2fe860f0b9e01f415f823280bb01c424d805d00ca1c3446a88f9120215045fb83a90eda30a4333825904ba106c20c85830b220404313405d89aa022c468805d119d022e29e856117ee155433086670cbe19a42fe860f0b06173c311823305ce0afc03e88f70c4e17641f5407d89aa11641e183f3083e0d7425940718ac201d200bc4c9002e01c4268890e80e3075462586610cce19a42fe860f0b7e188c26888fd120a0f0c57c83d1083e0de41be81b507e6034c218404d80620184038804d12fe01ee4b685b711c90136030813d009a01ec4b3895d00e625c203dcc4b0cc2199c2fe858307a20c842eb814b067e1384282850304b60ea4470407189a21422001c459074e000c2f781c906ca175c14081b300f9017662586610cce17f42c1841f0c4e052c10b403180c200c402e856100e2230c45b88a510fa22b41d4841705c21292038c0310ac201c445c88811162229c1708417067101c62b086cf05c221ec43b808910f1017609e8895112601cc44840598002291c26a85a506aa136426e84bd00b20174038807b011601d446a408b8ab2198432f860f0b9e0b2413682e10f9623e447786af057e277a03dc90d00eb0b84164407180e2013c228807511b224ec0f9836705a101d6164863d05c20d9c467407183aa01c407c89fb020d01c61368bf70aaa197c17085cf11e20a6c08187cc80bb291c25e84d509ba136402c83550822065c02e897d12b2258c4908bf7078219842ab860f00e1017652384d909aa0174027891b0032249202eca4709aa136426e84bd00b901c62a589de80bb013420885530cc2183c02e80f90d8a259c4ae826b13be08dc4fc811d13d9017630785fd0822065c473898312ca096c3b680a10dd101662d2805900ba01ae035887c80bb169402e888d02c21b3a02ec13904da0174035c2e107110176362887e80b3226c44c889d0032224a022c5a5113e01c445f404385de2aa201fc8e711be03ec471402f89c6)) (q (ReplayFast.packedGroup 6 0x704116802301ea0a143738a63055d008e20889cd02c6008c147802501d6004a011c17d005100261f28017038a072400280010a9e09bc4fc8411148e09ec2388539011e006414286790011006600689cd0031007e00080e3000a000400b801b07c90036001800d007a124a00dc54f04de291c26b84d50022006c07b82850b4e299200dc27b0822153c4e68003051e108411d84f7018500660348028800b0014000826f002e0a140a082a68017117c0058538802f0d2c0004015803a00841e7400f89d61242005c051007208ba004c53304de039c11c81dc800f153c21f82b4800b0d34000c00104e229341758009000a0f9452382230b3900161f2800104e2308400482eb025e04a43668a4d074e01bc52380050b3a0b4c12984bd082a090c11081c3151e03bc142800709be280c3d6827d0a9a002c007801500761fea00ac0150cc2156413c89c6802b17f457c400f8642003c16283848017002400083a7000a1094175859d04e2293400387ad025201bc1298a4709be04bc13e854d0a76065c208824304422a3c0778c2103860ff420a811d035207c400580150f1a0f4c30085fb0c7e18341f789b10bda26ba00ac3a7000a280c1698a8f050a167412b8a47097a15643b68661151e03bc17a801506fe0dd45344015802a0794154401586fe0dd4538400f86420bd2005c017001d001e00082eb00120b4c13881290b3a01bc1298a4d04422a3c14280ef032e10441d38243184200140e1842507fa095c20a8a47097a04bc36681a909aa12ac254809f0af214ec00381190ab219842fe819b00320bd2003c53b0016001c00d8023002a007c0dd88d880370c8400d8019006206ec019401b864210bc00cc0550ed9001e00d801f000e0064265400785ea06ec3308559000d007e257801f0166286a00fc1e50795006e00d86610ab2003a00dc5fd061900260008271149a0bac03780090036071c112821f061205d400f804b09de065404683e4803f15b41388a4d03f207f41758c2100de0d042098c1d074204c41fd80b50521006e004800105d60fc400d86a502b205c200dc00100120fc400d805f07c9006e1388a4d03f207f41758c210c8a0bdc1134009800209c4610802f003e0f94000805f04e22934017803513ce0bac004802d08661712004c3a70002017c2158271149a00bc01a89e70b862a1418182570ea606d417582d918421b340d481f1068612c44e58093019e097c09a8bfb08b2009429c836b0a760e0c2708027007e144c217803301b6006c3f987df10261edc16b800900fe0754082802b14b1006e00d82e5043217242ff84828037214c00d8840807f142c2ac86f30cc2199c2fe85bf007e20443ee8bf30f8100fe288803f03de120c08a83d4807f120c07e40278ea60c8401f8215033e1f443ef8813004e1eda01fc50b042a1564379866102de1fc201ac00105d60c24000802f006a0f9201dc991003624ea01ac2eb04e2110421d856d010a0ee2019c8db11ea006c3e8402f800209c41f8802f07c900c64068307075500be1758c2100be19140aa80a501261134184857d04d2139c256400f801e223a016c27106c6177c0168c230346080c12f402d84e20b7c272825e804f01fc1fb401f80820b0200bc1390aad004e0d28c708007192c05f400187ca000c00080790026075c1dd83a68027000c03c84210026005c00083a7032e0e7c1d983ad0319005e000800309ae1aea00ac9b9128a12543cf401387ca000c0008421000a0e9a003c015128d000e1f28003074e000452381b9000e137426b80450026010c27c83bb03a6109c1cf40138002291c26b80470822065c053802e800f000452384bd074e10440cb8003000a10540038927127a236c49a82e1002625440f9836707b60874309861701de18fc2f0815f094204742ee40138006236c49e8001111e291c26a80ad128d001e00083a7000a109c21281b9000e098c0de876e800f0004001819708220e9c0dc8005082a007c0078a4708e6001c26f80130a9a115c0e680270a7206b400b401384da1e34009802d006200cc228836718d500ce4d08655102500c640b8655134500b600989af016226c2003c0010006065c20883a7000a105400f826d001e291c23984d5000e004c00a8337005a06ec47f865511e900b63c680c508de264c0b289ae803f128c3f44015901a26b432a899c801f1f0c4598655115100160dc8197073e0eec1d983b1075a063414f859d0afa13dc1344003874e000400780150086000c1af81d109d60bc400f83af05ba091c28a82fd0511000e0078003002a020c1d380050ab219a4311865f0c0e199c2c186610c1e153401f8031006600d41738587005a125201ac54d0cba15e420a84e10c4e0a8a002c54d09e601442bc80050cc900ce2a0814f132a25ac4d3855302060f1c32f85870c0e0aca00ac001000600cc00a800f06aa04f401a803b010624b403989368077051449f403586aa154c33486230cbe181c2e78661027a00d40a285fd006209b4195874300761b543f7899708a20754119899905360b9c0898052806b0354018826d006900fe4a2802d127d00ce00a8003001e000409e83550aa619a4311865f0b9e19842fe8033028a0d5401f8945127e24dc044892c807f09b401a803f0076266a01fc035065600ec3f7899709320754089829a8077034420b89a90dca) (q (ReplayFast.packedGroup 3 0x2426f81d1093a0a840078463048e1184036843b041500260c8854f08be13cc00585390476032410040078006001452384110002153c13789f908ae13740478007038a11d400c8285001a1bbc0c8827b0dce00241f3400d80f20982004c457002a0b5401b4007800a291c26a80010a9e1374266826f13f2000c22b808f0dde0a1c14581d907ce0c6c4f280790625000e000800504de000c17987a50f4604b464680068007000400280170012007c1f282f9190a153c137841104f6011c1b181cf0022004c001828508cd000e20889cd0006003420081e680130f94004801f002e0004002854f04de104452384df038e) (ReplayFast.packedGroup 2 0x36183e50002000c03780ca800700042a7826f000e005c0e381c109fa001c0028017082208b400184f90002064413d826f03a602dc00e8021139a0a141e786e70912102a003c007000600040028a470822153c004801b039e004426f849d08420f3c147864b0cd9002652384110a9e09bc143828b01ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18696 : (runProg 6 (evenMask 217) (s18696,get4 s18696 0) p18696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h38 h42 h52 h64 h76 h84 h90 h94 h96 h106 h107 h108 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u42 (R u38 Z2365 38) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18696 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4885 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R (R Z6791 u52 52) u116 116),Z1070,Z1070⟩,Z2334,Z3712⟩,⟨⟨Z287,(R Z5070 u84 84),Z287,Z287⟩,⟨(R u90 Z1317 90),(R Z6995 u28 28),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2625,Z3898⟩,⟨⟨Z500,Z5293,Z500,Z500⟩,⟨(R u96 Z1640 96),(R Z7254 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2888,Z4206⟩,⟨⟨(R u71 Z751 71),Z5579,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z7550 u52 52) u116 116),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3321,Z4642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4912 u84 84) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z6861 u52 52) u116 116),Z1105,Z1105⟩,(R u127 Z2430 127),Z3760⟩,⟨⟨(R u71 Z328 71),(R (R Z5157 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R (R Z7051 u52 52) u116 116),Z1372,Z1372⟩,Z2741,(R Z4026 u76 76)⟩,⟨⟨Z615,Z5426,Z615,Z615⟩,⟨Z1712,Z7298,Z1712,Z1712⟩,(R u57 Z2942 57),Z4338⟩,⟨⟨(R u65 Z840 65),(R Z5809 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2023 71),(R (R Z7616 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422,Z4695⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4964,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),Z6902,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2493 108),Z3808⟩,⟨⟨(R u71 Z363 71),(R Z5183 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1453,Z7107,Z1453,Z1453⟩,(R u62 Z2777 62),(R Z4086 u107 107)⟩,⟨⟨Z654,Z5494,Z654,Z654⟩,⟨(R Z1817 u107 107),Z7372,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3022 57),Z4364⟩,⟨⟨(R u90 Z895 90),Z5860,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7710 u52 52) u116 116),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3517,(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5042,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1217 96),Z6939,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u121 Z2547 121),Z3859⟩,⟨⟨(R u65 Z422 65),Z5228,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1509 62),Z7183,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2825,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z702 u94 94),Z5560,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1874 38),Z7469,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u62 (R u57 Z3131 57) 62),Z4498⟩,⟨⟨(R Z968 u84 84),(R (R Z6746 u52 52) u116 116),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2212 u44 44),(R (R Z7780 u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3596,(R Z4819 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4890 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1075,(R Z6808 u28 28),Z1075,Z1075⟩,(R Z2345 u125 125),Z3718⟩,⟨⟨(R Z297 u102 102),(R Z5097 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7003,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2657,(R Z3974 u76 76)⟩,⟨⟨Z515,Z5300,Z515,Z515⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7266,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2908,Z4228⟩,⟨⟨(R Z779 u32 32),Z5703,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1987 7),(R Z7578 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,Z4655⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4918 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z6881 u52 52) u116 116),Z1115,Z1115⟩,(R Z2449 u107 107),Z3776⟩,⟨⟨(R u71 Z332 71),(R (R Z5163 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z7056,Z1381,Z1381⟩,Z2749,(R Z4036 u76 76)⟩,⟨⟨Z628,Z5450,Z628,Z628⟩,⟨Z1741,Z7309,Z1741,Z1741⟩,(R u57 Z2946 57),Z4346⟩,⟨⟨(R u65 Z849 65),Z5823,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z2044 38),(R Z7633 u28 28),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3437,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z6915 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2509 57),Z3825⟩,⟨⟨(R u71 Z367 71),(R Z5188 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1469,Z7153,Z1469,Z1469⟩,(R u62 (R u38 Z2786 38) 62),Z4098⟩,⟨⟨Z663,Z5499,Z663,Z663⟩,⟨Z1825,(R (R Z7421 u52 52) u116 116),Z1825,Z1825⟩,(R u127 (R u121 Z3045 121) 127),Z4396⟩,⟨⟨(R u90 Z908 90),Z6059,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2099 57),(R Z7741 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3530,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5048,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1231 u84 84),Z6953,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2581 u52 52) u58 58),Z3863⟩,⟨⟨(R u65 Z430 65),Z5232,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,Z7199,Z1564,Z1564⟩,Z2855,(R Z4164 u84 84)⟩,⟨⟨(R u7 Z714 7),Z5564,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R (R Z7499 u52 52) u116 116),Z1888,Z1888⟩,(R (R u62 (R (R Z3194 u46 46) u58 58) 62) u64 64),(R Z4594 u107 107)⟩,⟨⟨Z982,Z6756,Z982,Z982⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R (R Z7810 u52 52) u116 116),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3645,(R Z4824 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4895 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z6820,Z1079,Z1079⟩,(R u126 Z2390 126),Z3737⟩,⟨⟨(R u71 Z319 71),(R (R Z5106 u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1353,(R (R Z7020 u52 52) u116 116),Z1353,Z1353⟩,(R Z2661 u116 116),(R Z3982 u76 76)⟩,⟨⟨(R Z545 u107 107),Z5305,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1689 65),Z7273,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2926 u116 116) u128 128),Z4237⟩,⟨⟨Z788,(R Z5793 u107 107),Z788,Z788⟩,⟨(R u7 Z1997 7),(R Z7590 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357,Z4666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4932,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u94 94),Z6889,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3783⟩,⟨⟨(R u7 Z336 7),(R Z5169 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,Z7068,Z1391,Z1391⟩,Z2761,(R Z4050 u84 84)⟩,⟨⟨Z644,(R Z5477 u107 107),Z644,Z644⟩,⟨(R (R Z1763 u102 102) u106 106),Z7332,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u121 Z2957 121),Z4352⟩,⟨⟨(R u65 Z856 65),Z5833,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2073,Z7654,Z2073,Z2073⟩,Z3456,Z4724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5026 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z6921,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨(R u1 Z389 1),Z5215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1473,(R (R Z7170 u52 52) u116 116),Z1473,Z1473⟩,(R u62 (R u38 Z2792 38) 62),Z4106⟩,⟨⟨(R Z677 u46 46),Z5504,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7448 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z3059 121),Z4408⟩,⟨⟨Z919,Z6407,Z919,Z919⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,Z3574,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5054,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6965,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2593,Z3873⟩,⟨⟨(R u42 Z453 42),(R Z5281 u107 107),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R (R Z7213 u52 52) u116 116),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,(R u127 Z2860 127),(R Z4172 u84 84)⟩,⟨⟨(R u71 Z733 71),Z5569,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1922 u102 102),(R (R Z7510 u52 52) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3255 127),(R Z4610 u107 107)⟩,⟨⟨Z1023,Z6764,Z1023,Z1023⟩,⟨(R Z2319 u46 46),(R (R Z7830 u52 52) u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3672,(R (R Z4873 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4901 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1098,Z1098⟩,Z2403,Z3753⟩,⟨⟨(R u71 Z324 71),(R Z5110 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z7040,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2665,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z557,(R Z5422 u107 107),Z557,Z557⟩,⟨(R u65 Z1700 65),Z7293,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2938 57),Z4248⟩,⟨⟨(R u96 Z804 96),(R Z5803 u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u71 Z2016 71),Z7605,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3390,Z4680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4952,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z6895,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 Z2485 108),Z3801⟩,⟨⟨(R u7 Z342 7),(R Z5175 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1424 90),Z7075,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2770 u125 125),Z4062⟩,⟨⟨Z650,Z5484,Z650,Z650⟩,⟨Z1788,(R (R Z7341 u52 52) u116 116),Z1788,Z1788⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4356⟩,⟨⟨Z871,Z5854,Z871,Z871⟩,⟨(R Z2078 u102 102),(R Z7689 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3471,(R (R Z4754 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,Z5033,Z161,Z161⟩,⟨Z1189,Z6933,Z1189,Z1189⟩,(R u121 Z2538 121),Z3839⟩,⟨⟨Z410,Z5219,Z410,Z410⟩,⟨Z1490,Z7176,Z1490,Z1490⟩,(R u126 Z2809 126),Z4116⟩,⟨⟨Z689,(R Z5554 u107 107),Z689,Z689⟩,⟨(R u108 Z1862 108),Z7461,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4486⟩,⟨⟨Z958,Z6725,Z958,Z958⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R Z7761 u28 28) u52 52) u116 116),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,Z3591,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z5065 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u121 Z1276 121),(R (R Z6980 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2608 u116 116) u122 122),Z3877⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5287,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u127 Z1597 127),Z7232,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2868 127),(R Z4184 u84 84)⟩,⟨⟨(R u71 Z745 71),Z5574,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1930 38),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4624⟩,⟨⟨Z1051,Z6770,Z1051,Z1051⟩,Z2323,Z3689,(R Z4879 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4886 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,Z6794,Z1072,Z1072⟩,Z2339,Z3713⟩,⟨⟨Z294,(R Z5071 u84 84),Z294,Z294⟩,⟨(R u90 Z1322 90),(R Z6996 u28 28),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2635 u52 52),(R Z3902 u84 84)⟩,⟨⟨Z503,Z5294,Z503,Z503⟩,⟨(R u96 Z1649 96),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2899 u52 52) u64 64),(R Z4218 u107 107)⟩,⟨⟨Z754,Z5581,Z754,Z754⟩,⟨(R (R u38 Z1948 38) u46 46),Z7567,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z3335,Z4644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4915 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R (R Z6867 u52 52) u116 116),Z1106,Z1106⟩,Z2431,Z3762⟩,⟨⟨(R u71 Z329 71),(R (R Z5159 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z7053,Z1375,Z1375⟩,Z2743,(R Z4030 u76 76)⟩,⟨⟨Z618,Z5427,Z618,Z618⟩,⟨(R u42 (R u38 Z1723 38) 42),Z7300,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,(R u57 Z2943 57),Z4340⟩,⟨⟨(R u65 Z843 65),(R Z5812 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2030,(R (R Z7621 u52 52) u116 116),Z2030,Z2030⟩,Z3425,Z4696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4971,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z6909,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 Z2498 108),Z3809⟩,⟨⟨(R u71 Z364 71),(R Z5184 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1455,(R Z7134 u28 28),Z1455,Z1455⟩,(R u62 (R u38 Z2780 38) 62),(R Z4088 u107 107)⟩,⟨⟨Z655,Z5495,Z655,Z655⟩,⟨Z1818,Z7378,Z1818,Z1818⟩,(R u57 Z3032 57),(R Z4388 u107 107)⟩,⟨⟨Z897,Z5864,Z897,Z897⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7713,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3521,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,Z5043,Z194,Z194⟩,⟨(R u96 Z1222 96),Z6940,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u121 Z2548 121),Z3860⟩,⟨⟨(R u65 Z424 65),Z5229,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1510 62),(R (R Z7186 u52 52) u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2826,(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R Z703 u94 94),Z5561,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1876 38),(R (R Z7472 u52 52) u116 116),(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u62 Z3181 62),Z4502⟩,⟨⟨Z971,Z6748,Z971,Z971⟩,⟨(R u108 Z2285 108),Z7800,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3613,(R Z4820 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4891 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z6811,Z1076,Z1076⟩,(R Z2346 u125 125),Z3719⟩,⟨⟨(R Z298 u102 102),(R Z5098 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7009,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2658,(R Z3976 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5301,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z7267,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2914,Z4232⟩,⟨⟨Z780,(R Z5790 u107 107),Z780,Z780⟩,⟨(R u7 Z1990 7),Z7581,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352,Z4658⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4919 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R (R Z6883 u52 52) u116 116),Z1118,Z1118⟩,Z2454,Z3778⟩,⟨⟨(R u71 Z333 71),(R Z5166 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,Z7059,Z1388,Z1388⟩,Z2755,(R Z4038 u76 76)⟩,⟨⟨Z629,(R Z5473 u107 107),Z629,Z629⟩,⟨Z1754,Z7311,Z1754,Z1754⟩,(R (R u57 Z2948 57) u58 58),Z4348⟩,⟨⟨(R u65 Z851 65),Z5825,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2055,Z7636,Z2055,Z2055⟩,Z3439,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),Z6918,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2512 57),Z3827⟩,⟨⟨(R u71 Z368 71),(R Z5190 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1470,(R (R Z7156 u52 52) u116 116),Z1470,Z1470⟩,(R u62 Z2787 62),Z4100⟩,⟨⟨Z664,Z5500,Z664,Z664⟩,⟨Z1831,(R (R Z7442 u52 52) u116 116),Z1831,Z1831⟩,(R u121 Z3048 121),Z4400⟩,⟨⟨Z909,(R Z6195 u28 28),Z909,Z909⟩,⟨(R u121 Z2126 121),(R Z7743 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3531,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5049,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z6957 u52 52) u116 116),Z1235,Z1235⟩,(R (R Z2582 u52 52) u58 58),Z3864⟩,⟨⟨(R u65 Z431 65),Z5233,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R (R Z7200 u52 52) u116 116),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R u127 Z2856 127),(R Z4166 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5566,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1919 u102 102),Z7501,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z3207 126),(R Z4598 u107 107)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6759,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R (R Z7815 u52 52) u116 116),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,Z3647,(R (R Z4868 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4896 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z6837 u52 52) u116 116),Z1082,Z1082⟩,(R (R Z2396 u102 102) u106 106),Z3738⟩,⟨⟨(R u71 Z320 71),(R Z5107 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z7025 u52 52) u116 116),Z1358,Z1358⟩,(R Z2662 u116 116),(R Z3990 u76 76)⟩,⟨⟨Z547,Z5307,Z547,Z547⟩,⟨(R u65 Z1694 65),(R (R Z7276 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2928 u128 128),Z4239⟩,⟨⟨(R u96 Z794 96),(R Z5794 u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u71 Z2007 71),(R Z7594 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3382,Z4668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4933,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z6892,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u108 Z2481 108),Z3784⟩,⟨⟨(R u7 Z339 7),(R Z5170 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,Z7070,Z1392,Z1392⟩,(R Z2766 u125 125),(R Z4052 u84 84)⟩,⟨⟨Z646,(R Z5478 u107 107),Z646,Z646⟩,⟨Z1765,Z7334,Z1765,Z1765⟩,(R u121 Z2961 121),Z4353⟩,⟨⟨Z859,Z5835,Z859,Z859⟩,⟨Z2074,Z7668,Z2074,Z2074⟩,Z3458,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),Z6923,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2524 57),Z3833⟩,⟨⟨(R u1 Z392 1),Z5216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z7173,Z1484,Z1484⟩,(R u126 Z2800 126),Z4108⟩,⟨⟨(R Z678 u46 46),Z5506,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u108 Z1846 108),(R Z7450 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4412⟩,⟨⟨Z922,(R Z6455 u28 28),Z922,Z922⟩,⟨(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R Z7754 u28 28),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58)⟩,Z3577,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z6969 u52 52) u116 116),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2596,Z3874⟩,⟨⟨(R Z461 u26 26),(R Z5282 u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u127 Z1592 127),Z7216,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 Z2862 127),(R Z4176 u84 84)⟩,⟨⟨(R u71 Z739 71),Z5570,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1923,Z7513,Z1923,Z1923⟩,(R u127 Z3256 127),(R Z4614 u107 107)⟩,⟨⟨Z1032,Z6765,Z1032,Z1032⟩,(R Z2320 u46 46),Z3675,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4904 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,(R (R Z6854 u52 52) u116 116),Z1100,Z1100⟩,Z2405,Z3756⟩,⟨⟨(R u71 Z325 71),(R Z5111 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),Z7041,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2719,(R Z4018 u76 76)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5423,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z7294,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2939 57),Z4314⟩,⟨⟨(R Z806 u76 76),(R Z5804 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2018 71),Z7607,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3401,Z4684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4960,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z6896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2487 108),Z3803⟩,⟨⟨(R u7 Z343 7),(R Z5178 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z7076,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R Z2771 u125 125),Z4064⟩,⟨⟨Z651,Z5485,Z651,Z651⟩,⟨Z1794,Z7342,Z1794,Z1794⟩,Z3018,Z4358⟩,⟨⟨Z877,Z5855,Z877,Z877⟩,⟨(R Z2079 u102 102),(R Z7690 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3505,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨Z162,Z5034,Z162,Z162⟩,⟨Z1195,Z6934,Z1195,Z1195⟩,(R u121 Z2541 121),Z3840⟩,⟨⟨(R u65 Z415 65),Z5220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7177,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2813 126),(R Z4132 u84 84)⟩,⟨⟨Z691,(R Z5555 u107 107),Z691,Z691⟩,⟨(R Z1867 u116 116),Z7463,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4490⟩,⟨⟨(R Z964 u84 84),Z6726,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2204,(R (R (R Z7766 u28 28) u52 52) u116 116),Z2204,Z2204⟩,Z3593,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z5066 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u121 Z1277 121),(R Z6982 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2610 u116 116) u122 122),Z3878⟩,⟨⟨Z493,Z5288,Z493,Z493⟩,⟨(R u127 Z1598 127),(R Z7238 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 Z2869 127),Z4194⟩,⟨⟨(R u71 Z746 71),Z5575,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1931 38),Z7539,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4628⟩,⟨⟨Z1056,Z6781,Z1056,Z1056⟩,Z2325,Z3707,(R Z4880 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4887 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1073,(R (R Z6804 u52 52) u116 116),Z1073,Z1073⟩,(R Z2342 u125 125),Z3715⟩,⟨⟨(R Z295 u102 102),(R Z5088 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1328 90),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2652,Z3947⟩,⟨⟨Z512,Z5295,Z512,Z512⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z7258,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R (R Z2900 u52 52) u64 64),Z4224⟩,⟨⟨Z758,Z5582,Z758,Z758⟩,⟨(R (R u38 Z1949 38) u46 46),Z7572,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3337,Z4650⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4916 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,Z6869,Z1109,Z1109⟩,(R u127 Z2435 127),Z3763⟩,⟨⟨(R u71 Z330 71),(R (R Z5160 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,Z7054,Z1378,Z1378⟩,Z2744,(R Z4031 u76 76)⟩,⟨⟨Z625,Z5428,Z625,Z625⟩,⟨(R u42 (R u38 Z1729 38) 42),Z7307,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,(R u57 Z2944 57),Z4342⟩,⟨⟨(R u65 Z845 65),(R Z5814 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z2041 38),(R (R Z7630 u52 52) u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3427,Z4699⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4973,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z6911,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2504 u128 128),Z3821⟩,⟨⟨(R u71 Z365 71),(R Z5185 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,Z7146,Z1461,Z1461⟩,(R u62 Z2781 62),Z4092⟩,⟨⟨Z657,Z5496,Z657,Z657⟩,⟨Z1819,Z7399,Z1819,Z1819⟩,(R u57 Z3033 57),Z4392⟩,⟨⟨(R u90 Z899 90),Z5866,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z7716 u52 52) u116 116),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3522,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5044,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1223 96),Z6947,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u121 Z2550 121),Z3861⟩,⟨⟨(R u65 Z427 65),Z5230,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1520 62),Z7190,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2851 u63 63),(R Z4160 u84 84)⟩,⟨⟨(R Z704 u94 94),Z5562,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1877 38),Z7489,(R u38 Z1877 38),(R u38 Z1877 38)⟩,(R u62 Z3183 62),Z4506⟩,⟨⟨Z973,Z6752,Z973,Z973⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R (R Z7801 u52 52) u116 116),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,Z3620,(R Z4821 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4892 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R (R Z6816 u52 52) u116 116),Z1077,Z1077⟩,(R u126 Z2377 126),Z3733⟩,⟨⟨(R u7 Z317 7),(R Z5099 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z7014 u52 52) u116 116),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2659,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5303,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z7269,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2920,Z4233⟩,⟨⟨(R Z783 u32 32),(R Z5791 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1993 7),Z7582,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,Z4660⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4922,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z6884,Z1121,Z1121⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3780⟩,⟨⟨Z334,(R Z5167 u84 84),Z334,Z334⟩,⟨Z1389,Z7061,Z1389,Z1389⟩,Z2757,(R Z4042 u76 76)⟩,⟨⟨Z631,(R Z5475 u107 107),Z631,Z631⟩,⟨(R (R Z1760 u102 102) u106 106),Z7320,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u121 Z2955 121),Z4350⟩,⟨⟨(R u65 Z853 65),Z5826,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2061,(R (R Z7641 u52 52) u116 116),Z2061,Z2061⟩,Z3446,Z4712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z6919,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2515 57),Z3828⟩,⟨⟨(R u71 Z369 71),Z5208,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1471,Z7158,Z1471,Z1471⟩,(R u62 (R u38 Z2789 38) 62),Z4103⟩,⟨⟨(R Z675 u46 46),Z5501,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7446 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u127 (R u121 Z3055 121) 127),Z4403⟩,⟨⟨(R u90 Z910 90),(R Z6255 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2128 121),(R Z7747 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3534,(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5051,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),Z6959,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2585 u58 58),Z3866⟩,⟨⟨Z436,(R Z5277 u107 107),Z436,Z436⟩,⟨(R u127 (R u96 Z1586 96) 127),Z7203,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,Z2857,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z722 7),Z5567,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1920 u102 102),Z7503,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4603 u107 107)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6761,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2316 u46 46),Z7824,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3653,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4898 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R Z6841 u28 28),Z1084,Z1084⟩,Z2401,Z3739⟩,⟨⟨(R u71 Z321 71),(R Z5108 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),Z7037,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2663 u116 116),(R Z3994 u76 76)⟩,⟨⟨Z548,Z5308,Z548,Z548⟩,⟨(R u65 Z1695 65),Z7278,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2929 u116 116) u128 128),Z4240⟩,⟨⟨Z799,(R Z5796 u107 107),Z799,Z799⟩,⟨(R u71 Z2012 71),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3384,Z4675⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4934,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),Z6893,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2482,Z3786⟩,⟨⟨(R u7 Z340 7),(R Z5172 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z7072 u28 28),Z1393,Z1393⟩,(R Z2767 u125 125),Z4054⟩,⟨⟨Z647,(R Z5479 u107 107),Z647,Z647⟩,⟨Z1773,Z7337,Z1773,Z1773⟩,(R u121 Z2962 121),Z4354⟩,⟨⟨Z864,Z5838,Z864,Z864⟩,⟨Z2075,(R (R Z7676 u52 52) u116 116),Z2075,Z2075⟩,Z3469,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),Z6925,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2525 57),Z3835⟩,⟨⟨(R u1 Z398 1),Z5217,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z7174,Z1485,Z1485⟩,(R u126 Z2803 126),Z4112⟩,⟨⟨Z679,(R Z5551 u107 107),Z679,Z679⟩,⟨(R u108 Z1853 108),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4416⟩,⟨⟨Z926,Z6719,Z926,Z926⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,Z3579,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5059 u84 84),Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6971,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2605,Z3875⟩,⟨⟨(R u90 Z472 90),(R Z5283 u107 107),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u127 Z1594 127),(R Z7217 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2865 127),(R Z4180 u84 84)⟩,⟨⟨(R u71 Z740 71),Z5572,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1925 38),(R (R Z7520 u52 52) u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u127 Z3257 127),(R Z4616 u107 107)⟩,⟨⟨Z1044,Z6766,Z1044,Z1044⟩,Z2321,Z3677,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4906 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z6857,Z1101,Z1101⟩,Z2414,Z3758⟩,⟨⟨(R u71 Z326 71),(R Z5112 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R Z7043 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2735,(R Z4022 u76 76)⟩,⟨⟨Z599,Z5424,Z599,Z599⟩,⟨(R u65 Z1703 65),Z7295,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2940 57),Z4316⟩,⟨⟨(R u1 Z814 1),(R Z5805 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R (R Z7610 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3413,Z4686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4962,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z6899 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2489,Z3805⟩,⟨⟨(R u71 Z361 71),(R Z5180 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z7079,Z1447,Z1447⟩,Z2772,Z4068⟩,⟨⟨Z652,Z5486,Z652,Z652⟩,⟨Z1797,(R Z7356 u28 28),Z1797,Z1797⟩,(R u57 Z3020 57),Z4360⟩,⟨⟨Z880,Z5857,Z880,Z880⟩,⟨(R Z2080 u102 102),(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3509,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨Z163,Z5036,Z163,Z163⟩,⟨Z1201,(R Z6936 u28 28),Z1201,Z1201⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨(R u65 Z418 65),(R Z5226 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7179,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2816 126),(R Z4136 u84 84)⟩,⟨⟨(R Z699 u94 94),(R Z5556 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,Z7465,Z1871,Z1871⟩,(R u62 (R u57 Z3129 57) 62),Z4494⟩,⟨⟨(R Z966 u84 84),(R Z6738 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2207,(R (R (R Z7768 u28 28) u52 52) u116 116),Z2207,Z2207⟩,Z3594,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u38 Z266 38),(R Z5068 u84 84),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u121 Z1279 121),Z6983,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2611 u122 122),Z3881⟩,⟨⟨Z496,Z5289,Z496,Z496⟩,⟨(R u96 Z1637 96),(R (R Z7246 u52 52) u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2874,Z4196⟩,⟨⟨(R u71 Z748 71),Z5577,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1936 38),Z7541,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4631⟩,⟨⟨Z1058,(R Z6783 u28 28),Z1058,Z1058⟩,Z2330,Z3708,(R Z4881 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4889 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1074,Z6806,Z1074,Z1074⟩,(R Z2344 u125 125),Z3716⟩,⟨⟨(R Z296 u102 102),(R Z5096 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7000 u28 28),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2655,Z3955⟩,⟨⟨Z514,Z5299,Z514,Z514⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z7265,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R (R Z2904 u52 52) u64 64),Z4226⟩,⟨⟨Z771,Z5584,Z771,Z771⟩,⟨(R u7 Z1984 7),(R (R Z7576 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339,Z4654⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4917 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z6876 u52 52) u116 116),Z1114,Z1114⟩,(R u127 Z2437 127),Z3775⟩,⟨⟨(R u71 Z331 71),(R (R Z5162 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,Z7055,Z1379,Z1379⟩,Z2748,(R Z4034 u76 76)⟩,⟨⟨Z626,Z5429,Z626,Z626⟩,⟨(R u42 Z1732 42),Z7308,(R u42 Z1732 42),(R u42 Z1732 42)⟩,(R u57 Z2945 57),Z4344⟩,⟨⟨(R u65 Z847 65),Z5817,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z2042 38),(R (R Z7632 u52 52) u116 116),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3428,Z4700⟩⟩,⟨⟨⟨Z88,Z4974,Z88,Z88⟩,⟨(R u71 Z1163 71),Z6912,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2507,Z3823⟩,⟨⟨(R u71 Z366 71),(R Z5187 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,Z7147,Z1464,Z1464⟩,(R u62 Z2783 62),Z4094⟩,⟨⟨Z658,Z5497,Z658,Z658⟩,⟨Z1822,(R (R Z7409 u52 52) u116 116),Z1822,Z1822⟩,(R u57 Z3034 57),Z4394⟩,⟨⟨(R u90 Z907 90),Z5869,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2095 57),(R Z7734 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3528,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5045,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1228 96),Z6950,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2556,Z3862⟩,⟨⟨(R u65 Z428 65),Z5231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z7192 u28 28),Z1553,Z1553⟩,(R u127 Z2853 127),(R Z4162 u84 84)⟩,⟨⟨(R u7 Z710 7),Z5563,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1879 38),Z7494,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u62 Z3192 62),(R Z4590 u107 107)⟩,⟨⟨Z976,(R Z6754 u28 28),Z976,Z976⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),Z7809,(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,Z3642,(R Z4823 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4894 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1078,Z6818,Z1078,Z1078⟩,(R u126 Z2384 126),Z3735⟩,⟨⟨(R u71 Z318 71),(R Z5100 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z7017,Z1341,Z1341⟩,(R Z2660 u116 116),(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5304,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z7270 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2925 u116 116) u128 128),Z4235⟩,⟨⟨(R u96 Z787 96),(R Z5792 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u7 Z1995 7),(R (R Z7586 u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,Z4662⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4931,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),Z6887,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3782⟩,⟨⟨(R u7 Z335 7),(R Z5168 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,Z7063,Z1390,Z1390⟩,Z2758,(R Z4044 u76 76)⟩,⟨⟨Z635,(R Z5476 u107 107),Z635,Z635⟩,⟨(R Z1761 u102 102),Z7327,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2956 121),Z4351⟩,⟨⟨(R u65 Z854 65),Z5830,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2062,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2062,Z2062⟩,Z3454,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),Z6920,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2516 57),Z3829⟩,⟨⟨(R u71 Z370 71),Z5214,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1472,(R (R Z7165 u52 52) u116 116),Z1472,Z1472⟩,(R u62 Z2790 62),Z4104⟩,⟨⟨(R Z676 u46 46),Z5503,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7447 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u127 (R u121 Z3057 121) 127),Z4406⟩,⟨⟨(R Z913 u84 84),Z6271,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7749 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3572,(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5052,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6963,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2586 u52 52) u58 58),Z3868⟩,⟨⟨Z440,(R Z5280 u107 107),Z440,Z440⟩,⟨(R u127 (R u96 Z1588 96) 127),Z7209,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,(R u127 Z2859 127),(R Z4171 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5568,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1921 u102 102),Z7506,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u127 Z3254 127),(R Z4608 u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z6762 u52 52) u116 116),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2318 u46 46),(R (R Z7825 u52 52) u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3656,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4899 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z6845 u28 28),Z1088,Z1088⟩,Z2402,Z3741⟩,⟨⟨(R u71 Z322 71),(R Z5109 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z7038,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2664 u116 116),(R Z4002 u76 76)⟩,⟨⟨Z551,Z5310,Z551,Z551⟩,⟨(R u65 Z1698 65),(R (R Z7285 u52 52) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2930 u116 116) u128 128),Z4244⟩,⟨⟨(R u96 Z800 96),(R Z5802 u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u71 Z2013 71),(R (R Z7603 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3385,Z4676⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4935,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),Z6894,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2484,Z3789⟩,⟨⟨(R u7 Z341 7),(R Z5173 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z7073,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R Z2769 u125 125),Z4056⟩,⟨⟨Z649,Z5482,Z649,Z649⟩,⟨Z1787,Z7338,Z1787,Z1787⟩,(R u121 Z2963 121),Z4355⟩,⟨⟨Z868,Z5841,Z868,Z868⟩,⟨Z2076,(R Z7688 u28 28),Z2076,Z2076⟩,Z3470,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5032,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z6932,Z1182,Z1182⟩,(R u121 Z2535 121),Z3837⟩,⟨⟨(R u1 Z402 1),Z5218,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1487,Z7175,Z1487,Z1487⟩,(R u126 Z2807 126),Z4114⟩,⟨⟨Z685,(R Z5553 u107 107),Z685,Z685⟩,⟨(R u108 Z1859 108),(R (R Z7459 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4478 u107 107)⟩,⟨⟨Z938,Z6723,Z938,Z938⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z7758 u28 28),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3589,(R Z4806 u76 76)⟩⟩,⟨⟨⟨Z261,(R (R Z5064 u84 84) u107 107),Z261,Z261⟩,⟨(R u121 Z1274 121),Z6976,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2607 u116 116) u122 122),Z3876⟩,⟨⟨(R u90 Z483 90),Z5285,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u127 Z1595 127),(R (R Z7225 u52 52) u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 Z2866 127),(R Z4182 u84 84)⟩,⟨⟨(R u71 Z742 71),Z5573,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1928 38),(R Z7523 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4622⟩,⟨⟨Z1049,Z6767,Z1049,Z1049⟩,Z2322,Z3679,(R Z4878 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4907 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z6858,Z1103,Z1103⟩,Z2423,Z3759⟩,⟨⟨(R u71 Z327 71),(R Z5113 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z7050,Z1369,Z1369⟩,Z2740,(R Z4024 u76 76)⟩,⟨⟨Z609,Z5425,Z609,Z609⟩,⟨(R u65 Z1704 65),Z7296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2941 57),Z4322⟩,⟨⟨(R u1 Z823 1),(R Z5808 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z7613,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3415,Z4688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4963,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z6901,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 Z2491 108),Z3806⟩,⟨⟨(R u71 Z362 71),(R Z5181 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1450,(R (R Z7080 u52 52) u116 116),Z1450,Z1450⟩,(R u62 Z2774 62),Z4074⟩,⟨⟨Z653,Z5488,Z653,Z653⟩,⟨(R Z1813 u107 107),Z7365,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z3021 57),Z4362⟩,⟨⟨Z883,Z5858,Z883,Z883⟩,⟨Z2083,Z7698,Z2083,Z2083⟩,Z3512,(R (R Z4763 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5040,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u96 Z1210 96),Z6937,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u121 Z2544 121),Z3858⟩,⟨⟨(R u65 Z421 65),Z5227,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7182,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2821 u102 102),(R Z4142 u84 84)⟩,⟨⟨(R Z701 u94 94),(R Z5557 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u38 Z1873 38),(R (R Z7466 u52 52) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u62 (R u57 Z3130 57) 62),Z4495⟩,⟨⟨(R Z967 u84 84),Z6745,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2210 u44 44),Z7777,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3595,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5069 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1316 90),(R (R Z6990 u52 52) u116 116),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R (R Z2612 u116 116) u122 122),(R Z3895 u76 76)⟩,⟨⟨Z499,Z5290,Z499,Z499⟩,⟨(R u96 Z1638 96),(R Z7250 u28 28),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2878,Z4200⟩,⟨⟨(R u71 Z749 71),Z5578,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1937 38),Z7547,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3319,Z4636⟩,⟨⟨Z1062,Z6790,Z1062,Z1062⟩,Z2332,Z3710,(R Z4883 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18696 ok18696)
