import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 8560172060188781084734) (lf 57349)) (node (lf 8191210140627843104918) (lf 1008923970718318603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 7822284280641524072506) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195735) (lf 16443113520) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 7084387477402337886232) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 9150503904843137646664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 8191102041038283653128) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 117656200708182) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 104463000387596) (lf 2007221) (lf 2007221))) (node (node (lf 18143619751945) (lf 963872583899070522) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577454263) (lf 12080414772) (lf 16577454263) (lf 16577454263)) (node (lf 14698569923) (lf 1103473178103300116) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 104463939911706) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3260743) (lf 7674755369545411149892) (lf 1138823)) (node (lf 12953329817) (lf 119855828156506) (lf 12953329817) (lf 12953329817)) (node (lf 141300197630113) (lf 954865382295502906) (lf 141300197630113) (lf 141300197630113)) (node (lf 193520556818464) (lf 16443293766) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1351817) (lf 8043744270026546003992) (lf 1351817) (lf 1351817)) (node (lf 57729259987013) (lf 1035937872303915080) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 108860778528776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 918833289090400308) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430800) (lf 981879285223211052) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449862223) (lf 1117012562812010586) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7231799298206673846292) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404224882845061103626) (lf 981890280943468608) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 2040001) (lf 7822284278442500816950) (lf 2040001) (lf 2040001)) (node (lf 52232641470487) (lf 1103490770423824406) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326231) (lf 8560145022098342395936) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 8560226109981379395658) (lf 2483134469)) (node (lf 11476967587) (lf 136348502524004) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1116994970625966138) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 1103512766159634536) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302673) (lf 136348502523915) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 10201579544) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614601) (lf 117661435084876) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857051963562) (lf 82472767504396) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10268876933) (lf 837769595309211702) (lf 10268876933) (lf 10268876933)) (node (lf 12148170915) (lf 7084387492795500675124) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 1117019159881777254) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 108861583835156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684845205) (lf 13422878792) (lf 12684845205) (lf 12684845205)) (node (lf 12953559227) (lf 8043699250522946633782) (lf 12953559227) (lf 12953559227)) (node (lf 9076798001593970114710) (lf 1103503965234642976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8043555118842196099096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 963875881829974080) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134550210374361710628) (lf 82472499068936) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473613) (lf 10201653272) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 1117009263874310228) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 7453223273088327909388) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 100062269456395) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058197) (lf 8043699249423435006004) (lf 12685058197) (lf 12685058197)) (node (lf 1008921229187940496) (lf 1103509461182251016) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 981901276059746388) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 8265123229802647207990) (lf 69823216672799) (lf 69823216672799)) (node (lf 120410617757850) (lf 1103489671985922086) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375413) (lf 8781650069469870669862) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 8560181067388035842110) (lf 548869)) (node (lf 53330676293663) (lf 14362402902) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575613) (lf 8486367067296275890234) (lf 12953575613) (lf 12953575613)) (node (lf 123710025162911) (lf 1103489673596534846) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 7527136356769936703512) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 8043744296414825070664) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941351) (lf 7231979435594699227144) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 11543085063) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 8265060173910305767468) (lf 16040468655) (lf 16040468655)) (node (lf 112713499443340) (lf 14362329174) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527668744) (lf 102261292744711) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1499317) (lf 12080627764) (lf 1499317) (lf 1499317)) (node (lf 46734814781461) (lf 1103489670777962516) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 108861986488346) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3424585) (lf 8560226106682844512324) (lf 1204363)) (node (lf 15101075617) (lf 1035951068658057312) (lf 15101075617) (lf 15101075617)) (node (lf 6644342851) (lf 117660227125306) (lf 6644342851) (lf 6644342851)) (node (lf 141302345490641) (lf 1103496271471706186) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13758505101) (lf 3408255) (lf 13758505101) (lf 13758505101)) (node (lf 1908913) (lf 963853891597418520) (lf 1908913) (lf 1908913)) (node (lf 57729259986953) (lf 126457259802696) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 111059801817096) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 963869282075574283) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 11543543852) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 123153758847072) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 7453178241490100633620) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12550660251) (lf 105559827677195) (lf 12550660251) (lf 12550660251)) (node (lf 34638576050203) (lf 8486367065097252634678) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672278) (lf 1103503964563554326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162395) (lf 114359947362336) (lf 3162395) (lf 3162395)))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 127557308317776) (lf 78582687194285503361908741)) (node (lf 12013854883) (lf 15435874315) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 7896125303430559924288) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 7231790284410349322248) (lf 1859779) (lf 1859779))) (node (node (lf 1433739) (lf 864774700399067160) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 123158993305676) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 900819990092513334) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 837768495193604148) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 1103464381204840456) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018081) (lf 7305604289999667413014) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684894349) (lf 109960223506504) (lf 12684894349) (lf 12684894349)) (node (lf 12953559213) (lf 112162400469046) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275530) (lf 1103478676735262756) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309863) (lf 96768163708966) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 9150359763266782461976) (lf 12148056227) (lf 12148056227)) (node (lf 954873085387358340) (lf 123158187999296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 84671522357256) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123788) (lf 7822257251347178405932) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698537163) (lf 14228111444) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 7453232280287582666764) (lf 2007267) (lf 2007267))) (node (node (lf 118208171548823) (lf 12214255627) (lf 118208171548823) (lf 118208171548823)) (node (lf 30239992635415) (lf 8043744285419708792884) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 1103475376589717516) (lf 5704933443) (lf 5704933443)) (node (lf 3457285) (lf 7674728322658879438870) (lf 3457285) (lf 3457285))) (node (node (lf 6375596055) (lf 116557293060180) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 1008906380545622070) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 16443031590) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 122057199960106) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8560226103384309628990) (lf 286739)) (node (lf 10625612834976808763408) (lf 117656200593419) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 17248559295) (lf 900822188511789114) (lf 17248559295) (lf 17248559295)) (node (lf 8265145767599913156766) (lf 1103503967247908926) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 864774699795087384) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 8265123239698251857992) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 8560145008904202862600) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3422740499) (lf 94566456066059) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 111060070252556) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 12482723851) (lf 10805780631) (lf 10805780631)) (node (lf 16711688375) (lf 7896044233139708969014) (lf 16711688375) (lf 16711688375)) (node (lf 1531270608053633044) (lf 16442884116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 7010501426313609642016) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3244363) (lf 111063962566726) (lf 1597587)) (node (lf 8265006124671624741008) (lf 123154363039840) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161584323) (lf 1008908579568877626) (lf 14161584323) (lf 14161584323)) (node (lf 140752589668560) (lf 16443375696) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 112711552835717) (lf 83571943604235) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 123155503644696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 1117002667207360584) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 8560226073697495678984) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 46732801155093) (lf 98962757812235) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 1117015861346893920) (lf 14966972615) (lf 14966972615)) (node (lf 17249018103) (lf 87970862596116) (lf 17249018103) (lf 17249018103))) (node (node (lf 14698373275) (lf 105562176995392) (lf 14698373275) (lf 14698373275)) (node (lf 1414162721943142426) (lf 7896107283534492270646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 1103509462390210586) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293467) (lf 91270471270436) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 130857453863016) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 16643981323) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139264549) (lf 8559955857719852957704) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1695879) (lf 981868287690473479) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 810742499382820908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 126457528238156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648386740299874350) (lf 8191048000041778364428) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7822230218758660702340) (lf 954863185621057590) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 1103478674856214536) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 87970996813846) (lf 3162371) (lf 3162371))) (node (node (lf 103364831690892) (lf 112159246549068) (lf 103364831690892) (lf 103364831690892)) (node (lf 1548461) (lf 9150539923744552026166) (lf 1548461) (lf 1548461)) (node (lf 12765570287405265141786) (lf 1103496268921569316) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244331) (lf 8781505954281794551846) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 98966247473176) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 1116998268758032448) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 7305631303900850290696) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 82209907429036952849055752) (lf 837764092583575563) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288719399) (lf 8486340038001930223660) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 119861129461846) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 7305676342096147333132) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 100064014286859) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578662) (lf 963869284760207412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586627) (lf 1103496267310956556) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 100064014663734) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909938767) (lf 1103478677137915946) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424567) (lf 108863462883376) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 8781695118660283990078) (lf 1138821)) (node (lf 12953329823) (lf 1035947770123173978) (lf 12953329823) (lf 12953329823)) (node (lf 106115557105825) (lf 8265060181606887161914) (lf 106115557105825) (lf 106115557105825)) (node (lf 1004422578034032798) (lf 1103496271069052996) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 1450151) (lf 112160387203096) (lf 1450151) (lf 1450151)) (node (lf 8486466157489772093574) (lf 981894678385999944) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 837768490630152203) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 8265105209906579554348) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 119855223963738) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 114358605185036) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876937) (lf 102263037575179) (lf 10268876937) (lf 10268876937)) (node (lf 1581237) (lf 102266795671606) (lf 1581237) (lf 1581237)) (node (lf 134154714497172) (lf 1103469879702585366) (lf 134154714497172) (lf 134154714497172)) (node (lf 3211543) (lf 8191102054232423186464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 127556637229126) (lf 1409359877)) (node (lf 6644080675) (lf 819207) (lf 6644080675) (lf 6644080675)) (node (lf 15235342531) (lf 126456320278586) (lf 15235342531) (lf 15235342531)) (node (lf 140752589553824) (lf 16443572328) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 647215) (lf 105562176487435) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 83571340247064) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614661) (lf 9150539935839179931724) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973761226) (lf 8560289124092278980616) (lf 15973761226) (lf 15973761226))) (node (node (lf 117108257235091) (lf 12080734260) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 7527091336166825705524) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 1032292) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 7453250299084138692628) (lf 2105589) (lf 2105589))) (node (node (lf 10805797013) (lf 981894678989979720) (lf 10805797013) (lf 10805797013)) (node (lf 855787295844221098) (lf 9150485880549023481910) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999917328870719638) (lf 1103486373048336416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326241) (lf 96768029491236) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 136348502573176) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 9150539929242110165056) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 7010438362724686807048) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574581133446) (lf 1008889885857349643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288702989) (lf 7822239236948668891180) (lf 3288702989) (lf 3288702989)) (node (lf 99739700883462732043010058) (lf 117661971955796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 7453205258689818394636) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 981884780365135883) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 900818888232075316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265082710607389065360) (lf 1103492968507588616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 13690830859) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 8486466144289054965814) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 1103512761596231716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 114360350015526) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 8264961083723387158552) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 136352327729216) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726957799) (lf 8560009900915381501960) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14026940557) (lf 954857684640038923) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 864785693166534700) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 9150593984532266614870) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 8781415867995595816972) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 900822184887795723) (lf 1253401) (lf 1253401)) (node (lf 12819292339) (lf 8486511179185817124916) (lf 12819292339) (lf 12819292339)) (node (lf 14295916691) (lf 1103512759985618956) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 116556688949259) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 12214845494) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364418639) (lf 1103509463463952426) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 130853695766576) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3309887) (lf 7674737351848366751806) (lf 90117)) (node (lf 1318945) (lf 117654455762955) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 7896071256936496496698) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 1103503966308384816) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 10268844169) (lf 3342703) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 837753100285984792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113812943986883) (lf 954873078876897352) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526599) (lf 8781397851398063046664) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 981879286095626284) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 900814491930394668) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 126458199326806) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 8191210129628363997196) (lf 2023543) (lf 2023543))) (node (node (lf 1261025489527685140) (lf 963872580610506763) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12282290327) (lf 98964503035956) (lf 12282290327) (lf 12282290327)) (node (lf 14698569875) (lf 1103475377126588436) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 7674728324857902694426) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3293511) (lf 8560199085085080240196) (lf 1204359)) (node (lf 15100813465) (lf 119855223881739) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933595480224) (lf 116560715481146) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457250336) (lf 1103503967784779846) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1908901) (lf 8265105198911463276568) (lf 1908901) (lf 1908901)) (node (lf 40136939708425) (lf 13422592072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 8560181037701221892104) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013756563) (lf 918833285130780683) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381414416) (lf 1008900881242652716) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027448523) (lf 1035951066443448416) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 7305586274501646270484) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368998033136959498) (lf 981890277923356683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 2039961) (lf 7896071254737473241142) (lf 2039961) (lf 2039961)) (node (lf 47834326425623) (lf 1103492969447112726) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408153) (lf 107762877497376) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 122059347443786) (lf 4630618117)) (node (lf 12013838499) (lf 8456536071) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 109964048269376) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892579) (lf 5903588682303826657288) (lf 1892579) (lf 1892579))) (node (node (lf 1433745) (lf 810731504870522904) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 6715425585324827770924) (lf 12550791339) (lf 12550791339)) (node (lf 128107132035269) (lf 963882478899740748) (lf 128107132035269) (lf 128107132035269)) (node (lf 827469) (lf 8781325796003048243212) (lf 827469) (lf 827469))) (node (node (lf 12147957909) (lf 837769590141796363) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 7527109350565335220276) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 16644030584) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1720444884563640414) (lf 114359142055956) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12684845197) (lf 13422362635) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 8265060179407863906358) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1103509462792863776) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 122056797306916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 10773348927598900822020) (lf 774702705502683160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284611965122) (lf 8265123235300205346880) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1892455) (lf 8559964864919107715080) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 10200743947) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 116556689080404) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 90169349013516) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 1035927978913873974) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148056213) (lf 112162266251316) (lf 12148056213) (lf 12148056213)) (node (lf 1728595) (lf 1103464381473275916) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 104463671476246) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 981901273039798283) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 119858981978166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7010555475006696325162) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 8781541996272953114686) (lf 286727)) (node (lf 35736342700049) (lf 14362001419) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421873) (lf 105565599039546) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245099727) (lf 1103492972131467326) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 8265006119719660945432) (lf 12282355879) (lf 12282355879)) (node (lf 127007486189767) (lf 8265105225299742343240) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 7305766411889671651336) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 11543830572) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 112161729380396) (lf 11745452199) (lf 11745452199)) (node (lf 114362968211596) (lf 1117010363788755030) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147447) (lf 8191246158425383026700) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929301) (lf 102261292744715) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711606453) (lf 7379535399074901999670) (lf 16711606453) (lf 16711606453)) (node (lf 186922681647172) (lf 1103490770289606676) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244303) (lf 111061009776666) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3457353) (lf 122058944790596) (lf 1335435)) (node (lf 123705863905425) (lf 15033491552) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 963872583295090746) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 16443326538) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1908873) (lf 8265123213309972791320) (lf 1908873) (lf 1908873)) (node (lf 57729796874309) (lf 1035937873914544200) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 8560199052099731406856) (lf 16712016103) (lf 16712016103))) (node (node (lf 29138736029715) (lf 981883680853491723) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460909) (lf 1116987273641754668) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 126458870415456) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 7010483405318030360596) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698143899) (lf 12886007872) (lf 14698143899) (lf 14698143899)) (node (lf 1414164371814629418) (lf 105565330604086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12618104419007622332438) (lf 1103509462121775126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195163) (lf 122056528871456) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 130855843250256) (lf 9463472261)) (node (lf 15235080355) (lf 1117019160485757030) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 8043699256020504772672) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 7305577260705321746440) (lf 1859747) (lf 1859747))) (node (node (lf 1695883) (lf 900803497418096664) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8043591158634331406380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747652) (lf 13691027532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438291535) (lf 7010456379322219577356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295408773) (lf 918834384642424839) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 7527136372163099492404) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 1103469878763061256) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018049) (lf 84672461881366) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684796045) (lf 954875276826345483) (lf 12684796045) (lf 12684796045)) (node (lf 1581245) (lf 918834387998048310) (lf 1581245) (lf 1581245)) (node (lf 1558297154224275482) (lf 1103486373316771876) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326247) (lf 7305766428382346068006) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 774702707247513624) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 1008911878103760960) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365607) (lf 8559982879317617229832) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288604689) (lf 810742500255236140) (lf 3288604689) (lf 3288604689)) (node (lf 846771849111306380) (lf 8043618180232095678508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698504387) (lf 1117009264277127252) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 91268860657676) (lf 2007251) (lf 2007251))) (node (node (lf 118209782161559) (lf 12214951990) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 8265105214304626065460) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 1103478675124649996) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 107762206408726) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 116554944118795) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 1035927976699265078) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701911) (lf 1103503965637296166) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 104465416306736) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 122058542137406) (lf 548899)) (node (lf 10625756950164884619280) (lf 1008926169741606919) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197744817) (lf 7822338323837052616762) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926708973726) (lf 1103509464806129726) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 981894676641169480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 7305793433487435923464) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5570224147) (lf 819754097288069172) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1008926171754922074) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 8191264172823892541452) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893321) (lf 12483387450) (lf 10268893321) (lf 10268893321)) (node (lf 1499289) (lf 8264979114614571089974) (lf 1499289) (lf 1499289)) (node (lf 186922681532436) (lf 1103503964429336596) (lf 186922681532436) (lf 186922681532436)) (node (lf 3490065) (lf 90170691190816) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597603) (lf 3260747) (lf 114362497499206) (lf 1597603)) (node (lf 1335331) (lf 123153758814219) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1035930175722520634) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 1103509466014089296) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 13758734477) (lf 94567060045835) (lf 13758734477) (lf 13758734477)) (node (lf 10994466657705893576714) (lf 1008889887871205400) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532530700077023300) (lf 8043735291414593568844) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040878251) (lf 122054918258696) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801122309) (lf 1035926879402246196) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 11543756844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 15435874404) (lf 16040714439) (lf 16040714439)) (node (lf 16712130793) (lf 8560009907512451268628) (lf 16712130793) (lf 16712130793))) (node (node (lf 120409073901723) (lf 105561572507659) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 8043681236124437119030) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653068487) (lf 1103472079396962336) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 7010528450110397169700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 8781695136252470034526) (lf 11074117765)) (node (lf 1351717) (lf 16644137080) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 918839885556187200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778806341) (lf 6051207670890045292552) (lf 6778806341) (lf 6778806341))) (node (node (lf 1433759) (lf 981868290710913048) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 6863008545114027376684) (lf 3020251173) (lf 3020251173)) (node (lf 1044949476249747592) (lf 136353133035596) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 954863182198259723) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 9150449850652492824628) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 1103486371437723656) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 8560009908611962896406) (lf 3187075) (lf 3187075))) (node (node (lf 103364428988556) (lf 1035940073541779532) (lf 103364428988556) (lf 103364428988556)) (node (lf 1564735) (lf 954863185017077814) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 16443015204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 107763280150566) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852209157) (lf 3457383) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517413499013) (lf 6863008534118911098904) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 105561572802624) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 7674566185375712411656) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940489) (lf 900814492534374444) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 102266124582956) (lf 4228259887) (lf 4228259887)) (node (lf 5436448843) (lf 9150566962934502342742) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 864793392096739386) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 8265123228703135580212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430150867) (lf 16442818572) (lf 14430150867) (lf 14430150867)) (node (lf 3211529) (lf 111060741341206) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 14227767307) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327662) (lf 126456051843126) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451415) (lf 1103496269324222506) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 114361021104176) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674737355146901635140) (lf 1204357)) (node (lf 15100813471) (lf 14630469643) (lf 15100813471) (lf 15100813471)) (node (lf 12953460897) (lf 918836585276473402) (lf 12953460897) (lf 12953460897)) (node (lf 1843297) (lf 16443277380) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 918817895323631640) (lf 1368201) (lf 1368201)) (node (lf 8486466157489704943750) (lf 1008916274405441608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 8191237149027105013768) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 864790093561856052) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 117659287601196) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 126458467762266) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 122055186694156) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780617) (lf 918839882200645643) (lf 10805780617) (lf 10805780617)) (node (lf 1482905) (lf 9150422830154240180278) (lf 1482905) (lf 1482905)) (node (lf 1098995421161226388) (lf 1103473178237517846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227927) (lf 96767761055776) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 130855172161606) (lf 2483101701)) (node (lf 2886000675) (lf 1106020) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1035930177333149754) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 16443621486) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 117656804573195) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 126454038577176) (lf 11611234467) (lf 11611234467)) (node (lf 128106595147973) (lf 954875279644983372) (lf 128106595147973) (lf 128106595147973)) (node (lf 15973761194) (lf 81373255860236) (lf 15973761194) (lf 15973761194))) (node (node (lf 12147925139) (lf 1116991672695062580) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 819754094939258932) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 136347898544228) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 7305766418486741418004) (lf 2105533) (lf 2105533))) (node (node (lf 10805797005) (lf 109960223293512) (lf 10805797005) (lf 10805797005)) (node (lf 855787295844221082) (lf 900819989488533558) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568553951382) (lf 1103489671583268896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 104464611000356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 7084324427007554584600) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 954868682575216704) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 7231799291609604079624) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 83569594793991) (lf 1187857) (lf 1187857)) (node (lf 3020201997) (lf 8043600165833586163756) (lf 3020201997) (lf 3020201997)) (node (lf 12175202411205714526218) (lf 119860995244116) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 87970325725196) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 1008906381149601846) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 109963242962996) (lf 169328347742228) (lf 169328347742228)) (node (lf 941365585509941392) (lf 1103496267042521096) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3252619) (lf 93468555034646) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1117004866834595916) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 117659958689846) (lf 69823350956079) (lf 69823350956079)) (node (lf 122060489244874) (lf 1103475378334548006) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211569) (lf 122056931524646) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 819738701776470040) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 12885934144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 90169080578056) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715081) (lf 954857688331354156) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 1035945568885309526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 7010555458514021908492) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 918836583665713163) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388631) (lf 123157382692916) (lf 12282388631) (lf 12282388631)) (node (lf 14698602707) (lf 1103464382010146836) (lf 14698602707) (lf 14698602707)) (node (lf 3326217) (lf 130851950936086) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 981902375571374166) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 1116992771602710582) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418591) (lf 1103489672657010736) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440955) (lf 7305793463174249873470) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3326271) (lf 108864402407486) (lf 155653)) (node (lf 35736342749209) (lf 1035945571099918422) (lf 35736342749209) (lf 35736342749209)) (node (lf 1441187619047604256) (lf 8265006138411358617658) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195679) (lf 1103509463866605616) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 11745419427) (lf 102264782405656) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497987) (lf 116561655005256) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526567) (lf 93467615510536) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7674638256168252833928) (lf 94564711235595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 7822338316140471222316) (lf 11879702695) (lf 11879702695)) (node (lf 114362968260804) (lf 1035945570495938646) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523817079) (lf 8560145011103226118156) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261021641035644936) (lf 981886979388424203) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16577388695) (lf 126455917625396) (lf 16577388695) (lf 16577388695)) (node (lf 8043744303020015894674) (lf 1103478675661520916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293453) (lf 107762474844186) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3342663) (lf 114362363281476) (lf 1335431)) (node (lf 12953329809) (lf 123152013983751) (lf 12953329809) (lf 12953329809)) (node (lf 4765294659) (lf 954865384040333370) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1103509465343000646) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15637717129) (lf 963853889852588056) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 1117002666804543560) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598311496) (lf 8781541966586139164680) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14161240211) (lf 954862082686615563) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8486511174787770613804) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 15033204832) (lf 14027448519) (lf 14027448519)) (node (lf 1117028512710705334) (lf 82473304375316) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116998272919437464) (lf 8265006136212335362102) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 52232641372183) (lf 1103496267982045206) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 108862389141536) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 127556905664586) (lf 2483200005)) (node (lf 15235063971) (lf 9060728932) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 900825487046672448) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 7453115184498247565320) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 819738704125280280) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 6862999537914772619308) (lf 12550758563) (lf 12550758563)) (node (lf 114912455598217) (lf 119860458373196) (lf 114912455598217) (lf 114912455598217)) (node (lf 827437) (lf 6051225687487578062860) (lf 827437) (lf 827437))) (node (node (lf 14295441557) (lf 864791193073483830) (lf 14295441557) (lf 14295441557)) (node (lf 12550856883) (lf 837768493448773684) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502292496) (lf 1103458883646619656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563640382) (lf 122055723565076) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805747853) (lf 13422911560) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 918834386253217846) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1103473179177041956) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 88255274414894044026257412) (lf 8486276976612030644248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 119859653066816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 7231817306008113594376) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123812) (lf 819749698637578284) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698520779) (lf 126458065109076) (lf 14698520779) (lf 14698520779)) (node (lf 1666396739890462770) (lf 8781388846397831544844) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 12214255623) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 918833288486420532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1103472078054785036) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 8560145016600784257046) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 1008906378800791606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 1103492970520854566) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 107763548586026) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 111063425695806) (lf 286731)) (node (lf 53330676293657) (lf 1117010364392734806) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575601) (lf 9150449853951027707962) (lf 12953575601) (lf 12953575601)) (node (lf 122610245099679) (lf 1103496270666399806) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 864774698050256920) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 7674701293364533772296) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570207763) (lf 11543085067) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 918828890439909420) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1008926170010091610) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 8781541968785162420236) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 12482723847) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581239) (lf 7527109351664846848054) (lf 1581239) (lf 1581239)) (node (lf 186922681647124) (lf 1103492969312894996) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260687) (lf 8560226083593100328986) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3162443) (lf 127556503011396) (lf 1597579)) (node (lf 123708011454617) (lf 15033171979) (lf 123708011454617) (lf 123708011454617)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 1103503968053215306) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 1044931881714614408) (lf 981868288362102808) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 114358336749576) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801122323) (lf 98962757812231) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 94566456524844) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 136354475212896) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7231844334202947633172) (lf 25233924214) (lf 25233924214))) (node (node (lf 12550627475) (lf 12885426187) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814629402) (lf 9150449851752004452406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631495) (lf 1103486372645683226) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 127554087092256) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8560289163674697580624) (lf 10000343173)) (node (lf 12013887651) (lf 16643981319) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8265060184905422045248) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258211) (lf 7674512142180183867400) (lf 7047258211) (lf 7047258211))) (node (node (lf 1302663) (lf 954846692946640920) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 936859236700815496) (lf 1117004865827799116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291503) (lf 7305604284502109274124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670933) (lf 918834388602028086) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 864790091213045812) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 1103472077786349576) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248821441) (lf 7010483406417541988374) (lf 17248821441) (lf 17248821441))) (node (node (lf 87971266199692) (lf 981896874993221639) (lf 87971266199692) (lf 87971266199692)) (node (lf 12685058221) (lf 954863183272247350) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 1103489671851704356) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162411) (lf 104464745218086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 810731502521712664) (lf 12148121765) (lf 12148121765)) (node (lf 954875284611965060) (lf 1035933474257403968) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 56631493189671) (lf 7010483398720960593928) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580074636) (lf 8264979109117012951084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043708269824413548682) (lf 8265123247394833252438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 8191102043237306908684) (lf 2007219) (lf 2007219))) (node (node (lf 118209782210711) (lf 1116992772206690358) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 963869283015376948) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 1103486371706159116) (lf 5839151171) (lf 5839151171)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 1035944471588290644) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 12214632502) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 1103509463195516966) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 8560145030894435418160) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 127556100358206) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 1008926169741606923) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953559217) (lf 7896125300132025040954) (lf 12953559217) (lf 12953559217)) (node (lf 1008928926708908190) (lf 1103512763341062206) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 11879637157) (lf 7896125281440327368728) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 119860189937736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 7453367386077380771848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 819754091852234763) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 954857687458938924) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1035947767908565082) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 8560199054298754662412) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954912905) (lf 1116994971229945914) (lf 88520954912905) (lf 88520954912905)) (node (lf 2039991) (lf 837769592960401462) (lf 2039991) (lf 2039991)) (node (lf 117112149942421) (lf 1103509461987557396) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 7010510433512864399392) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 8560226107782356140102) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 126450683117575) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 12483067962) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668512) (lf 1103512764549021776) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7527046280383705464964) (lf 100064618266635) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 1035911484024848408) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532526851584983048) (lf 8486457149184428113996) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040681643) (lf 127552476479496) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182981044251920580612) (lf 12080701492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 6863008549512073887796) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 126452293746788) (lf 16040845519) (lf 16040845519)) (node (lf 17249018089) (lf 7010510426915794632724) (lf 17249018089) (lf 17249018089))) (node (node (lf 120409073868947) (lf 954873081225707592) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 900819987743703094) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 1103473178908606496) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244321) (lf 7453250307880231714852) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 1106046) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713432342723) (lf 954868680830386240) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806309) (lf 6124994647185017716744) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695903) (lf 981868287690473483) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249731208) (lf 13691240524) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 8781343810401557757964) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238247673875) (lf 963870384875814966) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 864790092957876276) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085524113) (lf 1103489669972656136) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195139) (lf 90170020102166) (lf 3195139) (lf 3195139))) (node (node (lf 103364831641740) (lf 13690830855) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356244535) (lf 8043744286519220420662) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1103503965503078436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3539303) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 810742502000967812) (lf 7084369463003828371480) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630151028807) (lf 126456722931776) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 87970057289736) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715085) (lf 918828891043889196) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 837764097147093036) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 1008923970986836054) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 93467883945996) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551489900678) (lf 864793387331960843) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512780695877238806) (lf 119858847760436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698586323) (lf 1103503963892465676) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 1035927978309894198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451407) (lf 16443064362) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 122057602613296) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 108864805060676) (lf 1335429)) (node (lf 123705863954585) (lf 14630871130) (lf 123705863954585) (lf 123705863954585)) (node (lf 17248559281) (lf 112162668904506) (lf 17248559281) (lf 17248559281)) (node (lf 53332689952801) (lf 1103509465208782916) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 1908903) (lf 8043735262827291246616) (lf 1908903) (lf 1908903)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 8560172030501967134728) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 864790088797028363) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8265123224305089069100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 127552744914956) (lf 16712130743) (lf 16712130743))) (node (node (lf 720660063086346376) (lf 963875882433953856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2039989) (lf 7379562420672666271798) (lf 2039989) (lf 2039989)) (node (lf 134154714382484) (lf 1103478675795738646) (lf 134154714382484) (lf 134154714382484)) (node (lf 3277079) (lf 7305766425083811184672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 8560289158177139441734) (lf 4630585349)) (node (lf 3422871587) (lf 819211) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 136351925076026) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 1103509466953613406) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 123154362793995) (lf 1187979) (lf 1187979)) (node (lf 12550774955) (lf 1035911485635477528) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 8043744298613848326220) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973564586) (lf 7010438364923710062604) (lf 15973564586) (lf 15973564586))) (node (node (lf 14295408787) (lf 98965107228724) (lf 14295408787) (lf 14295408787)) (node (lf 3959840803) (lf 100067638165556) (lf 3959840803) (lf 3959840803)) (node (lf 53331750363153) (lf 136354877866086) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007229) (lf 104463537258516) (lf 2007229) (lf 2007229))) (node (node (lf 12684894363) (lf 1035937874518523976) (lf 12684894363) (lf 12684894363)) (node (lf 855787295844155546) (lf 7822338321638029361206) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108003719927611542) (lf 1103496268653133856) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227941) (lf 8560145024297365651492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 7527046284777389129752) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713432342661) (lf 963875880085143616) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 83571944226840) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 8264961094718503436332) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 123159530176596) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 6272631652368769122316) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 1008906378532012043) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170917) (lf 900818889976905780) (lf 12148170917) (lf 12148170917)) (node (lf 1008921229322190992) (lf 16442785800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260675) (lf 96767089967126) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 112159246762060) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 9150548930943806783542) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489244826) (lf 1103478676869480486) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244337) (lf 127554489745446) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143287027277830) (lf 3342697) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 100065759117336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1116998269160849472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 7305658325498614562824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940553) (lf 963864887317676076) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 9150449846254446313516) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 14362116182) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 96766418878476) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 954865384644313146) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292327) (lf 1008905281033994292) (lf 12819292327) (lf 12819292327)) (node (lf 14430134467) (lf 1103469879568367636) (lf 14430134467) (lf 14430134467)) (node (lf 3178765) (lf 8560289131788860375062) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 981902372551442443) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 7379562422871689527354) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 1103490772168654896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 7674728344649111994430) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 8191246185913173721150) (lf 286725)) (node (lf 53328528793625) (lf 14362001415) (lf 53328528793625) (lf 53328528793625)) (node (lf 175926222913568) (lf 864793389747929146) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025162959) (lf 1103512762401538096) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 13490135177) (lf 3359091) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 837753102030815256) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 9150539933640156676168) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 96766150443016) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 1035922479140667399) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 7896125292435443646508) (lf 12819243183) (lf 12819243183)) (node (lf 114362968260748) (lf 136353804124246) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261025489527685128) (lf 1008908580172857402) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 1103486372243030036) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 8560172040397571784730) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3408201) (lf 8191291225207982391364) (lf 1597575)) (node (lf 15100813457) (lf 123154362826848) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 963872581550260282) (lf 5033730115) (lf 5033730115)) (node (lf 193520556703776) (lf 1103512763877933126) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 1450121) (lf 117657945423896) (lf 1450121) (lf 1450121)) (node (lf 44535120453641) (lf 109959619313736) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598295112) (lf 7674755336560062316552) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 7748434236364146507923) (lf 963869285364187188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 1117015860944076896) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8559964871516177481748) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 105559827677191) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 864791190724673590) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672326) (lf 16442900502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522841) (lf 8191246169420499304480) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 122059750096976) (lf 4630814725)) (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 76974940848136) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 837753102634795032) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 7527082324569524437036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595131529) (lf 981896877409255500) (lf 128106595131529) (lf 128106595131529)) (node (lf 630829) (lf 6125012663782550487052) (lf 630829) (lf 630829))) (node (node (lf 117108257235077) (lf 864791188308672523) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 102266661453876) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632502259728) (lf 1103463281693196296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563509310) (lf 127553281785876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12684894357) (lf 1117002667811340360) (lf 12684894357) (lf 12684894357)) (node (lf 1548475) (lf 8486421108292781178934) (lf 1548475) (lf 1548475)) (node (lf 52232909840411) (lf 1103475378200330276) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 130852890460196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 94568200896536) (lf 11611185315) (lf 11611185315)) (node (lf 918844288368394372) (lf 1008911876358930496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616103) (lf 7674539163777948139528) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 83571944439832) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 7084387488397454164012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198019) (lf 136353669906516) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 6272640659568023879692) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 12214919222) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 116554944118791) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 123157516910646) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034767) (lf 1103496269055787046) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 108863060230186) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3506497) (lf 114361960628286) (lf 548875)) (node (lf 53330676293649) (lf 117656804900950) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575585) (lf 109963645616186) (lf 12953575585) (lf 12953575585)) (node (lf 1008928926708973774) (lf 16443228222) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 105563317338136) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 963880279876485192) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 104462731952136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 7896161321232462676012) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 123159932829786) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7674755338759085572108) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 12483354682) (lf 10268893333) (lf 10268893333)) (node (lf 12953510041) (lf 7822257256844736544822) (lf 12953510041) (lf 12953510041)) (node (lf 1531270608053633044) (lf 1103496267847827476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 127553684439066) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3195211) (lf 8560289157077627813956) (lf 1335443)) (node (lf 123708011454609) (lf 1117015861950873696) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 123157785346106) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 1103509465611436106) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13758472325) (lf 3539327) (lf 13758472325) (lf 13758472325)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 13422805064) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 8191291192222633558024) (lf 16712016073) (lf 16712016073))) (node (node (lf 29138736029701) (lf 98965107015732) (lf 29138736029701) (lf 29138736029701)) (node (lf 106114751766673) (lf 126455380754476) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 15033417824) (lf 16040714443) (lf 16040714443)) (node (lf 25233924200) (lf 7305631310497920057364) (lf 25233924200) (lf 25233924200))) (node (node (lf 14698111123) (lf 1116998269764829248) (lf 14698111123) (lf 14698111123)) (node (lf 1414164371814563866) (lf 864791192469504054) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122609976631447) (lf 1103503964831989786) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277083) (lf 130852622024736) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 127558247841886) (lf 13221568645)) (node (lf 15235113123) (lf 16644104312) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904130) (lf 918839883811356736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731139264581) (lf 81372987424776) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1433735) (lf 963853892201398296) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 9150395803058917769260) (lf 3288703019) (lf 3288703019)) (node (lf 8560226109437932765320) (lf 112158642569292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1648378493358686254) (lf 7453178237092054122508) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 117110136283269) (lf 918834384642424843) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 8486367063997741006900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556937) (lf 1103473177297993736) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303889002688) (lf 7305631311597431685142) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103364831690900) (lf 981896874993221643) (lf 103364831690900) (lf 103364831690900)) (node (lf 1548469) (lf 116560447045686) (lf 1548469) (lf 1548469)) (node (lf 1558295504352788506) (lf 1103490771363348516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 8560145025396877279270) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 11611185285) (lf 8486313005409049673752) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 12885721152) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 819749699509993516) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 837764095402262572) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 981902373222563926) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 100064618856502) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579116744491030) (lf 117659824472116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839151123) (lf 1103490769752735756) (lf 5839151123) (lf 5839151123)) (node (lf 3383707) (lf 108861718052886) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 1116992771199893558) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701855) (lf 1103512761730449446) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 107763951239216) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 130854635290686) (lf 1106053)) (node (lf 10805829785) (lf 119853479051275) (lf 10805829785) (lf 10805829785)) (node (lf 12953559201) (lf 8043699252721969889338) (lf 12953559201) (lf 12953559201)) (node (lf 1008928926440472734) (lf 1103490773510832196) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 1368229) (lf 918817893578801176) (lf 1368229) (lf 1368229)) (node (lf 8486466154191170060422) (lf 9150566955237920948296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 7674728314962298044424) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 837768495797583924) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8043744281021662281772) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 14630551642) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 102263642112058) (lf 10805780629) (lf 10805780629)) (node (lf 16711606425) (lf 8486340043499488362550) (lf 16711606425) (lf 16711606425)) (node (lf 134154714497220) (lf 1103512760522489876) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162391) (lf 91270202834976) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3178833) (lf 122059079008326) (lf 872488965)) (node (lf 2885984291) (lf 126452897726564) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 102263037919290) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564843680) (lf 16443490398) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 139271) (lf 102263641554955) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 10201366552) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077023240) (lf 116561923440716) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15235375275) (lf 130851011411976) (lf 15235375275) (lf 15235375275))) (node (node (lf 10268876947) (lf 12080021515) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 7084369478396991160372) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 16643981412) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284712) (lf 91269397528596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618172539877081226) (lf 963880280480464968) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553951430) (lf 1103478676466827296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277089) (lf 7010555471708161441828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 1032203) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853827) (lf 116561118134336) (lf 117111478853827) (lf 117111478853827)) (node (lf 55531981545509) (lf 6493929528659879837704) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 1008889888475185176) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 7527091331768779194412) (lf 3288703013) (lf 3288703013)) (node (lf 1663051) (lf 963886875201421396) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 7010483400919983849484) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47830433718291) (lf 981884783385329718) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856916) (lf 7527172400960118521908) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322191048) (lf 1103490769484300296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 13691314252) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 963870382527004726) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 1103509463061299236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 8191246172719034187814) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1035933475868033088) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 8191075019440519381000) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879456909) (lf 918828887084204043) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7527136367765052981292) (lf 3154468903) (lf 3154468903)) (node (lf 5167996997) (lf 123159664394326) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 8560054939110678544396) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 900822189115768890) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503480342) (lf 981883683269722164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916739) (lf 1103509461450686476) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 122055857782806) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 116557293273172) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 136351656640566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451359) (lf 1103503965905731626) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359035) (lf 127555160834096) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8560181070686570725444) (lf 1597573)) (node (lf 10805780625) (lf 1117012563415990362) (lf 10805780625) (lf 10805780625)) (node (lf 17248559265) (lf 918836587021303866) (lf 17248559265) (lf 17248559265)) (node (lf 193520556818512) (lf 1103496271203270726) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450149) (lf 116558433779736) (lf 1450149) (lf 1450149)) (node (lf 44535120453701) (lf 1008916276150272072) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 7674737322161552801800) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013723795) (lf 900818890580885556) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 119858310889516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731143) (lf 14630764634) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 8781650055176219508748) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 963875879145439243) (lf 1269787) (lf 1269787)) (node (lf 1581209) (lf 7527136373262611120182) (lf 1581209) (lf 1581209)) (node (lf 1761367) (lf 1103486372377247766) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 104464342564896) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8781650087062056714310) (lf 1409392645)) (node (lf 6644097059) (lf 1138788) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 12483280954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 1103512765488545886) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187975) (lf 1105931) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107132035271) (lf 8265105227498765598796) (lf 128107132035271) (lf 128107132035271)) (node (lf 15168258218) (lf 7453160222693544607756) (lf 15168258218) (lf 15168258218))) (node (node (lf 117110136283283) (lf 98964502642699) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 819754096684089396) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632502292552) (lf 15436071014) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17181868220) (lf 107762072190996) (lf 17181868220) (lf 17181868220))) (node (node (lf 10403094669) (lf 13422362631) (lf 10403094669) (lf 10403094669)) (node (lf 846779546229620890) (lf 7896125297933001785398) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108007568553853078) (lf 16442982432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 10773132750418740527108) (lf 7822194189957278826520) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 117660629778496) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 7674521149379438624776) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731789) (lf 1035911486239457304) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 819749696892747820) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 14227898452) (lf 13893214411) (lf 13893214411)) (node (lf 811091) (lf 7010501415318493364236) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 100064618643510) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170901) (lf 7896125296833490157620) (lf 12148170901) (lf 12148170901)) (node (lf 1008921229322158224) (lf 1103503963624030216) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293443) (lf 7231979443291280621590) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 963886877550231636) (lf 6375612447) (lf 6375612447)) (node (lf 69823216672815) (lf 963870384271835190) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489179290) (lf 1103486373450989606) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 8560289140584953397286) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144907794593103878) (lf 819738703521300504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 112163608428616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 91268592222216) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879587985) (lf 963864884028997643) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 864785694911365164) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 1117010363385938006) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 7305766414088694906892) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 954865381221548043) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292311) (lf 1035926877187637300) (lf 12819292311) (lf 12819292311)) (node (lf 14430134419) (lf 1103472078591655956) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1008923973335646294) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 7527136375461634375738) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 1103496269726875696) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522875) (lf 107764890763326) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4706059850aa37f00dc05151bd8eea1f428dcc50f00c210ac8dc51bb80c246e6253847c906f20dc2a151b78efa027a3adc75b01751e463c880baa36b1d041f2478781761e1c44f877100f146ce030817f02c1422630e9088a3631e1c05d51a3a23a09fa451d1a30175222645188890dc9461e04f91870f9146a603091a8a35f1dd43ee51ad82fe46ae072807d80c201f28d4c03b00e9469e0bf80e505e2449a8d2c61d1401452e1ff8320a24f01848a5885d0f9209f40088007224d452e03087790f3e452a8d1c78d100321fc40051a18f361eb2894c015017644a43aa47d590ba1f521f1c1e3011e0f8a40cc88f1031467e12082e8904b201c41243e387c60684401885d0f611df63be80ba8f131e2405d512b875202ec89581a0a11302ec2a390890f0d46768c28406a2c7458c108519b80c2037404f807723331dd43c05197821e057a158c3a9056146562b585e50b95464e2f28d28a32307dc18383f6a31f0244158518d87ae10028c5c8a90ff3228c3fc47d390fe1f4a8c4c7d5230f21743c25185912a20323b0c76110791d7e42e875ea307159c888476b8ed621122b0c5610c414606382872aa2ff22a4429c8a310a543a625f855a8fef43a43fb4895912e22523c7c78f017545f64268869115921064518840a2f705ec1ab50a786720d5a3e6c7cd214e0c728bcc40121e743cc3fb5177a2060d528bac70f0bd61d1a8b9c33906a945c644e9062a2df1fac409916d913a1cb28b5c33b07ba0eb2452c8a7114a441a8b4c339075a1fdc45388910e55459e29480d8a2cb14d430a47cf856602ec89487ce8f8b223c3e251638f6a1dd64478774a2af01948ab516180c602ec89f8164a2bf229c3fb515d81aa0fea8adc35522b3440c39547db8f9e1f6c18f4195809a06528abc03900e94556882872a8eff22843bf5119a2320c7a8a7c09100ca08ec8a782b30f8622843e7513b80ca453a3bec787113e1df23e0c0e105aa0c7a3b2c04b009a074a3b0c0bb0eca1e423a9c7c10f921d4c3b08771104644ea3c5c78b017544ee89d8078903f223c40f51538f92217441151518a5a18628a7c23b04fd4536087913ca29701d4002815ea293027c18e91478efe1f6e45087daa28b026c8a1c52301b1450689f80baa27b44f405d479b911e1e6a89fc79b111e1e2a89ec78d213e057a3efc7610fbd44ee004847c8f2f227c3cb475780c61d5a89cc063007603940bf913780ea445e05d91170ee144d643f87aea26712e42335131903a1eca891d1230f8144be0f0815ea25b227c3e047ab91421eaa40ec89f103944ae3d5912991421e22419c7af10fe20ca890c7b304251d6e890878e8eaf043c05d87870f121e2c3a987570eb61ecc3d5879b0426068c2f281608f8f04540b7479d8f3a21fc3e3512782be01d4892c7972247227c3b8479591421e52890c27d223f1d843e4511d8f9202ec3b0878e836f025c0db511b847609f20dbc11d036d446605d87d9222f227c3c35115a0d21ca286ec097036d41b6382906c87eb14c431843f387ea034c1f947f58dfe116c2cb476d8eda1fd2125d0dd0fed0926124824b0df5430e1e590c2a2271bf43548736a2231634887c8450e5a1dae3b5889aa21b43bc3b7c76f1149442e054850aa213211419c876b0fd20d5a883c7050e8d434686887f6a20b0d5c881c8930fc7228c3f1510191261cb23b3c8950ece2034200484990921dbe3b788910e5943fe18b8400a1fb1c4c23b85a6a1f704a41ab50f98dc60d5a87bc7050e5943d684c8034a1e71dbc40448658c42159443288430b1943c6433876b101e100a875c6fd0ae643aa877c7110e8d43b61068402a1d705342cc50e98ede202420150e790121fb645387eca1cb21044518862a1c715ac2e550e18dfe15cc0a285988fcb1f9420187671019437e45290dd914e1f8286dc33706ad436604384d2a1af056c1b9488b91161b92421c89710851e963b587a4a1ab215c43487fca1a720fc428c8a710a143464538890a19f08a431c50cd8ece1fc41b950cb907e43264538848a18f225c3f250c58152089c0e850c3844a02a40e850c18e2e42fe0ad85a8a17b1ba483a50bb861a0b1a85cc6ef0dd21d2439b50b789ca141285ac61f0ac3225444b88648aaf155c0628560a1671c441ec8370a16315942c54243848609041df45bf886a16fa857cccb215b334c34d8cd0a1573ab42528ea0a153001c00082f104fe0c7c3e090a7913e1f62852c3c5077d428e1e4873ea14301bc24a871f0925065603480fb032a022284fc87f0f3942760f98614a137032c0688034a133090c12286faa12f01bc2958492a12b1c6c307509380de1cdc38c871b0935424629a80d8a11f17a4311508d8a4e157a845c0ff0665422644f8836a10f0c2436b45bf813614ac27645b98b7e1bc42dc50858c5e1cfa841c6290e7d42062dd85b90e3e184a83ec09b085e41f2309c52500de12e421684948c1f184c06a860ea0f7149483d507f80d203f42628088a0fb13f429184eca0f713042af507987a21cfa83bc6eb20eb0f2c39f4247848e0b1a436c8a310d941ce08d8125039d41c62a6855501b141be38286930d2e1a64364906d8e5641ae3a290699122419e45388a4a0cb1c2439650638e161cb2830c5770af200d282fc6dd06a9417619d83d50755416e123830b052541662f290578ad6172282ac4770965) (ReplayFast.packedGroup 6 0x4ad605981b103a54ace2b9859aa5631d3431852af866e0f641b952ad8ae61662955c7fb218e429a954c2bd21494a9e2f185dca54b0f4c1dd52a389ca176a950c8630c3d4a7e391816b0b754a760d885dc8b9b17a42e6529b810e135294cc6e307614a5e18683f6a52b083431352938296166a948c2030a6e189a947c5750bb54a361e2873ea51746142015289844e086c06c5287829a0d92942c1450b314a0e15e86baa5030af41dc527f86720ec293ed19510aa49ee44a872ca4f305342cc48238ace173a006c0651046207c88f878b001a09fa8e5d0c30796472a93bc42b095249d623e9273a3a201e28eac1f302024752938c03d01ce12bc03c526f8c861ae2021c0e109f2010c051526d9fe249ae2518feea4d33c5c3378f06a4cf182c932c57b0bb5498e0c7816ea4c30ffc0ee9162a4bf0e4c0bb525d83ce0dac0af525b8af618042ed47db859608dc3ed475b811e019417e81e30eb549660f88230a4af072439f51e9807601e2895c64b23d11a0e34186870df5108621c84370df50be604882f92255106621084190e7d49562928494a4a715cc2cb5251846a46a4891827ca49f14c424d524d80d607ec06c524b8c5608c2924c4150e7d491e8cc80a0a48b07f40b7524386120cca91ec3f707f20f1c91e51dd80d64772920c0dd006e01d291fc36707f148f61a283bea4770f44175523987d60362848c1ff2121468e11b82b32346098291bc6d7246b190c35f52338ae61fd2918c42508f548be08a8176a45b46ec234522b84fe004c23e52298a6a47e2848c3152121489e3218692a44b14c4249522386720eaa910c36707e1487e2928492a43b0d543f1880b0801486e3ce8282a43305843aed09f0eb9485e06180c107ed4856101819ca427104439f52118066119a907c7770f6e084a41bc82d106d48360178274a24320b4890520b83fe46c28d0c1612342068a904c6bf0c9609d2903c42d0935481684c8274a4071dd403c52018a6647fe2168494a3fb1c0437e83a4a3f71d8c3f051f9862a1b5a8fbc525093547d60fd91f3822a05ba3edc2ef0fb60aca8f8c42d097611a28f7c77500e9476607c85030169470e2168468a37b46f403c51bf9022100a8ddc43308621bea8d9c075224a44ba8d8c31507f1469e3f687e0a3471ef43e8519b90ce187a8b4c2f12127038402082d52125454e0808558a29f159c223858aa2971dfc04f5149871a08c289cd0850abd446e8a9847c82cb07ac0b2475783ca1d5a3e6c2ef0f99424e0469148914f023488d477d811a1df2451c0652345228638591688ea7019c3a9489f83b644e2158c0910561225e179914a911f0bf48e1488d811a466a445c6fd2125221e03791d8910b076c8d9488383b6469a440c511237521fe04691be90fb0bdc8a7407980c201e203ac06100e901ee030807a80ef018403b41a1811e068213ec06504f9028e04680a2814b023405242b381220aca0d1c08f0345069604781a488fb019c23e409f811a027a26dc09309b511ee033847a8903019c240447f80ce11fa141c06505050a06032828082c3018c0b0416380c6058a0afc06302bd136604984d881430234050487b8dfa228a43cc8971115212e44b884a9053225c41447f1912e1fc23acc88f0eb121a644788788f7b223c3de482d913e46c23a8c89f0ea1204e44f882c9023204c40847ff90261ffa3f5c8130fd51e9e40987a681e321a4078486790d2219a42bc86910ad2136434884c908b21a44224049910a0122439c88510e520ae442882a90df22144374763914e1d8a438c8a710e1201e403888290bf201c43e485d900e217a41ec8071079206e403881a90b72174440481790ba21ea3dfc85d0f7d1eee43f885a8f6f21fc3db475591421d523c9c8a1102d1da645087ba8dcb22343724763910e1b92078c79301e101263b48048802b1d8c00a475d8eba00523acc75900291d563aa80148ea31d4400a516381ca01848b1512f821e018c89751db83b2476a8f6c719222542ee04c90baa0f703f483d44ed813613b205ac09501690d963808364852701b414942c781320b1a123c099048d1cde37e87368b331bfc2cc449580de12520b7c06b02dd05d6035817482ef01ac0bb408980d202220b9c06b02e505c603581708b3b1bfc2ce45978dfe165a2cdc6ff0b35125e0378496893301bc24c449380de124a84bc435212d416e036905a8f9b1f3415951eb80d607bc0c8816ea2c7458c03a47c783de01ac0c587c6a3b7023c8ed51e98c9200d28f3c5030ab5455e0739156a32f107c39f48a38e361cda3cfc2f301d60ffc18e45f583c601941b5919682cb228c8b081650bea1e7c40183e4914717cc2f888a307c9126e037849aa3cb185430b87d38af617823d7c7d30f5d461e080855a900721744014b178bd62c5a41ac80710691ea644f87a8a2370bc4070911b059a461a3e4c08d01c20b54020809e8ebf00543af87c8a3c700c423551e1812e07e48eb51df822e00d28eec1ef01b141fe24685bc8f1b013c83f427f80ca09fa05dc78d0175476e08581a0a3b3040c29280d8a3af040c8eac52701b11df63be80a286530ca406c51d387fe08428e8c81d0ee1473e0c88386905f228441751cd81320c0c06c51cb81b202540e8513f817644fc0b051c980da0c1406c51c383c6023c8e151c78a4e18628e2c36b224d470e087836b22c1)) (q (ReplayFast.packedGroup 6 0x4f0638d93c29d6f01bc0348eb70cde3a828d7d1af063d412e066806f00d63dd4819836b0cde403c8d8904aa07f40fc9e0503d81a20334037806b0c2e40f430a53c987a60e1a9e3cf551cf605fc7c953c580da01ac0348e7f1eae05fc7cb53c380de01ac2b985bca7830e840368fdb00d63ddc9df80cf019a02fc1d182311f5605fc1ca88c506d60fe480953bf80d23aca9dec20d1f55414e06880bf0abe411a81fc0d1019a01bc03586170c2a1c6c81ec57b0b793f8606680bf079608c27efd03d1fbe3f5c3328fe0a07b414c81e8667207d414e334866f20a54eee037806d0e32489a8cdc747233622b29dcc3d921de4ede20093b5902222ba96fc3d125bd4ece0d881cea7631f8c1ab53af862e0ab27a7c6691e9d4eb61e7873ea757034405f855ea19715949d490cb21814ea609892d8a74f0bc445147538ea609fa9d2d0e708054e8e37a86f904a14e8611a939f85fe09fa9cec59702a14e6e23e80b904fd480e2a0920310754e6602580f30111462629984948fab190c36047b18da6190c34647838a020ea621784ec8563175486e41a187520b3415881a1000a00448c442b18f6244d43ea87830562001c04f51b583d60c048da518985de46229cbc06303d21e3a9cac40f082e0ee221ec43d0df54e4e05f80bd085e016401a418b831605c29c8c5d70b7d4e3e02c84d308cd137626e9266a3430784087817b23414e36106928b0e5d4e2e318837720e108be11785530c6d4e260808634a70f0f440e881d5022e4372668ccd10d8634ca9c2d2890c6d193e3f087eb0ec622743278728845b01ac034822d03394e0e1e0873ea70315cc39186faa1471d3485151f789a247dc26a537f8aee119a9bec86f06ad4dee39185baa6a71b6c36e9352a6f307c497c537789ca14229bac4df0a0d4dce1a1813f06c94dc62f485c8a6df0f4405982e8a3c7006c8f1536d87b2100a91ac09b013248d2475c8eb13254dae86485a891d723ac52993658e960f2c37e873ea6c3026c04b85dea67b032c05e809b012a4cf29a3c54f0c71240e04d8095005a00649b246e58dca21142c548eba68e23aa47dc6c90e8923be04386ad091a1342475c8ef11d623ec38583cb1206025404b872d112621049b0858c91d723bc04a80970796074c094814d20c623ac9b4c8930fc6429a9b3c13126c5240e04d80970ac6159c2f08902a6cb1424283854f08d14d8e8b7835690df21bc3f3535b8796025404b935aa0ff1c7c83f53618252074a9afc3dd20d93bee16882cb1df54d7644987e322e53ede76f82cd1f6d4d6e11481d0a6b3159c2c653578136025c9a550d78e2e435a9aac6ff0e7d4d4e2c6935186ae4d3e3f58846a69b025404c82e8a69715d42f05349812a026417546778cee1bea9a1c3cd26854d1e3628a3ea4ef145c93b534586560ba29a1c26d05d54d063859340a19b4334455533fa67e0dca9a0c3730e5a4cfe3b6889ca67b157c283533b8bd2172a3e9c09b012e1f4a03bc03700ee466443f5339812a025c11181d0a66f025404b81d0a66b1b2435e5333812a025c0e9533190f222aa997c69909a14cb602a80b4a6571ce4994c24d049e1bea993c85310c61882992c3d125854c8e30b80c10ab94c8603282350ea14c7e049851910594c6e17e81eb0f15390e07080eb1c854c5611a825ea61f03dc17080b4a6171c343a2530581fe4c060f880d8a5e303fc977c1f301b1458618182dd08f309041634283821e078403187890f1645843aa87c508f20a0a188d301260a4c2c97781f107e60e9497883cf07a6080c1fc80c9019e0c4418683bf037206b41b2827104d209b401a930f26224c5469f931b1a664c763508ca8a637460444e8811080631d298ad31326294c6659993178d8a34e298ac7070e5622744089315080631ba98ac6c508062bea989c69f0d36328a988cd370d8a2cc2987c71f0c8a1a3a452c8a5112116ce8288fdd0cde40e221cc57d0b6610e437d52efa60a4c041d292f103e20f3c11883f3262218ac1fc80c9019e0c341df81b9035a0d94977827104d24c3c269531183e20fcc98880d707f14c461bb83cf03e24c2497c80c9077e06e40d6836523d609c413485b9261f121401a437780d60dda986c57b253949e62b99278a61707c48d85309a5f2036404b83bea60f1c2c3945305a6020e9497881f1079e0fcc151836503724b2c1df5303a516418a980c1f104621bf43a483f325ff0f1c39f52ef85420d9497752fda2fe172a1bbc06f0b710dbe1b786dd06ed462616691888faf201c3eb518f80ae05428c4c09f2312463a97dc7490e7d4be604c830d01b14bde18383f8a5eb048c86e514b80ea452c3b9513f80c644fa979c05b00694bc619f83f2a5df0e9438d874905561cda976c32f079202ac17452eb85de08dc16582b2a5d3147c332847ca5cf07d408e8176a58b14ac962514183b645040b152e583ee0edc18683f0a5c70edc85d52e1a18e2032886c3dd22194b7e05981d4a5bb14d484352dba0ce1d0a96cc5650b19210e2b28842a5af17ac8ba92d58c424b4e43388ac908745d42c6884311554b463829182a59f15ec2ee52cd8aea1fd2965c30d07f14b262ba8596a58f03e42ae52c5886a1252236c0b305d9118e231801f08d94b0e07c80b4a58317a431052bf8aea166292dc4e524b54af619f83bea57717cc2e852b98aea166a95bc3d7075d) (q (ReplayFast.packedGroup 6 0x22e49e7862b1f4a05fc072806d1faa14dc22082a309663efc413803b046a46a43f187730ed20aa47f8888321b60b5c12f53cf80de40da45fc06f117e401c9d78629206d4ebe037940f05523fc2803c4a709523fd431493ff20913fd682782a91fe922fe24e80d1017e01b4035805f01ce22fc25384a30952401c7d4902b208e3ddc82782a30c5e156c7e18fab09de140c01d81db27f63c6a7d4c74d019e0334035862d0c523ea47ba888306ce0dac1fc900ea00f3f6c3148fd8917f504445f806f206e3efc31482a3281d22fe88e806f200e4ebc17888bf113d4476037806b1edd401e3a6911d279e401c4d553cf80de4ebe81b862d1f49401e3a680cf019a01bc03583ff200e0fe41b388831edd401e8018629200d44763a4874d00de12c49e785150c5a29544d58a4f1f4a0ffc83648b98ce24f6c0378069275e3a84037806921564efc6ae8ead1d6a14441518e7b22de01b40348e7f046a3ad40358e61019e033402f874d0c5a0aa473a8e8703b603b417888b91d1e0fe41b3827d0f8a22fc3c548b985e2076c02f836b07fe09f445c911ca80722948c0516fa2de18e29d7c49d01a202fc9d7855aa7831274a0353af8ce24f6c9df862b00de01b4035806900be13bc9d793c127ee3a847308e7f1cea39ec74c81db008e128475a82a91d0e03ac84193fb0396391a9fdc2f1046a0b543be80a308ea1e043e2827ea7ef01a46ae53c180d235741b18017004a500c84153af8ce24f6c9df849d25b6420c1b093af002e0094a0153af8ce24efc24e92db27ee420c06780bf275e4f041e88332a78301a474353afa78201b403493aea7ef0f2c84153cd8e164f0e8ac90daa7834f6c24e92db0ce24efc27e9083019a070406893ef0b2a178430c93c327821ac296dc027002e1bfc234516f838e1cfa829c023002e1c0437f8150945306c41a283ba944f231c4f2d16f214d235e90791a88ce3235c9f9849d01a203344f28a27094e12a43388a292786185c8294671893a01b433893ab1fb1289e513849d01a202fc03780691d6a157c8554a2793ca235c9f980d1019a01b403486991d6639fc3388a292786185a338d03f145e19c4337872911224b6c51849e591ae127406880bf00d24f344f28e99093e4fda4f2d3f3207e28bc4f28069279a12740378441275642ac51353cda7e640fc51788d7094612a44f28a27a81a1cba46bd3f3207e28bc45e93db019a01bc035806927f6504451386a120723a847b782a301d23efc1548ff105e2505c7d293cd03b6220c44f88d7238a0d9c28a839f200a46c481d5417819a02fc0378197046207141fe91691e11505644994138fc6436aa08c06f00da3f52a07d033096240e2a06c8931082164a9edc06f27b63d02a05c50303994f6ea02849d27b64eaca04c4a71e854f6e24e94050946129c9ed8f4501a2033479f93ef257e1862a03c0d1017e156a9edcf45255a18049ed8f42a7eb449444253dba7ea009c00b86290c563cfc232850327b6073211fc23f047a1d8aa02c0691c9d4fe6034806b24294fce30d820727e64fe274bc4a11d2d500e1e88274a7f3127406880bf00d24fde2af8eac8f131bd437785bc82ab1c049d6411185e2017c3c4878f274e1d5488f86710cda0444089827d0ec60554448872911c94fce9fc8699040e4fcc9fb540185fa47129ffc2a91fe5412e13f836720954fde9fc93f7040e127481f80d1017e01b42af8fd905463f0401d823505523fcc07382f127fa239403a9251073e0e4c3b8904b225a09fa9fec06d1fb20bc40358f75019a02fc0bc817f1f5208c40e283fd21263c629fdc49d27f54f0e38f93c2a7f7034405f806f27f54fe6103849d01a202fc03793f927f7157c81953f98952081c24e80d1017e157c82446958fc60d6a348c6950dde1a429fbc207093a4eac7a153f5804e005c37f84691b114fce85a872ea7e312749d553ef804e005c234509d8e5e14e63b590b0840f081c06880cd0c2e4f3a103ce57095a081c24e853902f24f3406680bf1fc208c420f935521394fb60be8f6ea7d701bc7a053e982fe3c9284ec06f004e005c9f445399cae12b4103849d00de009c00b853911c242749f4c46920394276068806b00d24f3c0ce92bf21394f9e3828742a283139435c45399cae12b410385390a7a1274470806f004e005c0cb901d1f4a11a4037806d1faa01ac7b7859f019e03349e1872322820e7c9f1c3f92009395e1038e5580d201bc7504207a7c640fc52784a50e5e227440884a70a7214f410388bf00da01ac034805f1cc239fc51d839f07360aa41518393135624d47438e7b12ce096c178836b2232076c2014207a7c640fc52784a50e5e226c3d288bf094e14e429e849d019a02fc036806911c2081c73f86b105520a8c3318e871cf60bc411a88a303ce076c7478e751ca7103c118420780da01ac0348e55030e081c35882a90546198c72b8e5327cb08d49d353e3894a129c0348eb4a7c3158439753df87ae441a9eec42b09b14f6e066802325fe43729ecc0cf019a10241fc514180be0dac17e88b522814f5e3f18354a6d34da439753d582f618829d9c6af138149d6009800724e9392e1e393b28f2711443c987729c93392c24f8e4882ab05640aa9128a7a7056c7bb53d18262164a9e7c06f00d23acc2539036a79b01bc03584a71ede05fc7d253cb8d5e134a90ec3372439) (ReplayFast.packedGroup 6 0x3a1417b823b05f20a0c9108e8e882b01a46ae8fc51d524eac315908506ee3acc2d281bd082a39a27a4c36b12a9395606880bf23cd081e0f485a502c106961038e5500de3ec47f8849d034a044472a8039004e005c88e817d021250448ab87730f2a3d242345117804e005c7a484649f8b009c00b84fd20fa4afc2324fb985aa08d417890931f720ff43c087bd0f8a4c5413e835106ce0e927dcc2d5013d06961038e55022201bc0d291168be3112c80e41a5a7e218ac0378e211f723ec4037849d019e0334036806b00be49b40738e211ede3f540be810922ae0bc43b887970f52497480293ab210a18ac0de90371f120794047912f105a05841b385f107e20e9c0d24fb19f8a0aa47d8501fa03e12b42579034a03f406c258901ea22f407425690329f8b0aa4037849d281e445c1e88fc4a22f034405f91389f8b106c06780bf06653ec624e806f25b63894771c4af1c2d081e103806f1f4939c60f39400840f01bc0358e71040e076c7b7420780de40cc72a81110302039401c82071dc53d262c38134840f186c1034e9783b6458a739d15705e2445a424c7091092169a1d9c0cf019a0ecc1f84e71819e0334037806b1ce2076c0ec81dd1e923d84739840907660fda739ce7103b601ac03781df1ee2368484193f09ce3127406880bf0abe3954088818101ca00e473891ef0f6939c630d8e55022206040728212840f187410340a181be0282737c3771419397e7378e73093e39c2729c49f1cbd235e2528e96917f0dac44140a385aa028a45ec8410b1d1d8620e92488a8b1d842a248b9846a09f244fc76b0e5d11c60668023078e437220ac5df0b8e27ea0d0c6f90de61702088c1a10bc60ddc036806b00d222e420a88d70222395428e86711d0e3ab47308e7f01de0bc42d288bb05464e5c73d911f046a09f41b3836b1d1e11c48b7863088e3033405f88bf032e394a088c11100de503ca0885e300d640cc7f88f6f01d2144c17881e905463efc01d8471282e3e9430e88bd113d11c6037805f0c660714784808d05aa46da088c5e306ee01b4035851d042a12a42538fd91eea3fcc15181e90b4a039c0028fc1117605e4039823527fa4e9c31884710e6a044220ac8b90342178c24e80d1017e01ac02f8fc527e2449c25184a9082a471489d8f251eba3dac7bc8fb101ce0a8c8428f550ab63d4401d84ef0a06077c9fd8ec0a277068489385a50bc644ea8e2c5e306ee01b403590531ead449e037806d1faa01bc0358f6f117201bc7f881a11f8a4fc42f1806f224e05fc7a08e211f4a3ec4842512785e23f1407381a103d24fc42f19127238a0d9c0378f411c4240147d8873f22df033c066874d07f1001628e805f03d2169445d80e705e220b489f8771000a01d289dc37714113f16037806922763a827d8c73b1f613ee63a6873f082e18d245cc0691172393c45c93eb09520aa47a348d780de5014a048f409173068446b88b90e76178c24e80d1017e157c7d8c1c70c69235e46b88b88ce3085433848d78342235c20e849d01a2033c05f806b0552157c2ad829f066618bc27782c91f7244ec7ad84a90a063eb47bc8fc51f623c7289dc1a10bc60ddc03580691cc2414e2d28a089f7302fc24e80d10ab601bc0348ea109de01bc0358f930a063efc7d28f6f1e123ec6072817f007646a48cc80a29f274074257903891af178c24e80d1017e01bc39f905325b6065c9fb86350abe235a7adc4a3095240b246bc8d7094e128c81248d79c3e12b470b48bf8bc60ddc03580691cea3ab4730861d0b4a27fa45cc317055219c410a93ae8ce301bc03490ab1d69085625384a92091068633888b9042a068424e84a3082a22fc06780bf0e7e0f441e58332916703940bf81db1dc5209e154902c834322e410a93db0ce222fc41381a1038e18e20d0d3db0ce222e410a8827094601b403581c703423e8c7b58fd324d603940bf81db11060bc48e2836727b23ffa453c23b114506869ed86711172085441381c7095201b403581a11f5a3f747bc8ff701ca05fc0ed888305e247141b393d9202906869ed86711172085441381c700d622cc7a88f5d01ca0a8c7aa803b07a20f1c03581cb1d8201b47ab82f1019e033402f802503820b1c7a58f5b03b2229c0d083671ec60f2c1f848b3a7b622e40e393f311663e6c15180e502fe076c46b8fb891674f6c45c81c727e601b407388b31f2e4f1415181db11ae3ec2771d20f00e922ce45c8215278213bc27e88b30a060b247718f9301263c42459c8b9042a4f6c0e588b30d8a28ea459c49d01a202fc459855b1dc70bc427784fd1f263b6c78882a30a2e227c7714f9385e2039c02f803701461e043ba87c500ea05fc1518f93046a4fec0ac827c904f12742518415117e1cfa20ad2db1c3508569ed8671117222fc10a806f1c4245ba10ac67111724f3c45f80cd00de01b4035862b1ede3f547d28e2101ca05fc0ed821520721cfc20a8ff105e2220c8e28367200a10248d886912076199c523441580de105414f8fbf007601bc0368fd5019e02fc03a87710ee644b43b48333046a0b2416f82611fce1a74259c2f72275085645c806b00de3dbc33893cf0c563e940bf80e527e612cc80e803d00ea01ac0378f6f0c563e940ed817f01ca01b47ea80cf019a1ddc3db821507fa0aa47f8888307fe0d9c9f144b38d3201ac0378f6f0ce2)))) (q (q (ReplayFast.packedGroup 6 0x39ce1e392b4912f03ac44b488d806e22321d9c1f90765028601f80a0831707bc0c54e4381ce390a734c3d921dd21fe06e887e91fb0cfc47e42b183f20ac2123c30b048d395e02982749cab28bc4c547538cde1d4a6a0c1b10bbd32860d885dd0df20efa517c08f012249fa50cc53513ff0c3c06c49ed8e12443c9d4495b836219c247ec3c30771233607387528623103c18848bb85961e7a3a9d2750ea522d60ff861491631c4c384870f1a8121ae3918721092d2176253901e842b0854855483f9d6a085610a940e904f32949898ca088e300dc23842b1824a0ac20b1c79d02c51e5e11a82fd04f91dbe15d82ea8ce315d42ee462d8df646ec312c647006917fe38291150e851206216921e88e719ec8c4447181ba452a20bc1250bb243721d9c52d0bae18520d2c64909c61ae20b2c11506f6498a088c2bd05c9038e3638542800b19bc9cf400380d612740d2800302ca129c7ba93ab00d601b400181a5022205947ab849d00d2129c7ba84a31ed612a47bc82a91eba395476080dd1b4e00e409480051eee18ac841819d1ea20a8c0c092611eaa0f2c0718f631f720e541d94005893a01ac0b284a31ed6129c7ba8e550252178c002863503cb1cec0ea4005893a059403584a71eea128c7b58da70bc60ddc0368f5709523de41548f5d1caa3b0406e81291f8a3dcc01c908505463d5416a800507a206f47dc88fd1e96177c35584770b8e2862002c06b00da05947ab84a91ef2128c7b582a31eaa08d42f18377093a129c7ba82a91eba0bc472a8ec101ba04a47e28f730856145c049803900be05e48ab8771105a00140f292bf08e23d2a0b2c06b00d23982002c05f225a09fc331847702ca22ec3a8839b025a001220ac6eb0dce17021edc5670b150cf63b78742845b170c308420783b603ac89f416593be11dc4f64005924e11dc499400382220694094806d0006129c0be8415000a19c47ec8165045a0aa47f980e722ae0bc43b8912d05463f0492882352095059620a81a50006129c002806d1fb219c4088817d02ca411c103863927fe01b47ec817d0212039c8ab82f10ee21e5c89682a324ba3f048079251046a103c8254207834a129c7d49006800b1054088800302fa06942518039021204a4036806b00d2017c002819d1162059410383db119e4ab430088cd11ce234c2b3858b107e21442e485cb0a2e10ac0f081610f321e843d58755104a12043868641047e1d8c7cb833d23b50f6e088800302fa0694034812900d600140ce88b10952128c036805f08e60f6c7e988271f4649ac07281db1ce50f6e0d2847308ee1054088800302fa01a4094806b000a0674458849d095201b402f8e5507b63b6c7d68f9701ba0aa47cd915705e21dc4896882d02ba0a021edc61b007222ca103c49d034a128c088812920563f1472a862482cb178c2d28377119d001620a849d034a000c088817d021204a43158377000a3f1472a8165119e16943124005882a18ac1bb8111000605f40d284a9094601b47e9902b104e00149354165822204a420a822d0c560ddc101861b093a0694001817d0952042402f8fc51caa18940f4851d0b4a081c20b88bb133a1e8442e872f0bfa17fc44e88110806101c1ec83db07ae039c0b24625834a12a4088803900da413c7ed8f1b20863fd4046842b22ae1dc499082a31f85105e2d281c8882b0444001817d034a105420b85e30b4a0ddc0e488ce882f069420a8417000604440be84a7021204a4036806b00d240fc472819d04061894435881127e219c47ec839f135e0aa47f991570ee21e5c92e8402882f28bc20b903e882b127406880bf0abe105220bc5e30b4a0ddc4ff44158222000c0d284a7094604a424e9025082e4fbc035806f0b7203440668414882f069400184a7094640940888129093a03440668027002e105c2d290470c224afc23444178222000c0be81a50952129c094806b00d227fc467872f033a226c10188670c4d105695f861483930e8c50640e382520732001c0e300d20444094806b00060674470400381c60694088849d00d210543388ead093e144474c88b5082e3ec40e4810900d2017c0af913d0f32023404980030f2a391c7548501222d0726034862d03c239a40de81c8882f01a40d284151d5a044408480e30a22105c0368e7f019e03341b3836b07f23a3a316c0cd00d2044408480e3034a10543388ead0a22414c7478417019e48fc0d284150ce201a475681110212038c28884171f62033405f862d046222d402f913d03d2395c1c9895a916b01b40348e7f05e222d27d8c0691f61414e034862d00da39fc02f82fd06d6079c89e8fb181de22d61548e868c5b02340478e47037639a220bc06d00d239fc02f841b081e3a1c74782f101de0dac0f3913d11620e3c45a441581c6069424e80d1017e157c034862b06ee3acc2d28223119d038e0348d5d034a044409480cd017e05e40bd8e7501c63a6424f8ead050608c4317862b0b3a0ddc75985a513be04c49d6892681c701a4088817b1cea05e46ae80cd017e038c1188fe1232d0be637886f9070d038e088806902f639d46ae80e30507107c20b873e81c712740d28069022204a40bd8e75082a3ab407181c9834a01a46ae873f0c5a0ddc8298eb281c7144403680691cfe042406780cd00be00940e481bd07a20f1c7238e69058e023401f80e303c2) (ReplayFast.packedGroup 6 0x1c7c37d86258c8a1892327c70b0c9d20563238814a7934324833856b0be616a43a38153279154160d883baaa0717cc95255018e1e056c734917da2fa16a2a7fc567254b224c448885320ce4a942e553d59126224444d88412192219c9ea48a58e0a229293dd17524f622aa9b5d36b112153f61e381b1261a183496554fb84d209c401a54f98e420a3c32294f7890e1a4aa7ac3370e2221e2a79c57d0c8a510aa78c5e9267645fc87754ef810e1342a76c27106c953ae07782f52231193e19b87630dca193c44883550cba1ca2880c70b22011eee226844b18fd17f605d87bb0bf94bf6387856b0be64bf43a354e98be63aa48bf8e689a272f841ec8d12a9cf02bc0ea54e5866e538e0988356a9c3067c0e752d5a5aa1d1a906c0572419537e9939058a9bb17a42f58cf0a9b7347c8ca8d08962f17a458b54d99cd2437ca0f4aa18bd217ac55054d78d5e1cdaa6ac44b07b5534e87694d1a5c20d5aa67c333055953360c78191039d532e22d945aa993007401781508c2314b430853818a924e029a5c1b12695531e2f28620a8bf15ac2f2945f23295316210849aa98716ec2de85310c294d460989350a983073c0e894bf80a20542a5ec131285d52ee0628616a0d741ac396527d8e1249f2a5cc0d50ab152de0908172a96b040411894b381aa1572a58c003138152be2be8485087d4f5696c93d50b5152b6a4994ab80aa074aa54c56b0bca4302a53c2970d254b2e1df92cb0775509e098942686330c6c18c80baa94b04c41ad54a38af6519aa50c5370bc6187aa4fc13126b1525e38f9496a93b1234269481585121a4a228c751102a1142a0ac48d2829526e19b8372a9331c84a4bc48d0d2552561068406a16b42d43965493839e074c07a80b4a677159c99d54918e221d123b5c76b0b1d523e13b948aa91b227c2c7548b866e1c2c1b850818f8e4202a44c52d0c2d232e00188ca8043025c010947ca90f51dc1dc548589261a42950c7050e161c1c5fa4b77a32a17949504b6996d22ddc2f28b7096d317ac2f48b68a9070a7c2115481878e51d41dd947f83e2073aa3ec3bb077a0264a3b547b812e02641de5479817a031c11893368c3b3e7c807861d202551de1a5834d006951d60e781d301ea08c2a39c50928e303e42af546f81ae1842a36c70526c551ae2f292a120b14536031914ca1f7158c37190faa8d31bc439b53b7a76e1d12a33c6930d1e51962998492a1f743ec2cd5463833e173a8cbc567232d518616b941e8c5b00d41a5862ca8bf215442590c0a8bb05bc2e0545b828a16729f8c5e927e151661ec9174a8af1c8432386fa99f317cc2f48cf8a8ab0834a255453815e118428554518a76187aa27c5f319e9513637b83b8a897158439654498aea165c95f9447885e511602c8466a8871c7c37d54418512191c128543f868a0fb41dc543d80b6015c2cd52a5a20e067c95247678ece1caaa1dc3f9077148761ec921ca84b0c5ca12543982621632a1bc44b0b1550d602d8468a2030cdc4449100a86704c493154318dce1ba4346542fa6a2164aa16c5eb0e8521c64388890a38b0cdc38a8762a1ff0f4c87f484d90ce2134422870f238950aea0f82d7080147162b285eb238949862b2926121b550a612d9177a2ee418aa13d351275150961018406a8471c7c24685b6a8331c1ca0c542184b6507e19b835499430f1c650443d887610f21f3c3c1068a0f9c1dd541d862e0b929a9c28f0d25498e9a99262a47f0f6491f541b84a60d52a0cc69b0e5543e687c859090cb17ac4325417889a42c2a0ac71f0d19504634c9402a37f46fc4575177866e45daa07c7e328115036291855ea813429c1ab83371729501e38f8696a80b0cac156839f011144761e4911ca7ff47bc39653fd813641842cb8599085e04f401a53fb8d422d6a9fbc15b26814fce06a83f8a3bf026c2cb8599085e477a9f8c5eb19dd4fbe2309292a7d71fec93dc70524f54f8e1ea9302a7b7000c4e453d98006271a9e7c3d926054f166578d3f0d3a34e29e0c30d03ee0fda950c85325414ebe0cf927ea75b00c400f8150a74f00bc86e4359866e0d629cfc6e30b9d4e062a880d8a647080c20152fb8dfa4bea98ec57d006946768ce872ca63704c48c1531584064b7a982c71107b21d1296dc21701b14aee08081d08497092c91152b587ae46048689222a4eb43544115103a14e440c8c0526d8afe00d2935d0df0e89498e39688930fc63fd64208ff4a4c34d3c2c652518202157a924d1770e5d48fe3f290daa4430f4c3a2520f8e3616da901c7190d1947be34a8892a3cf159c9b851c58b16169c24f861ea36f00d41a6883f8afe1bea10ac215107d434e2b390d31045465e9b890d3a1a6162a8b7d2e1080d455e0778836a2972144430513da18e215289dc6e70e7d44462b29110a2730cbc176512f81a608c2893d27f049645ca452c8a50e59447619582eca22f1aa434751118e12444288ac45d0a154436a0a9062908f211c3f590daa15707b406c50538cd217fa825c003123d26d600189b4a087021c0ce50078a421df27fad0f90b193f166df861d1c6d3ee607492029f6f1c4488647cd81221f3277dcefb1f6d3ec6032931a9f27149c991485d8a6e2172051c0410145235e25488d69eb73d6c7c94fa98dfe4e027b9c2230c693d5601d93149e971a6c98e4f1b860e4c12754c56b2575)) (q (ReplayFast.packedGroup 6 0x25b43908a4a93a7067c8b549d1894640a24deca2b146217ac2f489fa932b239c2f588ce929b0e844a6495f936e17ac4e4494d86220e344b6839f11ca0cdc506896d02b628ac00189c70e061bc406880cd00de01b430b8a59125e1c9435686910d921d0ca8d88ab0ad61fc450f83730bba0f740d88994925f29642f58a0c922f25542f5896e86230c4448b871b27b248cc490c9db0d86290248bc3110e3e000c48b89bd2466274c3618a36922f0c4448b94b10e4648cc956812912420cdc49789d1220a5062497c6c3147524864a686c312bd245e825923312421b0c49743118e461c6c06880cd06ee178c30a8311122624ec49e86f3114a0f4c1ee8f3b122d0c461888f349e770f04a824f35873e2382188ca2b06220ddc2f1870300d601a4011801702f20544396950d10090c4606880cd06ee185438f87230e361bcc05f806b00d2292c4fa8f3b2bc2239409888051e6a3f841889504abc301ac034822103393cee0118017073e054279ac96d14b2033c066806f00da26541fd90a707ba1f8479a8f3b20ce19bc98555df8bc60ddaaeec06f00d616f2aedc17b080539e60be817b1cf1576619c8762880b039c0728404abaf1ab434955d586760f541b85281878a4a023cbd283057a51323afc2350ebe1e5a8b7c17b22dd53e60598508a2371ab4a7c4111878a0442051c0e101453dce3a48f72831704540c54757811e1d5a002c66f223600128b7c1db2b150cbe8b790a6864f0cbc19380d8a6a34ea419c9350aba70f4497d55d1809a0222146c28d0d1d573e1e6873e88cb016423255cd8202459a945d28b0e555346a68957cab9717a48775139814e44e2ae4c6bb048e1a5aae3c09501361422abdc097013617827adcf5b1d3255ec75a55c5a09e40dc2548eb287030e0437d5549812e025405e80c72a91530e37994c280430f1c04b8099018e032491e8020ab4b51dc01a8137035a15fcad255c38e420a3ca3355c181e602d2adfc299070d56f614382508f571eac3b955bb8d121beaadcc3cb04520752adbc5e30c6929ce1eb8a72ab6b176c2f0926703f203627e3c7210d253f0e7dd8fc31f8d56ce2ba857921b956c694b81f103ee0742ad7d333028a51e2ad6c0c3225d56ae0f690dc9a2307540e88117231d33e602c815099e70d2486e4c7d99f233cc6884c41988231f2ad4c035035a51f2ad3c57d087d56960b38126968306b409348b191622d02ad1c145044618d40e682b10b3149ae1eb926b22e55686300959f037a18d2acfc601259d56760a292beab370b2c20055998596488a41fc71f107d4e9e04b8099077d3f8e0a0805c9f674e9c1634efb9df63f8c77782d51f65565e86e81d09c9f026c727559583fe0eea569c3d907ae2b4a7e1c7411f85564e2938616ab230f3c09d81af03a52cfe1ea8b3ea9471bc4a514d05835e3412a42cf672909563e8f285de86070c0c18486baa9730304a5c558d83ea05c29f4c1f5023a05ba798c1f721b9393e2178034900b562479893e91c9d1b4636888071009562e0848160ab13562473081811ea156260bd817d1ce9561e21d84ec8fcb1f941aa551581825452ac2c7f9111217141d65583a07a0ddaa44d4890bc1223e073888eab0314c424a557f834e073c0f78126a55f1c449574c4198820f545fd557d87ae100aabdc4a11d41469ea0f91a7255d55e60d585dcaaef0f1c0d885750bba4b2c7d48616a67f1c1499f90f6aaeb557479e555b8e4241ac37d4badaab62eb2182c3050d1d55ce1eb8b8aaae3048437d556f827600d2ab6c341068600d2835c34720d5476602a91d8a0a3414480a8741209d41ae1a48034981b1c14835433d8e0a0cf25d6cc0d07ba2eb2679c5eb19e555ae0d785e0a3170f5c3a3918b075d28c65188a210bca283aab4c56b0be643f2ab3d061006a04f42cc55658bc617faab1c0b30a0d2e461eb83d9172155861118632aab34c14aac8744aabb55747b1555f87ae0eaa543c3d5150d55760be8e8e95432a8455585f3154530062f28aa88eb708d43ad4ba198020f745d0555b87b255661eb8b9aaaaf06ac2f05555995e14ec66a55538fe222aaaa8c11902361beaa2fc19f28bd2f763828bdc90cb04c4432554f818a035411852db83e6185a10fc21f25b555368b983d70495552e19c83371725552611881cc930f261c2f58980aa8f4d748c05545814e07429c3d28901b2029c9c34d058b0617725a0c7071a092cde59b83dd168153c61ec94f0aa8715ac2e7523987d248e2aa0c1a9077954fe1e880a7065e0ba2013c017004e01a4037846b099954f600b802700d201bc23584d0aa43088ca90553b8a62134aa9cc4d70a0d54862a786329ed300a4a904f678e3e1a3a72dcf691cb6129c7b352458b7a49142db55378e0a1c2468455358e0a1c2c5fc55338d362e12479c00311e554c60d885e0aa5f1bc42cb552d818603041fc552b885a125aa94c69d1a794f2638793c8a17f17cc85f5527a5421ca2678c5670aca33c2a92c5e31cd1548e1ec8400a17f15ac85f4c81889a3202a90c01902a24ccaa6bc74929ad547e300930caa3b2cc412d8b86aa371c3c8be874297bb1c3c3888bdcaa334ed43a251bf87b246fc98251138e321d2488955178e924d1aa8ac0c50c3132062258c80aa270f1c97d55118aa6152c06c550fa7aa4192a86c2030ac1542e3618b0caa131bd42bb9466aa0f) (q (ReplayFast.packedGroup 6 0xf8e108831106ee28ac06780cd00de01b42f183e31cde1c7438c871b07f2245c5028a0f07b240147e687330cd240521f1c3111456167c497821106220ddc1d1871d145617ac4b7859f019a02fc0358231132a08340ad8f5086ef28ac4d7903f0e362002188c21107c60c442f18a2b06ee20064ce85eb13610f8e1888a2b2bbe0f8c2f28a0887c720041888a2b07c6000c466891b2bbe231c381872d113a204444d88671126214c42086f30de201ac03489fb12ae26e419b936302520674515806f00d2080c2019285109a24ce8588a310c4d246e46985e911cd23361888801118e1c9c10881790749231e39189bc9003084418883e30de2178c2ee819f100228ac10688c706ce1c9c1d28a2b06220f8c38186f10bc617740cf8801041a231c19b936302524fe2463ca2b0bc61c0c39688930ff2231c2f5896f0726239a463c6f1119a1c8c463895f116d2336037806b0b722552400c31110020f8a463c6f10e4624ec1eb88b7a53a2602400c70314561cb444d88670c4e1bc42f185dd033e1bc42f1929d0e061cb444e88110806101c17981eb0a2603bc02f88930ff222dc05d88010fc6231c9e783d5132d231e37885e3253a231c4b783d71281231e37885e3253a0bcc0f58723118e0f948b987db24fd231e1eb898687c70c4449e85e3145601bc03585eb0b72249a188c31107260f8a202c72d1136219c44890c91126214c2b5927d20b2187c2d4808f0a1e45321f1c0d107c6167c06686170e061cb420283110de61bc4463896f250a22941eb8951128215941e3929d254a255a463c405118e28ac381872d1136219c1f1889120ce224c420800306221bc403780691cd2272494289f72162187c22085370d5a133a464c0ef080d231e39383e30b3e1c92426c3d307aa25f41e383bb033e06c48ca89e0880b08444d543e384221bcc06880cd00de01ac1f1884d080a25144d885b9114a18541ee94fd12e510161f180cf019a0844188884d07f21c0c396889120ce1bcc068806f00d61014463896f0b720f5c30a94fd1281231e06880cd00de01ac73483d5132e16e4a7e8614880b1cb444e881111221fb4001817900d222944b7893d066e0dcc74793630212100c20293f500f92136381872d1122419c4ce89551cd2283a1f1c0d1019a1c8c49d86171eb10c4651582110e06034406680bf00de01b403482310622231c00183e3109a1c8c4ce861711912136108872707490f8e1088727074a167c0688311019a185c390884d06ce231c10880bf046228ac38186ef0de61bc4037872d1136219c1f1891b146e08344998fa687c728ac39688930ff2229419e83010d92000c06880cd0b3e185c037806d00d223241f189a10bba55dc0cf89730d760abc93f48c9914a0cf4180820d1f323e9c73b919d0a3e271c46648c7862228ac10886f101a2033446488a507b20f5c46288c70e46233c30b8fd7253a234a49dc723141d195e0d883e7878e0eea002c51f046a0012188c21114561c0c4d8945511cd08463818a2b062224ec740865704220e7c7b88a0f1442239c2b5906524fa224c448889b033e1f8c8648867218216a4310896f02f60f9c853899687c7419444d88671122432444987e30ad649f431085a902ae05ec85383e29faf1c0c377872d067a224c364885320b23df626b86b89eb301bc0368fdb206e271c502872112aa3cec452421181a20c4406686171d0224ec37882111ee2283c8328003112627243f18f589ee3034418880cd0c2e195c49d838d114a259c79dc06d00d63f6c1b58f76948b0f4c45248df8ff2257a108c0d10622033430b86571d0228ac49d8a4504221c841c7884d80de01b403580690046005c0a88fdb1eee3acc81b8f4502fa271c46f421193e2282439387250cc60ff4381872d0aca224c448889b27aa210483390c910ce2134858910727ce169c30f8621084a077428f8210948b1c9c1fe8703141e27dc2b28a450e4a4f6c4b78663093a432c396944b1126224444d88412192219c85885a90b4e187c212815d0a2208460768211226211f2522c565071e543c47348b7945e4a7445b49dd822604242c6495f86720eb232bc31114123cec2d08a2b0bd624ec1888e810e061bc4001906512be224c3f188411ee2265c19c9173214e222409489dd13ee42c432b8a449ee30c444de85e30de24a7279dc5e31d0228ac49d83110de226f479d85eb0006257c7b8839f13293dc6832889310821f8c9d489f71eb33d6409489dd8b36116c4ee86c314893d66853929d132d3cee188893b1d023d644aa8a0f137a178c51587030de21cb444987e3071e265494e8987214e04a40988f3a9eb3283c4de85e30de20cdc9a083dd253a261a79dd2bf13bd3a0649d8a2b0622249c06880cd00de01ac30b893d0bd63a047b88f3b1186056c1c689129e7701b40378fd700d63dc4452836b071e244a740ca2b0622249c49e85eb01a2033430b893b00da24cc7ed4a379456249c49e85eb00da01ac06880cd0c2e3d640348e81118605fc31049338e0601bc03689c712661c84489894d0b4628dc34c86911e6b1b2419e4a3780d63df4356904a938f19bc829494d914a0dac9b5906492770c44515894d1276249c81f85eb12791d0e2b2806f00da01ac0348fdb1eee40dc3a188a9115a2104433884d0b16187c4e38a31888214dc26647438e061d1c3a1836b0cde) (ReplayFast.packedGroup 6 0x23140988912a7af21b49eb86e10cc1577607480e71bfd47268e4868e847b08d411e8354a2b31c2c8ac941e9cef13fc07c8e76a7134e249df82272b1957061148634ab2b1b9c375860d02da16eaac6c739277a0362abbc6c519ad546e70e805b27b1543e11a950d85e209faa7ecd2528eb1b0c66454558a0211aaa0ec63d2389504e07f82eca8031ce410e93f98c1218d29fac1f90c694f9e385928aa7b70aac0ce53d98dfe470a9eac6fd0dfe339a9dfc6e70dd607cc0f785baa77b181c9c55389a53e1ce431a86390c1241c29b5c6ff2663337c34d8ce4a58f1b9c37584890b6e149c269529f8dce1bacaee527f82622afa2aac0f901e6134a115c7390aaa08ac31c521b8e420e1a908c6430d75469e17290ff11f946561ea905d08020abca0e517d8dfe41e28bcd5510069453615c90a4a29300749084d4189ca35028a1c2ad010e0e92898c5350a5a49ba883c1f92b2944162bd9586a19b018403180671cb9432e1ff90c185e6424a85dc0330056009400e83c7290d05ae2b9872302d616f282cc5e927cd0286387917d0e8d00fe01f80df013e1b1c050404b80965702829c0532585412e2b9929ea07f4ab4814c0590b2d3f861ee833b07553f6e27f8051258531de04c830f2b99302639e81ce801b0bc4334800c97531c7c40a891b00691e4e63b8c0907ba2ea23a9c51f0ea513e601e842709f21e4c7ebc0dd00f13e9e0ee80ed0f213e6629284989ee341741ea917890971fc442583730dc616aa7acd3b526d93d469c486308f7f489c36b47858f7e1e127a4ce8702fe3d720b0c02d08cd043e08781609e771b5416086ba9e6f0f2c0e84f25a6520b1a740d329217539de291855a9cdf12e42404a4b8856145c23e4a37818203542ad4121824205da507c01b141d0eb619d83ac94632b348538af2944f07f40ba4a1f8122023c7644a0f8062119a502c03300620d3c8dd49fb89fa156a4fac78d0c7127863a4863893bf51d40f781ce93930474ac649c7809a05424dec0fb046126c60ba81730182006c04440138a5610d424d400f8cce4e843e5885f0d450036006847d001e004c45149af8a42145430f49a180c601941ba499d8f361d642b6958a932f13942f04995831e261e08a8172930307ec0ba497d82624ec24b9c3c10bba1784296842f247251f24b7c0e7235e01e24a6c65b22ed25162b2893ba20219448bb493380b609d2497c74910f5249e1e18364924304a42cc491b8c8a123c3494917a6621d1a46fc6f90de616ea469d0610b2d233e1958110919b13ac2ed457f8afe16f2463c05b1c9d230e27f92c691831d2439b45398a7243da45bc711234d218638890cd21dd21360f680970202450a3c3c0610f0d11ee28b842b08f5042e08581d903452086163824f0d71200646f880a8ebb0f2c9aa45f588b64cb22c6c0e700f111fe169865523451016321928287c71c3c866917486ef0ddc06880cd0c2e28ac037806d00d60f8c202870521ee2244833847f0bd645d49df90371fb63ddc7a28f3b05fa168c4e3810903ce05f40af823f243511fe20283e321ee224c420870514560ddc06880cd0c2e249c23f89bd257e277c2fa88cf026227942c68563116d17d695f89df000626dc87b889d1022226c4338893108201bc0358069033a080c3138537099a1104110858b133a158cabe88b688ff000c037806d00d601a481b8fdb1eee3acc7a2833d114a271c28f847f0212079c0be8821213e0582202c3e306ee0344066861700d601a42028927141a40fc4de92bf13be0e8c46781311e4a201406680bf00da233c1188131081e0e4479e8f491e6d1016515806f00da01ac034805f0bd61c3c81f93bf206e3f6c7bb8f45118200e42d1817d021223940ce8203080a27d495f8a1f0c42218c430885320ce08fc82c919522ea10ac3ae85f4880b168c38785eb0c42218c430884120ce08fc8589175084a1d7492e43e386ee01ac034893d07c60674101840507462962202c0031392283c515806f00d24194449889b1082219c31089bd257e24cc4fb43e3941e28ac06680bf00d601a44738805040608c41d08a5920ca224c44d884110ce4ea44fb92bf137a18821bbca55025203440668617145601b40358023002e0ddc0a8817907c617ac9df903f1fb63ddc0cb8fab01ca076ca0085eb114a210c4fa43e38046005c1bb8151145604a449389df07c6498c1d1892e87c740fc9318a0c86ef0344066861704220ddc4de903f07c6249c506840512aa20040949107282622a2400c4051e762552202c705025201b403588a507a60e1c1a289e513010f8e1bb89bd01a2033430b83e301a2033430b93bf207e02fc035814511ca3ddc0ad817f12da45247d543e38e1e28ac0368fdb00d63ddc03790370b4625349df814507c605fc07281db11a61c3c45282fd08090f8e515870f28950dde06880cd0c2e15d42ee837714124efc1f1806b1eee4a140dc884d11850f8e2ba83e3100121360bf8faa900340fc9ec87f512410f8e9df870f0aea1774942806b1eee04a494e81b91f5605fc5134377945617ac5044311a76a55f2108c80104220c441f183768e871454107883686ef03442cf80cd0c2e40fc52c8a2b06ee1bc405f874313ea4a14472823127792006108831106ee0f8c81f80d1019e0334037806d141a1c8c38f896d149629641fc83d9200a3f3433786d7202d))))) (q (q (q (ReplayFast.packedGroup 6 0x542cb22901cad671d2431856618dde1bdcb3056b1829604f43125133885a44cab57d57d230a43da8cdc5eb23355ab62f096ab8386141ab54c3d52d3919063f8837088a318f432084508ac3158483256a78d5a1352b52c4d5240e134ab51d08d0a4e030430b56a1841a1882b4fc29104a15a7619d90d6a76b1c3c1eb918d276a1d1a0bbc171072e05da917c121245e1662b4dc56726b2172ca70c12929c15a6668882eca10342042cb5645ac8a40ca7a8cf510ab618c2b4bc46308d2015428356958a52157ab49c7c50fba1f02b48c71f0b7956d6ada84e901b25a3e3069578a43f007c90f568d8d7e1ae4b45c30f0dad1f3e04887cea10318c48408634ad1303fc1185687abda1082b42c5bd022a49121bac15b06e95a0e162825082cb15cc956859700b2119c0188433085a16dc2de81fd031e05bc0b28fa8a1cf439c1b8568186762222b3fc57b254523ee32a88888db318ec36c88fb0d7559f6b1886f5132d59ee0318061030d59e69ae90f6acef0f5c8ba567583aa07341e395b28d130a3c344868504920d3a3ddc7bb190a112465b56738e9a1cfab38c17f1c8d3a5e0bf8e96acdf1d343a483a4a2b71a6c383915aac3f146cb0f566d80b24eb4234566b8842124ab34c0592459463e1b1918ea7071d349c156658b7e5994266566787aa0f7462256658a4613b223dc4a308f5598e0e88051039d49ce02b805303a511ee939847aa63b046c98e46078c0e18cc29285b8acc3108424b565f8e0255b437d55298d2e1a4c36486990bfd2e8e5c88ba2a297452c2e453278bd24c9c2e547838d7e0bac29787829a6331f46984827904e54a4350869f1a6554a6a948d36acbb1814abc565b80660b1c18781a4acb3192cb185657857a0f141754273829209caae1c5730aee570a86fd41f21be4c12b2ac3cd2ada0d92b29c4610b3559461e881ce90df21bc330427384e6249a977c09b0a5a4bbaa6fc5e529bd593e2a7850aac9b33143618d16ac9717a467b56498bca3422b23cd0f29ba347a308c1f90c2133ce1a28cf2ac8b542c2568ea0914f0bdc45355cf8e02573ab21c45b0b39540e2b59502997f32fc3618cf4a50f0f3c943564189d61ae23d7c0eb2231068e7f0916b05661ebc0d1563f87ba0cec0ad933e97871b0c5e1563d8e3e1bc44cb92a3035644c430b563b866e25f44499064ac7307fc30b5637857a1afab1ad37708b258ce01a864b058a58c627286beac5f11642cd562d815e11842845583878e4d52980c2112b052a0628981eb105929fe18a93008a8f03ac2a34a7394e629fc1ec83dd15013d2e1e58422904f209c7a58cacac57015472756178dae14bc35f532d812a0f1c05795a8a353137c93751258a024cb2493c33f124d057e0af9125235148ae21684929077199c259481f85de585a2a3c2f50f1514461788511094a19a42a3883b103e1f149154473885a11ca974c4a925d158a60ef931ea2cf040c8b3427d8b1a001c13e55bb86d609f2342c6852b7542260ef9088a2cf0c248b356278c861ad434754b989fa52e2074c0e90f0d5896299849aac4707ec0bb56218a1e587e21384daaae3047cab850898a264222891c1dd05e620b2140d1230501587613e912300f94bce8dd92f2ac3707f40b8561980765862008c01104f9586607480788a8f03bc2a3561785960c7a3ebc2fb05661f5c36748a78122229ab0ac2cb10f919e6955895e8cef19e433b4473897611cab09c3d1014e0752a85d50b1d32129c812550b893e128c7564b978d862d9254bcb9714c61b1c54b4c3b8d8a542a5cbc6c50d86297257fca8715ab2b543628ae68f271e4c61d83d517e92b9e5f88c7307aa30da56ac6c515a72b4c5d383dd180d2b4e1ec83d717292a463c983d907ae2e5a543ca8715aa2b9c1ee8afe950f2b4c57283d515e929fe5398a87152129ce5398a7e98832eb46205611a0c62fc2602cba507ba3012852c3c521494dee0b6937aac1f03ac3ed560d80b611aa03bc0dd00ed582eb058542a8ab015437f9454ac1720e441784daa8ab10bca2a4e27ac16199c3348e26ac1737bc3328de2a7b301549ec50a5a14a07dc1dc4a75843a18d2539ca7314e95826129811097270f5c1ec8b92ab1f1854ac780d8aae703f4ae84c5b87b255ca5e9cbd3184a0f5462d4c6198562f7c1ea8c609d3b129c24f8e9cac0f12ac8195605803a00cc23452d38ae6510a847d2d3211d580e0a69602a4bf497c0ce5603879e4cca868d06321a241729a1c09501324d0a475c095012e3cda1fdc0c9018e0fec4754f599eb239a2ac7c0cb018e026c04b958eac031ceca3c55ff87824e9a3eac09b01321f52afec6f30dee1a32afdd2370d79534619c94d0a03f1a64254901eabf30d149d34ea58cd23a9299bc3d1266d57de04c8097068a4292afac0c9017a0cca3e5c85f0f9557ce91a80c901961b5c04d80990d794d1604d80990d7d23ae04a80992be223ac1e49344abe3026404b95ef87820ef295ec099012e0f0c95e55ed806600c41a74307878a0b8418383bf03ee0362af5c45909c21422af4c3cd04da0b92a8cc3d72a3255f2af3c7390c7125466b089511c65579626f8504abc714bc8fc487fa33221fa93fc6fd0dfe1c045c3927f19cd546e25384ad2a35578626f86b8a6a71ba4373848d26a5577e34d8abaaa37546c7124951894e3892489d5331701231637f870112a2) (ReplayFast.packedGroup 6 0x1b244d5833d20d230342f1895507ae17cc4a0895711fa1ad42ed493d948e16ce4c78395127a3f444c780cf0cc6034436b85b3073a033c06683f90cc6034436b89ab00de295449a89670e1a0cdc1ec90e70cce275a49ecfd1019e198c06886d713b63adc0bf893c931f263c5274fd1931e4ecc5274eb780de01b40358f571ede19a47bc4a41866e509a504d0191fa2275e334900a931f28ec001806f00d25064449889d0ff220444ed89d714120e244e0896709a20aa4151898e93e30f54acd905c931f26ac362890b02220f348ca898e93af1b0ca0c889310821f8c5208441296224d475b89d708b627c275bc13121f1290600189c100de01a426689d70a9e0842515c14d0b39282634d863d2832224c43684410cc21b14129889d1022224c3fc89ab0712259c48583cd232a263c15e91a693b7050c470493d80da01a475b8e7e8b23073c99281cc82870e4c00189c1028627c4a658a3b0d86275a0a1c96702860c5c2c8893d073624d451d94290d86242c4eb846d87a211b249ec39b04a624d42c8917712cd16461d18a4e84230844037806b06ee40f42dc41c987b24b5a0a1c39b0286259c0e48a2b07461594037806b00d2293c83288931136210443392d90b1604a4220819d252213320e4c22300d201ac0ce81290746159403781c90a9e134c26686990882523452741c9926a436c3f488450aca44442c889db089a29020a1c14303920e8c4b389ab00de01ac2dc85e3277229620a1c96714121c2c4d5858700de01ac03485b90bc64854111819d0252050c49e872b0d3254f249ec89311221f8c83390db1cd224f290ac5e300d601a451592a72896050c90a570580de01a4a9ec4d30a9e54f2473c5e3114a239ab81c33f2a094ece00193b28b6701bc03685b2adf3450437a92a28c7f04a42ce44518c7e114281dd03b0b4a3deaaa2d6f91ec552ae1129544a06b1be49368f25858a0efa758c05929553a8e15e92a9077a1bdc1a281ff23624a0a4e8cb290d8e332a42ec85d1d62274481a4e9d8d721afc1878f2490bb217474e8ea2ae03303c29d8c1ca1571bfcaa8859503c12dce39d81ce96d7025c8554b6996d22dac5b956ff8e7618d2b03c52b220a425a767c4a12c0d349e8169039093e412267fc08d01263b3a421cd2719fe33844218d3a9a431c2469056fda0c2166ab7dc3dd18155be680985a5200949b62c196f8a0ff41fc2be926cadf3160401a56bd8dea5af2b7bc63903e618c2b7ad6c12d195bceb1b852f2505582618b9608addf5bbc62156f1986a31bc9ef8d38addf32b46578b5b256a303a3d5cd2519fa17ac69c401186d61e7c17980110fb90ace11d82f70565042e08587ab00e95bb632582bb0d755bae82d86baadd30f1415e82e882c7079c1b581632b75286604c8a18a1530bc407390a912dd46be07391af24e12df606080d50abd2dae5be85f316d5513ea278d28991f17a42f28c8ea94342dca5092a2a6bb4d7439456e787820ee2834d06320d24c128bcc069009a45e2b72c4e92dbd455e28a9156adc70fcca3b92ca870341ac1c056e1819613a42ef85e121221bd436056df8c06177ab6ed2c50e3e16ea03ac03901ca060403a56db8206157a778c091011a3bc2b6cc6f90aee15e4a7d9286adaf1bcc37b868eadab1b143618b0aada714bc1d455bd8576192cade56d1857609423dac19f0f695b3e15d96cd8c960942b65c70d0bd21d1a873d0e708054d3e9a79358a1ab43542e647f787aa1fdc9f5514787aa534a3e0c0a3228e1f029d8c6dd2761304662d8c10ad9341ac01a864b1f51058600c8160a3430f5c8c2489f8d42227ca1b4801ad5e33a23dac80108051e6e1ea833b20c64c0c9a08893113a05ec0ef810922de1fe4408879b20ba0eb420087b501220bbc8d080eb040e179c10955258a5e13b291fd23f21b6080c3f0863520ce5492b63c60926f50fd639d852507e94616201918523015b1660e86c318695b0e3618c50ad831b5493756bf8b7e561c2de51f180b647c2adbc26704de00d2884c2032b6d2d268849358966b0f641eb8b34967f2cfc5a456bd824e1892b5dc0e51ce14fae1ea83ac9ea74fec5c34f339e6639e47a9479da7d61e72b5cc6b70df50de61bc83f2ad6f184c3c44ae787ae2292569cad315cd4a9e108903c9f73067c953479d87ae257a087c3ad0756043c3ce84b289eb14547dc407789ea01da2d3c56b0be6169ab30c3dd22e958861ee90ee9a431c2c3828bde97f72f7438b8bfa828f31f469041398272051c01a5619841a5abaaddc2fd2b7550b6387942c9d3b129474e52d38dfe4b4a9a9c6ad26a55706073807ca49707cc9255139879644e293bc6f524ed4f7628b93dcab5313c4b1055a189625862ab9c6e92cc153ae3a695c0a7ab040c9214f3b8c8e3cea9b5d36b27a93f5e01b8fd692371c7c48d48c38a46230a010c02d004122c639388b0943f023450f503f8ae640fa0dbc1f5036d528e1e395a8a8af1454a7552778b02528a87ac73b2b4142fe38790be9933039c93b402180320082458c705116132461a39456845f1d341174c89991232642f58c908903425c240850693ff1ae435f853313fd18462eb861083c3015c87a410f83c2043a92ec1992ae500463cd87c500224972b5ac06303ce1e3ab22c055085e140423349fb8a4627ea209ce7f1cf6391c8b48e868817102c209873eaa17)) (q (ReplayFast.packedGroup 6 0x10bc2834ae787362e745738c0f06764fda5cecc11173a3044b338bfc9763405c7ff8fcd1f7600148024b8b8da61ec4295926e95cf2eec5dc8b9d17162ecc5d885f315cd304660883d518b62eeaa7dcf631d1e05fc7cf4a47948e49baa71ca0f265952c62b18920a9470f4c9c654878ad65072a3fc573251151f652a8598a7ef32b464693f7152551de192832d01b1518e061831301120ab2a26c1ef02e951260d48326a84b4afc2cc857900d5508606686c080d701ac0e953bba57e16642ce85790aee119c9dd805500d54d2ea24934aa7fb28142334f499e923e6a9d2c3d5041a4e94b4e53bb9d62119a8a3c339228d4ecea24928ea7574b7ca12846c92c70f444b149dfa7d2277a984c14d261216629c4d5ed2cd54e1e978868ea70b1bd4ae1538183ee51fa9bcd5a3250a0514111859d0c7218d402a85030562164281ad5f106530cc41944003800640d2855c00321554cb600196fc9433000c50c4b6b80062daa936c00324d94c9600196bca0ff000c83f531d80065b220f0c00303c14c2600196d8a603000cadb4139800604e297cc0032dc10e060018380a5e7000cb7149ff800627fa978c0032d614bbe00195b4a54f000cb2a529f80064bba948c003263918960018624a513000ca8352878006597a939c003265945160019144a473000cb15521580064bca463c003118d459e001916694ff000c53f430780060c1a8f0c0032b19477e001955aa3af000cac751d580064e228dbc003236d0ca6001832891a7000c4694ba980062ea263bc00318ed47360019486864f000c19351cb800657324b9c00312e52136001884ca34f000ca5151378006569210fc003043d393e0018e4ea257000c91c51258006559a888c0032ad943e60019510a0d7000c83550f180064e1a848c003270141c600194faa0c3000ca3b503d800651f2316c0030c5940be00191dea047000c9fe501980064de2805c00323993f4600192f09f0f000c97c4f1b80064c2275bc0031e353a8e00192889b47000c8e54da1800647526cfc0032121366e00191e09903000c8eb40d98006036252cc00320e100d6001803494ab000c8304a4f819a4a0a2b0c5e50ac1291e84b86969477000c06a8a37270928a600180b325be4704a7c884d03a5288632686590dc9283611189e093ef197c32c924893d30f4405994f903a6135ca3149b98c8657224dbc2af0d7526d665189ab8d8a2c024bbc32b08d9259eb40865307b5258e05982ea92931004157831726dd24d607c855a921740bc81185c71f0d23d663f88e78d86328a472c3c51d45238622c846101a1237615e944d2c6d2336001963508c24dda465c30301ee0cca462d697216d0dde1bb83b7132d1d8629a91e486ef1394b1886bd0c8648a20afc003078606c40af929d029240d217ecc8719023292108c00324da233401a415f924e0cfc1e181b11a8249cc954949281a3000c2338997036a58ca067c6fb019b000c89540bf814e5ba2037d0f10c4d01b60018ca1253a0ae4936406bab560752034c4590b2d017e073815e804f000c0a4956e804b000cb7482bd2c6e1af437b90a522cd008e08a8170802f55c40b8400380060e840674003802e084406780cd0046000c1cc8150800703440678701000608a494f83768007009c067832b004a000c37483cb017e30240ea912500be4b8c35f405f817e009c067832b00060f2c0ea9125019a01a41c6805f00d601b44d588e080db35f46dc836b118901ae00b8701004e033c195802504ea0ff403680691b6a353c6e2803b1d2d017e037806d00d601a402f8da31b3235ec6d08d491b3e024c28b80e5007206040ee913705fa366a001c003004e01bc03482a909a1084637f80d1819e1d840134005884a0012001c027019e000c19588e4819b0e7c0674027804e232c47a80d106ee4a7c037806909a201b4156802501990346b82806f00d2134403682ad004a1bfc066c90b1265009e067839f0d3223d40138935149e232c26188dd04221cac44988531082033c06880cd0e9a08a4a758f4b0bc60f4ca01894911ce4b2430c48e7819e53ac114806b00d2008c00b8151100a239a4a4c0cf29d6178c11483cb24a618044fb969b1441232e52780cf0796009c46586ff2ce64eaa49ac38d019d009e01388f58732033a46ec70b0e0e1ab44b14027926a009c067838d12cd009e52794b10e16252444987e311ba009c37f88f51217033c851821091eb28eca1086c311e92376034806f09a61334385894911261f8c19b80cf08b625dc1cf890b11ba27a24bbc2a308d92376a7188dc92175084485494980de01a4395869909a5247e3a690ce9197033c00189b5073e0e341cc88cb1292247c38581312c764c6c4f289b7137225dca8f930093b704c44f248f3829a23cc94349d78e220f7496a49c18bd2512a4ddc5e92d35263e4c78364935705fc0bd8d46931f1be42cc496d91821bc42cc4957833e4faa4aac3c71451250689687710b1924f62e184ec91e71be42cd48e593761b1447945b3866e1c441ec9305115222ac8df87e30fe245ec1b9414384da4a1a067c0030b66033c4e086ad148d033e49e806d00de1a440a189ab01a2033c066806b0f7e4eec390871f07f225044728a5912da28341ec815b1ec525060a193bb019e01bc036869101a21efc39083a50e3e1bc452a80cf019a0fe4036806f0d22) (q (ReplayFast.packedGroup 6 0x4a4e1c4953297731b1459749ed8b4e1a845dc8c9d195e32341c98a93051e1c8435087272be61a641c48f5313da32143cb93850d924e1c2cc506b8cb242c25dcc38d1771322e37c906b188b117c9494bb9988a0e4c1c4828f0e4243dc44890671772477c3648c8b18d250b462f51df851e1c84af986990d1e1bd4881d2f10b312ee687b889b10ce2ee45a88b7b16de29c42f596a0977343dc449884117722a3c62f93a918ad2ee6390869919161b245dc458f8cba163a645cc0d067a0f4c1eb8c97185e17ac6144c4587260e346224c838cb645ca622cc830dfe446c39095f31a5e34245608c7b20ca083444d889d10ce2044a6390ed1a3e0f4c2ba8c8b188a04f40f04c83871233a45c489dba8662b022d3c5a719061c9c8ef88271a6657cc1c98ab713b6337c92992ad207e115c7dcc13d2639276e3838fb913b64c6c88151df851e169c641838921022e0466f8393156e04c469c87052306276c881cd172a3e30d2840c699123657cc37f8573255a40fc97891de827f04fc01a4fc7a12e1a4429787be994b1c842b186f50df23f1c1c3846f02a616aa458c73b0c711e768b992e12319169e65288b119fa34cc1c68d390f3a345c2f99065067a224433290c90b4d1e761c98ab70f3a3ee61c48b808f3b419444890671a7250cc66f85750f39326e64d845725913c6e2f9856b254a4192652c38d07122e041478d3919fa1c8434c8393156e41944489067194a345c78d92770f3b1e7494e89550bc6291278dcd1707122e04af9911b193650cc66f4ca5a0ce34e42f993c9068a5bc23cecc6f1a7230d4b788fb90f39326e37f8575191632440a59124992f0d1464b83e69907320c6924c9793920e1a649c2911f8d322e37f85750b36117c22b8c878c86477a641c38d18de0e4c55b8c831a712eeeaf986991775320e106961921ee30d444d889d10ce204496090ed1a2e0f4c4aa4c118d32304262dc13d26593116832889b0f4a1c2488d828f2be61a64106919d062e0ab40388081030e41ac0a9921a97772eec47e4c118c8623f25ddd2f125592ed63648c0c96b331cc93d8c5c91fb0a3ca4c47978bd60cf2316c441294117de1e2879682bf194c0af83c10bee57cc41388f5136a0cac31648fba522510a467c57d251117de4da8bb7195e2eec44987e302be194c47a88cf0bee2d6a467c2bd25da0f0419f88fd214a0f4c1f48f1b20da137c99a48a18252166a316c2bd0222101432186bf25da09bc36984e3225647322fbc33706aa094c467415f976e194c0108caf1946057c47d85f7104e3d4c621862d16b23252316c3d9066e1bfc4508c8d0ae64384956903f0e3e04f49ce9685091e18b22fbcca3195e2edc3298bb51886460444890670e160f649828e690a42270c4df8c950bee1b143b3918505ea1eba47dc15f194632bc5db865311f6310c5accb5921ed2ed68c08b5918852d7615e83bc96b3224483381b100420f1c73485e3253a1be4a8292cb03e2000eb31800291f723ec4138f5318861b1458088f501662d6247dcc952302224c3858c8516b6159c19b88fb22b1057e3298021078e0cfc0af865300424c24329833f195e0f1c5db8b5d0d32209c6428c43192a2ed487b90692a06249c3648c8d052e316a5dcc6430d1d2d763298caf176e310c8c0889120ce008498286c9136a09ce19f827316b92ed609492d096bb4aa40d68a4e96b31014b2b86c904a6437a0afc1b12e064b2c0ff815e96af15cc84092ac92cf159c4b34ae7a59e15ec5739264960732242f485f319152b9e9f48a21adba16e24a6c3d1128b02cc0e846538ca632b2450c7110be615ac450491787ba419c8af891721dd0f8e0ad83e2922f178c1d6819f0ce1194e4a28653176e328c4a68f529143245c32894d88eaf0a2489246538ca625143ab83cb181e28845db8caf07ba2d6c45091030d8a067c0948b0103a602cc47a4a218796329c5da8b5907ba460445091032806226c0cf81290bc6219c0e78671040608a464992c119351d5e4a28b9d19462eec44988910fc61fe43f68c0f176e1c2c19d83ad07560dcc1b8819f05ee28849af94030a422d6c62193e70ece45ec075875694431c2c5ae8c4522aa1b149f381291606080cb2849458ca624eeb01930890fb1d341148f4a8ca732b46428c0f144232bc6518bb70ca621f47a99313021f0f7419d87050e5a4d8c99f8893112204c43fc87ed128a043ca45487d995e0f7438291810d86500c44988910bc61fe43f6916b1fc2067c15785dd0ac65a0431e893b285221f4a45493bacfa2d5a329ca21176e328c3298f53192a159c49d4a21995a303c5108caf26262edc45383991885229e1ee833b0e0a41a483193e31126224444e8fb703be1fe43f688110a423f841b8918d01d6229a510cc0f1442328c6578bb723021b0c4498c7f0ff245ac7f0819f055e59f2510c3991441194e5db870b0e522b9c607865307ba32ba329cc8506761c2c6578fb7192a1ca4449884107b6194cac24ae79126214c4208c831926159c9ac83db11ea04a422089e9136928866088caf181e209c34c8ae714422e744da826d27ed28866438ca51772325c19d87110ace28829fbcc0d11ea1b24236829918b7190c7b34c11973a0fcc47a89b504da0b24277846d01660aa41538f051d2200dc7eb919901492eee39591810e162eea5fec6d30daa03625d9c46308d2) (ReplayFast.packedGroup 6 0x598a9bfc14526fd5a4e009850492cf21044b3568f8e4e1d3ab33d35916e9597e9ac83db0b1f04a42c751fb8ace47ea8e2c567238959561299194a703469c9c08034aca715ac8e25151802613324f4c5d703f245424c7c73b078e4de2135c59d13d209ac4c7537f84460f440ea80ad25be4a149bf859ca70306b49c092f295b74704727956295b32b649ac8adaac6b04f49805633814e03624d8cf7902ea26544d881ef1e8e3ad40c08fac94b72a343628a5a9477034c51d557f82e605d408f957eac5f125c21b859684e74af413948fd8d5a23f2b15c7270ca501b69b0806ca9570f24a554bfb8e122feaa8dc49d2a35046e2ca811a91bb0f1446e524b8202492a67fc08f19fd58662bb962e933b044c4ce557b85e25a4a3c1c7830d751d7e032875e92e755ec4b9515785ea455a183c095060d212e38b884aa5df15ec977447b807a11ea13ec2f104f9448e0759122919b4d5c466551b8962546a3a9c2ff0ea54736a3d91cca8770f14a1d5603887e1bc4349543ba14a50eaaefd0091d22128c800558f8e3e1bdcac79110abb30aa423655cd891e569aae4c17d14e52a6e54d8c52ab87016423555b99d46073aadbc71f091a15cc92244658df646ec2ca8464ab6b27a42cb55ab88ba5696057805ca50f115422e9286ab470f64674559b84d209c41b1947cab3305f47bc558f891e1a5a944c7d30af64a2209fc6f92c5e04fa916c33f0e0248b4b348271124d56362479384827f0d0409f9653222127a622f8457027e51f2479d00b0771163e22089e88287050c47993730682117c2c755718e760b92ab7cd390d3634faab6c1b12595559e0ad92aeaab731bc34d8c74aa7b05cc4c385790b3154de67e869b1a0554ceaef8ab6aa2b04ac5f6869b17e541fe38f848d2be61a64a77881508aa117401a816720fd2f5e384870b17ad54462bb8596aa0f57cc34c86f1102a2952a82c3371731531e55c8a7b07b22a32a5dcb8914e22dbc5a3963f167952c60958bcea9330bc44b7547f83ee46c2a37c45b0a15517622f80570b394fc634d8792975312345d44ca5a7e23292a27c1ad0069510e0d482c301b150b6385870717d54ffe8b9941f17292a4626984d5090e11aa0d9c1b31522177c37c9106952306cc2f0479395221e4a9fbc16720852f663838bd8a7cf43849f1c71f091a15ccb4292ac95372a6c66196a9183d4ece62983d5183d4e1e64d857b1a0a51729c2c6f9068649120fdc1ff03f616e23c4c71f091a1e243494bd98e121c2c5ec501f8c022d5a74fc5e32765057e393815e9d271bfca3f48d7a03e235c74984ab1d3d433e86791d92b714d9e1ed8b74a66b1f843f690b2a43f487c044531d97da465461a530982022daa976c6a11a711ebe831889d102241a429093cf2a46077c3d752138e16484a970d0db255e4b460bd93cea59344345f85293a05e2b7a910c6250d1d484e19b9366a3bf034ca374cf399e60e1a88dc0c5066502ae0558506a15b014c02b81d4a103087c0ea437d86fa0ab283ac74d20e9046e08d8cf8a0d7030c06b855c881310249094f358bc63cd2817d0f7113a204444987f907ae59e4acc918ca0532cb43638cce95f32be47e3c6c7189d3d4e22b91249a1b1a7c69a4ca5a89e343264dc57b2d1d208641086bc992f33e44e384d498230304a5d4a4580aa07521f7c3ed07de03624f6c8bd205d04fe0a7813e827327942cc859708b204e24f2c57714aa04e4230859c9387185c0fc85e0937f009c0ea48bda0521662328c7050bd242d22d3c5252cd514e63ee831e825714e42d3812b0e4e209c34d87270ca2339491990ac8ca31a6c1c98abb28664a4a2c7c457006914e609585a70d420e4c1478c11195e2a4c29c9081190914e638287270a7222f2095c5a702564a4c2d3812b0d3654dc68183931576163c672865118720d1483283c7137e346ca818d3e937f256c4aa85e3148a34fa328d065112622443f18650917b0e247a948018be64f7a095c38d0b4e04ac1c98aa707122dbc14787212a6e1cb444988910fc6419c29c8cd923be19443648c29192e4884684453982621cb49ff93631126197437188bc82570e4c14787210b4e1c9caf9838902563d4c88d9065112214e464d8c8b16ea4f245c445398b4e0e245c4853916cd04ae147872113da169c3508699100232bc4e189bf18862a4c87b88910b1e32149c2812b181e0d1464b83ed27923f1ca988c94825704acb574801a2360e2414787212be6200464d91df19162794632906511224f2463d49e5abe6326c38487210d3241944498891113a1f8c8648811194a41ac3288c2d279230fa328c9e529621942652c20308060f4c652921b03161662835cc9707da0fbc52c86332a2a367a400c801151e315c2c7c56502621c2483288931082163a695c65d27fd20063909065113a20446418d2b08060f4c64b8801184534ae3908c8313e627bc54f90651122080c674812b18460d141e38c9727920f4c66d88a50362178c68294c082570814832889d1022224483388930fc61c244f2917327be0f5c8c68651025e04ac12b85f90e8a151c2b687588b1f163c9ff4c83a0ca224c420906a8ca345cc32895d88a73196429c49ed8b4e1a6c4f68d031a560e4c55d8c83071a31d2641c5a72526169c34d820d20ca226c43394c71a36227440888930fc643b41e98955190630e2856c6c32159)))) (q (q (ReplayFast.packedGroup 6 0x169a2d8c3f30d3204a4321871f25121bec2b185b10faa3104b0b47d58c865cec837948c8b63190c38f86fb07e6198c33d85250b621f5435d883f05823a8c93795871fb63a345398e63150d19de09d81491e5a190c1e78701257a5a0c01388fb16064c4434c8fc10cee3b3a7e0cffd0252190c2b186f10d2e1b24a468c0d07a60eec0d48fc113a152363978893108233a4a469598ae6f0e747968e7902920d7c1b18129145605541cc839d0e020a74b9b86531cb60fcc34c86430e3e1bec2b197391c9a3104b9dcad3171e5236225948cae73190c38f86fb0cf612442d687d50d7618cc41f82c11d455cde09d81490c861c0495e968311f62c0ca858f2cae6b0f6469d573385120ab2b98c33f257a190c136811125060af419690a517f91a1e34386b8ae5f0bb414c9626ae5b1a84b71572b8e024af419f89271cf209a41388e492e533d6c29290972cd61a1c93755df855a4f54348511ba57a0d7c1b18399055a446c1848f5b1cf2221c9ea82bd2149446e32194852506446aabdc67b148d3a367e68feb1f760bc411a827f2af63c0427f96451d19542621786b89cc759c49e382d51e91394e2cc92ad0de25422728ce531cc6394205ac3cf016a01540354ffb83023cf20aac39d02a93a2e08889d09cbb39747234e89abbe3a2c74484a91ff53a2e25784a11d155c9e0278088ae4b3494b91c6c5164d5c3e0f7922e89eb3cf47479017201e00e427a4a27944e05d40f78634ab6b053cada54938c96524ab2dc30306650fd61fa8498ac2f5c3c7ff5603ac2e0a1412854dba9b60f741ec8bfea9b72e341eb8b9ea81b50342845493ae4a033221cc4390c6551ce3008210816b0d0c035970b292602d406090dca7e72744901c45509c6153c282500387e629ccb8c90149ffb06c42c084eb0bc13f2e06b93f29d9f06944e84d27a9b634ba670c74f25fd334ea3985049963199c3328fca887f1be421f4cab99563ff47fd84ab200532ae80497232021318635592028907121c2414c318c92300eb2d970482ab0e643a7815497d330c463583d517d12e8e06180c50dad2e4632296028e8b2e4463046418e221d1432088aa97232e8c1ee8b911805329e6558cb10d36329a252cd271d9e4094252901c80ef3c04807900d00ee3a3a241c43509065a32666c6c319a532e665c8ccd19c12f4e7dd8fff0cba40525d0d33119cd2e3e5e98ba107ae0f645c757258132032484d56dd8d7e5b7435c4ccd888e112c6664cb98892112c65c4f339e66299a288d0151fd63f348078511200955beab78d42ab6b2954ada53f195a64fc46205723893e40027fec4a509423ff2b8cd719157d5c860ad8d06ae3f330c5df83d918915c767ff8e8f095e4052b8dca990d862adab8cc6a1156d5c5e3618bc8a843209c3589014858f28dc2ad80d7058e5082ac6c6f32b19446e06b911a9d1b3a34747570b867e4444b2d970aae2b12548c492c501ae2082b89c0d301820ccab88d3e923ea0eeab87ce8f09464012b86c49b09995c2e37b97052221464e24386ad2bf934668c98d18ae132ff434846c18a561b02b83c6c517d9575e37b86f32bad0a9626582a5099923f632188fca1371924b64909b0dad5c1627186beae07571c06656c1a4662742a44d4890bb93db632196c11ed9566666f93591a2d565e27492669f93334c3618d3693a35b544e84d31a2ce451435c4c7d8d8a34da0a3cc7d1a62051c2f28d0a9ebb004c21784e70aba132a799c6c5156d3cbe0ff85ba9e5b057c6564c9f993e39e2582c44908962c12793d2351c913c6699e80cc9cbb397478c4f239fd63d747e48f491ce13c862818b7d2b2d327e64f84689d573d1cacc8eb49d1b403c2568ffe9cbf171c7554e539e6606040bf8f269c9b393474684a3095a400a726cffd1d12129c7fd48cf919e394a724c643107d233e7268e5f02f6392241fc83f119e00d21d4c3a92d1939360be8f211e4539267248e4c9e473cb42518f2e9e4306040bf8f2109463c8a969c64325a55bf628292c510b95b8601884689fe310cc218803100661c040d296e10cee0cfcb2d47c99276118a3c2ce871fe6129c7f8426580820b543e4878504c959c676096711db551ce2ab90970a4a51cab78c4e30a093f0627181a50a1202a45fe4e799f8239e425584ad1d6939e675684af2091398e73c8e629ff34e8413f82f11ff15b8e61a8d39156e2fb4b1f8cfc9d1b3a2c24f8e8c9edb11e435f4ea58e4a485272ec4a71e112ac6b718ab09cb7542c84b8ea49ca7396c7b68e531cb95b8e29d8a989d4b19ec9374e83a12e51943604e7d9d4a39f43328e82adc3393c35f54218ab614a48a280cb2841323e6478eb4adbf585c35d56dd861e0b1ab6cd6c9210e585c324909aad931aec35e809b01993eb67d68eb502fe3de27e0d02d204a12c474c4e7b9cf63f042538fbe9fb301642344ea58cce3a9273fce7f1faa129c7ec4c8f991e3d1a64fc42d0429323e0be89b099131494b6d4b038cfe108484d966a91af2c0c6448c8f193d217646b885c9edb12b42518f6cad7b149c31a56b18a6248aab57cd071a3a17cc6a15647846a55eca8654dda9ba591a21fc6f7087d592629d8cd2ac8f33dc69785f32c8d5376a6e96492c8d457606b915cad3b04042ae4c19925e15cc956871b24a612ecb42487190e21caa60acc150bca3062b4bc1b1078e54c4b6f926d1d46) (ReplayFast.packedGroup 6 0x190c236896301664a1c14c96270a1102d649d80b5054209a421c80a50d5a049413884d123c6231c7b64271824a02d413880a505421ab45489053246a10e4243848b20e256442768f6c824b1c0405a826906ba003c1e7923505420e6421c83f30c860294356849d073a13bcb6e873f09ae13943a7861b0a9e135426984410a0207540e98203033e049427a8c41171e434c6328be3279e347a05ac439001e029432189d1079e0d941a1834118064ccc05a80350102569221cc70107320e74052800f079e4af421bc92704d209c44e892ff2702480c3a74077aaea01da210c6f3091a4e121b0c6430d76091c34742658206596a12fc3b904be0fe2092c701090e1a0c092907084bf0ee40fb83be801f029412f923506be0d8c33f8027090e0e6c38081491e4e261c1cc973107e60e740a681290c861ab40078085054e0a6cb84813f2bd21a4434981bf038a1ad437887030bc20804ae78b910c1e18a4220861b086d003e052825f246a0d7c1b1867f004e121c3809731001e053409486430d5a0e641ce84d1088246ec21787030d7e0abc7e4872d112621042c98c57179e4344611425f93a2003e09d8149029a0d841af83630c860294356839d07321c0439f92350e9e153c901802705120944b4182c10cfe0994199825f0842153c30d81290c86003c22084bd0d261c0c21bc3f30a2231045c787450e5a15943b5400f8a9e127426585052c9e42dc23786b5038a18cc2f183f3001e31045c7874519e22122007d017202a3eec7e68bd3001d10863568ba884cb030405490c50a0e13947d9425f8c860a2412882c1299d05568339490814b05541e7839d014a209c358839b07320d4412f9399054e0a8414d813f08423cb40ea81d3124e0d9410d822707e64bd4044804f14564ddc57f8fbd20023fb47e78f0505aa08d4582826488434e6409f86b10e020d7c0a68149032a49747968089176602f4062952d174610dc57f8cab0842125221bc1490276033409f96831d9e009a210c4390931097e0aa839d014a1ac41cc86771e5a097c2d8826d04e2108421b8585042916c679683cf0d621c0449383650dee10843228215210a4b7c3e442c7a7d2073a12fc3cf02aa19dc999839d014a3cb4358870104be09b41b286f71cf242147ad92df2c264b1451b89fe84bf0f3c33b933307320e740528f2d104e1ac42d8826904e20b1c9c083f315fe3a2492a825e858f39e47ad8649058d16c679688270d62249c1f98aff1d12097c29285b08cef0e7405286b107320d8c0a6814902763cb433b8fd92c0a118c21984e3034a1afcb468ba320b614a41568adb248519de09d8149073a029435894931cf20b1c7ad4645a58a480435c458586ba09a40528155073a1c0495e858508c6283c9568ea48b0b4af42a584fd2d1a566c377922c886f54ac95691c288430fcc57f9420858f4b14292968c84bf3a4480084ad202102960aa839b073a029415582a105360f3c9cc825f03aa0d94999821b044e2ff4b6b425f879e4e64380804d032a0d7c92e814d027602240e886331e5a097c3e496052726141a12fd10b094a4e449378683086e49dc2d68584827f0f3417640a5827e09b41e780a506ca1bcc493815526660b1c2108b8b04be11b496f821b28ed108609f826d079e029449382c7055211b412fd3bb08c5029609f826d05920b1c0aa83cf07360e741cc870106a20d7c0a6814902763f6423191c3006600b4218864509de11b40598adb107e0aa414c8325210a074484190f9130e4a8c0d486532b8a400c9e39671008202943c087bd04be08d47ee972d2d5d04fe49d82c708c6108409f8155079e0e7438086431e5a10fc33b8c03016a53b42344677924e09c464f4421873a0534380814906be0d8c09f82c71fb210c48e1846307323cb40d28c9f0d0a577a09fc2c7079e0a8c2109333124e0d9433b813f13a119de05a8462887f476484281d4816b0d0c1a086f7079e4cccb6e84e5016910860a681491fb23fc423142c782aa0e74163826d0842249c329843f079e0d943798701171639e4842961325be156a21fc39d058e09b421089270ca60f3c1b2933304da0aa4236829d0dee1bcc1e7839b05da57a405680a7222210fc5238677146e2ff221fd1112b1e123c35a843e8cef1bdc379958d2af6542a210c2c706be09b41ce87010c8648d4b9886530cee3d6c33f8027084210d4343467f8c860a24b684677a46a190c09d814906be09b41e7870105520bb423695e9014e0aec7248b032a1639dc51b857d97fa1ae2163c3cf07360e741cc87011e5a0b1c999857d2e560fcc73c867704d209c41ae8e492e3a400c620972d191d19de1e783650b621bcc29287b08afb0b1c32183cf02aa0e6c1ce839905460a741b286f30afa16c436985250d2d16c61e78365266616c4b8592c3230e07522d8c05d015e24d22becf2d1cb6249c1f983cf26663cb4321857d280e393436a86d314e63a8cadc93e9119d15f61e78365266619ecac7805d015e2742163c39d1e5a0554380835f2e6e16c4b94813b02920d7c1b1864314560e64380871f0df615f433b867f0512009c05e8903058d19fe15693d51ecd19de380864306be1c7c37d857d257a446c14491b68b635cdc09d814906be0d8c0948399073a28ac796815507361c0434c82a9053a19dc1f985b10cfe585c6208745171e1594b9d467f8cfe)) (q (ReplayFast.packedGroup 6 0x2c6658c91a69e3b4fa40b7834d07cd23861f3834d2981233613387d4836b15d49ab86ff07824b3495189972ce623840da908d01f22332592c4410cc103de804866f1f9d02c61e282bd0222595c6798095016241848e68fcb01ed2c76b2b8ea501624182565c2bd04bd2b2656494d515952c6616291cc95cb178cb7c4a5f8e0a1c2c57248e18aea238485b46598e5a224c32c865b1082297c4b39679148d2b765928add1632521c58e4f058d8a2b32572c6c515c92e4e82c8b9326e13c06272963711ba1bd41bb4efd8d8a2b82775c5751db7450495186c92ac926de8c088930ff24d7c7f086c9136d305e1578c169d9f0ce4a824ec18696344a75ac3451d4b4a0487f81109d230f4c18b87669d1b170c2df4e898fde1f8c32d941e965f1a6c489951528522cba73ac12b17d9398e599942917f1396e0078e4d97d22e02723c2c104a1390e225909c9a371b143618ac6982f305c6474d0d81fa156a653c727194e1a846864d138c965a0a514c3d114512bce3238af297f7167c5fd4cf38c925c12034c57700d1103620690348d13003c3444cf1801e450a4cec063133926fe9999080879f0f3c4df4ce18612518a66bc00f240932ae0769088993f1d348674bbb97764f9a108d36104210dde1bb8d4099371c3c8cd4307818a4be207bc0f7060d323e3618cd498c758dcb7984ec987f1bfc8514c39a20e185a60bd7171fc25b1260ac2bd11ba57bc2fb852f2891301615e9283214a2ff4b6f4c0387a61b242fb4be98d862d8a582c1730daa53ac3048b0497a718f48e24bb9815a3f8a5d9c137006929160a08a449753180c274928e973b5af431c4b938d923df25c8c2872d052c169ad8a59123d2c0e0db8cf295ff006c0a5806a95e70d1cb4f4ab18e9e45f254dc2c522492a1e261863094bf347c1ed8ce8948f30b41ed8c229457326c89c83d12b2e4bbc19382b705c9263658883db163d259e9b38b6692cb45549e18339173124eeb338b66926b0f1415e878290ff21fc92049278e8a2e7423b879292130bdc8d148fb97fa0e72467c73f03aa088c3a748b38d86229e3628ad690931b1c5e2483f818252ca410c0a725751f5615d87828f934244285479b8f361bea3d8d643267a29523cdc25114a91dae3218a468e07137c06c46878026589435e46859d6a11c478e46838dee4c9233bca590c7116c63618cb68b0b1b0c60e45558e3e4e1c2468ae68a2354ecb5244f5817a022217eccb905f9137622f92b889171aec35e864909d910e601a9291022a16ea21bd2a9037e595a210cc15182d0f365588a9287873b6c77e8e471dd63b0445f8f00875b30ec814439dad920264066964100690e6e2638596871314d4b464365a2a214121aec5c920ae0d0e2b38cd6868330d43628af2801f0e24007428586760f549a0427194c24d6452f426d8d86314a135cbe9172630120b9c6432829053e36186c51611050e6898c62827739b40be8f4c824b1b0c3628af6816b39d47cd8faf1f2e3e947d18e4309461d4a052c4dd09ca5a32007c00f014a0e7409280b526224d0c1e6826d26e604ea05ac125014a02d413683cd2686050a09dc26b06be053cada80cd2dda0aecb0140b5801e049405a80a507320e6c98c813b027e0a140b9869b20da500c36286cd12122b8448687ae82e75b04b71413f95f61b14637413b977234ca092c0b5001e0e641ce839b024a04ec69e8d4318821c341648abf1a6e29345288c7917ee339c61e863d0676333409f87ef101622a4aea837308061004aac82ff02b203ac3659118827f1fe4b408fe1075a159c157819f2cfa347209dc125079a09b41ce80b5001e0e64950813b2ade1cac449889d0ff2204461f8c7b232a2fe209dc00f2542049405a83cd04da0e6409d813f04e21a6c0b9872c84e30a143958893113a1fe44088270850b0f5c1ec8b9884e30f3413682c9073641b436586cd04e246548c6957d12ca25a453e820b040a4462138d06d0d9a500c1648b99132226343d74173913a204444987f9263904feaad8bab1816315c637872b26be0f7419d863d11221b24a0187632d86178c2b396f918c904ee61c8bf3114e31d2092c39d26220e7405a800f07320e6c98c813f02764fc44e888a5024a303209fd2a104e24fc40b9813f2a6630d4a8a955b2c7e1e6c4524271a5421cac4498aff280609c43628ae1163e2c444b38af284e34a8466f8bed156e30d46378d172c7e1e6c8c1414981862e8c410413f8d8a1a6c597413b93a22bfca01906d024b178c36496f8816b0e7409283c3257a02941cc8701086e049419f83c3257a02941cc839d0e020d8c0a4813b019a02d409f802684d31b1458a41739742460c68d869b1a2d04fe9f98ce0824b0cfc1cc826d057a0444192943a816b5a0c162828504bd01de3628b32801f029400783cf246a02d41cc973104da0d9437c86f3024a0e741cd8143084201dc6208ad3171e1d14690872d1126224442087ed282e536c54d8bca80ef0e6c1e7800f016a09b41b28343014a10840b9923504d21b541cc973107e61be437981250d5a2e2c0a1864300ee4a9c243869305320a6c09f8a910aaa157430d8ea31f763cf47b18e8f1f3e01144594077879e09b41b286ad0de60b2424e80ad0102017409f82eb0532589caeb8e6f00ed09a61a183410de609b432186ad0d1e464c14c8035015a04fa092c6ad04da) (q (ReplayFast.packedGroup 6 0xf4c36485f718390f0e34d8cd0876b2fa42d886c30e5a224c4208a991e7a34ac9e84361adaa0b0616080b50d42057c3a68229268d0b061cf80b50d4257cc160815f01660cac88e936f056e0c9c22d94f91452138cb1a4327816644741e588e11a210b0605a86a102be0e7ca9a8b2f0e5a224486482c117764b341938a7116f62cf45b794a916e90c9ea9a872d1122432473186c51e4d0b067828efd28524434588813114cd08be0d68137039d089626f85290a0902d611780b5187e305c11786ff016a02cc397889310da0b0410c8225064e110422d933d08324dbc23682b704a60364330937509be18ec29486b8864f0b041128219182e02d4a7c91c12b8e148c8a28327058f0adc9b742c1982e08bc05a83cb11d64b7c06f813d0582116401a917d057610749b742c1845e305c05a92df027a0f2c06f88eb29f2138c01a82bb11bd02d605a822f0dfe0a0a05ac22f016a06d63a6875c816b0f2c60b822f01be23ac39380b521c248cc2b9815f078606d4160845920c22c6496982c707d20fac1b0864515d616e21b0c6ef019a0ed45a042c1a466438495982c1027a0334208836125a6418427195cc86c30d845d1969487870f2c39788930ff21f8c1e14409a7d216ea1e1cf0506823bf473183dd12bd0d8635896fc85831c0c04440b58796305c11780df11d6102405a80691631037e0a594e6816b08bc4758c17079630c43978893016a07540e780a9033e4b9c160864301be116cb22926f0d7e1b245fe9465048e07e47be85990de21a4c9ed939906c2201455085fe86c3214c69342c18796305c05a81cf29ce075411786ff0e5e224c42987f911d61c9c39280df08b659141608e9d2d1a0354ad942c1833e03340d783411dfa45ac69340df816a167411740b5982e30c4204822f11d61bfc0a2813d0296261c06680b501be116c2ca962b05821394b1e8e9c858303341e583fd0c1e3c8416080c101aa08040448493037e085472e829d05460aa473f8e7b22d21e12160c3cb21ba074486196450af9037e60b8c31045e23ac0a5813d006a02d479d80cd028a261c20480df0de215d43078077058208040df850b16fa2b644dc84bf06c10b061e588eb2b6607448618da315ea579206fc597045d02d660b8c31045e23ac0a5813d006a03340a289870dfe0f2c39f840907fa1c9c56485750c1e01dc2ca82c101a6035410096df0dae126c0df824708f241447e186b105520aac24e83c308262ec405a80df21963c8a160cc17045e1bfc1e5873f027a052c47580cd186200d4564857500ee56cc0e890c315ea141426f80d905825b2456cc6c929ba17fa564c7270e4a1cbc4488e9d26561394b6480770d9217fc5b486c515b90ed637f813d02960334b6f82c5076a29ae52a80ce881308bc37f84089377045c67c42c7a3ea0b1a1bbc2ab099508be60b822f06ee0f2c1108f6911c3089410c80b3065644749b782b701b2137ca7c95630a92472c0d2943491bf0cac9b74377982e08bc0598376911b3054b7447c99aba22346b9470381fa442a208c1a50d760b1401a43318282539a117cc17137608bc198841f21790cc620783cb04423da410c82250e0608641e5841f0e7e1bb49ca83e718ee1ad40dd8506845f26ec60b822f217a10441e586f7274e192c3249273234e0cc402c81d48663192c32486f72dce49cc35b850884e31394a98422f873e26ec1e5822f07d606a4470422f8796305c7b4822f13761d841fe872f1126224442087ed11be030c05490c30662075468881ad27d204a467c89c70f92057c362827115b22b249e396711e921c2c19b909322d20bcc1b848df845e1cbc44988410796305c4dd87610d8a237c5908ad1162a527c53548df8796305c7b4822f13761c0c5fe86c50d921cbc448876115d63c142ff906d07a63c7456e88df13fe16e246fc6b511be5b9a56ecb1715b91c0e35d86b905861c0a575c61522ca57823b0c4e5228235040d881b30ec126ee1178c171376086411089b70c864a84396889315d64a8436283411e0a210474b4aeb8c861bd427292a3132e06ec9f493770a0e5adcac949bb845e305c1e58aeb22ba26dc37a86e90dde190c74092a123f21cac35e889309ca26ea576c4e522823df45fe968c95d72bac1fd89b7073e08bc32192a10e56224c60b83cb13761bd427289972aae06bc57680af01993df627281ab0bbd26ee9508f0510a6210436289bb1d2f4d7432f898c936f1b144db4af591861afcb6e86b9058214a45fe86d695db079479b811719f24ddc86e4aeb87960ff439f842329060aa4153839f1b86375c7098d6103ba00ec8b18e97030236ac6ca93e915d30454a6049bb95d62bb457a89bb15d108be60b822f01661036114837787960e7c688911c845f08a43a68c1707961c9c39f90770dda1cbc449884110a61b147c3822f0bc63df41e9837728062c54b4d8b20845f4d6c958822f0a9644ac43e83e7035210327c3c6c50e9a42f44dbc3411dfa26dc5994f7d8e9a0f2c39f822910fa0aa47be94831bad3df648f874d07961cfc2a7854b0aa638e435882a9053a198c43e8e011bd258540ff8f871be901ae631806b05c61afc35d852f2b0d3cf654c8131196d3cb6a9f912a92bf429ca70895e982f323c8c088930796274419587f92e2e2fa48ac82530222305c17240038362000c94e4f2794ce2b8458f90bf1635) (ReplayFast.packedGroup 6 0x74c0d482312d12030c08096e913a21bc42bb85730dea590ca2989bb28ce0a443ae40198de23cec06380bd003200ac11895af28b61cec8f687b102c13cee35588c089eb006427a4f278bd64ed2791c6ef0dee56fa790c6fb2132048c4634c9b87ba326a77ec0670126145c3c548b985e222e274ec1d503a2045c4e34e97a5e2166a68cc6c3177d329668c8ca51a013a1673c92551eb53506120800f04e917fe883861884e34aa437b963683670f1c27282711a8206cc37586f5210617fa740d389092539fe0a2898f0446075273dc54f28dd2e4e449889110a6419c5c9483781de446441b82c909de012a627cccf178a0f646274d19994a3462545d54f174644bc36b4a79956629e41ec8a8a9cc755b430c4e5d856e0baa6d1ce851fce128c7f24d2baa9e454a5d8c1d51762074a693c01b2dc110f621e84ec9a27553c9284cd18e7607940e981ed1379316e29486d6982f00bc00d8274982b04ac83647cf8a5a185217bc23b05ee1f3a5ddc3d12d312e465c892c0976307b4b444b91a1ca4d625a0c5292d192cbe9de80d896431c3496a4b178a5627fa536cb4d041a29b258ace4f0a0d2c1618196d895ff06fc1744af589d60e241e14aed8ace4c9a575d1c12ac6110426b91968d8350342ab46978c862ff406c86c10d2d02fe1a2928125520fb456e8c05065a02fa56ec649035a033498080ad2cad0bf617e8463136e155c8124ad9988a1f224c6c34713192b260a58eb10b352a86195931094bf2724a444a3188ba02bc9bb49e5868e0a1c84c93292d9913760a584dc937701a48928461029616724dcc34525011c4e2b287130dc9120684b84810a1126de69696491959263613395bc92cb4a8c8a09631132e30440fc8a1892bf15d4a444903a54613941c448eb80ae09d2470c0c50aa25c3246fc34517212336b6486bf0a5e29fa3eac2bb078501ae0a283d128b65674942845f08ae1bd42bc8a5500d61f52465c0ad15fd231690886bf0da6561a44cc019005a11a4ae3462d8af618b202ec0ad04de020422f814b00b91f267a988d28f2f088c31c4761878e514c3b08b188f0b138c22a850488270f1c209476188b25bc23aec3c70042418454d825e8e4b013c234470388d23f64a7346858fc61fe44af42c79206003c8e0956309be191410d82c68c8b02cc1e892df1376074223cc0af22290ed6b2281f90bfd01de03b83b507a211e437f806901be42148e0956328a6026c272912504ce18ee32587d481bf01a41e8933725be037c09e912526020aec4b14479801e01dc1f4872712060e941da80b307a201dc111833125be074408b80cd0c8a153c0af86a1033211e431d464587a24704ab18adb09ca2332163cea328ee0b1a1dac00f07d21c9c1da83a48c0709d412092088bff141c35c86bf015228622bec1ad077d0ed603b83b50afa567427289030c0619142a585530bfe190c9378aed0c0a2ff22ffc07707d25674322854b0a6e139492d815f0d421c9c358872f113220acb4686f504e20fcc2ff90148c8b139446246039ffa30c22bec3b500ee088c30192350c8615f40a290e1250a586437889e50512519c9ed922f25ce07f4b7f81ce8c070ed403b82230afa0514942859d0dea180c2a5907d2d19180e31c863303ca59141c4457d876a057c35095350afa1ca22ffcb8f0e8a1e4c2259054876b01dc111800f2406153c9a394cb010e558439d89030662180c2ff8699165e4a6ca4e9535226211043968619112607e40ff87e3108240f44c6896704b60ed2301c4e50c06181428380a901b25bd437a80cd035e265a2ffc0770a9e532c2ff86ad2536110434245ff80ee088c9a3872f112621040078a5f0e760cc4a6589030a9e558404392030d0a1104282929b099a137c00985b50bfe4f6c322812912ca24ea342c72f11262104362898c8c8b033420891f9163117fe09b93f687130e2435c40778e4e0fa400783a50e4e0fa400780770d42057c04381790c8a02cc16487c90bfd19161f48727001e19141d2465989c600d2322c72707d2003c03b86a102be1a6459786430c8a13948a09631081a3db41238cf111964f5428346458e4e0fa400780770d42057c597907f299619143a7860f29ba38dc97f4645801e01dc69086588bff1d3c83c447184ce09bc62d9300876b3b3c1aa40a5a3323f5a03bc3e90e4e0e940bc83e90e4e1d3c03b82c9016641e471c8d73055611c46ae4077814a1cbc8708076814b029432183b5081a26da052c3e914be1c9c3a783b509ca1914052857b24ca1ba42f1873f2d5a14dc85a972280ef224483383e900ed10361e382710dea1d821dac3e90e4e1d3c20685ff00424bfc0af86ed010e19141da8e3905460a746899137028256aa322c3e90e5e224483380778d8a04fc77e80772e46516458d463b81660b240bc86848bff1cbc2bec89310821b1458f94d5162111e615195d888270cc41178410881b1cbc44988410fc61b147828efd146226344fb835322b10fa600780b48787341410843b589c6115432494ae86c315eca5042c18aa2442a05ac3b506c202d4350815f05820e7c195887d07a630fc20680a72a6a0f2c3a6913b045257cc34c83c3160a2e2c89594bb0e5a224c3f187f912be308c5428b992c7630a21dac39f016a0d841609535076a54d4396889120ce1a840af83c327c61b0c5e48cc919aa330493d87972cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c7ae4fcf8c86426a4d8c17913612a6e04c8a9a8f631ec42cc4fc3ae0627427e0c2351ff1043e34d810e8fa71f4ca394a3b818e28ea241c64909053ef6321949292830f8c3719500917300ec4a088b89e7704ac8c04f3587ae1ed24a2c84110a6251217bc0eb05ed2b2e1e28aca9dd715cc56c4edb87ba4bf2479c3ef11e51d2e3a5826a99cf350c1eb8c789627358471284a31c392b3e0958faf19ce3b6c69e4a6994d22b3c0988b129db704c46564ce78256339a5c9d11d0e9d2d8e5029444941f1c6479d4997a6ee15d495c81bf132d261e1c683e8930351344c0842292cf1c349db493b857e50fa49cd12b2dcd23f639f86ed07710ad615a8aea8aff123438f857f2b6d23264c394b70b3518b64c394b72afd10165fe84048b27536c5e5458fa7323a721b0c20f1192189a0b9c5c72b52187a05ac173170202d45b7872916ce41944498841282e2d8c85884e5088253e47824173970202d45b7872916ce41944498841282e2d8c5ba86c50b1e2b3205acb8106c22dec2c98173062202d45c2941917020d845bd859302e60c443948b67016a2e1431e88930d862d8c5c4854f113a2044429884111221c1c92d8b7512ce159c2208763066a141426b88230b92067c2f186332562080c5a8957d0d8a2d1c9548acc82e71ca45b3844b0e5e224c42086c312ce496c5b140b58b262e043568b892302224447e817320ce2cf405a86c9260a2d422c9cb81025601dc726436186c21ca45b38b81170a5064361889311362d8c4208867127204a42c9862d127524e65c086c316c62e14a0c889310a621043628acd17120f4439489390882259c2bd8f3492731ca45078b6686c32e041b08b5112721a6409593fb02e62cf43649069171124e63948b810d861cbc5b188931082190c5c9844112ce15ec49c4b938e522d9c5c0872f1136219c44988410d862d8c5c994370896158ca50896697272e043618b6300ee23f41884a0f928a02cc9bb8b7486c32e0405a812b0d861cbc5b18a0f0882226c433872916ce190c5c48b5b06c22dd25adc5671725283e3948b81016a04ac397889310821b0c5b189670af6190c49ccedb17111ca67268b810e520e3405a472997121ca45c087270e9e45f47824729970224e403b872924a61164507472992721c9c37f90751f7a2d6c5ba9181112243248338b8100ee2d445b78729100217cc2a78b4728060f4c3b04b5b8aea160c77593ef01991ca65b78b5b16a21c144009569168e2e141a2828f0e422dbc095872917124f244484fbd970e04ac03b8b809f733c145c04f35a6662c0479a92a2928b159cb2f487187a202cc4a289628ce71c1c43886729f6700cc00f82749f5f244c5c34fa381ce4bac01d91bc9f3702b41744f978bc616ea7c3c3d7182916be1ec93b6824316bc0904f6d897654aa7a9c5330a52132a4e1c0c306124722412c9c30c1d1e863d0882524613cf629d83109b37170c83e4d9581d6474a654c52521d1063608a804d031a32a2657c337266a436a656cab70d362afa654c00f02a1146628c84da807f1dcc3bf803e9947365439f4c9d8af6508a2efc4e52282240c1c4968d0dd6177c29496ab0e7d2c0605993770b0613948a096ed0d7a1bd437b86e90dde0adc4cb8b01242a0bb24a2c1d3055e4eba472c1b1057a2392197d0a70fc2457c19c83d112c611b4157831707620cbc0cf8203128932561ea87b4991b49b4ab58034990b04aca014583835e160c4cb4c4384ce5102607c1f32d112de63f090da969f099c1e147d587a20bb417280ad0fa92c06ab18d9b0bb523964728ca092930f4405394132c251ed63da8129214e1f843f1915f1016252491147b581660f4496f81d304061ed2575d09108f22b6a549d0912ac509ce5659281062a09ca507d2ad207e3ee24fdc4fd20fa27ec8a48463141e4e4c95f4a6f988201dc56949c5a46a2ff24dac31320b65b7a2c7c56720ca224c420885325b2163c85841278dea1bdc09348f5969e29bc1068b7891cf1c9c09583e9074921f65fb80b517d91d762e1860e8da30c0429091b50e821b421d0c3890bb5017e084805e8723052c52a4229845221f49718f3686230c44656815f001e1d72125c24b214d0c4647383a1193a0e8c54993651886083447a8391194627141888c8d181e094c12d8b010573258c15c89ba872332141d08c9d07462a4c9b28c43041a23d4657839100de26d429b8aeb2ac6139464a4c8d995e0e8464e839108061f9440486dd0672419c60791750e8e32342f185e919512ede0ad90d710c21fc42f1880d264618d24d5c6ab2b010e86ae989b4872332bc1c88bb707b20e821c8c3d30722303c65189b913550e4665783d70722310a654d30d192931fe38883712aa643ba514c33707b2534a188ccaf06720f5c10694d302620c446424865841a21921d0c3a118850a463f1884105210c46a68831102524ab46464311862259da473c00f16b51d766578ca30e0a04ac39588930eba32a451486c318fd1d760958caf0e0a1cac4498ca316b61b1458089c50c86239c63f80b30eba094caa38695181e04a44dc96f32dd23adc96f4a29994618f46578b5b0d8a2c04095886d0eba094caa3915b0d2a198460783350252110494083ed14511d76059872712c6595c157911d2ddd0a461ab86e3287105862d28f7880330e8c35580190de2230439b873b284a) (ReplayFast.packedGroup 6 0x100436485e3040603ac18b96ed0e3e10845b495470fb64ad217dcbcb16ca307cb2a941e84772c345848ad728b22c1a087c6c307d201dc362836118a6313457b8b9f0052311c87b889120ce181c5ff94db2c42572c2f7810f001e2d2a087d0f711221fb444987f9021e488cb3c936920da522c11d82fb0caa193c08681a28c0f0f444728c4b0bd22d6c37b94fe86c301dc362860706c24384016927914ba2c3456b92ad158e04a451443618c0e127403b86c50ca6323c1f4807716160d8465a8bbd0d3650641ec889328061fe42f185e91966239496789d318250d8603b83e921ee224c448889b10a6419c4338361178e252c4a7869b0fa62f0482c933b0ca24b04b6586cd03c61d0a3e9d0f7113a204447294db171a41b4452957d231a1b242f18203062e1e0eb76871e86c341a436496ed21ee22448338e690bde178c44d8867135e0f64ae5889d102201dc98183612a46080c18b82f50e3e273c4e691188e3f0f443ea90ad0785194e321860700ee323cb8b8cb707b243dc5ad88a5198a178c64e4273867e09ca303c07728e915fe03b89d089bb1a84721441f89ba3ff40d88a9b20c20efa20ec5050a1602bc32c43eba0c2033a10aca71214e2a120fdc8b116f505ae2169444805b15cc2cc83a90ae60f440b58ac921c2059437f813d0e7e3ef41d2841f1e6e00b413382e320461afa016c16b07a2059401490e1075215cc5648597005a04f47de83a503f60feca558a2b0f06416c358940483f7059401686ff21c205ac1d4814d07a215cc5648597027a3ef41d283fb0e3e07ec50290ab145507ee0b283d10ae61bfc38f92d30afe0d3a016c5730b2e04f41d483d102d62b24870802902ca07eca558973005a40f41a491f507d64d6ca6193a6805b15cc2cb90e11592107409e802d085a4914379871f2e22340435885b90a4e08520fdc3d100420d2421692450de60f9c0fd92ca891303342448348883b065404480f303a10ea692990e1255a05942b9871b2d0a10b409e936521d60f440b58ac900521bfc8be87492c02342c1a481e12652258c5b1416ba1c205942b986ff012e4fa4956814b027a06fc1d4871b24a616f4216803503c205aa10ac21506210ea695681b9037e04f40a58097005205941e886ff0e7e0334303874f083a2ac417482ed2dd2348c7a582b7052e0a8415186530aae041448d92ef21ba0354b4683a9086a2172303d2ad027a025c0a580cd029a06e4870816527d21bfc929860718320af415d834f006a3d2c3e994f307513066870816527d24ab40dc8607187e04f404b814b019a0f440df80290ae60ba435f96c90606408c510947f217618247a9463b829604f40df8ab11a1515fe84c863a891310bcb1b402982ca1bfc870925308be1224adb857f005e00a408f8e4889131224929845f08ae48cc2b98599027a3d5c775848f04ce28aa558d19f05d9122624483d1255a494c22f8457246604f47de8f571dd60aecb76848f0d7e14bc8438aff2b3d122655890e102ca0f442b986ff0e364ab4b4284891832099c99482e5210e5bb260cc3d121c2494c22b845f26ca059460c91251f5300ac0148d0a9f3300cc247c64b091d3d5e015809901924d5c7e78e7c9c9f026473e448f857639f21a4c03520c245321a3c13d006905ae994923a82cb15cc0078bfb068e0d24956903f02ca026c7278035086a05ac9ce416597f61bdc1a38349207e3d2c39186bf013200d4247845702c93d4e30090f0891f3d4c5fd86f70d7e026481f8347069200d482595a7091e0e227a9d03f17f60d2400792ad0ae64e727a5c6590d7e026401a845929f1196604d86589cfb1aeca9286be97f72fec9564d2386564d349804d0ba8f200d25fdcfa9027a052c7de43918b3a165c9d18390843308647a54bdd97ba2fec6854ad195a2489268ac4bb2449340689583ba95a314c492786a9111511a6234805505d9092e538824b15092b163618bec95872b0c56283dd15a133ee10a952b1cf131767a9968a97b340dc7cc90469743340461383d718b91dae390876a8d3b1a7418849f5801e2e1a458d0a7185d17d60078b7a8b23073c2c888b0850732b4094800f1f5e04c400b90031f91005e656800f1f5e04c45d0936b02524ab40c3801702560a0c1d24187aa2a056ca9b40178252209c656800f1f5e04c45d0812b0bea005c0c380712b11061e09592ad17b232b40c387a722d9005e656800f1f5e04c45d0936b104e04a4101817b0302005c4fa812b255a4afc73e812b001e32b41d288e7079639d46918cfb1a2a517c0e745f5a55a4fa40ba94b7039a594406085f50b3539f695685990b3a52dc73e49f5840627d273ece6105363d5a4fad31125be3f2200bd5f3255a16642ce845f0de21bd42bc8a5513ea04ac1438d3d1eae005cb0d80d301aa18cc90386d70f1a39f27abce611eae12f4804c6691edd27d6007953d1cc259bc4fa5003904e590c5d04cad995a2aea800c5732d093fe602d8cd695c745cc6174adf95be0fa45714ff1801e3a727f6c1ad19e603348e6947f0d750e9600783a49fcf1b747f2c12b0e553f8e0be8f749fbb14d44124fdba69e436a7cdc70b29351d2e3a4874a9b2b07746ca4939abfe24e2649c3d11f35232e1e888ca845f0f1c11748df8c96237a410c3d11041191e3238c92836706cc2064b87816a2e1a090c1fd02411b4e36991a89ebb)) (q (ReplayFast.packedGroup 6 0xba43438ef11df20a543378ee68c23190c52486fd20f20f44049808d056e1adc4df85db1e2e14c478386650e6a3c521d0c093011a02444e286111de61acc1d0461189d21ad484382e8891f06bc0d583d11f7a123c01a8ab105765bb418189c52dbd123e0d78fbd035600cc47d8af4873b06bc0d58211014e0f4452f823103aa3fc48c7808b0126023472e80d909d23afc76c8e4502fe5c6a108c0a707a2022c1d48575250a070c0d581af073a176c27584e9091e15d41d49285073a176c1e881c3035e030c108859b1762252455888c6842315d42ed84eb07a21bf40a582111f7a0aec17596df09cf1c640f0448f87a208c406c81d5029618ec7de8302873b0f440e181af035615d46088611104a14d411896ed03aa052c1ce41c383a219c40f9895e8247023c0498091134a28546178cdd24ea4ada053c0a70246023c0498a2d135a295c50d82a50b9a17a442b88ad1cd225a41a292a88247029c5168a57135a023c04888e513224adc3fe87ff10ce22bcb3b8a0b259e178cb50962111c60e5c4b440a78246070c0d581af014e02b47de86b90d7e0aec50c83c28387070c51682a5811e024c04889ad14ae264450d90d5256d0a4e047809122be0a4c4d18a23256e2612149d15f10a2023c04980910b9a173c94c89988387048c05681ad037b3ef4b1b412382460ecc0568b4f0386048c059829314ae0ecc0d0808f037a26a44c58a1714060f5c97e41a1836e16fc37e871b0342170421e80d5082d06f62df82e30766230c37e8091091e292438c8643118a3c8415281bc891f1c34047809114161b0c2f5899b231625ea149c0b31f3206fc05380ad011606a40d68405149e48e4af1932d13720a4c21dc9a90d86266a149ca5705260c3636189d88527023c4b089eb29e2285a0e1c0b329f9048e045812302ef029c05680b311ca06a40d682bd022210147cc8fbd1609048e0458177076606ec05380ad01660f44186843b024655c48c881c3078600d42df81b709da39f483980d70a5e190c9078f230d5e292414994dd1fbd10ee1d980310c92120c27584e70876437424786b5090610ec90786490d5e31847ae430d82ee02b41868731001e00c4045843b0dfa033c1ca95ec891f034c37e96c92dbe1c6434486ab0f7d0c3604581772c8a0ecc0dd80ad01660f44091957103860f0c01a85bf036e39f483986ef0b8202440de41c3814e02cc24796ed035613a44e29086824706ec05683d10dfa0aec35b803520e6048c39886fa837b0e8c9cc8da311ae3fa20bbc6fd20f1006eae9801a823b3bb478f866f1e15006e007801a809702340488ef480371f540e191130e924bec42e854d037a18d400d81c103f2012c45884c9125e1cdc30c86ef0bae5a32025c3c7023a06dc87a817680371d2431a83c722260c340e5804b23b24b0c00d801f116222cc0fe817721ea5992459c08f01263e2a458c19d100a238a186ca49011e02340488ec919fe091c35a8ec71daa19bc3338ecd097e3b4a0dec54d01164bec3a486fd011e0234048862b24ae06f47518ed11d9233fc18686b51d963b543a08a5690bb4bec1e38a490e921bf4047808d0122278431896f7044e495c0de8ec919fe28641238ed51d8e19bc766801321ea16fa3eac9370e92070c9a3854f141a1bf404692fb24ae071c4718e7b1d7604c44f941c3838624da3e9d3eb1229070e97d83a303850fd63628a3c83870f1c42e83c7011e02440e187d321ea1d249569253038e072c0e0863920fa33fa0e1c3c70faa070c047809311fe23c451786df0ffa04a442b92bf12023aa448841c39162283c1e389791306023c0468a4907ea11dc78481c31f1122c60478091224e227e12d8a3c90bb24dc47181310dbe26423eac08f01221f4e47c897f224e096c4f54743ade60af479646dfa55628ba329d36514a1158610692c086c31b0c362807706c22c2a210c2712c8a231cb2b4271857a2374138947f0d790d860af86ff20f20fa4b47423b8dea15e42ba85771f32318c465803482bf1b0c035815f06c208ec03b83e90d8a1a8444f844b0e5e1b7c2b38893113a21b43fc88110cc2094c5e48cc5161623941e891951839107e5a18ac711ca2d821b0c6c300ee32da11dc07707d25b0a035c3e900d601dcb61406b821e01dc2108d19084201dc1f4823b06c2107c1e395af0c9e2f0c03b806b0d862f0453b820d0ac1193e03b88b2884301dc210814f06c20fa411d83c72b5e01dc393860780d60e92210c3e904760d8421086c307d208ec1b083c72b5e043c03b86c50c0e2c1c0358a95041a4f3c661460786c2067c36183e90476107c03b906524fa22448339459198d10861e395af08420b143e4814b188a117c37c945b290110861e383bf08421be46224421878e0efc1a587c8883f0f1cad7841e86c31b0c1b0428582b60a121b0c23b021e01dc36295f3161601ac6608c1d179233249d28a988477043c03b823b0d86330403b8c83196d0bee384910f282d08ee361800f021e01dc3978893108208ec5e58cbb16ca330c19b89f7216108ee03b872f1126227440886c51122419c11d82fb06c22dec59c945916bd0d861f488e507a21cbc44e8811112601dc1b0924922b20cd45df8f1b17810d86690807707d2094c32a81111d4a0c5c19a87672a462224b8f856517790bee1e88d210ff21f8c03b83e905f6536c83694032516) (q (ReplayFast.packedGroup 6 0x14495c81ab83561b142e7890081a3029c034808b014e006c3fc8a2f10a621b40478093011a0e8437086e3066e0ea41628a55068e4cb41ea844108b604ac06883791d760d4c3308ee11d8a285c35a83b70ba23b943688ede86f3022c1d482c5265a023c04983790a023ca41a98f7e868f022c1d482c5068d0ea619b86e1075e022c1ea83a9068d0f561eb801a875f0cdc370801b01160ebc1ea8501265a0ea41ebc07712c10f5604980911f6a0d4c79c43af811a024476e83531d750ea600d812b011600bc760864b15e6104413b8a490d9219ca1d0c0a701160e8452a88df003601dc51e43a1814e1f8c490835686f3022c162944e861b070c44e88110fc6022c15e830d19e62c740e1825306b60d54094833525020f4c98a8402861b070c1fe88e50386029c44e88110fc60c341298ea50df20cd437b8357126a2282186c7e310a60d54371830d0357023c04985cf142d029e3fc837903560ea44e580a712fe3c041d089ea814f28bc05343a187520de44e581ab113a20444f180a710a61f8c04780930742094c9cf835487530de40d5889d1022214c00d808f01260234048882307520ebc1e78a17001e06dc15e8077025602cc9b782a91ded0f3e12983cf05d3003c17443cf9e0213943fc87e310da006c1a88355042201dc37094f902562c921d7c093011e214c41187f903860ff41d743c3945e23944bd43a98126023c42988230ff2070c1fe83a9075f273c472897b145e003c49143a98126023c4298823073a285c1d0800f035d0e8600d81c306a206dc75a8076873b1fe400d8093011a1394780800f042201dc059846d02560aa478a42e9816a006a0d5ca3d05d228f436288f70356024c0478853104624043fc8a2f036623c21bcc6c306f21b1c482438b83860ff450b88e5001e08421bcc379001e24c21bcc9eb0126023c42988230ff2070c1fe8351142e239410842e98d8a23e20d3c1c307fa0af42fb88e5034d0a960078914852b023c04985cf12b1070e0e189ac85272584a0f89308423395449841b790a61fe40478093035e084451781b68423214c3fc897f145e06ba0e1c01b130e28f20dbc823130906be0478093124a208c49541ab801e23a20d3cfcb0915029e0078924803f1b0c4b0401b94a2194c00d8395001e007c4d680a70dfa022c0d381ab12ba2dec0d7871b074623640db8cdd0ae6494c95688bd2d0a04f421683ea836f023c0498823227a53920d5c9ad003e003c1ca81ab034f28544ac892b1446069c19b83a311aa0f8c51489fd025204c495689e2835725a452b83d9035506be047809314662574a748a008357023c04985cd22fe572a0d3c95907b2288a0d0c1311451048e0988cdc803f029c00f81b3023b243436389d8814f264451680a714ae26b40478091075e1fe4405957d041a0e8c47140a794ae04741ca80a6823b0f641ee8974814f251c1eb894280971c6488b402789fe4b0a00fc0a7011a024c78881af0356007c05386fd011a009c06b80d50a5e14ac1fb804b024606dc97a841709be1adc37d81a10e3a1c641d08a4920b60a5408e4027804e012e0538a1f03560f44025919105d1012e04680a7012206ac0258eee804f06bc0d5801f014e023435a80270e361c7438c83f31492004c82d8123023a06dc15240278356007c35a86fd004e4a5c09192f5082e5ae2091c1af0356007c053808f012602347688ed51d96070c3a083a91366266451189f907aa208c4b888590ffe28bc1c5893e804f06bc0d586b5014e0f44045808f011a5bb435b8211034a56c40918ed11daa074c76587410252009c1ce412387a21bf40d296ed0356007c053808b011a06dc0f681a703aa0f3c01a812922f2232c0a0839d02460a4c3f0967104290a9614a83a0842306bc0d5801f014e1bf4ac385bf09da10f40188379036e3cc40d083a1054a08444d24295852a02340e18f0d0b4a3b0a1d0c08d1e063bfc75e85a5140228442f489fc86f306bc0d5801f014e023c0468ed11daa483c0e183791d95070e3a082951466179451141af803e029c84a81af01aa07e40f981fd19fe2534b5f860e835f007c0d580a70f9e425437e8cff25ea0ac437d8615011a024c29a85310c863c5c7838a4924d21994774829d1e2906ae05381ab01160af4b798add143d06ae04596e9057a287c0d49476803f239405383d10116007c0d583a92bd615d40e1928527de06bc01a8ab1062e2ec4094814d073a264436f8b7b123a3c9c494439d93321b7c49f41ab801e007c053839d03560f440458093011a024427293771602141c7798c77074619121cec4e519fd012e02589ac803f029c1e8808f011a024421d801f1d9256c4765804b94ae0f5c4c8401f8096007a108ca3307ae30ba025c5d7014e0e7200fc01f014e022c10892ef056e012a00fc01f1822084606280c3035e0844053808b0742176c1e1848f0576139c0dc832d0e3d139e275808b26022522247c3d105d60ba48c78bb08787176c27583d10dfa26fc0a083c315620aecb76908709ce0baa1d0c0a70bb20e76049808d1e210a564cf8a1107ae260a00fc0a70356022c049808d0122007c37a85d50bb23bcc78989ff0d720adc78389c518b63c3c1d189c904623afc76c85a52349007e04580a7091e007c0d583d1073a05041d082950d761ae415b84e9137d0a561e8808d0122190c524861105d6) (ReplayFast.packedGroup 6 0x34ca020c6e906065b7c36e86fd008238e49899515025655bc34f905b0a661ae4713852b05ba37bc36686cb053e0a9c6e28d4f007616bc07483a11bce036c0729145277e36d22d7c1d707c20364194952d1bbd0b76383866705b914ce37f86fd2ade04ac99886e906061ce436b92dd0a5e0354933938b1a2e34945ad865285bb1c0437f86fd2ade54549988913062e484c2d78cad073e31ba020c6e906061b9c375869b0082390436b92dd0a6616da020c6e906065b7c36e86c90d720b7436186ff0d361b140208b1085bb1b0c34d82dd112614d216ec69b0dd21b2435c83032dbe177c020c2e105ba35dc0208dd68bbf210434d86e90d921ae418187390d8a2ccc58591810bbe137c58f8b5b29aa2c9c1888ea3268d0106020869b054e0a646b08ded01ba19bc71292c5093a491c03c46dd8dd24d1236dc6ff0d42057c8ea83108c1338cc6b083110c12254234bc6fd18e22fbc2d78d3a8c1348042568e1c89cf0c44653869f181a2fac1ec8c6c83eb1cf49a495f4804757cc37692810726139c01182990dda4a0437483030dce1cf437f8701070e0454a60832d03ea1a5a011d5f306ce1ba418186e70dda1ce437e86ff038a086c1138ea30372143430496df22c20a641c38023031a0aa459788271c2635846eb8ded1aee36c406e875a89cf0e4caf986ed25021ba4181873d09ce086c1138ea30c125b7c17081d305321a5e37386ed070e2c0c97789c88c131b9c1548b8a89cf57cc37483030dce1bb439e873903aa4b7c0e7961305c25b7c14784e70d2e47543048a3a89c302cc27084550a1106be09481ae8da3168410346b387b22eda344d09713fe190cab946878116224c3f180b522e60d02339c34b1e49194e0af942d0e59192658886c519bd18ee99c8f688c2355dc5874603a1a227c448495d48bfb003c05a45d98dde1bcc08882bd214a5bcca3b45d79cae23ac75d45d5a08a413c2e38f8e88d31cb4449940f016910a6a1a846885d32b145e24239a20210a401e807b0ee20ba411c91768ba3423cb654587aa8a340c07bc0f71411151eaa791dc8197031c06586168a8b07a418645358116549a280cae316f50e2e9828e690a420f6419b88110fd61db42008403283e42cc07581df071503de65880f689f303bc289829489db0f1c58c44e993e2507a273c28f0726272490d407f80fe29145dc43e587ca200c14a448b8dfe42647fc88eb0b35006e00d921888a3006c41b443d80361eba21dc01b2241101600d845087ef006cb5a43f58036448a1f5c01b0a8d0f8e00d8a8087af006c2fe40e9803603a21eac01b19550f3e00d91568787006c7d343b1803626721d7c01b0ebd0ea600d91288743006c3c3439d8036515a18cc01b06310e2e00d93e4840f006c103437b803615121bcc01b272d0d8e00d9320868f006c7d8430d803644fa00ac01b00290c2600d875485d3006c3a842d180361e4205dc01b01750b3600d882c854b006c3c5429580361e3a149c01b0eb10a4600d88a2849b006c88c42258d8a13e2108d701185d0786b7d8c7a83873f2cb1c41b7963e1b1468b41af90e243cc9d541ab82620a420d3c1a705a20b546f841a79b8e0b346e4411fa31e1bfc0f0411d8e721cf421191fc814f463c1b1920c804f014c013407586f6047c8f5403f807e01d2050d72110f9024e37180a0811f139496689970b0615d4b1684591e32240c4b28e93191a0934b18408d857a190c20287432a8101460948870803f4d540598d108037006c00f889300a2022e095872e80a325a400f889320c6006a00fc00f00a2006c00f8253036e022c0468f3b1fca0d144fc870917f62842046c01f04a606ac0459657022206dc0e183fd011a239405681af03860ff44728f99062e0f1415e81a70d920c2412f86f72c6e408c4a985af13f102360e183fd0161022e3fc81c3011e023404587d31231022e046801f04a606dc0d587f90fc6006c0458a2f12fe250c86d8129042201dc048c23b0b31023600f8253036e06ac02887f900363cec7f28709011a28bc4cc408d924a0594494401f80a2006c04880a7023a023400f894e811b1f8c049811d044a507c0d5885301190896492941f12a5029e049801b023a029c03b89ea814f04740d587e303860ff400d87270166029c73f83a4835f214c00d86db0e160a5208ec0510fc6006c79d8fe520be24fa048c0910ff21f8c0e1808f023902460488fe4812706ac0e183fd012623940db81af0ff208443618923145e25ea0d7c3cf0355024e049808f10a6208c2c380510fc6006c0d78a23283e3cec4ac41b78126023c42988230b0e06ac02881c307fa006c112839d036e288c79d80b0844b024c0478853104606ac3fc81c307fa0e2c36189230786273a0d5c00f0356243444f893683570fd402887e3003623a4a0f83551fce23b208ec11d27d628bc152411d9232507c4a140918ff21f8c04780910dba0ec41aa8918814f006c1b0829280a30144174408d83860ff40478093005a239449495431255014602887f9145e2642028c051061a0472028c30d00360d4405387e3011a02440288253283e06ac230845b0c0635041ea964502560a8c77b41ab814e1f8c028825306b604a41aa86e3061a4ae40d540d189be089435c4051814e0c343f180d108c243ec02884e50357214c0478093035501463f1846121f6214c04780930a12)))) (q (q (ReplayFast.packedGroup 6 0x39c43b88d87225a29fc80c8d971076360a021c2dd0086010434c8263093a045c11284d1031e16d42cf84851c1e0a5c0ce805702f257cc09b827f006a353c6a4823302c5063e34c84d10dfa0a5c3808179093a008c8fb801300623ecc16481fd031e53e4857827504fe35446a78d4b0022352213fc02304fe36746db96bb1bb909fe07395c10eee1edc6ca8d991ce236d213ace0909ee382a0fed04303fa497a112c04105ba010c13182250d32134424191f6844b1b9c3758274822f0b740218263044a48a408b86990dd2134400986b8822f010c02082dd0d32098ca7784850b6a067402b81ff24520e4c1cf95f30e7a09fc08b92f284ff015caf986e92602350435d42258082010c37386eb044a09d62dd818f1b21089602082dd07260e7c34c82630e721c0426891f70c6a14940098fb329f254b42ae4043804638046ae804104c6127416e8281090e0a5c02180570cc605e4af980e72b821dc43bc912d0fbe089413a8df504822eca13ac2c905de0c7a112c0570e0209d4119950d1bd1010e37486e70d321a3c33180230e02351c6c28d891b0249c417887710ee644b43bf84b304fe360c11982e30bae1ad46c6822500850b8e0118d8505920b8c75d80430d6a3632140c6990501010616e8041265e098a181c6691a7908e66c586691b01010616e826300461bf437f8d5d1c02386c073803d24e21dcc3bc877f0fbe01046c88297231e029c6f4811505920bc46d3831d013e0ff46b983a5038a0d9c4418dbe8083008c70092710ee61e5401e8061093a1bf438082830cc612340208da702fa042455f8a71026a04ac4738589047229ea020c0231c021cf414b862d1bd20d9c02042dd84c60b7425f8e3885bb098c15184d085031ba437394a684c70a8c1888263043a3582131ce1b062208ae2578d5c83ef1bfc21784fd08d5027637f84b92385010617882810b19008e01182a71ab9008e11580230082425c131848127b253e411580230082425c131848127b2141404e81f684c70aa437f802308c60874188422b855238e40118311095238820fbc023008207dc73783110552087670d84af1c7107e601e803b1b9907de153802306220aa40fac16923b22c4c0b6c16d1dc6355a0b6c4a1095235520b4cd771ade12a46a2410b895e12ac6ad410386221bfc7198d61093e38742318d272c0a013c58a40238dba008a03fc6e70dda473a011c2a9054e35740118dbf00fe008c08180410e7a05fc0c0810b039e27246bd410b80fe008c081817f0082369c39e86ff0e02272457441039c721bf455f812b23fa0cac799402381fe01fc37486e70dda1bf414c841b074a040c10d830300463a8a081c0ff0dce1bb4b4495ad0a8e07c41c3402397160cccb6f8c05252e008a03fc07f01aa031406b86e9020634c486c410381aa03143748b1680ff0e7c37481030456596c08180870dd21b9c376873d0e720c94a3b821d14ea4d1c0fe81f9033a0a6414f807f03a204dcb67930f006a53dcb6f4103820651dc08580410dd21bac4e8896529b9042e08180410c2e38da081c3930182034c1cf808702f2127402086eb05320a7c0818eb7249a07fc0fb85dd01d207fc0fb849d1b8236a46af8e3d1bd637546d780e5235600ec11a87710ee61de48d987a90ed2205c1b4836d02d20d841f98263074e476c9b1410382f20104081810b06c2383c06080d30dda1cf45698c390776357c6f592e716d636a4b5d8dc08217040c020810a82d3196c353410b8dfe1bb439e86fd02d207cc88381f90c1e31042e18d531c2636e46d68dcb0216196c42141698dda1cf437e8e111abe37ac6ea8c41007608d41dd807b25ce1dc46d4912d2b75040e02086eb0bc655e4074c6fd028e0d84652404182060e3414c80410dd21b9c29581030dda1cf40b480e9065105a61fd82a700821ba434c949706220b745be8e3109623572081c2a902d20104afa971303ea422c081816d0dd20a647b395e70d921bf437f830502be4c42182c6fd1a6e31bc5f690691a7107d637486e701ae270a081d7132bea1ba4373810322ce0c141994169864a05b402086e90dce1bac1548299053e0a9c8fe891b0d26525c0fa849128ee50045be81690b760c4402084910dfe3f4473c8fd9033916be37e973518e10bf637e86ff18b20f64675416d85fa05b402086e70dda1bac1478f2f24350bf602086e90dce0bf406480d70552270a17ec0410dd21b9c39e86ff0e020bf407f828f07263da406c852b89220aa434942fd85fa04ac1fdc2a91c710bf6020828f26a61ce437f82fd173a18d431c81030ab6226464042fd8622010437486e70e7a1bf437f82fd05520a9c44c86931236221c3818e7885bb1ce49df93f880830aa402040e9a74e0fea020c6fd00822a8471c80e90dfa010469e86dd062e1b9c376873d0dd6209cab782dd05320a7c15391fd258e421c295947702d216ec883860d116a2eb46ef86671c2914ae37e8d3d2ade1c343808faf166214ac3338dc50a67096c69b452b9bb2096c34b42dd85ba0c9419680e90dba1b9c37686eb0a5603640b6959526f622d4adf452b8dfa209c15392c685bb1bf4020931081d31b7437e86eb1c72209c07491fd2d8e0b74196832523c10b7637e88270dd20c0c39c908b0ced03a637e8e39104e1ba4043940104564b1c80590870d75010636e80411c721ba4181812b0db6) (ReplayFast.packedGroup 6 0x13f40644057817a12746ae80231c02009c6e9803b0b1a1dc440e84b91c4200fc002842b19324ba433180571c75032639e86ff085e07dcae18eb1109a0752021c313008502f60028699004e008c37486fd0622209c15680bd02f2036c277822b1c3613f428186b90d1605a40648d5c81b7001434c802700461bf405e839f055a209c14783110dd21bb439e87390dfe155c2318a371eb614943458f510ab603e417686bb0d72091c9c892ca817b001437e8827004e008c34c82ad05120a3c18886ff23fa02f42ab84631eb6149434580db0ab502f60138023000a1a6437e82ad104e0a3c8fe83112e321b9c39e87390dfe1c0437580e10a521a2c0b68d272cda140c92280bd05da2604ac48c9f24a1038600283110d321ba46ae86b909fa087206dc0230dd203e489c82290d75032601184a910fe37f416a8dce817b362c2548d46814b353432e8d548133008c0d38d6b1aca0b2c6b440578626316a021c6e906161aea01fc0050d32009c05e40059aba015c24e803f004e38e46e984c3097e386c04c80430076008c700858d0ee2207471084250eea039c03086e70dd60bc445c800506c60d9c71d8107245238dc2db851d2c460a94918815d1b4d015e6ae80271ba61bf40138e390d62198c02b86810cf614940118e011c7637a47e096470f8635cc41780f91cee4f642ad8e2b1c3613bcb0f40579c720c4401186ff00ae374a03fc1ff07f1010614e8d60807f00fc013807f00821ab46eb4041807e010403f8099893a198c0118e391aba380471084c30076039c70d8079084a1dc440e912d08fa147c71d867d1bd208d49cd407f808200fc331802700461bfc1888dd31c72357402bce011c42128c70d84630a0635ccb238043853a37a2020c0271ba6008c01f8e39097e19ec34086631aba38047078e3b1bd2018407382f32742591c3e187c5223e35cc41780f91cee4f646548e2b1c3613bc213851b09b20d1c15283f70b8638dc0eb8da70b6a471a01fc04100ae00fc71c87390dce009c01186fd0dd61ac425f849d150e16dc31a80471aba383c0218dd51c06388c179809903ae079c0f18a591b5236bc97389c9051601fa04cc0231c06039c03c877507423bf428f8e2d1c7e1ad47d18df68087008c0f58e011c42039c179851d074100fe02080270086155c835849d18b603846ae80270aae130c02384bf20d6316c24e803f1186383c71d8301053a0322021c02700461cf4021811705d9010e27787390082009c39e8099008623f4b4580a5093a038426180471aba008c70080e700f21dcc3bf8e0f1c760bcc06d8dd5014635d408bc8c3007d03860118d611c0a375c7098e3d1c82039c01d82f301b707ac29083a0814b010401380230dfa157c35880db01f235847028dd71c2638f46bb8e4100c200ec17981eb05aa401a021c0990dd21bf4b468c3109fa010c18886b12e2a2c4a021c6e901325a3446184ef004e008c24e80431ac238146eb8d77014a028a021c49d0dd2010404c968d118613f42778027004612fc07081171c02374c0218d451f4635a208bc0232d16381c6ec80431af1038602386e90d921aec12380e1022e0bd406441179aaa355c6a680051a9d032606480790ee21dd470781171c46378c2908346822f018428f8753059a07ac6f540e1804637ec6fe8dc9000a3772064c02301ce03746b540bd80460ab204cc4ef0082009c01186fd0a1a14942a483110d6207d46b08e051bae384c71e803701c20b5403082f303d61df202bc6e901320324b6f40418e7a1bfc3808527008202f406380c90c76475a020ce39004e010402386fd0d62127425f8057022e02720b1c25b16a5045e6e98d5d1c1e38846df80e705e6077403c83a10ef2147c28b87df1c7638ac45d86b51be902760118e0080af008c70086fd0d6212fc71080270082015c023c1f91aaa011c6a64057804e015c6e9407b838a359202bcda10c5641ac27786fd0d62127402080431ae6230c6ae8e1b1c56039c03c847b0ee2167c40991df0b864f72021c6fd0d62127405187810eea3f5c6ae40418dfa38e426186b0804f009c14b86e705461ba402d809d0d2607dc01fc6e916821ae2013c6e90dce1bb439e86fd0dfe098c16e86990082010c094802707a60a5c1cf8393007e015ca8a94b1292e1a3c5c586d500f60eec537874515a60bec2c9405785ba00fc0208393073e0a5c01383d3008604a4af9869904c6094c37486e70dda1cf4268852500ae525c34786d500f60eec56995b900d501ee97393090339015e37e870122ee3eba01fc04107260e7c01386fd0dfe00fc17e8bd0807f098c16e869909a214940208393073e0a5c01383d3008604a4af982530dda1bf4380803f1a7a015c32b807b1f5e16bc19b87150dfa18f468e91fb283d01ee37e8bf680af1bf4620403f87a61ba437386ed0e7a1ce437e94970d1e310447e83bb061e4b9c10f819c804f0a5c021804102f20b74af9869904c6127402b819109a2357408b83931c1e058c24285b502ce4c0471b8dbf1bd2077c0118e0101ce00e4032807b0ee20bc401f931f1ae6009c7154163a3ee00c4b1141178dd21cf4a4b839325ce533202bce0f0086010416e8263025257cc34c86e909a20674292810114fe406435d4043808205e416e95f30d32098c24e8023052e010c0808197032213446a38d851b0235ec29280e72b82)) (q (ReplayFast.packedGroup 6 0x7e04e8005001200fc6ae80371bd20bc437e8701170e1bfc02391fd06ce22e402b801f00be31e462b8a8f011604c48f7401f8e7a1ce437f87011b660a8c6e1812b24fe35f49d680a70592007c8d7960d1b75017e37e8701170e0bc403086ff07aa0ffc02f8c8513b633a202fc6fd0e722afc10686391a59015e1b386fd1b7a374444182a31b4a38cc1bf812b1c1a0ffc63c4047813a0014004803f1aba00dc6f482f1004657740308179072601f43b887790eea1f7c18f970700ae36f444b807b008e017a03dcdbd05e258a40ef8e29054a148471a86b5059e37ca02bc09d000a002401f8d5d1bd20bc401195dd02f201f43bc87df063e1dec41e805700f6144c071407b8726008caee82f102f201f43bc87df063e5c1c01195dd05e205e403e87790fbe0c7c1908f59262d017e01195dd05e205e403e87790fbe017c18f4057804600146ae95dd013a002401f8de905e205e403e87790fbe0c7c1c9806107aa225cb838023000a3574aee809d001200fc6f482f102f201f43bc87df063e017c023c6fd0e022e1c01180051aba577404e8009007e37a4178817900fa1de43ef831f06420e4c188804704a6096c15694111a71011e37e8701170e53648ac8d390d36015a01bc023000a3574aee803f013a002437e8701006e0ff41c6839f081e21f405182c900f6377c17983210fba1dd47eb80790072011a03dc70105e20c843ee87750f8a47a47eb8079000e00e403d8d7f1b0e305c1b591eb1af5028e01195dd00c21cf439c83230fba1f643ba87c523d23f5c03c80070072011c17890a900f635fc6c78d8705460dac1f18ca31af6364c11c85b5289901ee3e381c51ac656ec6b640479ace07146c040378406008c0028d5d2bba00fc188809d0012011c15686990d5a028c01b8079293225bc3bd8de701720bd4177883d0a8637bc6ed86b509e6379201bc039006e00ec03d8d7e8147008caee80a300be0bc437e8701170e1bfc29a86c51126227466f8c6f1a721f8c408823d26da22e4a52961c81470b5c6e24047808e00246f44047804600146ae95dd007e027417880a3063e1f743ba87c500fa09f40bc80468147027410186fd1aba00fc1888005014631f4178812b00ae016c3338c6f1a7246fc5f640a38e020b2460b8fb30dfa2e1c15182530dce1cf439c86ff0dd6017c8ac86c519be28fc5f68393023e2adc0988ca280bf1bf463e404786ce47f2020cac1026233a201fcd5d000a38c424e809d00121bfc25684a7096201046f68de11bc6118c9ec91f108e613bc6b38dc5007e37ba020c0410546546a020c09d093a002401186fd055a1ac46e98663094e12b424e950f0f861dfc70d86ff08c613bc0518e2127b235ca004c009000a1bf4380805f053a38cc7d78027008e14cc01180050082577400486fd00be0a747198827093a011c8f487790fbe0a5c6ff873d0dfe1c0405282ed05ca416c1be8393159e38346c7879f038a36f202fc02300820024376873d0e720a5c14e80bd0592032482d824706ce0e341be839307060eec06d8e051bae384c6d582d503ce35dc0df81bb1946394402f40db80461bf437f8701004e2b3c65680db1b3a36140bf81b91b6d036e37e87011a6e31e4a8e8dcb1afe0ffc0dc8db281930b2414e86fd0192009c98840c9804638146eb82cb1bf102f614e82970046001402095dd00121cf405e83fd071a416c17280a51c0a375c6fc82370f9902f614e829700460104004873d0dfa1bfc38080bd20b60df41c983830192009c0528acf195a0bb407080db18f235fc6e583ff038a36ca070c0231b0a36740e2817f1b6d036e37e865b1a6d032601180052bba01847028dd71c2636ac01d82f303ce0e7472086b50c1238bc24e850f074102f614e82970046001402095dd00121cf417280a51c0a375c3ed8df8814b1bf40138b3080871bf4380816318e1010614b8009053a358401386fd004635440028d5b1a6e29343808faf01de1cf46a680a52a3a096c17682e528aa416c6ac837d0706143c6a98d4905e6079c12640098012010414e8023000a036c02180090cc61cf471980e11c821a2c712895101920a5c05e40e18dd21b9c36480e70d19036e0218009000a036c07086810d1638cc72080e781ce0a5c6eb40e785ea1bfc073849d095a387423193d909de1f046bb40e780760bd416b896e81c3001406d8289008600243318701053a3894a188951019224cc6eb803b0b1a1dc440e8a4b1c5e1ad47d18df881b7002402040c992a2133c18840bd85da375ca2a803b0b1a38bc8e891b88087002400280231c0a37fc6a886811bfa129c356831080130a5c01180091aa200146ff84b10cc63724ad08779051e205c05e40099aba198c002828f0086127406482f5052e02f401195dd0cc621dc42f881d0ef601e48f48009008e3764440868b1b9d03263318d5d000a010c1478057893a008caee86fd00ae02f635286a300b71ce437f870102be1e5c473405790d2217c3ee877b064257041fe81790749011e14b8dd080871bfc188810b095212c470f8e1923861a2c23193d900b638d42778d711ba200fe17a87c0800b357401180051c01009e374812b136a5baa002c0bd093a009c021804701ce001403c8779102e1f7c6e98e1b0cba00fc02b86fd1a6e207c095905b1be9015e24e86630d45010e01f80430192015c71540c9a8aa) (q (ReplayFast.packedGroup 6 0x29c58f80bd005a02941fe83d128f204c4a688c2d017e2f8a064c33707b21f9205ec071072a029c05e8a1319da2c7c1e88d1f155e0ff45f08143066e02940ad90d710c21fbc3b687f10c5a17ec3f188af101a436c9828401080604a41ce82030b3a20143c68f74817b347c05383fd163e0f44557820d017a03245ea8cef066e0f6451487e50252094c3618cbd01662ec423640c9841a17ac7ac8be2817b0e5403840a7814e2c7a05cc3370d65029e00280710e9241e2052c33707b202940538a9d01721fbc40588a9255e42cc20084031cd2516417885ed040e2774084884681730f643f187f9283e436c05c8253025a02f4200831705ae29841e882e5232a0af454240bd841e082419b880d1012203c3f8906710ce4abc859930528b226bc17f830c8173436c096941f008a23441ec8711066e3d6487392d7080617bc11e880d0fe24abc00d856929ea195455640a7945204c466d40a587b2284c66e8aab1482539409887e10fc632bc833880b260a39a4200840305fe077c29080a381d60f5a04ec33707b249ec9099263267e4f3c83488a5025a083c290854481330ce402b4071836e003c5ba809918ca347450e8d17013a022c05f8893185a1f8c19c835504a601c43618cc4813b347468b80772c9900e60888e910071026668b89871a3901f61698fe080f70f1c1a283ef0772510c1f340798a925792038c1af065d01861ec87e10fc6419c4058e692212100a02fc44b0621016e0078b7480af227440888930ff255f48c6960f2abd011e075824c80870014946403f8356218a01ec80710b60b441bc806506dd00e615e83c5077a009e0bb965680132b4c3938b87186a3b3c004872718de2e1c009d02f186900265f68a3918de004c989802712ce10043338008804f1c1434c8727062e008c17780270c82439c63f8521006f03ac0ef824c804f1a6413b866719e2094c93540238e4e488caa687fb04a61fc4a478cf080271c146998643001a4344008c2af0d761b2493596150c81003638293b70f3a3dc49dc8521046e1f5a004c80d0fe2522a003c50f09e2109cb0540058022002400380050dd21b9c37e86ff001a38e4043818d1b220a6c3478282801b001c00286e90dce1bf40064009800e001437486e70dfa0024008800d9c72209c14d868e801300446d380071c76001437386fd0dd638e40048e210b7a50c43328d3d010e061ca994009802600346df81f3000a03ec37e87011c722e1caf98071097a14c406c8023010e0a0c656818905421e8c3d38009276245b2011c0070dd21b9c146400d800e38ec0118e01093a369c03182f5000a03ac0ed800d097a130470d8e310a2a0f3c27d84511ae5003671c80231c02001c71d86fd1c4250c428f8665001a34f40138de8803f00dc0c44013803e0044002801301fa1b9c3758da70b7638dc01c84c1243d00e671c80071c763884a188038803f001c0118739002600140bc819b003e38ec7008da71c6e36fc31a810905ea148483d82070b4a3882009c03d000e008c39c86e70dd638ec7008da70b7618c471b8e311c420bd4290806303d213e442d94dd0bb6004c33186ce807b001c2378415002250c471d8da71c6e38e401cc5a50cca340a003c0050542001a004c6fd007a374a003c009000e001437e80110536374c71c8039097a00f670d865d1a6d00e66f48e390dd21b9c37e8e210d260c0a01bc1ab0f45007e01b800480230aac00240098012001401e80230e7a00e41cf839305360b941648199032605e400f8dbf1c02369c6f480111c1e4b94604403d8542001201cc0070dfa2cc400f80050012066439e81cf073e0e4c0038dd30086008c700803d05964b946fa40098012007e1888007000a01c401186e90e7a1bf437f870101f6066c1508195011213d49cc804f05560bb400f8a6901321d9418786b503da27fc28489c5239632e441381031c2d007e011873d05da1ce437e8ca31afe36146c48ebb0cba0b545954007800a001c101819b003e00e437f800500e21c0409588e719c62ae45c18bf1026206243d39170803f00e43648c0d07a60014003819b01f6008c39c86fd025647f400f803f038a364410c89c5002d00fe1fe80231c0243046b9401f800a0a846e94007800a001c00f403d8046383c70083ff1b7d001e01e8007000a008caf9812b010a367c043811c807b001c2f186c9062200e419e92ec8073001400fc2ab1c710026002873d0dfe1c042c740078012007c01c86ff000a1b9c39e87010dd6001c74e8d91037e063415585dd0b7638e471b812b01d100e6002873d0dfe1c042c780378332364200fc0090dfe1b2400286e90dce1cf438086eb003e163c0c9839f1c6e0aac14d83930b7638e41b080e909ce176c2759466803f127439e8129039e002437f86c900461c0401b801f1c0236fc71b8e3101de077c2898fc519ba2dec09882130f661ee441e8541089a289469483f5181900de24e80050dce1bac26484c1098a16dc71c812b25ce369c7108dbf1c6e386c2d2916f0a3a1e8200fc0051c62386c7e284c71c7204ac02d8d2480131ce431a4007810e001601b86fd0e022e1c01180051aba577401f809d00121cf439c86ff1bd20bc400f83fd071a0e7c211832110fa0f4c3ee83370eea1f148f48079000e00e401e950d06b21c543f087ed06e646b46d98d7d1b764eb405386452c19) (ReplayFast.packedGroup 6 0x1494a384045801e1c9c022806d07490116073806d008a0c44048810902521a8403b810b2302224c3f1811721b62fa208bc0772e2d042e02280772e2e0c44350870b0e56224c3f190db172d04261b0822302f21a8408482c925be59440cf97170e161cac4498891113a1fe442090670fda4fac2d886c329aa107c02d810311ca307a084c64f02f201dc350870b0e5622443f69067113a30ec0818d1a81cf01141b080e7028a0152073c091008a0c44350806d00ee039c8c08893112222743f190670fda432436286c3021600b4084971682171b0c03b88a71a360f648c088910fda224c3f186c5255e436c52e817b2309042608492af21b64b44081410994e22d7c14290bf083d039e0228077191d0246022806d00ee09b418880450d420244073806d00ee4d2c0848e9f2805042636194da81cf0c44022806d18ae112c1b0809100ee118c3618c5301ce137462440e7aa3e0fcca6d8ffe81771c143858bae81230c4402286a100da016c0488c5729aa211444d9181260e2eba048c06d0e4e02440a283a480ab4a1473f822328b6263c99c937f0dea591402a91d9039e1afca3e8633058a0ac2048c06d008a01dc05d95f3012102ee03b8124808b01b40228c6e811f0014a1e8cd6808b34e45f6806d001e01141ec808f01760cdc07493cf221a4d04448889d02f6039a083c0e911222274073d0670fda040a05dc3d916f649ec9e78b6d21c229b2047cbed001e023c0228b290c361ca451c9063066e0f644498891113a1f8c83387ed10220e2c9828e691f36548c20186cb0d9a45ec0f4831b0875023e5f68045001e0c44047869f1a7203a4448889d20ce0e2c394408f808a00b469083d100da003c395889311222274833881101764a2c101808f08020c5c073810717061a1461b4107a1de41b42f185f30d921e0c02d40e796da1a14613408f8e56224483388e500b603845c1808f16d903868ac96090ecd02ee022806d001e0f4c56983d925022e0c37c834b069a4f3421088a0811f17cc877404580da0c44047800f02f2011462b89a7174e2d34639833701d244344498891025a04cc3f187f910821fb405d8ad3180e522c4528c0d267e0bfc11e85e303d2038205dc0e91122419c44980bb027d038636480e107b617cc221801a81c3016c0d196f91f8d01160bc8045125a2cec5c183d920c64c0c4528c0d1126224444e85e303be14843fc90671022548c07582f5087651642f48b6d00b64c349678957168901160bc80e101ce03a44498891113a419c3f68bed10a621041d3870b066e44348bb89a1008a040c6718b2d025a1b1c12a8ccf0366016c2b383db08860a4c16b87ad106246748ed88230a32172a081d10d22ee011419b870b134220449e7906907b2229499f838b2a4642cc29082f503be19ac13c80eb054a0ec488040e781c205e404ecad301d2224c448889d0fc61fe43f6881127fe50240228353013a2fc49498b94813b100c20080eb0e163e6ca4589a103b60bc43018c21186e027483488a50a4210ea070c2c907a2038456980e91126224444e87e30ff2419c3f6881127fe1004129831705ca0abc9118b95131230dc1c5948b114a09ec21e40e1859203a44498891113a419c3f6881101762f344f38ce3066e4abc1c59523260a4f3c73490b303d209ec365804681772104472805b057a159c8a78945199e2f1462786d92201023e03685fd00e303a444887ed11261f8c070808f059202ec0388bcd25c2315a05dc0e9113a204444887ed20ce29ec46d94c7151a39a4a45952305e210f2047c0e101d2224c3f1889d1022023c53d94c714c650ac546408f81d2227440888910fda224c3f1807118ae2f34957936d02f6436a038c0e90356224a036c07100da0e7c04780ba81c32fc455c921319c502ee79983e901d2224c0d58648811f06d41cc872710fa0c441f4807100da023c02d80e101d2226c43388910fda419c44988530e160cdc4d080e7020634e42f48fb70175040e3f1941f0ff234a4591807d185d039e18883e900e2023c02d80e11a4a0e9c19b870b07d203a444887ed1342226c43390671126214c69c80bb8bd2572c82c8651258251441f083df135e14f41e180bb106a44d48ed85cd0b9615c426d40e187d203a444987e32592429c886805b07d22f945ca946d0bd20f0437183352549023e1f4806d00e2038407488930fc6023c853910d172a10344e8408f87d203a444987f9112201b409492b9011e0f2ca56819f03620eb41f4872701ce040c48b884882071b1c60d40e9a1ee5842047c0e126ae023a070c74d203e036407040e795be45ac57740e3800a41d2070c3e901b70e7cb7140d9800a4e0a036c071014a0fa41e4832b01b202cc1cf846d269a2ac4129826f01b659e4036832b2dd230ba036c0b307920e6403685372382558c56d842f224a349a036d0f71136219c3828651216a189c02d85e30bd6080c688806d005a309a06dc3e922ee2fc206cc3e91a721c1418880a507d21c9c06c88271a4a332c29d90b50ca2178c3d5805b073e155206cc0a506220fa48c0889b10ce349466594510bc61eac2f4805b073e2b9a052c005214501c61cc83e91701016e038936518ca029402d40bd800a41e2053d2850df243843a4898f04464de47b98b9d0bfd029605283a300e1029668b86c5014e343c58f80bd005a336c557820d1a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x22c44e88111122419c0288003059231449ef957d231a3e1c29080eb03be0bd44ea824c80ef16c4028c051000609bc03b898d02160c44095808b112617f412993d70896110434a81290fc645cc0928c2313264cb2092c07701de000a028c05100060f444b19349057626ea028c0770726000caf9812502160c442fe80770116224c42087f90fc61c9c1e880b300a202f405f8e5d0e9e0b1c61190f90c52112c7be8a46824b25dc001410b8216000c39383d10166049496f8221032504de96f822107a202cc0c94125800617f403b808b112602cc0858727025204dc0a0869504a6258c05e8b930166153c2838adb0d6a5bb2085c5fd00ee022c4498003024a0d1408581290d2a094c21b410b868a0f4402583511ed202cc045889d1022224c42992df03a639cc0cf81a900b604fc07f810b029e23cc11888230a9654e209fc1a9035a02cc1e8936f15620ad2092c003009617f403b808b11261fe43f1805107a20d447b480b3113a20444298a85024a04fc34a812902624b7c0e9819f03da053c9b78ab1056e2bac54990910b06135c163805b0b9a30ba0a7c203062e042c2038c56827f01dc04588930006012c2fe87f90fc601440928705150a0f441a88f6904a6258c611931b00b628c427082bb0b0600d2092c5fd00ee022c44987f90fc6000c0288a8500960f441a88f6910823094098935900b628c427084e5191a0aecb2c40efabee02fa001c9870005033e2ed805a813319c402d40038d8a04fc2bf808b001e000c34383411e0a0264599400380061b14593821d1e66033c02d800306c2022c44e88111136219c3d2812b06ce0e9c09f9295271a5254106856101de0bcc9f0967b03d6179c1f240cf80060d84095821d081a25540a7812529462a5a001c00f00061c9c10e8b87043e1b145338ae1121e50cc1a2872316224ab42b9903f027a033a10fc3670afd000e10e821f004215fc001800f00b6022c1a283c7044a1844a818268844b3c14a198f3280070d141e381b112aa000c7fe96e50ce60efc1f68ea32d2e598c2e986b70311087e2bf802113a2012c1e389bb00d20b1446f893b048a3a0cb6f82a30c8d08764e8839300ed08661b394db27650246025945d0f9200cc3258090800706c4b7283c71942000c1618ea2842b2fac5bf8c6d071634d2087c04b13a102ee1108393008a088c0878203043a0f1c1e88ad30176086457c40bb84420e4c0228223021e0f1c5698203043e02ec6398bb50429087e1c980450446043c1e3822115a6080c10c421d84421c9c111874f00f10856633821528962b9402d42198806203444a80e8842b02ec63389c118e5084e22383108087010c0e9862f0446142c9d6966d08ba4184954420f805e538a104ce4b00b5081e56e9636840306c415e88e52bde54fc183912a83ff16547ec41fd97122b045fc8d09148233a20fcc199138d07de73285c71d2907d6a8584cd0621079e3618aa482130424a2241e381660af4b2b96e9017e33cc137832520c22b2a028d173214e094c0284005800a29aa0eec00527f9075e0029686837f00145b141b7800a3c820dac0050b4d06ce0028e80835f00144f241a7800a321a0c9c005119d033e00280ce83230014232418f800a10fa0c6c00519ad06260028380830f00148bc4177800a102a0b6c0052cd505a6002966882cf00145024163800a55420afc005298905560028c90828f001497f4143800a092208fc0052651042e0028418821300148dd4085800a421203cc0050e7d01ae00286fa8097003c025806b0fea1bc4a6b404b80d64d943fa86f108b6516c35787372c0201ac3fa86f102124d9422d945b0d5e15dc042807907e648cc46492cd0c1e1be437a85632c8604a44dd811f0512205402581430982042c28481c5037e08044e2410b8a6e1b2414487370e764d9402d84d709fe1ad40858c4304a6051c101815529ba452c311415596f61d2caa585010fca1f8463581551749051e39d936503a2067c0a3415d8cf230ba0a3c3f300b6173c42a90c7042a0d6ca7d8ad51585050e084845b2466516c464964328de07140df820117f9047e03587f50d5e01e4084845b2466516c46492cd0c1e4d942bb805b23ee0a8414d839118ba04742609692823b0fcc2c3874504d61e4c2f28fde822f1c5c1ba410bac4e0ab4175826480d7042422d945b00d6153c48f83a480d7116c2ce845b28b604241d2814d025201e40849233021601ac08b410b88b6042c9888033005602cc238911c822f2f5c234410b88b6571c4dd40af828e01ac65240798216045c22d82c12b8e0f1c084859b2c321bd42bc80af265a01e42768673082244aca3f40af88b6166c37c82c1078e516c23c80af29ce15240e981a916d608c41618938822f116cae389bb0296116c16095c7078e0424019807909da0b14339912b1fd9042e1e3845b2c86153cb27813d083a06fc339410988b6571ca658109131a0174a7c932d027a1962084c1090a92154422d95c700f6003c22d838d021604242a785370116226c43388930fc618fc10a81fb252a04fa084c45b0a0a137c0848005001e116cae386ad0e420a3c28296270c86138c26f810b058201ec8e0847919161e6c12986868217116c1ca95c713762634988410980d2116c919849b06ee0d92042c45b246602142a896a711c1039e0a98f9a8123090473e406d8902) (ReplayFast.packedGroup 6 0x3b667d831081d3079c54a40e783ae1252070c1d7231100364448339066e003206fc15d16f5036e1a6857c81b317a44eb40d1824e033205fc95b00b5000e0018d368177000c55f40a18006028205ac00317b902be0018ce6813b000c5294091800626da046c0031f91022e0019310810f000c666407b8006341a038c00318f1017600186a480ab000c5e8405180062bf2022c0031a59005e0018d428027000c6754011800630f2006c003173500260018bf6800f0edc9e040059a0a016a001c00d000a1bbc00b80070022011439086f11206016c39386b10012000c9a2845910d61c8c230808b1122432409583110b3240e40948189070a13b480a8f7900ba2e842d1936902c243f46194005802e001c006845908c20044022800900261bd437c85790ae607fc9a28005131a0a1c028805500e213f4281818f0a96154c35c86bf0e765a2c03d89c527ea0732038c0070022005c22c81ff00aa011414386f5268a15cc2bc8461001201c403d863303aa0ed40e7407b8dea086c113817105f22334162929680e31bd49a280070ae615e4008804500121cec1e396f70c7205c411382f9252e2332028c007002615cc0088003008a1be400b800d08c21bd49a28579000a0a1c22c857500a21dac65294652a5234e2028c007002615cc00880030aea011409587270d62183c652904e8027005c0038011008a06bcaf989ba801b001c929800d0026005c028850909ae001c00885970aea016c2b18003008a022c4498853194a1722028c00703961672009c07900125a3a006c051002e001c006846d2382571c192854b1d46037a006c07100062ca467e8003000e005c0088045011622448648311002634e41a2800d00f634ca006c00700220114045800d112101eeab4899700b50036390828f001a4f2403bc57500b501c60018a3e80bb0044022808b1122419c004800f00062d345b68b8310022d12028c253000e0044022808b11261f8c2fe863f06b5005e0708017000600240078011008a01dc726808718dd005e00480210022011405f89d08023001c028801700ba0f4402580230b2e1664af98457027a1f24980801080a3002400b87270e9e02f200bc10f000d004e0048007001e000c3948c6f002634e2004c38d000600240388d388013000c0038051005a34841cf872d11261f8c19580090782003c39395f3057a0444a9f8253011a3ebc73a801706b101c60038051005a0294022832b00120f04393934d040202bc19e8c03280501461c6805080130e340048051800e01444e84009800e000c1c680450052036a003c00700062adc2fe94330006337a003c39302f200241cf80070bfa000c393926301d204a4448889d026e419c3f6807101c217f4001810318dd01c600182e880130e7c0018c5502f20e4c0018ce30bfa041c5e640078c92001c00480d9000e00241e3807b001e18ec022807113a2088c11783c72a42153c1988091019a482c20940718bfa000c03d8bed24263cca004c07b0bfa000c04e807100f6000c5f6800700f6011411180e10006027456985fd001246049e6889102521fb407390428013038403d8003013a003c004409d81c6001a03dc38d072601ea043c08b11261f8c8b9889d102204ac8c692b52c1e468203dc00300f617f404381310116227440888930fc6298c55c8a8314b645cc16b918c80f717f400380870262000c03d8223156d01ee1e395f9010e04a404588931082392c0e781d500b606b42b389d129ce02a4066807b0b16110406840878116224c3f18ff50bf9001e08585fd02623ccc001812501d222443f680450bfa04c409480872e4a0e7c05a80bb033a054c0038e4b15a602747cd8ba6800f0494022839f000603a444d88671122419c44988531082227424e85fd026604b4007805b0ace0f6c22088ef042a0504960865123ce03b400341418006011424e85fd165a290c5f886c7080a440205ac125073e17f40989725000634840a083c7016a080c10b944b0bc6329494e86f92ad905062fe800315a602745ac40b580061c9c074889b10ce224c4298841008a04a41d38e4b00b602bc05a83db06ba05cc310883323b504962fe813107263cca085d2630bf903860018d38816b016c65285cb21c60d0a048c4790f0a13b203bc0031869015e742831080a3012c0224039acfe016a011c5750aee1bd4727823a80233e6415d8ba92cba51dc17240038d86000a006ce9700d5000e0018051130e3142001c00300a23352001c3fd0022000c2fe91810672015caa340038006014460e400387fa00440068003057a008c1a289b925520f4c83686c92dda4a0c35e86f513d9008e001870507fa01140108201012200e2008c051001a1c9c00195f30256181c022400d80a2000c1648727021601141f495f30d8601dc05a86990d3617f485795351792335462892130c862a64043800d183a080413892830b7e5b4c268400d87b20cdc0068011062e008a05ac6c30216000c1f48051059254d45e48cd513aa314439583d91126224444e906d28061fe43f688110a4202d460e93eb2baa55f482e918d03b20bda05ac3d104e6038405a410b821601dc09295f3028201442c241418006022c4498853068a26e415e92a907a6067c60a86c90d7a135c411820100b504960288c8e8217042c03b8051071e003c5f494332e35042e0288c8f0d86)) (q (ReplayFast.packedGroup 6 0x2344fa808b0022000c79a8016800700840038071000e000c3628050800f038c003802900f6005c0088161014200841c6808b008a002406c8edb0122080c0cf894c80230084008416184ca001a050c00704ca00841c680a1000e0584048c007005202440228011002e01ec64d800882c31b4c05d40a1800e099405040bb805201dc0c9882502c102860038029001e0e7c05d838d104e1ac405089b082c3064c055412d80ee0e6a055c077019d02762b2870f0ec5001e003808c812700e40b081732122024a003c08b000e003c045809d00e20e7c1934093832600e40558092824f178c2f48038818f088410e821f1e823d1c0968f3e816b425c669406d80da155a057c15d00b502960c98504812f0cdc38890e6805300a405a408fa88a165a016cf8d209a171c8204029a55a1c6c052802921c24004929816b0ae622f40348597014a1c6c870900100524d9404b85bb23e6031c06980c101aa00b48928333011247fc04782890d560ab204bc069015e15cc45e8597014a1c6c8709001005214c4ac080970d561cdc39d802d224a4bc40478289265652146709237076659140c981d101df07cc0e540af814a1c6c870900100521d2446089ab16ad026e75385c71d5d025e04b809b015d00a6014810e815f031c8f240a5872a059404540958b5a07d202ac02f0066192c02a4043808618d202ac035058a5b2435f852f1279010e5ce81d8804f40dc82382211d650086003808a80270254b194007815e029402181a9035a004c00380ef00424bdc8d88126802702bc0528013008606b40d48021078e0af41dc90bb0df21bdc1a28ad92de6009c210943d265a51dc57f4013a50202bc021834502ba067c052802102ee215445582070bee135c36488230026315c982805482ef431c057833f170e0cd402180a52836009e010802680870f1c5ae80af014a00841e381770312010c56481a7041e008415e8a4f062a48f2107c02f027a2b6410741a7878e02cc4a682b9010a074c121813d15b5010e05780a500420f1c04680b3129a003c0214189815e086c4a6808c82ef1be4954414f800a016c0a78348815f02bc04641398282024c02d41279926293a057c2bd0166051c9b7874f02ee049a049c1730312475a038c011015e003c03887b5170d021e0498860804b3ae472f8e6a801b069c006802502721a6405c8719010e2304af98e6f097244cc875802d137632242459732834f009409c80b92be6440c006802502721a6405c8719118257cc3498143224a115c22c8556827302e400687192be61a642b98a551cde2052043c3a30f19009634c800d01721c64460845f08c2155a006c003001a02e4af9865b010e022c27e85030c861afc01280a5055e005c00889f52a9a01c2006c00d016b00b4045400d827209942af85570a06118427e84592db6011405c85371cde541c0068c11019d0036a83807b001e2e1c00195f30ad61794326808b0c3e069cb748863016a003209cc0b90d3214942948691051e149406a80b9027202ec3c682690b2a47ccb4882730012095403d427388ae09a402c86990172149429486912be61d5a134c6990172149429486912be609a405c8557051211843d841398172149434c85290d2257cc09c826988be0a243e44139abe6155c1448138817302e4132882684c717ac1ec894082eb212c45540b9a6ca02e40ba8b7d04d20d9c3098275048e098cac9922f2a8a09ca13ac17504ea09a41ec93c484eb31d434e8c6e84e7340c34e8cfc848f54b47e5855e82eb02e413483670c261314025883f20d64d941fc827304c60e8c0ba94b5048d09ce9b28367107e41ac1fc82630746564c0ba94b504da09cc6348c7b18be2a3c2f593d284e70f64647426daa8a53ec5534269872a2fb41ca82690d3a012cb8b4269872a2fca131c3a3255a1c6c80042458252063e03b85988173184c05c84c504c6063c0258e5a831f1a642a6826512da04a49b2874910f6063c637923f1a71063e34c896d02520d9c4ca9365031e31d462f83a3151e2de40ad83370fda402408b418f8d3225b40948367132a1d2486d80611a1234fc31e86c516660e8c09490db0fc21fb483383372be6594c12286350bc6063c734947715823d240ad90d7022e0ffc7a742638172098c1ca826580960232131c04b04935c5c17440b9904e0e8c4138699125e25b4460871d132a497405c8abb1a06184c124815b17e509560ad82499ede085c73040b9904e4d9434c892f001e230438e87490d3a2adc67e8d39170231bc05c8bec848f2adc69c8c6f17da0f64a7d42458c5608f60dc8098847707cc1164239893a14fa11bc49d089d017624e805c846712d4188422f896e0c42115c475062108a629e8310844b128c1884221894e0c4210fc4ad062101ce0398310843b12c4188421789520c4210ac44506210806255831083ff128418841eb895e0c420f3c477062107662e186188397170c30a41b18b86437202dc5dd00b506be2f0805a8327139402d418f8c0a016a0c4c60b00b505ce306805a82c3180402d415d8362016a0a7c58100b505062bd805a827f025c09f4137ab5a151a053d59d014d04ce21881fe825b10b468a40db878e036a095c3c72701006e031801a824f57c44464125a07604943328160824b3f54333903882170c444938b8f0be22b4a083c4490621040e26584a50621) (q (ReplayFast.packedGroup 6 0xcc009849500fe007402180290152119c04781f50012155a054c07f0152154c18a40a9815201fc021802f002603fc07c82a9020903e64fd80f881ff02a428380c10052564c05581b11042052207cc5370152010c01480c101860b04062803300261254038859700ee1424135834309ae51aa021c0c50066004c24a802f2c0a07d402182fa814f029c19f8bca80270084015802f003a1894168807f018a0304061803305de1cec17280f902aa050c08f9467244248dc07f8a2103960ecc0c981d10026274207fc0c104aa05ba07cc0c5006603e4249839081f300cc03f82d1005600bc00e862501fe0bbc172873b018200a40a081b1001e042c2ab80f903aa0544162838106c9042e060802f03620b44177873b00560074162805506ca02a488583810236075207fc6f905de1cec06281cf03a203e4054819103ea124c2d6960701eb00940a040d7aaaa34ba044c5e50be634ba03fc10101f600cc062807f0052124c1c880ed05d200cc03f80c50052124c07d8101072203b40d3808905460a749d1859901a7071c03c408986160304014922f07222e8c08080fb03ea080c062824f05c6095408f859500ee076419880bd028e1ae426b808904d6537c1a14089aaea3cca03fc0f5020203ec07f80c5018600cc017802b003a58140fa84952142124c0108289055a142c9808241031a4414afd4043ac0a00cc00e812105a20b4c16a838d00860b1c085807100fe0cd418a8227011101fe090802f03c9010e019812105a20e3416a82d30de60b94b02802f005600741e380d304be01fc1f381a902ba010c1138ea30446022406b81f480ff0b94185834500fe406431a40d382420b5416986f305ca00bc06982bf217607dc0f2863082430e0c01982e505de00841c6829d05520aac0d382552c0a00bc16380710242042c195832701a6167c922814102de06c480e8fef1fa63a647c28f6b0456223a1c6c2e524aa0e32090c2e5034e0b1c00e800f005e09540a882ef05560084b02802b03ea01c406b810b06523a8c9228635024220120f2c2e303c90bee06b855f01fa581401981e5004249545be80c305d2069c0a382c100e2494400e800f04aa05440b788050651079606b960500660bec1c7855f2db6494407e80f900ae0a2416882ad05de09548c781e4871f00cc00e82e504aa154c17880890722015a17dc5571a1a0b9402b82d105dd035e29283910a4e035406280d7003a58141c7855705f6069c0b78089057216e4038838302150e3e29485232c0a0074a7c838e87230b440108814871f3f0c35c438dab0218c21afc1f5012a165a0b4d66d06be05a204ac5310df202540b64387a04a0b1c8078327864e017c19742478a620246014849b240e5442045c091011501ee048807a80ff024403f40118122004210cc091048d042e048810a83c702440f140a781220862001c0a700050476048811c870b02444934383aa26000a1c0c39700050dfe0488d2a83c302440f0437d8122123a0e1c09103850de604895ac86ef2b4400143758122342a1b7c09117610db604895ae84e30244138436981223ea21b2c0911fd90d8e04892f68033000c048801886c30244a5a435d8122344a1adc09111e90d660488a8a86a7024453c434b812233421a4c091159502c604880b0868f0244aa4434581223f2a135c09104d50d0e048874484bf024412f4341812251fa19fc09129b504ae048812a867b024484543398122277a19aca0d00050cce4b6800286635acc001432f81222b4a195c0910f250ca60488a72864f02445c7432381225802190d5d300050c7e048924a863b02444de431593c2000a189c8c100050c464978002861f024490b430b812254b2183c0912a9d0c16a8b80028607444c0014301a8d2000a17ed2fb00050bee7b9800285f321ec00142f7a3da000a179d0b900050bc6445800285df1cdc00142e98e6a000a172c74900050b8e399800285bb1cc400142d58e3a000a169c71b00050b4638c8002859f024462f42cd8122315a165c09118a10b1e04883f28587024463742c181220fc215cc09107f108c60488230856b024454442b181222a32152c091151d0a3e0488b54851b024463a428b81222e9a143c09117550a160488afa85070244634428181222eba13fc09118f509f60488c0a84eb000c43d851084e702446074269ac963422132d3cb000509561d180028487000c1d18a70826f024407f8136843702447a18ead201e57247ba420f81224962103c091166a2cda100c09116a107de04883f31f960f1c731408f80ee023c0c7400780525ac400341ad805254acb1741a7872a000a0c4c1271eb105de2f185e9015d05ce386870f1a050596357800282c3017ca1741238bd20502071c78d01fa1b02067c0030e36178c2f485c1258a033a06cc12316f5026e33393a100bb1f2c02e4025804a00b406c80e303d6026c73340e3a042171c7c140d9843a08040fb402d805a08741008e9a805b3abc0f59026804b0094485821f005902860ae81ae81234d94001401f8262007a046c263179d022e5b78b511712098c59e407b99be33f46378b8110ca34e2022c04518022aca022c5f3008901c67ff9005044a3a3a028c0030d521e22022c5e9154500863558002802f000c35782ab0d56125c0fa40119f5a29cc80a400980061d244f08a370085001e84b80aa8007) (ReplayFast.packedGroup 6 0x202c3f1888906ae158c0948255154e04c42cc8cd8810b0b3c38686cd0d960f64362806700ca00dc95782790c7a0cdc18b804708063d64064880b03d2094c3f187f911120d5c0868b1b022230a4ac281a2808f076c02340378eda1fc4457880d0e8e100c01b840080cf18f419b83d90e1a025c1b88c7f03be1fcc3f88873101a19d42008067008d020e19b88a9115622bc3f187f110220d5caed92ae80bb3f3480a8fbb1fd64014334805d2a1d01ee0b282ab003901d60218005060e0d6409b827300ea478c67c836e80eb117422a80bd006a0dbc16e81190872057c009404384aa0046008845f08ae0014021805906b200a40c78307068e012c1b0807503e207bc276823b000a069c0b296a50536047203ac04b06c20c7413240598022166437881650625010e22b8029000a126c25d8333060d004622b8029000a065c008849b0c26493c19883068023115c014818b032e165422f80050086131426382a1053603ec0d381b900b2071c09e807506620dd4107801106b2047203ac02905fa1d7202cc029013206bc29692db253e0bcc18990230de6391a021c0250096115c0b2938f032e012c0218360804b00a40028195004a03b417481c726a900c61988089004d00960188595032e13f4006831f037206bc01285d48063065c0e38031010a0dfa019c0cd206100c60148005032a03b4012c2e901a500160108004803f0b449134019948233da002c255003e00140128599003202cc0114025800a0b4417782e50646007c39d81c5029604f4012837526021dba012c00505a20bbc172813d029606e4183802925b6007c0078323034e00cc03480250f9212240ee4005803e003c04182d105de0b9419181a700fe0c1c39d8059000a07140dc93ad2b8600c408193ad29920b4432188dd02c6061c1a78c9700d605b404a80f48063003c9d682d10c86058c980972f06f9001616882ef003e069c172807f01060164191808f060e0de439d8075129208c45b581f303a602b4018807b127a001402d80350df219fa03dc2d105de0b941bc8307003e069c03f808f0106016403a894916d608c40f9873b03a602b41918683006211ac081800f2bf61ae4987868b055a4e64054807a80630b4400f80ad001e069c0198031004a48e41388166804b020c16882ef05ca0c8c0d3801f0206121c0eb8435028600940a7407585a20bbc1728323054209bc1338a9108c6040c03a812b006210d40de407588c60e1c1e6821101ae55d41ee824880b30b9439d82d101664704ab1842f00b20dbc0e9846d085207b409f84170c8606da02cc00f00b201d2041c2d105de0b94191830706f2007c39d835d06c2040402580b316d6074c00793ad01060bb44b1829900ea1174b1394f880eb0b4403a815081070b4498080758c86058a00fc1a7003e0b4417782e504aa020c0a68029060e4b6c03a810481070b4417782e5003e095403f8029060e4b6c082873b06da16742cc81212c3200640258461092613b49cc91d90105041611e818e80eb0b4417782e5003e095403f8029060e4b6c39d836d00ea0d740a1808d0ec22742046c1b3010501d6087801f85a20bbc17281a7003e09541838123011e02a403a8a9f19d20b340468cd880eb0b4417782e5003e095418381a7011e02a40078123040601d40828ac114fa0724553410582aa0414432808a82ab2fe46848a41011501d616882ef05ca007c12a8307034e023c054812300fe1cec101807502923d8c167815b25ae0a02047c2e50e76023a0a4c255054901d6152828700fe0c1c13f81e1040605141dd86f900ea05dc05492db27a60b3a0a2c19f15da0572091c2d105de0b94b9240a9891a02a200fc2d105de0b9400f825506b9007e16882ef05ca09541bc833d0286007c091414385ca4e640ca834a803f069c16882ef05ca095403f800f0e76080c00f814320923ab40f58217204a40cc2168fd906723f8c7a1414384aa003c0a1401f803e050e53882a514ce2b0453e82d70191007e0a18e8f003e2f3cad182cc82870b4417782e50e76087410f8221205a40e42168fd906723aaa00fc01f1d1e049659e820107b22e22091ce871fe608747fb41218b3a1664a5681bb003103be18380ee823f1b1400781a704922b844b58b3d050e3cd40f18b9881fb4ea407e407b80f653f208dc0c501aa1a22085c05f297904165ed81a1011501ee03d808b14e101ee0fe807b050e2f6c53e8865179d01ee082971b0d8601ea082c2cb1982098c54c40cf8246033a07fcbe524c233d207ec20d059903e6172863481e7051418340cd97b2171c7c440bb80525c3a054c2d30b7a16e40778140811f1f1c19c4083803a009c044834280ff0c2c1074043838e0bf2017d509234d004e1638012803b0074807402b840e2cfc147401d9d1e08848024011806600ac00e84ec8013004400480f301fa003c0628033005e07e404187250206124c178831106950046008800901fa01fc18a8033018a02ec04740138b0e0cac1a181251fbd0046062800901fa01fc18a80c1005208b40198493018600bc00882ab03320a840b88391034e0a6c76086d70239004600480f300fe0304b3a859880130024162801d005600bc066801301865b7a004c2550026002402180ed0066015c187807f018200bc0b896050172069c008404380660024009805700525812004c1a7018a)))) (q (q (ReplayFast.packedGroup 6 0x5c6c018d4fb05420a9c14d84bd00b900be0d380090096009c016c0a70d860cba013c027054e0a84004804b1d15009e01680090046115c22f8255034e1cec17482e505ba134c0138345012200bc1b490610c8601aa017c0090046115c22f804b0e761be42bc8077274e015401a40278012008c22b845f0e76009a016c0090046115c22f8255002200a40d3953d00961cec17482e5107e41ac3c6800d05723eb480a8329004f51ec27640238012165c025802313a1007e30e80de80130b9412a802727320024071801e8013095401384f527320a6c01482e9035a1204729804d02d6574400488d2803f009c12a939909ea0a6c01481a72a7a0ba417282dd02065c9c02780c3018a0c2c608800914aa1efc00f8013005a1cec034850713da40f2016c2e904aa009cb93800909ea013c0d3830b08ce10cc01740278052069c12a953d007e003c17482e505ba011c02f8057005a07d40228805037e511c09981092bfa3f741728029004e02fc0188268808b00b40fa82e500520f34033802700ca0114a23818e80cf00b40fa8029034e0b940e1875d003a01dc0c78329288e0282016c029034e54f417282dd212e00b41e680652d620d7a032c2e5005202ac0229046805b00fc17482e505ba00a44028fad02d6165c1af8077005a0224134405780be00a4172933d00ca015c08d922a80af0b9499e804705d20b7402b406585ca02d40fa405f808e00a417482e505ba155c036933d00af20544dd40478052069c12a953d007e0ba417280ed0a6e08645be85572b2601a402b80b909fa3eb405585d5202a067c1a98b77154d00fe17482e50052001412a835d028603b201bc1e71d41006e10994bc802b083401f8620800300040d3811f17d9000600780150002080200ac001001e00541648fb8802b00040078acd1702090c1908b7b17d20d9c10681890115000636586cd0e1a0cdc000863d002a006c34c82e300be0f640338065006e4abc0a98097008e178c40588890ac616842dd808480bf006c00a80010c7a0cdc1b3870d0d92017ca0e88890fc21fbc14280a906e60aac151814902a6002c86d82c72ab9017e00d801500020cdc1b386630d92158c02f82cd00520b3c2cc85970ada15bc094899508823db49be81290d3218f41b3870d0cc20594129825d04ae079c15590db219a1f9c3f0829310e6457c3e886750566034a02fc01b0002059402f8337285e04c40a4401b815e005436480a9015e01f4333801500020cdc38686c9016e1fbc454837300360b3c06685a10e8d033605786c90002005403e8667016e22a438683370fde0dcc00d82cf0c7a50743f090db06aa04a432f90ef0be61b940c782cc803700a418882cd019a006ca0e87e129ca0522066c029059a11341658283024e43ba00dc029059a15a4089827900ca18f419b8367019a094c12e801b05260d5c3e887e10566457c069cfe1050a002c13e40cd90de507a05bc0af00fa000438683370c7a22242b187e321b604a405b8599059902de3f1833706aa0974386863d1112436c13c86c30aca159c167801b10c2178c01c82ca803702dc08981310aca15a4167801b0622076c5908282816f044c0f485a1059e00a416681310ad2006a057c07d00ca0054000863d066e1b2c366870d07b200dc9578153012e011c2f1880b1112158c2d0808505a616ea03ec01500020cdc36586cd00fa42cc744806680fb005400083370d9201f405782cd019a0b3c18880a9016d033602f863d0e2502be000807d0d3a005431e83370e1a1b2401482cf03ce19d443a876d01520dc203ec0010c7a0cdc38680af06e21fbc444807d059a15941678311016f0a0c63f8127009102be00a86c901530f4c14285f703c101f602580498d860b2a00ac6c500030b0c00083370d961b34386807d016e019433582790cce19bc05492af0092431c4148879283e436c12c80cd277202bc0bd8014815f16840f481132b16006c3cc85690f2a04d200ac3d90802203c9dc81e90bc6507c12c81130ac6436ca72817d02ee02bc2b883a90612005436382db01e220e440d8453047208ca066c001016e0124863946080931c3436686cb00020194335827901524abc337866707b20cdc40688ab0806100473481df06360c641f5909f10321b1c16b82d906aa1f9c3f0882b0ec61684089830d22de2214876837b07ae08bc2b38571046e01241d440a987b202a205bc3d9066e42cc054c7ef0fe21f8c406942a80fb000419b807d216602a461a407d87b20cdc36586cd0e1a19ac03e87fb0ff2431c3f8880b255e100c8bd80b680fb1c3436686cb0002019433580cd00fa30d2066c33706aa032445b94d9243a1f840ef831b22be1d8c08985a1061a08341eb85c50ace45ac6108029184d02de1ec83370ff61ffc3fc90c710f222bc40590db021a39a420186d1080102a63f787f10fc61fe440684e8812b17a4104400b822217dc94182bd06c61bdc852400185860cdc366870d07b202540318001001602dc4d088b70fe2098440687bd0a72100204ac09519fa0b4c1ec83370d961b34386803721664abc3358153012e178c023880b1112158c2dd40478806011c2004095866e1b2c366870d0129025e7ac80472771025612a83d914722adc01b90d6810b0cdc16783d90d961b3438686c5010a199c1b88a07006d0216167870d07b218f419b80850802) (ReplayFast.packedGroup 6 0x9fc0018009059a004c3f094e48027000c3888009059a0cdc3f690c900260c44167809d02b6435c08b856512fa16a41f083df047e16ac3d185f90cda060c0c280e50521004e0018009059a0cdc0d58fdb284e50bc43182cf0882004c16586c30585004e01c80a50bc614dc30f82828013000c0048013002e28a466e831119b1005e001800919d1004e00190db0fd221143d287e10fda056cb5492af0306309407e83c705fa3372008d0db0fc6202c3f087ed20ce4abc6578e69260a0f640ac852105fe100405184028013436c3f488452752004400482e500c23422008d0db0fc2419c3f48867108a4d64a1c85630fda05e41b383110022004c2f196a11a5d004e169840900b5004616992af1cd2054c7cb400980320684684400380060024ac14007841a0802001c1a70052000c30d80070026095418392db0022005c002802902e6080c08285e925a9004602580430021005e00380030c360954014830725b651340098005058e1264aa280030c36001c007825500520c1c96d8013000a080c1678d0315522f7c6158b7121da0cec38a87f721ce451c405880f0fca067c13d812f0ff2219c04c83ab0c4211fcac24013865e000c30d800700520d0c0028013014e012c1c2801d032e06b40c7875d002d007600180290686186c0038013014e012c0028385060e4b6c24c80170209004e0098255000600a41a18007000a186c183920725b6010c0828385002f022481b4013800e004c0cb859c802713bc001861b000e0014014830700220e1479e810706fe126480d4011800a0594048969d0205001e003801d0052001c001861b00221d740c7899500960b1c12a8013002e0ac436182b4802f01dc2cb94fb025a00c2009c003058e004c1068f9e8027000c003801100520b1c30d875d031e2654009805d04aa04a403b88bd0196002417b800f02ca092c1778275055e1bcc37782a1053609443e44013800e00a4001861b00221d740c7899500120bdc123804b058e0b3c1a18d03002609540744013a9f60834096829b1f423e743348f948023001c00182c700220594009401180220024001802906861794011818e8023001c00182c70052005c0bc953d003e187400894fa803f001c00ec04b0059005e163801f2025004e02a861c8023002426484c52a5e0bba006c00f00b1001e001861b001200a400382ef0de20b442cc81ad132a003407681990536574406180c518221b5c009400d8012001c17782d1035a1bc42cb82c70052003480a83852071001e01480030c360b1c0088017000e1d7430e8255005239bca9e878d04d9001e001861b058e00240148077031e001c155801d00ae008e03c81c10131005e0088029002e063c00389950556009a00bc2ab000600a41a185e50c361d740088fab002e3d14171800f058e3acc0c08329033a4b9c91780c101aa0234a058558802f00a44ca82ab1eee3acc0bf801e80230b8c001861b058e00a42cb86f900ee0aac3ae801106861794759902b043e089482381b5206d004630e81b500e1000e014801104d6005c01180f9007e0094023899524ba000c013c34304aa0084154829d06520cac1c28f49006e3e947b788bf1fa9000e008826b002e008c0128029008e49744ca800905de1bc42cb800d1f5a000c1944025802209ac00b8023001200a40b282ef06661bc44ca8597001a13147d6801e802f002400b80430b2e1bc40b282ee802f00441358009002e0bbc19986f1004a165a00bc017000a00440d68029070a0cac05d8343004e49740cb802506520a74151803700e60cbc7b7901d1f7e3f541b58157042a0eba013c01104d6005c3158537000a06b40148385031e16742cc8d9b009a00ca00fc2550651005e002801104d606b40148385065602ec00486312dee00bc00b818f0b3a0764062802704aa0d0c1638329006e086c9f680c6802f00140d682ab004a07d2008c2c7002e007c00880350c5601140c7859d0b32366c026900d2026171c7c0404d83da56ca022c005035a0094022401f802e0b1c00f801101f2011c01f8045001a013480a40478666013c2ce401f80460046014801119ed005e01480110096007c00b8023197d005e00480290086165c3788577002e0bba00fc2c702ca0152008c2c7001200a4008801f008e01744ca859d0b32130c180405d809600a402a84bf1f265512023c011058e011c02a40598a4a06ca02bc5272b2652e4412405580120bbc3788597001a4052023c2c700520b8c02385970b3a1be40da8044808f00a400f82c71cde0954a9e96a32a89007e163801f008e003480a804d009f03e42cc86f5031e366c0108388809b00a4261800f05c60b1c094899524ba53ec12a82a90546092c0df82af0a063bec1738a66808f0b1c00f80f9007e00242ce85970de20bbc0b28045a4ba01c201fc009005239bca888376803f001431580bb2a8a14940484011858e004400f8035800a0024318824700f600be00280090c62091c199810300b2009200fc011058e001401480bb003e010c0d69545003a3044013c19b2e4d007e00280290b2e167403b80f30eba0244aa24011804617d401182c706a2004400f8d2f0be6404a00fc0230132063c0cf8129003d008e0048638802300a43ae85e306a234bc387874711521f8c12281fa8013069c01382c7001209540118011005254f402582e9005e)) (q (ReplayFast.packedGroup 5 0x93466c89f1217e0824611400b8006001c0048131059a0f645e74007800e069c09240078016004c1b3800707060b1a003c179001a002c1b38007289a3d8c0ad8b6e8027002c1b3800701162dea003c00d000a001c0bc800b06ce0024094831105f201fc1ac808f2aea0a8414d9015202e3eec04d8fcc801b001c00682f90e760c440bc800b06ce00240948339100a0a6c0288b8902f204a41b3873b06722dcc5bd8711002605ec1ad8f6300020d047bd40139f3e4b5404a82c6801b002c0068b7b06ce022a006c00b06ce0024094817905ca00345138804801b001c04083130dde0c1418182e5001204a431a8591173a27a4b46400782f2002c1b380090252001c1728311002a005c0ad8b890026021c16885e30be618dc00f820902f20b1c0068f4d1eca3d840c081ff1cb21e347af4017800e0c445b74015800e0c44005800500272e245c28b6f0002079c0ad81752615001e005836702f22dec0038203000a01fc5c4820101162e143888001164254640678b4703de3c72003cb7b000e000c5bd8179001600240948013273207340cf8b8916ce08040a287f7168d004e5bd800b00120d9c09481791712022c38892d50bc617a40a0820900b60b1c9f4813a8017069c59e40098012003c72680030012003c0d3800b058e00ac00c8015002657cc0bc846d26de02f4059829704de099c15b82dd17760014183801706b2023c07b81a501ce126c04980ef054210e4aba40198642004a00ac0130642004c196829f05320c9415381a7001e0024005802b058e57cc164817916f6005416f82bb05c200640038f951cda3b5c7c8803b01ba3d543de8781013d00660018b7b00560b1c1018005060e2dac1ac836f275a01e416e801701ee039c24d80750272135429b85d11711005e0028b84802b00240078b7b053e004c19295f302f20f4417580ad002a001409b81bb038a0344b6f40158006004c14f83d105d602b415381a7001e0024005802b058e05e400a8151022a53ea00ac1a7001e0024005802b058e001c795400b8006004caf9800f034e05e415e8015064a0a6414f83490162595c00585d90dee0d34b7996372dbe52fc3df80051d1a082200ac0130642004c08882a12dd2014c15e95f301b64c040de842f086a230c0fa40138012003c7dc4009802a004c00481a7023e0a2a00ac0130012005400c8017003a069c08f80fe803f0b94513401d802e005400481a717b60e0c9a88b98802f002400b40198012005c00a8013001221940d38bda802f000c0d38bce802b000c0098017041a534400481a7179e2e6400a8b91028205da00bc3110012069c5f340138012069c5fc40098012) (q (ReplayFast.packedGroup 4 0x1612a800d000234d45fa80051579000e0018ce48027004c05e4011a4c20042003c001000e008414640158042001a009c2e9000d0016098833702c1000600381a705d200045f686c5017a2b82000c00505460aa40b282e9001a004c00082c30d8a02f41424001866e000469c86c50216000c2368b108027000c0068337000a05940098cdf0036332a009c049000600340b287bb066e001412a800119d20104a174001800216ca002c1a704aa003453e8005158100360038021170a000c0058b89034e00ac00382ab058e3a3c12a8a7100420804171800900024c2c80b88af01c22044038840302d23fea005c00705d2051a004c165000f0954003800f14e22b0400281a714f900160018ab7054a2a7c1ec800902525c6c79983d125be02cc64a8203000a074c5428403157605745e9880880130f6486d87e10fc6419c3f6880b260a39a495784010806000429082f503d203ac01e86ce800f003c0d380030012001c0988ce90006001c0048131059a002c5e7833701064c1438890ef00021484672800d255e559c1b8815302f6056466c827705fe03241888051046a0364148822900dd00360018009000e04c41668083260a000467280050716213c8778521066e27bc09487ef0fe21f8c3fc880d06aa43b4201840101b2081410582f50622) (ReplayFast.packedGroup 2 0x12003c00a80010006069c12a800d000e0004002800b146a2ad45f5813103423f6c008400b800a047c002800d000e000400594d9243a437c06488b703be148417a80eb00c60a5442d86ce8017003412d8007000a09540058013000200344838a6515e204c40d08b490021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34962 : (runProg 6 (evenMask 217) (s34962,get4 s34962 0) p34962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h108 h110 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,Z7774,(R u1 Z3 1)⟩,⟨Z754,Z4595,Z754,Z754⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5511,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2428,(R (R Z6518 u44 44) u108 108),Z2428,Z2428⟩⟩,⟨⟨(R u84 Z183 84),Z3824,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),Z4813,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨Z2649,Z6815,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z369 71),Z4223,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R (R Z5806 u114 114) u127 127),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7005 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z557,Z4386,Z557,Z557⟩,⟨(R u92 Z1374 92),(R (R (R Z5405 u56 56) u114 114) u120 120),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R (R Z7366 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,Z7803,(R u65 Z24 65)⟩,⟨(R u78 Z796 78),(R Z4646 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1652,(R Z5545 u114 114),Z1652,Z1652⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6638 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3868,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4868,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1821,(R Z5693 u114 114),Z1821,Z1821⟩,⟨Z2680,(R (R Z6865 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z428 65),Z4270,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5291 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),(R Z5837 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z7045,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4438,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5433,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2202,Z6206,Z2202,Z2202⟩,⟨Z3430,Z7459,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7835,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z4686 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5586 u127 127),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z6710,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1062 117),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1851,(R (R Z5722 u56 56) u120 120),Z1851,Z1851⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6913 u44 44) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z477 78),Z4314,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1270 121),Z5327,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,(R Z5868 u127 127),Z2052,Z2052⟩,⟨Z3231,(R (R Z7154 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4502 u56 56) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 Z1530 126),Z5456,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2241,Z6338,Z2241,Z2241⟩,⟨Z3498,(R (R Z7557 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z4776,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,(R Z5624 u127 127),Z1756,Z1756⟩,⟨(R Z2584 u58 58),(R (R Z6760 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4038 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R (R Z5219 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1902,(R Z5777 u114 114),Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z6953,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,(R Z4347 u114 114),Z515,Z515⟩,⟨(R u92 Z1326 92),Z5365,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2082 u120 120),Z6022,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4558,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1572,Z5481,Z1572,Z1572⟩,⟨(R (R Z2346 u110 110) u125 125),Z6418,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3563,Z7631,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7780,(R u1 Z7 1)⟩,⟨Z768,(R (R Z4610 u56 56) u120 120),Z768,Z768⟩,⟨(R u92 Z1633 92),Z5516,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2434,Z6570,Z2434,Z2434⟩⟩,⟨⟨Z189,Z3835,Z189,Z189⟩,⟨(R u84 Z947 84),Z4827,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1796,Z5672,Z1796,Z1796⟩,⟨Z2657,Z6848,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4241 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5261,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5815 u56 56) u120 120) u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7018 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4397 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨Z3384,(R (R Z7379 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,Z7810,(R u65 Z28 65)⟩,⟨(R u78 Z800 78),Z4654,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u1 Z1669 1),(R (R Z5556 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2488,Z6654,Z2488,Z2488⟩⟩,⟨⟨(R u78 Z288 78),Z3882,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4875 u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1828,(R (R Z5699 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2700,(R (R Z6870 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z440,Z4279,Z440,Z440⟩,⟨(R u84 Z1213 84),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2013 71),(R (R Z5842 u114 114) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7062,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4447 u114 114),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1461,Z5438,Z1461,Z1461⟩,⟨(R Z2212 u44 44),Z6222,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3441,(R (R Z7479 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z61,Z3716,(R (R Z7844 u44 44) u108 108),Z61⟩,⟨(R u65 Z851 65),(R (R Z4699 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5599,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6740,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3998,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨Z1863,(R (R Z5735 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2825,Z6920,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z483 78),Z4322,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1277 121),(R Z5339 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z5962,Z2057,Z2057⟩,⟨(R u126 Z3302 126),Z7181,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4510 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 Z1541 126),(R (R Z5461 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6358,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3505,(R (R Z7584 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),Z4782,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u114 114),(R (R Z5635 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,(R (R Z6775 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u118 118),Z5225,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1911 117),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2951 121),Z6965,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z526,(R (R Z4359 u56 56) u120 120),Z526,Z526⟩,⟨Z1355,Z5382,Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z6054,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3334,Z7267,Z3334,Z3334⟩⟩,⟨⟨(R u7 Z723 7),(R Z4566 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R Z5493 u127 127),Z1581,Z1581⟩,⟨Z2404,(R (R Z6434 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3569,(R (R Z7682 u44 44) u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7789,(R u1 Z15 1)⟩,⟨(R Z779 u14 14),(R Z4619 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u92 Z1639 92),(R Z5531 u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2449,Z6590,Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4837 u127 127),Z958,Z958⟩,⟨Z1808,Z5680,Z1808,Z1808⟩,⟨Z2662,Z6854,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z401 1),(R Z4251 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R (R Z7023 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4411 u56 56) u120 120),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1427 92),Z5422,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6154 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,Z7402,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R (R Z7819 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z809,(R Z4670 u127 127),Z809,Z809⟩,⟨(R u65 Z1694 65),(R Z5571 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6674 u44 44) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z292,Z3895,Z292,Z292⟩,⟨Z1044,(R (R Z4886 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1837,(R Z5707 u127 127),Z1837,Z1837⟩,⟨(R (R Z2713 u114 114) u120 120),Z6876,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z456,(R Z4291 u114 114),Z456,Z456⟩,⟨(R u84 Z1225 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),(R Z5852 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u92 Z3104 92),(R (R Z7078 u44 44) u108 108),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4466 u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5445,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨Z3447,(R (R Z7497 u44 44) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R (R Z7851 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z859,(R (R Z4723 u56 56) u120 120),Z859,Z859⟩,⟨Z1735,(R (R Z5605 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2564,Z6746,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z329 71),Z4017,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z5207 u127 127),Z1082,Z1082⟩,⟨(R Z1868 u108 108),(R (R Z5744 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6929,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z490,Z4330,Z490,Z490⟩,⟨Z1288,(R (R Z5349 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2069,Z5986,Z2069,Z2069⟩,⟨Z3317,(R (R Z7198 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4530 u114 114),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5471,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2321 u61 61),Z6382,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3521,Z7604,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨(R u84 Z904 84),(R (R Z4796 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,(R Z5641 u114 114),Z1768,Z1768⟩,⟨Z2633,Z6786,Z2633,Z2633⟩⟩,⟨⟨Z360,Z4199,Z360,Z360⟩,⟨(R u7 Z1135 7),Z5230,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R (R Z5793 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z6975,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z541,(R Z4367 u127 127),Z541,Z541⟩,⟨(R Z1363 u28 28),(R Z5389 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2100 57),Z6082,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4578 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,(R (R Z5498 u114 114) u127 127),Z1600,Z1600⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3575,(R (R Z7714 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7796,(R u65 Z20 65)⟩,⟨(R u78 Z787 78),Z4630,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1646,Z5535,Z1646,Z1646⟩,⟨(R Z2453 u127 127),Z6610,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4856 u56 56) u120 120),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1816,(R Z5686 u127 127),Z1816,Z1816⟩,⟨Z2666,(R (R Z6859 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z4259,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,Z5278,Z1184,Z1184⟩,⟨(R u7 Z1992 7),(R (R Z5827 u114 114) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R (R Z7027 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4419 u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5428 u56 56) u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6174,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3424,Z7420,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R (R Z7828 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u1 Z821 1),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1701 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6694 u44 44) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z316 7),Z3923,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R (R Z4893 u114 114) u127 127),Z1054,Z1054⟩,⟨Z1845,Z5715,Z1845,Z1845⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6881,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z470,(R (R Z4304 u56 56) u120 120),Z470,Z470⟩,⟨(R u57 Z1242 57),Z5316,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2035,Z2035⟩,⟨(R u126 Z3200 126),Z7112,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4482,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1495 u125 125),Z5452,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2237 u108 108),Z6314,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3475,(R (R Z7518 u44 44) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z881,(R Z4730 u127 127),Z881,Z881⟩,⟨Z1743,Z5615,Z1743,Z1743⟩,⟨(R u54 Z2572 54),Z6755,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z333 71),Z4023,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1092 54),Z5212,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1893,(R (R Z5758 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z6940,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4339,Z499,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5357 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2078,Z6006,Z2078,Z2078⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4543 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,Z5476,Z1560,Z1560⟩,⟨Z2339,Z6398,Z2339,Z2339⟩,⟨Z3545,(R (R Z7623 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3795,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,Z4806,Z932,Z932⟩,⟨Z1779,(R (R Z5650 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2644,Z6791,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z364 71),Z4215,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5241 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5800,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6981,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,Z4375,Z546,Z546⟩,⟨(R u92 Z1368 92),Z5398,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u121 Z2119 121),Z6098,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R (R Z7288 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R Z4587 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2418,Z6486,Z2418,Z2418⟩,⟨Z3591,(R (R Z7729 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,Z7777,(R u1 Z4 1)⟩,⟨Z758,(R Z4599 u114 114),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5512,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6522,Z2429,Z2429⟩⟩,⟨⟨(R u84 Z184 84),Z3825,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z943,(R Z4820 u114 114),Z943,Z943⟩,⟨Z1792,(R Z5666 u114 114),Z1792,Z1792⟩,⟨Z2651,Z6817,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),Z4224,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5257 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,(R (R Z5808 u56 56) u120 120),Z1963,Z1963⟩,⟨Z3018,Z7006,Z3018,Z3018⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4387,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1375 92),(R (R Z5407 u114 114) u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z7372,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7806,(R u65 Z25 65)⟩,⟨(R u78 Z797 78),(R Z4647 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1656,(R (R Z5548 u56 56) u120 120),Z1656,Z1656⟩,⟨(R (R Z2478 u46 46) u64 64),Z6642,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4869,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1822,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1822,Z1822⟩,⟨(R (R Z2689 u20 20) u56 56),Z6867,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4271,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5292 u114 114),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2007 71),(R Z5838 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),Z7046,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4439,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5434,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨Z3433,(R (R Z7464 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7837 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R (R Z4689 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,(R (R Z5595 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6716,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3986,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1064 117),Z5193,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1856,(R Z5724 u127 127),Z1856,Z1856⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6916,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z478 78),Z4315,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z5329,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2053 u56 56),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7163 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4503 u56 56) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 Z1533 126),Z5457,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2295,Z6342,Z2295,Z2295⟩,⟨Z3500,(R (R Z7561 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),(R Z4778 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1759 u114 114),Z5625,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2613,Z6762,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4039 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u117 Z1903 117),(R (R Z5778 u114 114) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2947 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨(R u92 Z1328 92),(R (R Z5370 u56 56) u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨Z3327,(R (R Z7261 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z4559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R (R Z5485 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3564,Z7634,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z7781,(R u1 Z10 1)⟩,⟨Z775,(R (R Z4611 u56 56) u120 120),Z775,Z775⟩,⟨Z1634,(R (R Z5518 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2438,Z6578,Z2438,Z2438⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R u84 Z948 84),Z4831,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1797,Z5673,Z1797,Z1797⟩,⟨Z2658,Z6849,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4242 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5816 u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z7019,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z573,(R Z4399 u114 114),Z573,Z573⟩,⟨(R u92 Z1424 92),Z5419,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6142,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3385,(R (R Z7384 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7812 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z802,(R (R Z4662 u56 56) u120 120),Z802,Z802⟩,⟨(R u1 Z1672 1),(R Z5558 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R (R Z6658 u44 44) u108 108),Z2489,Z2489⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4876,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1830,(R Z5701 u127 127),Z1830,Z1830⟩,⟨(R u84 Z2701 84),Z6872,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z443,Z4283,Z443,Z443⟩,⟨(R u84 Z1219 84),(R Z5301 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7073,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4458 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5440 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),Z6226,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3443,(R (R Z7483 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R Z7845 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z4702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5600,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6741,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4002,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z5200,Z1077,Z1077⟩,⟨(R Z1865 u108 108),(R (R (R Z5740 u56 56) u114 114) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2842,Z6923,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z484 78),Z4325,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1279 121),Z5341,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z5970,Z2058,Z2058⟩,⟨(R u126 Z3303 126),(R (R Z7184 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4515,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5463 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6366,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,(R Z4783 u127 127),Z895,Z895⟩,⟨(R Z1763 u114 114),(R Z5637 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2626,Z6777,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z342 7),Z4192,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),Z5227,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1914 117),(R Z5788 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2952 121),(R (R Z6967 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z529,(R (R Z4360 u56 56) u120 120),Z529,Z529⟩,⟨Z1358,Z5383,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z6058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R (R Z7268 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R Z4567 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,(R Z5494 u114 114),Z1582,Z1582⟩,⟨Z2407,Z6438,Z2407,Z2407⟩,⟨Z3570,(R (R Z7701 u44 44) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R (R Z7791 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R Z780 u14 14),Z4621,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1641,Z5532,Z1641,Z1641⟩,⟨(R Z2450 u127 127),Z6594,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R (R Z4846 u56 56) u120 120),Z969,Z969⟩,⟨Z1813,(R Z5681 u114 114),Z1813,Z1813⟩,⟨Z2663,Z6856,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z402 1),Z4254,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z5822 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7024,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4412 u56 56) u120 120),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5424,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6158,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3397,(R (R Z7407 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R (R Z7823 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z811,(R Z4671 u127 127),Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5572 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6682,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u78 Z293 78),Z3907,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1046 u53 53),(R Z4888 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1839 u44 44),Z5709,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u117 Z2758 117),(R (R Z6878 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z460,Z4294,Z460,Z460⟩,⟨(R Z1232 u120 120),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u92 Z3106 92),Z7080,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z641,(R Z4467 u127 127),Z641,Z641⟩,⟨Z1476,Z5446,Z1476,Z1476⟩,⟨Z2232,Z6294,Z2232,Z2232⟩,⟨Z3469,Z7503,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7852,(R u65 Z67 65)⟩,⟨Z864,(R (R Z4724 u56 56) u120 120),Z864,Z864⟩,⟨Z1737,(R Z5607 u127 127),Z1737,Z1737⟩,⟨(R u54 Z2566 54),Z6750,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4018,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1083 54),Z5208,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1869 u108 108),(R (R Z5750 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2863 117),Z6930,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z493,Z4331,Z493,Z493⟩,⟨Z1296,Z5350,Z1296,Z1296⟩,⟨Z2071,Z5994,Z2071,Z2071⟩,⟨Z3318,Z7200,Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4534,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1553,(R Z5472 u127 127),Z1553,Z1553⟩,⟨Z2332,(R (R Z6386 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3522,(R (R Z7608 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z156,Z3789,Z156,Z156⟩,⟨Z907,Z4799,Z907,Z907⟩,⟨Z1770,(R (R Z5642 u114 114) u127 127),Z1770,Z1770⟩,⟨Z2635,Z6788,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z361 71),Z4206,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5232 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1927 54),Z5794,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z543,Z4370,Z543,Z543⟩,⟨(R Z1364 u28 28),Z5390,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2112 121),(R (R Z6086 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3352,(R (R Z7279 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4579 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u127 127),(R (R Z5500 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2413,Z6474,Z2413,Z2413⟩,⟨Z3577,(R (R Z7723 u44 44) u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7798,(R u65 Z21 65)⟩,⟨(R u78 Z788 78),(R (R Z4639 u56 56) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u92 Z1649 92),(R Z5536 u114 114),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2454,(R (R Z6614 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4858 u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1817,(R Z5687 u114 114),Z1817,Z1817⟩,⟨Z2668,Z6860,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z4262,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,(R (R Z5282 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u7 Z1993 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R (R Z7031 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u92 Z589 92),Z4427,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5429,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2187 u110 110),Z6182,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3425,(R (R Z7440 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R (R Z7829 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5580 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z6698 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3939,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),(R (R Z4895 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1847,(R Z5716 u127 127),Z1847,Z1847⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6897 u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z472 78),Z4306,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1248 57),(R Z5321 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,(R (R Z5862 u114 114) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3203 126),Z7138,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4490 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1496 u125 125),(R Z5453 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2238 u108 108),Z6318,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3489,(R (R Z7535 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z4771,Z882,Z882⟩,⟨Z1749,(R Z5616 u127 127),Z1749,Z1749⟩,⟨(R u54 Z2573 54),Z6756,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z334,(R Z4025 u114 114),Z334,Z334⟩,⟨(R u54 Z1095 54),Z5214,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1894 u53 53),(R (R Z5765 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2940 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,Z4342,Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5360 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),Z6010,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3322,(R (R Z7234 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,(R (R Z5478 u56 56) u120 120),Z1562,Z1562⟩,⟨(R (R Z2342 u110 110) u125 125),Z6402,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3546,(R (R Z7627 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z935,(R Z4807 u114 114),Z935,Z935⟩,⟨Z1787,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1787,Z1787⟩,⟨Z2645,(R (R Z6802 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z365 71),Z4216,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,(R Z5802 u114 114),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),Z6983,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,Z4379,Z547,Z547⟩,⟨(R u92 Z1370 92),(R (R Z5400 u56 56) u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3359,(R (R Z7289 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4590,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),(R Z5508 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2420,Z6502,Z2420,Z2420⟩,⟨Z3593,Z7769,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3612,(R (R Z7778 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z764,Z4602,Z764,Z764⟩,⟨(R (R Z1631 u28 28) u64 64),Z5514,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2431,Z6526,Z2431,Z2431⟩⟩,⟨⟨(R u84 Z186 84),Z3830,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z944 84),(R (R Z4823 u56 56) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1793,(R (R Z5669 u56 56) u120 120),Z1793,Z1793⟩,⟨Z2652,(R (R Z6825 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z386,(R Z4231 u114 114),Z386,Z386⟩,⟨(R u71 Z1161 71),Z5258,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5810 u127 127),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z7007,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4391,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 Z1377 92),(R (R Z5409 u56 56) u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2131,Z6126,Z2131,Z2131⟩,⟨Z3378,(R (R Z7373 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7808 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u78 Z798 78),(R Z4649 u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1663 1),(R Z5550 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6646,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z3880,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1012 84),(R Z4870 u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1824,(R Z5696 u114 114),Z1824,Z1824⟩,⟨(R (R Z2691 u20 20) u56 56),Z6868,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4275,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5293,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3069 u127 127),(R (R Z7049 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z625,Z4443,Z625,Z625⟩,⟨(R u92 Z1443 92),Z5436,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2207,Z6214,Z2207,Z2207⟩,⟨Z3437,(R (R Z7470 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R (R Z7838 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R Z4690 u114 114) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,(R Z5597 u127 127),Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z6725,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),Z5194,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1857,(R (R Z5729 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6918,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z479 78),Z4318,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1274 121),(R Z5334 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2054 u56 56),Z5954,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7167 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4504 u56 56) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1535 126),(R Z5458 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2308,Z6350,Z2308,Z2308⟩,⟨Z3501,(R (R Z7562 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z4779,Z889,Z889⟩,⟨Z1760,(R (R Z5629 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2619,Z6771,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u118 118),(R Z5221 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1905 117),(R (R Z5780 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6958,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,(R (R Z4357 u56 56) u120 120),Z519,Z519⟩,⟨Z1339,(R Z5372 u127 127),Z1339,Z1339⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,Z7263,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R Z5488 u114 114),Z1579,Z1579⟩,⟨Z2402,Z6426,Z2402,Z2402⟩,⟨Z3566,(R (R Z7663 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R (R Z7783 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z777,Z4614,Z777,Z777⟩,⟨(R u92 Z1637 92),Z5519,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2440,Z6582,Z2440,Z2440⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z4832 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1799,(R (R Z5677 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2660,Z6851,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4243 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R Z5267 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z5817 u114 114),Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7021,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z574,(R (R Z4409 u56 56) u120 120),Z574,Z574⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5420,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6146,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z7390,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7813 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z803,(R (R Z4663 u56 56) u120 120),Z803,Z803⟩,⟨(R u65 Z1689 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,Z6662,Z2490,Z2490⟩⟩,⟨⟨(R u78 Z290 78),Z3885,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1019 84),(R Z4877 u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,(R (R Z5705 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u84 Z2702 84),(R (R Z6874 u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z450,(R Z4289 u114 114),Z450,Z450⟩,⟨(R u84 Z1220 84),(R (R Z5302 u114 114) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7074,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4459 u56 56) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5441,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2226,Z6258,Z2226,Z2226⟩,⟨Z3445,(R (R Z7484 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7846,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R (R Z4721 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5601,Z1729,Z1729⟩,⟨(R u54 Z2561 54),Z6743,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R (R Z5205 u56 56) u120 120),Z1079,Z1079⟩,⟨(R Z1866 u108 108),(R Z5741 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2843,Z6925,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z485 78),Z4326,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1280 121),(R Z5346 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,⟨(R u126 Z3306 126),Z7193,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4521,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 Z1544 126),(R Z5467 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6370,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3517,(R (R Z7601 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),(R Z4793 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u114 114),(R Z5638 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2629,Z6784,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u118 118),Z5228,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1919,Z5789,Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z6968,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z538,Z4362,Z538,Z538⟩,⟨Z1361,(R Z5384 u114 114),Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z6066,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3339,Z7273,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),Z4570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R (R (R Z5496 u56 56) u114 114) u120 120),Z1590,Z1590⟩,⟨Z2409,Z6442,Z2409,Z2409⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7792 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z783,Z4623,Z783,Z783⟩,⟨(R u92 Z1643 92),Z5533,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2451 u127 127),Z6598,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),Z4850,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,(R (R Z5684 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2664,Z6857,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z415 65),Z4255,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5276 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R Z5823 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7025,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z583,Z4414,Z583,Z583⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5425 u114 114),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2171,Z6162,Z2171,Z2171⟩,⟨Z3413,Z7414,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7825,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z4673 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6686,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z296,Z3915,Z296,Z296⟩,⟨Z1051,(R Z4889 u114 114),Z1051,Z1051⟩,⟨(R Z1842 u44 44),Z5712,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u117 Z2761 117),(R (R Z6879 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4302 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1235,Z5313,Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R (R Z5856 u114 114) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u92 Z3115 92),Z7098,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z644,Z4474,Z644,Z644⟩,⟨Z1484,(R Z5448 u114 114),Z1484,Z1484⟩,⟨Z2233,Z6298,Z2233,Z2233⟩,⟨Z3471,Z7506,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,(R (R (R Z4726 u56 56) u120 120) u127 127),Z869,Z869⟩,⟨Z1739,(R Z5611 u114 114),Z1739,Z1739⟩,⟨(R u54 Z2567 54),Z6751,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z331 71),Z4019,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5209,Z1088,Z1088⟩,⟨(R Z1870 u108 108),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u117 Z2864 117),Z6931,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5351 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z5998,Z2074,Z2074⟩,⟨Z3319,(R (R Z7211 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4541 u56 56) u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1554,Z5473,Z1554,Z1554⟩,⟨Z2334,Z6390,Z2334,Z2334⟩,⟨Z3524,(R (R Z7614 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3792,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z915 u114 114),Z4800,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1771,(R (R Z5644 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2637,(R (R Z6789 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z362 71),Z4210,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5234 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R Z5796 u114 114),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z544,Z4371,Z544,Z544⟩,⟨(R Z1365 u28 28),(R (R Z5394 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2115 121),Z6090,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R (R Z7283 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4582,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),(R Z5502 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2415,(R (R Z6478 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3579,(R (R Z7727 u44 44) u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7799 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z791,(R (R Z4640 u56 56) u120 120),Z791,Z791⟩,⟨(R u92 Z1650 92),(R (R Z5539 u56 56) u120 120),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2463,Z6622,Z2463,Z2463⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4860,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1818,(R (R Z5690 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2669,Z6861,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z4263,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5285,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R (R Z7032 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4434,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5431,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6190,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7830,(R u1 Z39 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6702,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3947,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),(R Z4897 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1848,Z5717,Z1848,Z1848⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6908,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4310 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1253 57),(R (R Z5324 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2048,(R (R Z5866 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 Z3206 126),(R (R Z7141 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z681 78),Z4494,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1497 u125 125),Z5454,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2239 u108 108),Z6330,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3491,Z7537,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z884,Z4773,Z884,Z884⟩,⟨Z1751,(R Z5619 u114 114),Z1751,Z1751⟩,⟨Z2576,Z6757,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),(R Z4026 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5215,Z1103,Z1103⟩,⟨Z1899,(R (R Z5771 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z6947,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z512,Z4343,Z512,Z512⟩,⟨(R u92 Z1316 92),(R Z5362 u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2080 u120 120),(R (R Z6014 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3323,(R (R Z7244 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R Z4550 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,Z5479,Z1566,Z1566⟩,⟨(R (R Z2344 u110 110) u125 125),Z6406,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3547,(R (R Z7628 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3800,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z4810 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R Z5652 u127 127),Z1788,Z1788⟩,⟨Z2646,Z6811,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z367 71),Z4218,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5245,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R (R (R Z5804 u56 56) u114 114) u120 120),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6988 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,Z4382,Z548,Z548⟩,⟨(R u92 Z1372 92),(R Z5402 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 Z2123 121),Z6110,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3372,Z7290,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4591,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5509,Z1606,Z1606⟩,⟨Z2423,Z6506,Z2423,Z2423⟩,⟨Z3595,Z7771,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7779,(R u1 Z6 1)⟩,⟨Z765,(R (R Z4609 u56 56) u120 120),Z765,Z765⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5515 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2432,Z6530,Z2432,Z2432⟩⟩,⟨⟨(R u84 Z187 84),Z3833,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),(R Z4825 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,Z5670,Z1794,Z1794⟩,⟨Z2656,(R (R Z6835 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z387,Z4233,Z387,Z387⟩,⟨(R u71 Z1163 71),Z5259,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5814 u56 56) u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4394,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1393,(R (R Z5415 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2136,Z6134,Z2136,Z2136⟩,⟨Z3382,Z7375,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,Z7809,(R u65 Z27 65)⟩,⟨(R u78 Z799 78),(R Z4650 u114 114),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1666 1),(R Z5553 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6650,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z3881,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z4873 u56 56) u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1825,(R (R Z5697 u114 114) u127 127),Z1825,Z1825⟩,⟨(R (R Z2692 u20 20) u56 56),Z6869,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z436,Z4278,Z436,Z436⟩,⟨Z1210,(R (R Z5295 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R Z5841 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7051,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z626 78),(R Z4445 u114 114),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1447,(R Z5437 u114 114),Z1447,Z1447⟩,⟨(R Z2210 u44 44),(R (R Z6218 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3439,Z7471,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R (R Z7843 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R (R Z4698 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R (R Z6727 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3994,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z5197,Z1070,Z1070⟩,⟨Z1860,(R Z5731 u127 127),Z1860,Z1860⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6919,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z481,Z4319,Z481,Z481⟩,⟨(R u121 Z1276 121),(R (R Z5337 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u56 56),Z5958,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7168 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4506,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5459,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2310,Z6354,Z2310,Z2310⟩,⟨Z3503,(R (R Z7563 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4781 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1761 u114 114),(R Z5632 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2620,Z6774,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),(R Z4046 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),Z5222,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1909 117),(R (R Z5786 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2949 121),Z6959,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z523,(R (R Z4358 u56 56) u120 120),Z523,Z523⟩,⟨Z1341,(R (R Z5379 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z7265,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4565 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,(R (R Z5491 u56 56) u120 120),Z1580,Z1580⟩,⟨Z2403,Z6430,Z2403,Z2403⟩,⟨Z3568,(R (R Z7669 u44 44) u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R (R Z7787 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z778,(R Z4618 u127 127),Z778,Z778⟩,⟨(R u92 Z1638 92),(R (R Z5529 u56 56) u120 120),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2448 u127 127),(R (R Z6586 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z4835 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R Z5679 u127 127),Z1805,Z1805⟩,⟨Z2661,(R (R Z6852 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4244 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z7022,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4410 u56 56) u120 120),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1426 92),Z5421,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6150,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3388,(R (R Z7393 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7815,(R u65 Z31 65)⟩,⟨Z804,Z4666,Z804,Z804⟩,⟨(R u65 Z1692 65),(R (R Z5569 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,Z6666,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z291 78),Z3886,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1023,(R (R Z4880 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1834,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1834,Z1834⟩,⟨(R u84 Z2712 84),Z6875,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z454,(R Z4290 u114 114),Z454,Z454⟩,⟨Z1222,(R (R Z5304 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7075,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4462,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5442 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2228,Z6282,Z2228,Z2228⟩,⟨Z3446,(R (R Z7485 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R (R Z7849 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R Z4722 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1733,(R Z5602 u114 114),Z1733,Z1733⟩,⟨Z2563,(R (R Z6744 u44 44) u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z328 71),Z4014,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1080 54),Z5206,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1867,(R (R Z5742 u114 114) u127 127),Z1867,Z1867⟩,⟨(R (R Z2848 u53 53) u56 56),Z6926,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z486,Z4327,Z486,Z486⟩,⟨Z1282,Z5347,Z1282,Z1282⟩,⟨Z2067,Z5978,Z2067,Z2067⟩,⟨(R (R Z3315 u120 120) u127 127),Z7195,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4523,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5470 u56 56) u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6374,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7603,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z4794,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1765,Z1765⟩,⟨Z2632,Z6785,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z4196,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5229 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z5790 u114 114),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4366 u127 127),Z540,Z540⟩,⟨(R Z1362 u28 28),(R (R Z5387 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3341,(R (R Z7274 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4577 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z5497 u114 114),Z1591,Z1591⟩,⟨Z2411,Z6446,Z2411,Z2411⟩,⟨Z3574,(R (R Z7708 u44 44) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7793 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u78 Z785 78),(R Z4627 u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u92 Z1644 92),Z5534,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2452 u127 127),Z6602,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4853 u114 114),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1815,Z5685,Z1815,Z1815⟩,⟨Z2665,Z6858,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z4258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4418 u127 127),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1430 92),Z5426,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6166,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3422,(R (R Z7419 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R (R Z7827 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4674 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5576 u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u110 110),(R (R Z6690 u44 44) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z303 7),Z3919,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1843 u44 44),(R (R Z5714 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2764 117),(R (R Z6880 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4303 u56 56) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1239 57),Z5314,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2030,Z2030⟩,⟨(R Z3118 u108 108),(R (R Z7103 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z651,Z4478,Z651,Z651⟩,⟨Z1487,(R (R Z5451 u56 56) u120 120),Z1487,Z1487⟩,⟨(R Z2236 u108 108),Z6306,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3472,Z7513,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,(R (R (R Z4727 u56 56) u120 120) u127 127),Z873,Z873⟩,⟨Z1740,(R (R Z5614 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2570,Z6753,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z4022,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1089 54),Z5211,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1871,(R Z5755 u114 114),Z1871,Z1871⟩,⟨(R (R Z2876 u120 120) u127 127),Z6937,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z497,Z4338,Z497,Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5352,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),Z6002,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3320,(R (R Z7223 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z705,(R (R Z4542 u56 56) u120 120),Z705,Z705⟩,⟨Z1557,(R Z5475 u114 114),Z1557,Z1557⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,⟨Z3525,Z7615,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3793,Z163,Z163⟩,⟨Z917,Z4802,Z917,Z917⟩,⟨Z1773,(R Z5646 u127 127),Z1773,Z1773⟩,⟨Z2640,Z6790,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z363 71),Z4211,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5236,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1930 54),(R (R Z5799 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2962 121),Z6980,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,Z4374,Z545,Z545⟩,⟨(R Z1366 u28 28),(R Z5396 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2117 121),Z6094,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z7287 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),(R Z4586 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),(R (R Z5506 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2417,Z6482,Z2417,Z2417⟩,⟨Z3589,(R (R Z7728 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7801,(R u65 Z23 65)⟩,⟨(R u78 Z795 78),Z4642,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u92 Z1651 92),(R Z5541 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6634,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3866,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4865 u56 56) u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1819,(R Z5692 u127 127),Z1819,Z1819⟩,⟨Z2674,Z6864,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z427 65),Z4266,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5289 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z7035,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,Z4435,Z599,Z599⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5432,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨Z3428,(R (R Z7457 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7831,(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z6706,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3963 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R Z4901 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1850,Z5718,Z1850,Z1850⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6911,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z476,(R Z4311 u127 127),Z476,Z476⟩,⟨(R u121 Z1268 121),(R Z5326 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2051 u56 56),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R (R Z7148 u44 44) u108 108),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4501 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1498 u125 125),Z5455,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2240 u108 108),(R (R Z6334 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3495,(R (R Z7548 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨(R Z885 u20 20),Z4774,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1753,(R (R Z5622 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u54 Z2579 54),Z6759,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4030,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R Z5216 u114 114),Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2945 57),Z6950,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R Z4346 u114 114),Z514,Z514⟩,⟨(R u92 Z1317 92),Z5364,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2081 u120 120),Z6018,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3325,Z7257,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),Z4554,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1571,(R Z5480 u127 127),Z1571,Z1571⟩,⟨(R (R Z2345 u110 110) u125 125),Z6414,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,Z7630,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z182,Z3823,Z182,Z182⟩,⟨(R Z940 u20 20),(R Z4812 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,(R (R Z5660 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2647,(R (R Z6814 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z368 71),Z4219,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5246 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,(R Z5805 u114 114),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7002,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,Z4383,Z551,Z551⟩,⟨(R u92 Z1373 92),(R Z5403 u114 114),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4594,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z5510,Z1614,Z1614⟩,⟨Z2426,Z6514,Z2426,Z2426⟩,⟨Z3596,(R (R Z7772 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34962 ok34962)
