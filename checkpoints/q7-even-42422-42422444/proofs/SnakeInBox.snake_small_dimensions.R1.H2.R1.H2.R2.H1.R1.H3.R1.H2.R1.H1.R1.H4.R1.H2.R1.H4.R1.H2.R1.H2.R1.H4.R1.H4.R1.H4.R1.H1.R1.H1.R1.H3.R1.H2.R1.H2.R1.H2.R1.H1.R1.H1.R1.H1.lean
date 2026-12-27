import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 8781695091172493295628) (lf 90117)) (node (lf 10773348923200854310916) (lf 125351037157387) (lf 882796791127900198) (lf 10773348923200854310916)) (node (lf 5570617411) (lf 94563771940908) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004484) (lf 9371972926716181774420) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 614411) (lf 3514795) (lf 936830091722801172) (lf 614411)) (node (lf 3288719403) (lf 102266795671606) (lf 8191237178713918963774) (lf 3288719403)) (node (lf 14698504387) (lf 9150503893848021368884) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574799) (lf 134701315047462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027202705) (lf 1105992) (lf 8191291199919214952470) (lf 14027202705)) (node (lf 34638307581975) (lf 15033303136) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329734800) (lf 864793388808405050) (lf 123159329734800) (lf 123159329734800)) (node (lf 1144050661371723958) (lf 101164196855816) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 18143888236565) (lf 918833285130780683) (lf 855785095008075808) (lf 18143888236565)) (node (lf 35738356244535) (lf 112157702848540) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 9371981922920320254016) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3195205) (lf 7453178241490100633620) (lf 1597573)) (node (lf 15503646887) (lf 1144037459110920203) (lf 909820588183830570) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 8486457131592242069548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777123) (lf 1144040757645852758) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 918828891447050372) (lf 3482023) (lf 693636810684973078) (lf 918828891447050372)) (node (lf 16040452267) (lf 139650460008506) (lf 8560199085085080240196) (lf 16040452267)) (node (lf 112713566560397) (lf 837769591081353270) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 5534689829625983565832) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 15301640203) (lf 7231871359099246788634) (lf 14161207443)) (node (lf 105015642841239) (lf 94563771711516) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681647124) (lf 9371864826031473524794) (lf 186922681647124) (lf 186922681647124)) (node (lf 140753864720572) (lf 101164197134344) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6375596055) (lf 981884780365135883) (lf 999887084515278880) (lf 6375596055)) (node (lf 106115691372719) (lf 1026940568519524380) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612367) (lf 126450683002952) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 6125039685380314759180) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 101165002162196) (lf 1409392645)) (node (lf 127555698213000) (lf 704540) (lf 8191237171017337569328) (lf 127555698213000)) (node (lf 47834058006599) (lf 9150611975841031946284) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 9371972933313251541088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433745) (lf 3359103) (lf 936831191234150422) (lf 1433745)) (node (lf 12953460881) (lf 15301640264) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 9150449851752004452406) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 5903633718300100444168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087049461892) (lf 102258473926667) (lf 936849887898239002) (lf 954862087049461892)) (node (lf 12953526453) (lf 981884780365135900) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672326) (lf 1035930176393625658) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061708849987774) (lf 936823494653034504) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 53328528777233) (lf 954868679756480523) (lf 104465953177636) (lf 53328528777233)) (node (lf 9371810785588483047582) (lf 139646433361948) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321425) (lf 8486457149184428113996) (lf 15101321425) (lf 15101321425)) (node (lf 3244321) (lf 747674508655378444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3490135) (lf 855785094202769428) (lf 319495)) (node (lf 1417261) (lf 123156845821996) (lf 999906881764573252) (lf 1417261)) (node (lf 57729796874249) (lf 8486340042399976734772) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040681643) (lf 1103473177297993736) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957261) (lf 139647037456395) (lf 936849887629803542) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 14227996756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 8265123229802647207990) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 7231817306008113594376) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 810742494416699403) (lf 101165807468576) (lf 1269787)) (node (lf 105015911276699) (lf 105560632983580) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 8412670166292385923136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 112159246647372) (lf 127550328717348) (lf 2617548835)) (node (lf 106115557171377) (lf 7822257251347178405932) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876195) (lf 9371972922318135263308) (lf 1876195) (lf 1876195)) (node (lf 3178801) (lf 909828289194442764) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548871) (lf 3162431) (lf 6493929535256949604372) (lf 548871)) (node (lf 56628540137507) (lf 136348502523990) (lf 909818389160575014) (lf 56628540137507)) (node (lf 15235326147) (lf 7822338316140471222316) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1035947767908483158) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3424615) (lf 8191264177221939052564) (lf 1663115)) (node (lf 3154468903) (lf 12214517814) (lf 999903577189695550) (lf 3154468903)) (node (lf 44535388921869) (lf 1026919677798563892) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 134703328313412) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812111379) (lf 14228185172) (lf 6272613645666841002010) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 136354743648356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933443) (lf 8486367067296275890234) (lf 5704933443) (lf 5704933443)) (node (lf 25233924214) (lf 1044909887320260616) (lf 25233924214) (lf 25233924214))) (node (node (lf 1279039888305635348) (lf 981883680853491723) (lf 936849888300892192) (lf 1279039888305635348)) (node (lf 69823350956087) (lf 981901273039798300) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 112155958018120) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293453) (lf 693631310845132812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3211591) (lf 720657306655916052) (lf 1204363)) (node (lf 11879637129) (lf 1117018059967332363) (lf 855785096081817648) (lf 11879637129)) (node (lf 125908377182403) (lf 981879282807259180) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 8412724223781565628506) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 3506547) (lf 8781343815899115896854) (lf 647185)) (node (lf 1450033) (lf 12885606464) (lf 999910174259494982) (lf 1450033)) (node (lf 121510062301325) (lf 8412553067204515938358) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 6124985639985762959368) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 917511) (lf 6494019610548032061466) (lf 1220629)) (node (lf 135801968320663) (lf 94565516541980) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916741) (lf 9150539925943575281722) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563640382) (lf 1044936277747367944) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819112095) (lf 864793387331960843) (lf 8191291205416773091360) (lf 12819112095)) (node (lf 140200686117023) (lf 1035951066443415580) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 1008926169741606984) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162395) (lf 7231844329804901122060) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 6494001592850987663380) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 15435874332) (lf 8560199074089963962416) (lf 90067113590792198824411146)) (node (lf 98531217785703672605851654) (lf 1116987273641852972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1035953266137808996) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695883) (lf 3473791) (lf 747680006213517334) (lf 1695883)) (node (lf 3959857203) (lf 116561923440716) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 918834387058524214) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 6493929528659879837704) (lf 2007219) (lf 2007219))) (node (node (lf 47832446984211) (lf 116553869918219) (lf 7674728324857902694426) (lf 47832446984211)) (node (lf 1116998273120780468) (lf 1116992771199516700) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1835220) (lf 9372062984415078187066) (lf 1835220) (lf 1835220)) (node (lf 17249067233) (lf 7674755336560062316552) (lf 17249067233) (lf 17249067233))) (node (node (lf 87046201075363972919820304) (lf 1026926274868150283) (lf 122058139484196) (lf 87046201075363972919820304)) (node (lf 175926223028272) (lf 8412526040109193527340) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 1035940071327055948) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 7010528436916257636364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3490139) (lf 936849887495585812) (lf 1368199)) (node (lf 26941055082509) (lf 139649520484396) (lf 114361557975110) (lf 26941055082509)) (node (lf 12101532530700077006856) (lf 8043645206227906461748) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15973564586) (lf 1103503963624030216) (lf 15973564586) (lf 15973564586))) (node (node (lf 3288604689) (lf 11543830572) (lf 7674701301061115166742) (lf 3288604689)) (node (lf 169328347856916) (lf 15033172054) (lf 169328347856916) (lf 169328347856916)) (node (lf 62127843385361) (lf 9371927874227233570870) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 8559982879317617229832) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 918828887084204043) (lf 828753601639006240) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 116553870278684) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 1026926274868330560) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 1144026463994478603) (lf 792724798580326438) (lf 6644097059)) (node (lf 141300197695665) (lf 9371783753541599313964) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 9372062994310682837068) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 1071957875780075532) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7674521155976508391444) (lf 286739)) (node (lf 10847144912192639614982) (lf 1008926169741606923) (lf 828759099868315690) (lf 10847144912192639614982)) (node (lf 1613893) (lf 8412634126500250615852) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1035951066443415638) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 8781587009179482718228) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 12214730806) (lf 8191291221909447508030) (lf 7449468967)) (node (lf 44535388872717) (lf 981883682330198068) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 5534653800828964536328) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422740499) (lf 704523) (lf 720660607472500762) (lf 3422740499)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 102260353335354) (lf 14698586323) (lf 14698586323)) (node (lf 17249018089) (lf 7674593206973476683784) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214846491) (lf 98963563118603) (lf 855771894828744736) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 1117009263874179100) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664121374) (lf 112157702848584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3342663) (lf 7231844334202947633172) (lf 1597587)) (node (lf 15637733513) (lf 136347495825419) (lf 936849889374634032) (lf 15637733513)) (node (lf 125908377182341) (lf 8412697176895033917484) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071984270166999206) (lf 8486529214475047567450) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 385031) (lf 3424633) (lf 7010483406417541988374) (lf 385031)) (node (lf 11216124826914795126800) (lf 126456722931776) (lf 1071971067906097222) (lf 11216124826914795126800)) (node (lf 990906280989769868) (lf 864791188845625398) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129454063665) (lf 7231790284410349322248) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836931262867980292) (lf 16643981323) (lf 8191120065332397817882) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 1008905279020367900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803989) (lf 1144016568389910586) (lf 14832803989) (lf 14832803989)) (node (lf 141304358887615) (lf 7674701293364533772296) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966579355) (lf 981886979388424203) (lf 91264163037220) (lf 14966579355)) (node (lf 140200551866543) (lf 1035953265466703900) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1035953265466703944) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 765688905285795852) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 8560036929110215540756) (lf 13221568645)) (node (lf 102816082665643) (lf 98967589650476) (lf 909831590682116158) (lf 102816082665643)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1144039658134306916) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433759) (lf 100064618266635) (lf 7453250300183650320406) (lf 1433759)) (node (lf 12550840499) (lf 125358016593996) (lf 12550840499) (lf 12550840499)) (node (lf 16040730831) (lf 8412670160794827784246) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7453160220494521352200) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 123151744991243) (lf 999883785980395546) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 1008908577555300380) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644833492) (lf 1144019866924679232) (lf 16644833492) (lf 16644833492)) (node (lf 17248821441) (lf 8560289124092278980616) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454609) (lf 126453166161992) (lf 104458302767140) (lf 123708011454609)) (node (lf 106115691421881) (lf 7527091331768779194412) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101206689) (lf 981896876469731404) (lf 15101206689) (lf 15101206689)) (node (lf 3227943) (lf 8560054939110678544396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3244383) (lf 855765297758978068) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 116560312827956) (lf 936859785516154954) (lf 103915460059277)) (node (lf 12175256455500821782538) (lf 981883680853655604) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 925773) (lf 1103475377126588436) (lf 925773) (lf 925773))) (node (node (lf 10805715085) (lf 12080734260) (lf 7674728322658879438870) (lf 10805715085)) (node (lf 103916265447573) (lf 17046683734) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298454544) (lf 9150611981338590085174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7231844327605877866504) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194820755) (lf 981879282806915083) (lf 8560036935707285307424) (lf 120407194820755)) (node (lf 12953559227) (lf 126450682888220) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 8486484164185122619456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1008922871206674443) (lf 909828290939273254) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 8043645201829859950636) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 981901274516242516) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 882782497476739084) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 828747003763834900) (lf 1106053)) (node (lf 12282290339) (lf 1144034160575987723) (lf 101166478835754) (lf 12282290339)) (node (lf 55530505183301) (lf 9371864818334892130348) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 125351842578518) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774698310208405636) (lf 3285391) (lf 6272586621870053474326) (lf 774698310208405636)) (node (lf 12819243183) (lf 123157785346106) (lf 936856480001867844) (lf 12819243183)) (node (lf 114912724082885) (lf 8486529193584326639668) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 6272523563778688778248) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 15033491552) (lf 84667093254170) (lf 12013707411)) (node (lf 101717107859607) (lf 810742494416699420) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 8043699252721969889338) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 828759097586614280) (lf 2105565) (lf 2105565))) (node (node (lf 2080595991) (lf 837769590141796363) (lf 8191237162221244547104) (lf 2080595991)) (node (lf 106115691405495) (lf 7516897308) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862875) (lf 116555749425224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 7674539165976971395084) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3490121) (lf 8560009907512451268628) (lf 872488965)) (node (lf 15637880969) (lf 12885426204) (lf 855780690921766960) (lf 15637880969)) (node (lf 1026937276495052932) (lf 9371927868729675431980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 1035947768579670106) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 8191075027137100775446) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 13690830920) (lf 8560289163674697580624) (lf 12953460911)) (node (lf 5436465227) (lf 8265006136212335362102) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 8191020976244990836744) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 17046790270) (lf 855785094605422618) (lf 117110136283269)) (node (lf 12416639157) (lf 1116991671687872540) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 9371954898024021098554) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310257855) (lf 7453367386077380771848) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8191210140627843104918) (lf 1144016568389681163) (lf 1044928579017981988) (lf 8191210140627843104918)) (node (lf 7084410014100092207262) (lf 126451354222620) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 1117019159478976584) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490077) (lf 909804095509135372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 882786900221427845) (lf 3490133) (lf 828759098391920660) (lf 882786900221427845)) (node (lf 11745452195) (lf 112161729380396) (lf 1071961177267748926) (lf 11745452195)) (node (lf 57729259986953) (lf 9371765743541136310324) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 9372063008604333998182) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 123154362793995) (lf 7674638250666331865110) (lf 1187857)) (node (lf 12282388643) (lf 139651667968076) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 981884780365398070) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 8781325793804024987656) (lf 2040053) (lf 2040053))) (node (node (lf 86871553228934) (lf 9329049628) (lf 8191291202118238208026) (lf 86871553228934)) (node (lf 105016045559979) (lf 1144016568389681180) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275482) (lf 8486421113790339317824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 666609713080860684) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453079184) (lf 981896874993221643) (lf 999906875724562468) (lf 1008911880453079184)) (node (lf 106115691389089) (lf 9150404810258172526636) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 9371954907919625748556) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 8560081960708442816524) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3375457) (lf 7453367392674450538516) (lf 1138699)) (node (lf 846773498580123788) (lf 126455917625396) (lf 1071978769453793374) (lf 846773498580123788)) (node (lf 120410282221763) (lf 918833285802065972) (lf 120410282221763) (lf 120410282221763)) (node (lf 630829) (lf 134700241305622) (lf 630829) (lf 630829))) (node (node (lf 11879456905) (lf 12482723851) (lf 936831191234428950) (lf 11879456905)) (node (lf 1098981675319574676) (lf 14630649946) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1008921229322190992) (lf 1144014369366868022) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 8191075019440519381000) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590588432522) (lf 1116987274916986924) (lf 7231916398394055458848) (lf 981871590588432522)) (node (lf 12953559213) (lf 112155958018076) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9371954901322555981888) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 6493929530858903093260) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 1117009263874179083) (lf 1071957877524906022) (lf 55528894275619)) (node (lf 9445602263833815416992) (lf 864785693971841068) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 1008922872280514644) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 1044912086343794700) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 5903633724897170210836) (lf 155653)) (node (lf 10773348927598900822020) (lf 125353654517846) (lf 7674728331454972461094) (lf 10773348927598900822020)) (node (lf 6644359235) (lf 1026915279751938092) (lf 6644359235) (lf 6644359235)) (node (lf 134155989721314) (lf 1035944470044786772) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 1155211) (lf 3539297) (lf 999880487445512212) (lf 1155211)) (node (lf 3288719399) (lf 105565330604086) (lf 8560172060188781084734) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 8265096207105371308084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574767) (lf 16443179078) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252833928) (lf 589835) (lf 8560226081394077073430) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 139653010145376) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 8043645209526441345082) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882780298319003656) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 954862082686615563) (lf 882806692772347936) (lf 18143888236557)) (node (lf 69823350956091) (lf 1117004865827602460) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 1116998268758130752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 7674521151578461880332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3227973) (lf 7674539170375017906196) (lf 1204359)) (node (lf 127005875298467) (lf 1035953267949748324) (lf 936842186350706730) (lf 127005875298467)) (node (lf 97926681115943859833552900) (lf 954857686519414828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608643239) (lf 136347495825494) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 139275) (lf 3359091) (lf 7453178242589612261398) (lf 139275)) (node (lf 12819226791) (lf 12885491776) (lf 8191291225207982391364) (lf 12819226791)) (node (lf 121509793849485) (lf 7822257256844736544822) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210993) (lf 5682263782215928414216) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013756563) (lf 15301959780) (lf 747682205236772890) (lf 12013756563)) (node (lf 105015642742935) (lf 981879282806915100) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 8043735281518988918842) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 909828288926007304) (lf 2089087) (lf 2089087))) (node (node (lf 6375858207) (lf 1026920777309929483) (lf 1044923081460072480) (lf 6375858207)) (node (lf 106115691372703) (lf 119854284357660) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612319) (lf 7516897352) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 6272613637970259607564) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 81368558370836) (lf 2483134469)) (node (lf 1044936280432230536) (lf 14630469660) (lf 8560172052492199690288) (lf 1044936280432230536)) (node (lf 56630151028807) (lf 9371972904725949218860) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 9371981940512506298464) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695889) (lf 3383707) (lf 999881586956861462) (lf 1695889)) (node (lf 864788446912544912) (lf 917576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989323) (lf 100061330079798) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 675614713312362504) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 105557411463179) (lf 999900282681540634) (lf 954862087049461892)) (node (lf 136902151184565) (lf 1008906378532012060) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104422856248672278) (lf 9371981919621785370682) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153061708313116862) (lf 999873890375745544) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 53330676293661) (lf 105558888153099) (lf 107764488110116) (lf 53330676293661)) (node (lf 9371806279240076607646) (lf 1144050653250650140) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17248821471) (lf 954875278705459276) (lf 17248821471) (lf 17248821471)) (node (lf 3277089) (lf 8560036924712169029644) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3359067) (lf 882806691967041556) (lf 581639)) (node (lf 26941055131685) (lf 125355869110316) (lf 1044942878038360132) (lf 26941055131685)) (node (lf 12101532530700077023300) (lf 837768494254080052) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15235375275) (lf 134702523547656) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214731785) (lf 1105948) (lf 999900282413105174) (lf 2214731785)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 8486484158687564480566) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 693629114103578632) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437673631771) (lf 837764092583575563) (lf 87965628137504) (lf 32437673631771)) (node (lf 105015911211163) (lf 1116998268757737500) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 954868681635692608) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 7010429357724455305228) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 112157702848523) (lf 1044949469739221028) (lf 2885984291)) (node (lf 106115557171361) (lf 8043618180232095678508) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 9371981929517390020684) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 936849886958714892) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3244351) (lf 828744804740546580) (lf 155659)) (node (lf 56628540203047) (lf 136347495612427) (lf 936839987327451174) (lf 56628540203047)) (node (lf 14161633475) (lf 918828887755554860) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 119854284357718) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3457383) (lf 8560199058696801173524) (lf 1155085)) (node (lf 4228243499) (lf 123157516910646) (lf 1044939574134489150) (lf 4228243499)) (node (lf 42336231399437) (lf 98963563397172) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541343790) (lf 134704133701702) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3422724115) (lf 14227767307) (lf 828750302701420570) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 139653278580836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107619411) (lf 864793390553235514) (lf 6107619411) (lf 6107619411)) (node (lf 25233924200) (lf 828753600028393480) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305635340) (lf 981883684142137396) (lf 999900283084193824) (lf 1279039888305635340)) (node (lf 69823350956079) (lf 1008922871206674460) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701855) (lf 981896874993221704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 6125012663782550487052) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3227975) (lf 6125039689778361270292) (lf 1335435)) (node (lf 15637815463) (lf 1117018061242564708) (lf 882806693846089776) (lf 15637815463)) (node (lf 125908377247941) (lf 1026915279752052780) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 8486511200076538052698) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 3252619) (lf 6125039690877872898070) (lf 253963)) (node (lf 62126769446959) (lf 119859653066816) (lf 1044946171204288582) (lf 62126769446959)) (node (lf 121509793800333) (lf 8486340043499488362550) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161873) (lf 6493920521460625080328) (lf 7584161873) (lf 7584161873))) (node (node (lf 29139004465171) (lf 1106032) (lf 828755800259641370) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 1144008871808172060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916693) (lf 9371900854828492554298) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563509310) (lf 1071957875511640072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595743) (lf 918836583665713163) (lf 8560226086891635212320) (lf 14966595743)) (node (lf 105015911309487) (lf 123152819290140) (lf 105015911309487) (lf 105015911309487)) (node (lf 9371954918371161129118) (lf 1144034160575987784) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 720652910891106316) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 828753600833699860) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 917532) (lf 8560226095687728234544) (lf 10994466657705893576714)) (node (lf 98531217821735768226848774) (lf 1144008871808729132) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 9150621013826612281444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 3506559) (lf 7674593214670058078230) (lf 1302663)) (node (lf 3557187603) (lf 13690912844) (lf 3557187603) (lf 3557187603)) (node (lf 7449862223) (lf 9150503894947532996662) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 828744803935240200) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 9060401180) (lf 8560172040397571784730) (lf 10256632915856606773254)) (node (lf 1531963) (lf 1144014369366392860) (lf 1531963) (lf 1531963)) (node (lf 16644833492) (lf 918839882200711232) (lf 16644833492) (lf 16644833492)) (node (lf 17249067201) (lf 8560199052099731406856) (lf 17249067201) (lf 17249067201))) (node (node (lf 10625756967207516225552) (lf 105560632983563) (lf 127555697704996) (lf 10625756967207516225552)) (node (lf 175926223028256) (lf 810742498443296812) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305041) (lf 112157702930508) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 765688907164893196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3539291) (lf 999900282278887444) (lf 1122313)) (node (lf 3288703013) (lf 100067638165556) (lf 122058139484230) (lf 3288703013)) (node (lf 1663051) (lf 864790092018352180) (lf 1663051) (lf 1663051)) (node (lf 15168258218) (lf 1103463281961631756) (lf 15168258218) (lf 15168258218))) (node (node (lf 5436088337) (lf 11543085067) (lf 8191210135125922136086) (lf 5436088337)) (node (lf 169328347742228) (lf 15301640278) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553310987325458780586000) (lf 1008906379606097974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 8781343808202534502408) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 954857684640038923) (lf 7231871362397781671968) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 5771952156) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 105560633163840) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 116554004594699) (lf 855785095410728998) (lf 11476983971)) (node (lf 141300197695649) (lf 7527136367765052981292) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 116555749441620) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 7231979437793722482700) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 8559964871516177481748) (lf 548883)) (node (lf 10847144912193109417990) (lf 1026940568519524363) (lf 792726997603581994) (lf 10847144912193109417990)) (node (lf 42336097181763) (lf 8486421102795223040044) (lf 42336097181763) (lf 42336097181763)) (node (lf 56631493189671) (lf 123152819290198) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 8560289130689348747284) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 139650191573046) (lf 8560226103384309628990) (lf 7449600047)) (node (lf 5436448781) (lf 9150566944242804670516) (lf 5436448781) (lf 5436448781)) (node (lf 16040911023) (lf 5682227753418909384712) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 14630838362) (lf 7674566195271317061658) (lf 5570224147)) (node (lf 105015777091751) (lf 16643981424) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 102262098165818) (lf 14295916739) (lf 14295916739)) (node (lf 17249018041) (lf 6494019600652427411464) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214846487) (lf 1116991671687872523) (lf 8560145022098342395936) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 1144030862041055260) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424395685918) (lf 1117004865827602504) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 7231817308207136849932) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3408201) (lf 720657308937617428) (lf 1597603)) (node (lf 12416589961) (lf 139646433361931) (lf 999900284157935664) (lf 12416589961)) (node (lf 1026937276964839618) (lf 8486484153190006341676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108013067185963174) (lf 1026940569324912730) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 385055) (lf 3449251) (lf 7231844335302459260950) (lf 385055)) (node (lf 11216124835161333678096) (lf 12885819456) (lf 1044957166320730182) (lf 11216124835161333678096)) (node (lf 990904631520952460) (lf 7822284278442500816950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488242360368) (lf 666607516339306504) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10182981046450943836164) (lf 16644137080) (lf 828759098794573850) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 1026919677798285340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295802005) (lf 9150566947541339553850) (lf 14295802005) (lf 14295802005)) (node (lf 141304358756543) (lf 8191210127429340741640) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12819095703) (lf 1026922976333217803) (lf 101166478606372) (lf 12819095703)) (node (lf 140200551866527) (lf 125351842578460) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 125351842578504) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 101164465291276) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 6494019607249497178132) (lf 10000375941)) (node (lf 11745468587) (lf 100067101294636) (lf 936853188446388286) (lf 11745468587)) (node (lf 40136939708425) (lf 8043600170231632674868) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 9372063007504822370404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 105562176487435) (lf 828759098526138390) (lf 1695903)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 14966972619) (lf 954863184077553718) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 125351036682251) (lf 1044919782925189146) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 1026922976333217820) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 7822338327135587500096) (lf 1794139) (lf 1794139)) (node (lf 1157564758855778496) (lf 5534689831825006821388) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 105563922088080) (lf 9329049672) (lf 1044939574134423588) (lf 105563922088080)) (node (lf 106115691421873) (lf 7822239236948668891180) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821409) (lf 9150566957436944203852) (lf 17248821409) (lf 17248821409)) (node (lf 3260711) (lf 828759097855049740) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989885118226438) (lf 3277151) (lf 7674701299961603538964) (lf 1188989885118226438)) (node (lf 103915728511117) (lf 12080300084) (lf 999913478834339920) (lf 103915728511117)) (node (lf 12175256455500754599946) (lf 1035926877187407924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 925741) (lf 134700107087892) (lf 925741) (lf 925741))) (node (node (lf 11879456909) (lf 12214919222) (lf 8191237156723686408214) (lf 11879456909)) (node (lf 1098981675520925874) (lf 123159932829786) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709085573325) (lf 9371972910223507357750) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 720650711867850760) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073901723) (lf 1026915279751708683) (lf 765699902281170976) (lf 120409073901723)) (node (lf 12685107381) (lf 7516782620) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 981890279399964736) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 5903633720499123699724) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 1008922874092453972) (lf 936849888703545382) (lf 15235113123)) (node (lf 9445602264933595545760) (lf 8265006130714777223212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778806341) (lf 9150566961834990714964) (lf 6778806341) (lf 6778806341)) (node (lf 3522869) (lf 7674728317161321299980) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7010456383720266088468) (lf 1138821)) (node (lf 15503515811) (lf 1026943867054456843) (lf 999900283755282474) (lf 15503515811)) (node (lf 55531042054213) (lf 954857684774584364) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 1117018059967332438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918813498284261508) (lf 3309935) (lf 828747003898052630) (lf 918813498284261508)) (node (lf 16040468655) (lf 125356808634426) (lf 999906875724578884) (lf 16040468655)) (node (lf 121510062301387) (lf 9371972909123995729972) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452463) (lf 6493884492663606050824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 15033171979) (lf 909811792090529818) (lf 14161191059)) (node (lf 135802102669479) (lf 864785690750451740) (lf 135802102669479) (lf 135802102669479)) (node (lf 981901281160872082) (lf 8265060181606887161914) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105533) (lf 792708305905909768) (lf 2105533) (lf 2105533))) (node (node (lf 4228112411) (lf 864791188308672523) (lf 8560172043696106668064) (lf 4228112411)) (node (lf 106115691405487) (lf 136347495612444) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 119852807929928) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 8559982881516640485388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 747678904554389524) (lf 1409359877)) (node (lf 101166882275464) (lf 589852) (lf 8560145030894435418160) (lf 101166882275464)) (node (lf 1026937276964839556) (lf 1008900882047959084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243941) (lf 9371981937213971415130) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187979) (lf 3187075) (lf 8560009908611962896406) (lf 1187979)) (node (lf 12953460909) (lf 14227767368) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 8412580088802280210486) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 8559955857719852957704) (lf 811091) (lf 811091))) (node (node (lf 98966046916740) (lf 94560953008139) (lf 882806692369694746) (lf 98966046916740)) (node (lf 12953526455) (lf 1144013269854748700) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 8486529196882861523002) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 7674728314962298044424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1318945) (lf 105557948629003) (lf 101166881308708) (lf 1318945)) (node (lf 9371810785588751548590) (lf 1117019159478976540) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 193520556703776) (lf 136347495825480) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522845) (lf 1044912086343516172) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3539285) (lf 792714902975676436) (lf 1105927)) (node (lf 12550791339) (lf 116559775957036) (lf 107764488126532) (lf 12550791339)) (node (lf 57729796874309) (lf 7084387492795500675124) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093924) (lf 1144050653250650224) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1140957193) (lf 126452897726475) (lf 855785094336987158) (lf 1140957193)) (node (lf 12282388627) (lf 14227783764) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 1035927976699150390) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 5903651732698609958920) (lf 2007269) (lf 2007269))) (node (node (lf 100065692762246) (lf 136348502523932) (lf 8560226083593100328986) (lf 100065692762246)) (node (lf 105016045559963) (lf 1008911876090232860) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224209946) (lf 918839884616663104) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3219847) (lf 6124985642184786214924) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453079184) (lf 1008918473160097803) (lf 1044942872669356068) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 9371765739143089799212) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 8486529206778466173004) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 855785093665898508) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3408225) (lf 7674728321559367811092) (lf 106507)) (node (lf 103365704237196) (lf 12080513076) (lf 1071984267011932264) (lf 103365704237196)) (node (lf 13758980291) (lf 8265060178308352278580) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 134700509741082) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 12483387450) (lf 999881586957139990) (lf 14026940553)) (node (lf 1098981675520925844) (lf 139652607492186) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 114912791199888) (lf 9372062982216054931510) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114783975) (lf 8560009900915381501960) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983952621706) (lf 819754091852234763) (lf 792721500045443104) (lf 981886983952621706)) (node (lf 12685058221) (lf 1008918473160097820) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1026926275673751616) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 828744804203675660) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1144030862041055243) (lf 855775193363628070) (lf 55528894341157)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 6778560549) (lf 9150593983432754987092) (lf 6778560549) (lf 6778560549)) (node (lf 3473719) (lf 8560199054298754662412) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 675621310382129172) (lf 286725)) (node (lf 1368103) (lf 9060614230) (lf 8191237165519779430438) (lf 1368103)) (node (lf 13624713411) (lf 94565516771372) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370116) (lf 1144030862041284692) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1269899) (lf 3391845) (lf 1044916484390305812) (lf 1269899)) (node (lf 4228259887) (lf 112162400469046) (lf 909831583300108350) (lf 4228259887)) (node (lf 1679437) (lf 8412670159695316156468) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 134704134553680) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 13691314252) (lf 720660605190799386) (lf 1204243)) (node (lf 11437260579116744491030) (lf 126459138850916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839167571) (lf 8265006138411358617658) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 74771488604168) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15944730714125) (lf 98965106901044) (lf 101165807747104) (lf 15944730714125)) (node (lf 35738356211759) (lf 1144026463994478620) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 1144019866925006912) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 8191029985643268849676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3342661) (lf 8191048004439824875540) (lf 1335431)) (node (lf 8486322024707295297670) (lf 125351842578443) (lf 1044928579018211370) (lf 8486322024707295297670)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 139646433362006) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 3391859) (lf 7674539171474529533974) (lf 253969)) (node (lf 16040452263) (lf 112163071557696) (lf 8560226106682844512324) (lf 16040452263)) (node (lf 121510062301381) (lf 837769592020877366) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 5903624711100845686792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 15436144742) (lf 7674593216869081333786) (lf 14161240211)) (node (lf 135802505322663) (lf 1008900880973791260) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681532436) (lf 8265096210403906191418) (lf 186922681532436) (lf 186922681532436)) (node (lf 69826438225983) (lf 936849886690279432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 100063074762763) (lf 1071944679626948640) (lf 10805829787)) (node (lf 140200686117047) (lf 1117012562409111580) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621479630) (lf 136347495612488) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293463) (lf 828750301761896460) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 936830091722522644) (lf 4630618117)) (node (lf 127555698294920) (lf 15033171996) (lf 936845484885590064) (lf 127555698294920)) (node (lf 56630687899719) (lf 1035922479812231212) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1117015860944175200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 3408255) (lf 828753600967917590) (lf 1302667)) (node (lf 1466419) (lf 16643981384) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 1144014369366540342) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 6124994647185017716744) (lf 2007267) (lf 2007267))) (node (node (lf 116560313360516) (lf 9328721948) (lf 1044936278955327514) (lf 116560313360516)) (node (lf 16711622837) (lf 1026920777309929500) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 1116994970223247418) (lf 16711950549) (lf 16711950549)) (node (lf 1148553160883421374) (lf 1044909887320539144) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10625612834976808796176) (lf 981890277923356683) (lf 12348604452) (lf 10625612834976808796176)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 9150539935839179931724) (lf 15101321377) (lf 15101321377)) (node (lf 3326241) (lf 6494019602851450667020) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3391835) (lf 101165002440724) (lf 1122439)) (node (lf 26941055131661) (lf 11543642156) (lf 1071964475802632260) (lf 26941055131661)) (node (lf 12101532526851584983048) (lf 9371783757939645825076) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15973761226) (lf 134699301781512) (lf 15973761226) (lf 15973761226))) (node (node (lf 3288473609) (lf 229387) (lf 1044936278686892054) (lf 3288473609)) (node (lf 29140480991253) (lf 139652204838996) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 981884781841825846) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 7453178234893030866952) (lf 8121147495) (lf 8121147495))) (node (node (lf 50029725442067) (lf 864785690750451723) (lf 936836688792289312) (lf 50029725442067)) (node (lf 102816351084699) (lf 1144019866924613660) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 9150539929242110165056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 1117004865827602443) (lf 828755801064947750) (lf 2886000675)) (node (lf 106115557105825) (lf 837764096207568940) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1117004865827897420) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 999900281742016524) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 7231799298206673846292) (lf 286731)) (node (lf 10846928735012479320070) (lf 139647037456470) (lf 1044926379994955814) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 8043699245025388494892) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1144034160575987798) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 3539303) (lf 8191291198819703324692) (lf 42334217805837)) (node (lf 7449468971) (lf 125356540198966) (lf 1071961172301365310) (lf 7449468971)) (node (lf 5167996941) (lf 8412697181293080428596) (lf 5167996941) (lf 5167996941)) (node (lf 13503584176538181550126) (lf 134705744511046) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570207763) (lf 14228217940) (lf 7010483408616565243930) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 15435956326) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839151171) (lf 9150449853951027707962) (lf 5839151171) (lf 5839151171)) (node (lf 16712130793) (lf 7231871349203642138632) (lf 16712130793) (lf 16712130793))) (node (node (lf 1279038238836817932) (lf 1026919677798285323) (lf 1044936279357980704) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 1035944469373550620) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1008918473160097864) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3260743) (lf 828750302298767380) (lf 1597579)) (node (lf 12416508041) (lf 1144039658134208523) (lf 101166881488944) (lf 12416508041)) (node (lf 117111747289221) (lf 94565516886060) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996386) (lf 1008926170815397978) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 385035) (lf 3375481) (lf 6493974572352735019030) (lf 385035)) (node (lf 62126769446957) (lf 123158187999296) (lf 999913472794427462) (lf 62126769446957)) (node (lf 990906280989769924) (lf 837769593765707830) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584161841) (lf 828743704423596040) (lf 7584161841) (lf 7584161841))) (node (node (lf 29139004465157) (lf 917515) (lf 765696603746287642) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 864790088797028380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 1026922976333447226) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358953199) (lf 7231979435594699227144) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671579287) (lf 954865381221548043) (lf 8560289137286418513952) (lf 10671579287)) (node (lf 105015911309471) (lf 1117015860944044060) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144037465621381278) (lf 1117015860944044104) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244315) (lf 7674566187574735667212) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 747678906701889556) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 16643981340) (lf 882809992917844030) (lf 10994520702001000833034)) (node (lf 98531217821735768159698950) (lf 9372062976718496792620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 9371981942711529554020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433735) (lf 3539327) (lf 8191102048734865047574) (lf 1433735)) (node (lf 3959873587) (lf 119860458373196) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 8043735279319965663286) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 7231799291609604079624) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 5771591691) (lf 909811792090808346) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 864793387331960860) (lf 34638576050203) (lf 34638576050203)) (node (lf 2031828) (lf 105558888218688) (lf 2031828) (lf 2031828)) (node (lf 17249018081) (lf 8191291192222633558024) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756967207516209168) (lf 1144019866924613643) (lf 130854232637476) (lf 10625756967207516209168)) (node (lf 1441187619047604256) (lf 6863008545114027376684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101304993) (lf 1144026463994560588) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3162463) (lf 1044936278552674324) (lf 1188959098322862084)) (node (lf 103915728511147) (lf 12080185396) (lf 127555697705030) (lf 103915728511147)) (node (lf 99739700883462732043010058) (lf 9371810779537410097204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857051963562) (lf 1103475376589717516) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436219409) (lf 11543863340) (lf 8560145016600784257046) (lf 5436219409)) (node (lf 101716973740181) (lf 917590) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 9371954895824997842998) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 6493974564656153624584) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 94567060389932) (lf 747685503771656224) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 123151745351708) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 1144019866924793920) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 8191020978444014092300) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 981901273039798283) (lf 882806693175001126) (lf 12013854883)) (node (lf 141300197630113) (lf 7822284272944942678060) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859779) (lf 1117009263874195540) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 855760899712466956) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 693635708891643924) (lf 548899)) (node (lf 88859811120685952352403462) (lf 119854284357643) (lf 8560081977201117233194) (lf 88859811120685952352403462)) (node (lf 46734143692867) (lf 918828889500385324) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 1144037459110920278) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3244399) (lf 5903651740395191353366) (lf 112711552868493)) (node (lf 11879702699) (lf 105565599039546) (lf 8560289153779092930622) (lf 11879702699)) (node (lf 5167947789) (lf 8412724202890844700724) (lf 5167947789) (lf 5167947789)) (node (lf 17114718415) (lf 5903588682303826657288) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 14630469643) (lf 8560009910810986151962) (lf 10134659219)) (node (lf 105015777091735) (lf 17046683760) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 1144016568389795898) (lf 14295916691) (lf 14295916691)) (node (lf 16712016057) (lf 828755799051681800) (lf 16712016057) (lf 16712016057))) (node (node (lf 4228128799) (lf 1116991672963498036) (lf 882793492593016864) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 119852807929884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 1144026463994478664) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 693631313126834188) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7674566191972782178324) (lf 7158066364012550996100)) (node (lf 15637881009) (lf 11543085084) (lf 1044936280431722544) (lf 15637881009)) (node (lf 954875284410613892) (lf 981879284283686956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365787996326) (lf 9150612001129799385178) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 647199) (lf 3473785) (lf 720658408449245206) (lf 647199)) (node (lf 11879702701) (lf 136352327729216) (lf 1071984262045827142) (lf 11879702701)) (node (lf 990906280989720716) (lf 864791189785149494) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974947) (lf 7453151213295266594824) (lf 974947) (lf 974947))) (node (node (lf 10182981059645083369476) (lf 17046757502) (lf 792718201510559770) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 1035926877187244060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 9371927876426256826426) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310388959) (lf 8560145008904202862600) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579351) (lf 102262098051083) (lf 93463186325540) (lf 14966579351)) (node (lf 140200551833775) (lf 1117018059967332380) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818512) (lf 1117018059967332424) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 855760899175383052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 828755799856988180) (lf 13221601413)) (node (lf 11611234467) (lf 102266124582956) (lf 999903583229689918) (lf 11611234467)) (node (lf 57729796874311) (lf 819754095744565300) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257893) (lf 1117019159479058534) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695919) (lf 112159246352395) (lf 7231916392896497319958) (lf 1695919)) (node (lf 12148170899) (lf 13691125836) (lf 12148170899) (lf 12148170899)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8191029983444245594120) (lf 1728691) (lf 1728691))) (node (node (lf 100615985488019) (lf 125353654517788) (lf 1071941381092065306) (lf 100615985488019)) (node (lf 1414162721943142426) (lf 102262098051100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 918839882871832640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 5682263784414951669772) (lf 3162371) (lf 3162371))) (node (node (lf 123156108132496) (lf 954875276826345483) (lf 107756837699620) (lf 123156108132496)) (node (lf 106115691421857) (lf 8043600165833586163756) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 1008918474234003532) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309863) (lf 7231916387398939181068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907717) (lf 3318163) (lf 8560145015501272629268) (lf 9731907717)) (node (lf 103365905588394) (lf 119858847760436) (lf 1044949475108126800) (lf 103365905588394)) (node (lf 120410416455883) (lf 98963563282484) (lf 120410416455883) (lf 120410416455883)) (node (lf 827469) (lf 1103509461987557396) (lf 827469) (lf 827469))) (node (node (lf 14026940557) (lf 12214951990) (lf 8560172038198548529174) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 125358956118106) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1035927977370370102) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114800375) (lf 7453205256490795139080) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 94565516541963) (lf 7453250305681208459296) (lf 120409073868947)) (node (lf 12685107373) (lf 136347495497756) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 9150566950839874437184) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 6124994649384040972300) (lf 3178761) (lf 3178761))) (node (node (lf 1017911383730471075) (lf 1026937269984591883) (lf 999900283486847014) (lf 1017911383730471075)) (node (lf 9445602264933595480224) (lf 8412580083304722071596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806309) (lf 8412724220483030745172) (lf 6778806309) (lf 6778806309)) (node (lf 3359031) (lf 8560172032700990390284) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7231817312605183361044) (lf 1204357)) (node (lf 12282355879) (lf 123154362925152) (lf 1044936280029069354) (lf 12282355879)) (node (lf 55531042086981) (lf 8043735273822407524396) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 1144039658134208598) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7010456384819777716246) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 12483166266) (lf 1044942872669372484) (lf 11745452199)) (node (lf 114912724082829) (lf 1035926877858742324) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 828739306377019400) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403111059) (lf 15033524320) (lf 6272640667264605274138) (lf 10403111059)) (node (lf 135802102669463) (lf 918828887084204060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 8486421110491804434490) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 855785093397463048) (lf 2007229) (lf 2007229))) (node (node (lf 6375596059) (lf 918834384642424843) (lf 909815090625691680) (lf 6375596059)) (node (lf 106115691405471) (lf 139646433148956) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862863) (lf 123151745466440) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 8781343810401557757964) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 765693303332306964) (lf 2483101701)) (node (lf 127555698294950) (lf 13690830876) (lf 882802288686039088) (lf 127555698294950)) (node (lf 47833655337027) (lf 8486529189186280128556) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755045) (lf 1117012562409291866) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187975) (lf 3219847) (lf 101165136379926) (lf 1187975)) (node (lf 11879686289) (lf 14630469704) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 8486367065097252634678) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8781316786604770230280) (lf 811059) (lf 811059))) (node (node (lf 116558232961156) (lf 98959536390155) (lf 101165405093914) (lf 116558232961156)) (node (lf 136902151184567) (lf 837769590141796380) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 1026922977138868282) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118878) (lf 8191237149027105013768) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 35736342749213) (lf 918839886160166976) (lf 96761721258020) (lf 35736342749213)) (node (lf 9371810785588751548574) (lf 1144040757645852700) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101321437) (lf 139646433361992) (lf 15101321437) (lf 15101321437)) (node (lf 3178785) (lf 1071933684510392332) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3359063) (lf 7453277320681902964756) (lf 73735)) (node (lf 12550758563) (lf 11543429164) (lf 909834889216999492) (lf 12550758563)) (node (lf 44535120437257) (lf 837768491569725492) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878283) (lf 1103463281693196296) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731789) (lf 9060614155) (lf 882806692101259286) (lf 2214731789)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 100063075024950) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 6272586614173472079880) (lf 2007253) (lf 2007253))) (node (node (lf 100066162565254) (lf 136347495137291) (lf 8781587012478017601562) (lf 100066162565254)) (node (lf 103916399583387) (lf 1026926274868150300) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558295504352788506) (lf 9150503900445091135552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 123158188531856) (lf 1026932871938015243) (lf 114354578571300) (lf 123158188531856)) (node (lf 141300197744817) (lf 7084387488397454164012) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024035) (lf 1026932872743518284) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 882806691430170636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 221195) (lf 3440993) (lf 8191237155624174780436) (lf 221195)) (node (lf 103365905588364) (lf 136351522422836) (lf 882809985267433534) (lf 103365905588364)) (node (lf 14698520779) (lf 8486421107193269551156) (lf 14698520779) (lf 14698520779)) (node (lf 69826572574823) (lf 134700912394272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879587985) (lf 12886007872) (lf 1044917583901933590) (lf 11879587985)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 864793387868880954) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783927) (lf 765686706262540296) (lf 17114783927) (lf 17114783927))) (node (node (lf 981886983751221386) (lf 837768490630152203) (lf 7674638256163890004000) (lf 981886983751221386)) (node (lf 864795044787683500) (lf 1026932871938015260) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14832804045) (lf 9371972915721065496640) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 7231799293808627335180) (lf 3293449) (lf 3293449))) (node (node (lf 55528894275589) (lf 119855827861590) (lf 8560145025396877279270) (lf 55528894275589)) (node (lf 5033730115) (lf 9371810775139363586092) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 9371954912317672259668) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522871) (lf 8560226075896518934540) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 6124994653782087483412) (lf 548869)) (node (lf 30239724199971) (lf 7516897291) (lf 8560172046994641551398) (lf 30239724199971)) (node (lf 14161584323) (lf 1116987273641525292) (lf 14161584323) (lf 14161584323)) (node (lf 134155989721284) (lf 1026940568519524438) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 1400971) (lf 3359079) (lf 7674755343157132083220) (lf 1400971)) (node (lf 7449485359) (lf 116560447045686) (lf 936853181466984510) (lf 7449485359)) (node (lf 44535388921925) (lf 954862084565925940) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 134705745166440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 13690830859) (lf 6125039693076896153626) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 15301738596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107603027) (lf 8412580091001303466042) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 999873890375467016) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888187405) (lf 98961818288139) (lf 909828290536620064) (lf 18143888187405)) (node (lf 35738356211743) (lf 116554004594716) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701911) (lf 9372062987713613070400) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 8559964867118130970636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3162439) (lf 8559982885914686996500) (lf 1597575)) (node (lf 12416589991) (lf 125353654616164) (lf 7674755355251759988778) (lf 12416589991)) (node (lf 125907840311491) (lf 9371900847131911159852) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1144050653250650198) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 3424627) (lf 8191048005539336503318) (lf 385041)) (node (lf 16040583343) (lf 116561118134336) (lf 8560289157077627813956) (lf 16040583343)) (node (lf 114912724033677) (lf 8264979114614571089974) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 666607514057605128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 15435874315) (lf 8191102050933888303130) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1026915279751708700) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804051) (lf 954865383100809274) (lf 14832804051) (lf 14832804051)) (node (lf 1720444884563640414) (lf 999900281473581064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805829783) (lf 1116992771199516683) (lf 8560199065293870940192) (lf 10805829783)) (node (lf 140200686117039) (lf 1026943867054456860) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708908190) (lf 139646433149000) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 7010483400919983849484) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 999880487445233684) (lf 2483200005)) (node (lf 1400875) (lf 15301640220) (lf 1044931877553094704) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 9150620983040286703660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 1144037459111051360) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 3441023) (lf 7231871356900223533078) (lf 1433739)) (node (lf 3691421747) (lf 17046683720) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 8486421108292781178934) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 6272568599774962565128) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 112155286536203) (lf 882790194058133530) (lf 1237015)) (node (lf 16711688377) (lf 100063074762780) (lf 16711688377) (lf 16711688377)) (node (lf 16644833492) (lf 1144016568390123578) (lf 16644833492) (lf 16644833492)) (node (lf 17249067257) (lf 1071931485487415304) (lf 17249067257) (lf 17249067257))) (node (node (lf 10625756950164884652048) (lf 1008911876090232843) (lf 114361557975076) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 8043591158634331406380) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 1008918473160179788) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 828755799320117260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3440987) (lf 909828289731313684) (lf 1237127)) (node (lf 24741897609229) (lf 136350985551916) (lf 111063023042630) (lf 24741897609229)) (node (lf 12101532530700077023240) (lf 864790089333997620) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15973761194) (lf 1103496267042521096) (lf 15973761194) (lf 15973761194))) (node (node (lf 5435957257) (lf 1138716) (lf 855766397270605846) (lf 5435957257)) (node (lf 169328347856932) (lf 14630469718) (lf 169328347856932) (lf 169328347856932)) (node (lf 62128917192777) (lf 9150566945342316298294) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 7674539163777948139528) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 918828891043889196) (lf 1044923081459793952) (lf 50031738724379)) (node (lf 855787295844221098) (lf 112155286896668) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 9371900858127027437632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 666609715362562060) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 1117004867103031372) (lf 828759099599880230) (lf 3422871587)) (node (lf 106115288670369) (lf 9150422824656682041388) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 1144026463994773580) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 1044936278015803404) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3326271) (lf 675621312663830548) (lf 548875)) (node (lf 10847144907794593103878) (lf 139646433148939) (lf 8560226090190170095654) (lf 10847144907794593103878)) (node (lf 1017928978064244931) (lf 8265060173910305767468) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273252903) (lf 1026943867054456918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 8560226080294565445652) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 126456051843126) (lf 8560199081786545356862) (lf 4228243495)) (node (lf 5436448837) (lf 8486484157588052852788) (lf 5436448837) (lf 5436448837)) (node (lf 17114718439) (lf 5460866824533992112136) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 1106006) (lf 7231844337501482516506) (lf 1812127763)) (node (lf 105015777091763) (lf 136354877866086) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151123) (lf 918836583665827898) (lf 5839151123) (lf 5839151123)) (node (lf 16712130745) (lf 747672309632122888) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302559) (lf 98963563118599) (lf 1071957877122252832) (lf 1302559)) (node (lf 69823216705591) (lf 116555749425180) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 1035940071326974024) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 828747003226963980) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7010483405318030360596) (lf 1335443)) (node (lf 15637880999) (lf 126453166243942) (lf 909828291610361904) (lf 15637880999)) (node (lf 125907840311429) (lf 8265123224305089069100) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 9150593986731289870426) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647179) (lf 3408249) (lf 828750302432985110) (lf 647179)) (node (lf 11215908654132681342992) (lf 125357211287616) (lf 1044949469739221062) (lf 11215908654132681342992)) (node (lf 936861435992506508) (lf 9150422830154240180278) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7583965233) (lf 7010429355525432049672) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801187861) (lf 16644104312) (lf 7453250302382673575962) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 981883680853491740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804037) (lf 102262098280506) (lf 14832804037) (lf 14832804037)) (node (lf 141304358953183) (lf 855758700689211400) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819095707) (lf 102260353220619) (lf 101166210138148) (lf 12819095707)) (node (lf 140200551866551) (lf 1144037459110920220) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915530023070) (lf 1144037459110920264) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277083) (lf 8560009903114404757516) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 7674593213570546450452) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 17046683676) (lf 104465953243198) (lf 10994520702000933650442)) (node (lf 44535120453701) (lf 7084369478396991160372) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044900) (lf 1117018059967430756) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1695879) (lf 1105931) (lf 828755799991205910) (lf 1695879)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (node (lf 14966989007) (lf 8265096208204882935862) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 675614715594063880) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 119852807454731) (lf 936833390257684506) (lf 10256777044238822162438)) (node (lf 1414164371814629418) (lf 981886979388424220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2031840) (lf 105560633049152) (lf 2031840) (lf 2031840)) (node (lf 17249018049) (lf 8560226073697495678984) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454623) (lf 125353654517832) (lf 882809985133166628) (lf 123708011454623)) (node (lf 175926222913568) (lf 7084369473998944649260) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821457) (lf 8486484170782192386124) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 7674611223571009454092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3211615) (lf 1071957876316946452) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 112162266251316) (lf 130854232637510) (lf 97318390292621)) (node (lf 12175202411205714526218) (lf 98961818452020) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 925797) (lf 134699570216972) (lf 925797) (lf 925797))) (node (node (lf 9731940489) (lf 12080701492) (lf 882787995034877974) (lf 9731940489)) (node (lf 103915996995733) (lf 16643981398) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553901350691461298487312) (lf 1026920778115612726) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800631) (lf 828750301493461000) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776339) (lf 94563771711499) (lf 7674593220167616217120) (lf 102815008776339)) (node (lf 855786745484361882) (lf 125351037042716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 8412697187890150195264) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 8559955859918876213260) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 1008922871206674439) (lf 101166210400294) (lf 15235080355)) (node (lf 7121298999747529801888) (lf 864785692227010604) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859747) (lf 8265123246295321624660) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 8560145011103226118156) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 6125012668180596998164) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1117012562409111563) (lf 855785095679164458) (lf 11745419427)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 1035953265466703958) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552835717) (lf 3260783) (lf 6125012669280108625942) (lf 112711552835717)) (node (lf 11879702695) (lf 112162668904506) (lf 8781695118660283990078) (lf 11879702695)) (node (lf 12248998395249496195084) (lf 1008905280094470196) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718383) (lf 630578717038575624) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 14630871130) (lf 101165404815386) (lf 10403094675)) (node (lf 135802505339063) (lf 139654620758136) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 918836584336949306) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812360888) (lf 7453250292487068925960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375612447) (lf 1144013269854748683) (lf 7674728328156437577760) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 125351037157404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 116554004594760) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3457353) (lf 8191075026037589147668) (lf 1089541)) (node (lf 15637815433) (lf 12214255644) (lf 1071957878195994672) (lf 15637815433)) (node (lf 1026932878448541828) (lf 9150566939844758159404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720846502) (lf 9371972930014716657754) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 3506553) (lf 7674566193072293806102) (lf 647215)) (node (lf 106114751783085) (lf 139650862661696) (lf 8560226109981379395658) (lf 106114751783085)) (node (lf 1695823) (lf 8043645207327418089526) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7674512142180183867400) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 17046683659) (lf 7453277323980437848090) (lf 117110136283283)) (node (lf 106115288719541) (lf 98963563118620) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 1008908578629353530) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 882780298453483528) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966841503) (lf 1116994970222805003) (lf 909820588183601188) (lf 14966841503)) (node (lf 140200551833759) (lf 1144039658134208540) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818464) (lf 126451354222664) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440925) (lf 76970511859724) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 12550774955) (lf 105564659515436) (lf 1044939579503476798) (lf 12550774955)) (node (lf 44535120453641) (lf 9150404814656219037748) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 1144040757645934694) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 9060401163) (lf 792716002487304214) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 136353133035596) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 9371900852629469298742) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 8559964864919107715080) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 819742003734659206) (lf 7516422155) (lf 8560199061995336056858) (lf 819742003734659206)) (node (lf 11584834533905444192282) (lf 1116994970222805020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275530) (lf 8412634137495366893632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 5903624713299868942348) (lf 3187075) (lf 3187075))) (node (node (lf 123158188531870) (lf 112159246434380) (lf 936856480001851428) (lf 123158188531870)) (node (lf 106115691389105) (lf 819749697698054188) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 9150593979034708475980) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 792710504929165324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79174032212100) (lf 3342687) (lf 882786895523250196) (lf 79174032212100)) (node (lf 96768634470540) (lf 125356405981236) (lf 1044957171689521246) (lf 96768634470540)) (node (lf 13893214411) (lf 1116991671688036404) (lf 13893214411) (lf 13893214411)) (node (lf 827437) (lf 1103489670912180246) (lf 827437) (lf 827437))) (node (node (lf 10805715081) (lf 12483354682) (lf 909809593067552790) (lf 10805715081)) (node (lf 1098979476296319124) (lf 126458467762266) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159329751244) (lf 9371981917422762115126) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 7674566185375712411656) (lf 16712130791) (lf 16712130791))) (node (node (lf 837756402512576650) (lf 1116987273641295883) (lf 828759099197227040) (lf 837756402512576650)) (node (lf 12953559221) (lf 139646433034268) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 1008911877164236864) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 6272568601973985820684) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338083) (lf 116555749425163) (lf 1044936279760633894) (lf 29140078338083)) (node (lf 9445602264933327044768) (lf 8486367059599694495788) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258149) (lf 8486511196778003169364) (lf 7047258149) (lf 7047258149)) (node (lf 3408183) (lf 936825693676290060) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 693635711173345300) (lf 1335429)) (node (lf 15503581351) (lf 123152819290123) (lf 7231979454286396899370) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 8265096202707324796972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118569510) (lf 126451354222678) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 918828891648401546) (lf 3457393) (lf 7231817313704694988822) (lf 918828891648401546)) (node (lf 12819226795) (lf 136351925076026) (lf 7674755369545411149892) (lf 12819226795)) (node (lf 121509793849541) (lf 1144013269855240244) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211049) (lf 630578719320277000) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013723795) (lf 15301927012) (lf 828753601236353050) (lf 12013723795)) (node (lf 105015642841255) (lf 954857684640038940) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647172) (lf 918836586081779770) (lf 186922681647172) (lf 186922681647172)) (node (lf 1810621) (lf 882806691161735176) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 954863182198259723) (lf 936836688792567840) (lf 4228112407)) (node (lf 140200686117051) (lf 1008926169741606940) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 125351037157448) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 720652908609404940) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 792714901499183124) (lf 4630585349)) (node (lf 127555161342088) (lf 14227767324) (lf 7674728336952530599984) (lf 127555161342088)) (node (lf 56629748359235) (lf 1026915280557473836) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498697) (lf 1144034160576168026) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302673) (lf 3416479) (lf 82468069998614) (lf 1302673)) (node (lf 106114751766673) (lf 15033172040) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 864791191529979958) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 5682272789415183171592) (lf 679987) (lf 679987))) (node (node (lf 116560313360530) (lf 100059182235659) (lf 909828290133966874) (lf 116560313360530)) (node (lf 16711622839) (lf 864791188308672540) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9371972912422530613306) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708850118846) (lf 8560172030501967134728) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 35736342732817) (lf 918839882200645643) (lf 1044931877552914468) (lf 35736342732817)) (node (lf 9371810785588751483038) (lf 136347495825436) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025212113) (lf 8265096220299510841420) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3424599) (lf 7674638249566820237332) (lf 188423)) (node (lf 6862972516324592599178) (lf 119858310889516) (lf 936856486981271620) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 8043618184630142189620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040878251) (lf 1103464381204840456) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473613) (lf 136348502523915) (lf 101165136658454) (lf 3288473613)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 1144014369366655030) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007221) (lf 828747002958528520) (lf 2007221) (lf 2007221))) (node (node (lf 819742003734659206) (lf 136348770959388) (lf 8781650062872800903194) (lf 819742003734659206)) (node (lf 105015911276715) (lf 1035933474257109020) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 8265096213702441074752) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 1035940073810214988) (lf 122052099489828) (lf 1335331)) (node (lf 141300197744801) (lf 7527109346167288709164) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 9150611993433217990732) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 101164465569804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3490145) (lf 909808493555925012) (lf 352267)) (node (lf 1433647) (lf 139650057355316) (lf 7674728344649111994430) (lf 1433647)) (node (lf 14698537163) (lf 918833287546896436) (lf 14698537163) (lf 14698537163)) (node (lf 62129856897071) (lf 134702523793446) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027071633) (lf 12885426187) (lf 7674755344256643710998) (lf 14027071633)) (node (lf 30239992635415) (lf 126458870415456) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329751184) (lf 7822284280641524072506) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781943) (lf 792708304429416456) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618172539877081226) (lf 864790088797028363) (lf 8560081971703559094304) (lf 8043618172539877081226)) (node (lf 1564735) (lf 1035940071326973980) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 1035933474928508992) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326217) (lf 675616914617319436) (lf 3326217) (lf 3326217))) (node (node (lf 10773132750418740527108) (lf 125353386082390) (lf 8781505954281794551846) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 918828887084433452) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 1026937270790029396) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 8560289126291302236172) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p39072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc049e6543d8072024aa1dc7790fb950e607284c1284950d625c805d07fe50d2a1bc05d286b115c224543381ca131c3079424a863211c276537ba6f602e2a17c0d3017e507a3cbc79701710e5e3928396a85b02e43c688bb0eea01c2a15c05d029950a61c081c4a5bf16cc96f54278ef2212aa12c4590ebf01743af54238f1a02e2a10d377041d229645f88a50d81507e2e884fea82f0174a0b541d869a0e42a0dc7790fc95066071807380ba01caa0bc03d00d9505607182830fa9504e02e938ea823017401f845f00dd503e1e382b2a70b16cc27847d580ba4ea443a87d5041a00440029384a75301743be87a527514e669cc8212a70f02e49c381ca8eb7005c05c875b0eb11f7e43a87dea81b035427f540b80ce06d40ac48239156208a418c81110614e569ca80b88f1f1e3c05c52df817213c496f878c826300ec02e80e3030201bc3cc8130a8134f440e2540780ba036c047806f280b1de43c25403821e052aa00c50b0b0615629ffc299077d092603f8248a7fb0e0c1e453fb918a200645f8800a7f31e843e053f7909e20443c547898fbe21d43c453f58dc616143fe53f39162205a3b3c767109d1dbe3b78858a7e314042db53ef8dc61c1a9f6c8c510cb22fc43248b1916622c23cac79501714fae43088811195214e45f8852a6170b2417447d98fb24c2c157481387921ffe40987fea7d31bb42c3872aa7cf0b2417353e5835e0f0a9f1c2cd071e0d429afc0f12725230646188c126bd1e663cc88bd0eed4f8626880d6a7bf135c2d5476981de1da29b6c0bf018a4db29eec3d901ee074a9e5c2c927954f6e12593d981721d6c3ed53d791761f629eac1e50c2a08529e9c8ab0fa14f463e0877991561de29e7c18103894efe03093bea79b017c05c939b02a54f2e173933f06a14f2646187fea78f034c1e153c5a6b61c1a9e1c7db27460ac29e0c04f25dd4efe01d806ca77b0b249aed35d0e0d1e0e45e8782a6e34dc415853af80fe01840f293af04961f3c9ddc8bd0fb54e669cc87d0a77301849d753b78322060c05c8091272b1e3445d87808f9b037c13482b08ed3020c02680988ecf02e43b487968eaf1f343ea87570ece1dd44179394a76b1e4405c475f81721e343c887570ebe1dd44159395a72a01c29d9c8ab10554ec63ea8875105d4ebe0f2820ea75b0ffc29e844ca75703fc2e881daa75301b4001814aa74f023c15793a58f064e8e45e87e2a74302249cfc4cd01ad4e769cd80b8a72f4e5c05c47a191561e829cdc7a1273322ac3c853978f264bfc0a547e98ece1fa29cac00708914e4e041936c8f3b22ec3ce539180be00f4071938f80da4dbe05c936f0ee91ebe44c87aea7034e043e648418332052a413c8bb0f991eae45e87aa8ec722ec413475b917a1e3a004c16b0f561ebc3ad87630f1e210405c800908d94e361ed83bea7171ebc44c8840a7131ef40e3537ba6f61e529c3d36f0f7905ee042817a8f471e8c44c87d2a70b052c03693838f3a4e0645d8774a6ff1efc9bec8bd0f314dee10693798ece1f529bbc7d501721d9c3ca417f810a05fa9bac1e5041905fe08e817ea6e70abc9b8c0b90fc24dbe45d878ca6db014c04c489f817e03041e1476d8eda227a98fd2d30e094b5e042817e877b1b8c96b43bb877a03441dd47fd89ce193498f47718ee21ff299fd33f0ffd07b60f681ef0dad4dae27385b48edf1dbc45b53698ee64d1a9b3c6e326be1dce3b988c0a6cb0d4435f8558a6c71b943228704a6c32164164876f0fe20ba29afc6e30e554cbe99787fea6bb0ba49adc8af0fdb22fc3f642f58dbe0bd23b5c8b10ed6205c1e447738ee622b4384535985520f229abc5050a414d5637884450a810bd616782f4a6a706dc1df80d50b594d4609482e8a69f1afc174534d8dc61c229a5c1c30b6d204e3b98812a69321fc3b7881907954d1e377872aa68b0f2c184934390261fd646187f48fdf1fbc1e5876b102d4d06460933f91861faa99ec2c705d14cee2bb8720914f229c36053398f6e2156459885490c7218c46187b2a66f1bd439f533590d22204402533390a24cc64618862a65f230c456532d8ed61fe4184532b8d82219c45988a6a6531504428885d91862172993c8b30fdd4c9614f825ea64715f421584aca64315dc23e84aca63f1c1498ec5b50a0322c4459887c89ef13dc06185008c031b6c300531b8e8e1c5a98cc6ef07120c1a98bc5050a3d4c5600e803108694c4e1cf8368a623045409d530f85624c363e6930b91761f82984c37506d9202645d8808a60f1d2c982c3790e414c0e06180d303a94c0641692ff91321e8a97ec37305a20bca97dc0c9019e00d297cc7150aa14bde26b80d6a5eb15ec25852f38356169a978c4b909dd4bbe07b92ed80ca01da436c8bb10d94bae2bd84b483bb02f406581d883af077405f81d6a5d31724973c4cf09fd4b9607e82c2a5c713ac41392df9176211a2e3c29b0d3916fe2e385bf0e4116a6044840525bd16962d480d30b494b8603280fb00ed4b7e24c84cd09054b760f5825e910b22fc44252db8af61c8296cc6e30c6618dc31c867b25af1c1c96ac72925a722b4968c8c311814b3e3738708a59b04940bc52cb8dd21c22964c5130a2a00d2963c7090d720b9a962c2cd07020d3a961c1eb053a0892960c583257f142c2ab52bd89c24aea6ebc4e309ce375a95dc44508c5) (ReplayFast.packedGroup 6 0x60c0e25503897a2202a80c0f3272553fe03381b301ad0f861f08720a9fb501404854fb85360b0aa7cc3d7077153de13982c2a8cf019ca3354f581a2074aa62c0db298953ce14693b4a9e306dc1dc54ef8afa1c82a76c3c105ae0db21cec39d01ad53ae14c81b728c14bde0db92f6a9d303e497654e7827a051408c82f2a9cb1a74a71c5e70cd553861fd8446a9bf20443eb54098366019ca0454dd838e0244a6dc7830f7d5366a19843880db00e40c1806ca9af518c00a8448a98f135ca6352f7854e4bdaa6ac5e10cd5534e3cd8784a9a3179c31954cf8366533608a8158a99716c427f54c9a7a2071aa63c73b29691e261338788a98b00e4a3c54c385920d3aa60c491012152fe0a692ff0ec152f640288690aad52ee0198436a9731b64390530f85061834353930f28c552de29e8152a71322049c45431910250c2a5ac2a70d3952ce2e084fea9630b4416f813aa95f1c5411f54ad90ea1a2aa4cd499077152ae130809ca9530d2c1dc54a784c20262a52c315294706cc0ae54a1869605a2a4fc77900dd5106072828104c65102a4ec3d903a5526e2e98720a9330a9c39e549787f61122a4ac0d50771524e3378a62a7870a049e1824aa9231cec15383c0a91f011ca46c66f0401218643086c0a9171e744205489811e521ea2d8784a8d71de4039545b8ef251e2a28c191030200ec036544581ea129c04e544183c600f412593a7a87651e23ecc265050201fc9d380050fb11e2602181e3011e1e24125543d80fe098c0f187d8a8734e0ca3c543790360f2aa19c409080e1b5aa15c19d1101508ea3c9383108150860d481d2a82b21fc2da540f81be010c13493a6866703d404c432b86561b3c19953b1a762112205cc0ed0171002604080088fb30a043ec53a780f64e9a9b9c07b26e54e5603d9394a80f0184a10539980c24e629dbc0dd276d4f56076945aa75f0204a1c53ad850650ca3abc0630ead4e460c99390a70b039ca2248c3897a4e1245fc285281d22f6040945091770a3ca2048b380c64f52455c4c3275904c60848130915301eca0348a7832651aa451c193285522860c99414913b12eca1b489b80f650f244cc289275d01be02e806e82d301f40b4420d80c20832049c07b0125092e03f824a82d701f40b5416d80fa05b2224c0630891023e03d808e88df0204237444780c6111a226c0630899112e031844a84230184108421580c20852109c0610425054e02f8152829b017c0a6414f80be053a0a8c05f02a1052e02f814a88db02042364471810211c2048c07b0121093e03f824e88e70204239424d80fe0932449c8b3114d2226459888890bf22cc42f4835916620d23fcc8b30ff1211645f88448f6b22fc3da475d91561d723e4c8ab0f911e6e455879a910322eca11475591761d5241dc8bb1125207645d883a9037207440d4807903a201a3f9c81d0fe51eee40e87ba90ff220443f4869910221a2430c88110c1216644088589073220441c47b991021ee2445c8a1111520de45088368ecb230c3b248879186221a408c81111392246408889090ef204443b484f9022213a412c811104921d643a889a911f21d444747cb90ea1f2a439c89910e51f0e44c87c28eb322f43ac4821917a20823e3c8bd0f8d1b0645486c08ecb228c36040178eca005a3b0c761002d1d763ae80168eb31d6400b47558eaa005a036c0e300ba01b2a42c34d03360a2c1c8544f80c2513a420c10f00be2102a3ec19128f94f760d493dca64b021c992531b8db24c6a974c0ff25d1120e04484828143020c050409d81060272301c6db0c050bde36f82f685f31b7c17c422580d2089212fc08704bd4b7604392dc82bf019c0af409b8106026a04cc0830131027e041809e82b3019c0ac46078db6181a302c6db0c0914de36e853685f71b7c17d42f38dbe0bca38bc6d90e2d4b3604292cc82f302140bc4177810a05da0bec08502f94bf636f92fca907014497752c380d24b0aa40c7490e41502615393e08fb31f64125406da81201b2a3fc1a702bb019c0ae547d80fa04240c08168a8f717b401a53bf822a056e033815a8fb703949df415780ce069c0ab420f80c21f7410787daa8070a1407483c7055d4e8e9d187da8f1b066c0308301280501de026806501de01da05cc0b9097a16cc3c688bb0f7a211c0e582ad09dd51e602e806ca8ef06ac2e281d4a8eb17440eb5473835616baa38c0ff09fd51be3d0880aa8db1c542a7541d83564c0c2d653758b8a075a406c87510190fde1478061033650741fb93748fa31c6438f83f087ef1f44455880a87df0fdc38d83ee9087204442147a991761ea23f1c07b01be09a4021808e841f22ac45e87c90fa21f8c100820f0c760ac2a35c107029551a604281b128c1519e0d380d6a7b34f64127546580a24b829b9c26901be4dcaa31c061041d02e607684bd01711e4e3c980b8a8c30404a2fc4cf01ad4e569ca8092967b2cf41c48b4ca8bb0ae406b545b88ae516635484eca8af01fc9e654558ec61dd2a29c7ab10514fe69fc81caa8a30ffc2395399a73202e2a27c28926e95136080939aa89720a441ec8bd10794e6e043829501ad20ae07e81d48f2302e49cd814c80e302e43c68791117622ac3ba882b00e2111aa24c3230785511e034829701ad511622e84eaa883066c03e944080e3001c038544386021f52a20c10f287f)) (q (ReplayFast.packedGroup 6 0x18b2a24c2a3289159ce2509671880a120ab37c6fd0e7d59b62aa816c872f068c1498396acd706640878152acd3017c0d08794accf03c404c5665881a1b5ab31c289042959862188604acbf55f438554bd83a213d42ea46b78e921b9437386e11c3e1adc70585992cc11ade37286e71c3e1ba466e965f06fe0ebc69796630b021cec2f386b90d6e52f2b31c7490dc25986347873ca97b551c333846b048e52f41a7565f8dce1b843728e1f0e921a3c39f565d94ee291c0978adcacb7238c484812f11dd218e03381590052035a0c5c863031559661b88720acaf1bec39e56558ea24c12b11c6b70d72588ab0cc6fd074a5862b29c1a92bb959461a39640ac9f11f4259564d8b9e4baab25c2d5026e0be2b24c3890795591e02a80a0a9c7022404394e2ac8b3c2c8f6845323dd590e37b96418e9e1c5ab1fc083010e09eab1ed0d323ce0c04914563b8112020c97a563986ee0bcab1bc2691f8d12beb1b84aea9731d3ca5c406d832201b23adc3ff0eb558de06480bb09fd585606480bb0112020cb0a562f83aa0fca88bcf8f04ce445ab0bc089010e5354041802d003658ba360c6c110b2147a476d61711d958d6044808729a958ce816901903063d82b12c5732c4958c645787ed261558be21c84b2ac5b0de4b0e562ba052060c7ac5629871e0ef2b13c8af0fda4f9ab12c089010a16642b6561b8a0e1482486c089010a15d4b0d48f191ce23c4097890cac471484b10c2e92c3f1fcc42d561d8106021c13c561b8a2215bab0cc74b0e81188631086d6ac2f0224043867329aa19dc51355538982554aa08c08701061c7c7d3c2bb04f13e467d38f90a05f1ba4b0b4fa7a82240bc0c28fa6a65b4cb44634f919f224432b0bc3090e121dc445c55a38dbe568ab0ac4ff0961584e01c806f280a226a7ccc18703023e62449c893118d56f61bc95bca0371c7c1fc4f91a036061c7c854118302060c7b146bba8224e0c0a546b58d6a1aec2a0561183e207cc36b544b89820ffc226944b08e5583e2e285acac1b040427e560b80c207843aa44c5898a0ffc30a844cac13043c3c856078102130c440560581be03a474a560381e609bc04e5601835e0d8c0bb55ff8dd61ca2afec0fd2bf706a406b55f981fa57de0d580d6abeb4614916924f2be706a414c83db077157c61e58815102e1fb445892c69b6f192c3238db6abdf1904322863d1b6531363398c4c9183230445655edabba035c042836cabd712242438f64aa7f55f496553edaa7e111a2acd3ed0ab157a607f80f11ed50c3625d84572a7e112a182c3050d720c32af3c263049157962aa846cabc71d3439055e18f5e1e1c04855df8332043c0b453a580864e92aeec087053e035aaedc107021e3d52aecc12325ad575e3ac87768f23017c3c8543ba8760922aeac2652ba7079412455d18e921cf2ae7c2bf06f2025413c53a385020abc9d18248ab9b0a040f182630495572e264860b08914e96244826901264e9415855c98d520acaae3c1ad023a057a9cec193273a0542ae2c1af06c60a7c1dc5369871e4da2ae1d3e92b8316dcadfc87f119556f615d83f8ab7715e43904145822e05da09fc145003a04fa99cc505031a4ce429055b98822147a21dc29f078110ce2198021087556de02a84a1080a10d2adac6d30c0956ce168836cab6316342af55af8a2214daad6c38306a556a62bb86e30bc211f42b495a90cc956ae2c385b6ab5319ec2c08726ab4f0b1c1c48308ab4b1b4430155a386ee1c82ad0c2cf05ed567e2158604ab3b200c993930aab37095c98455998b0215aaacbc5e10cc956562bb847d0ad1564e42985872b2321ec2da558f8b0a156aac6c6bf06a9562e14f83beab13208442455878bca178c01a55858a2215a2ac1c6cd0ad1560636d8720aaff0dd4390557da7e60f2aabdc8b1259555e6285855eaaef04bc0c65575a7921ecaab9c2570ccd55c62f08602aadf095c1b3556d85920d52ab5c2bb07e155a603e807b2acf070c0c55565859a0e3c1ab55638a0e15729f2c29f06c64f92ab0c061105e4ecc9bc955fa76a0034a31555d81021314440555b810603c406b40098aaa0022aacc5770add555e02a809aaaab1e0c414555387fe1164aa05551835603fca2f554f80be14f4455930102a5552e020805f01ba552c453954d8f3a1e02aa5c187011d0e4614283c70721552601f80e508be01baaa3c5e70cc9551614283c70f2a20341c85543807e114caa0c4492a7f5154037553d8ae615ec0bc801d013554ee026809a82af04740ab5539810a16742cc80d72a6f008c0bc5535835a04740bb55338d4a182c34454db811e536c0e3544182460b440bb4509833e0c040a54135a8820a240f2805d00fe00ec3ed81070eea1ddc3aa882727ae4df4a2793b9049e1bcc17f83010bb64f2c1a88135100614244495531834a05daa97c0e1008a1244049552d82ee05ec0928568aa57098c0f193c2a6f701f4030828f03364deaa94c3db03b5549e2e6949aaa4b06cc0ac5523899e52caa3dc5ef28f5548626785acaa3f230c33884eaaa3b09cc390551ba7720d34a8cd5130f9d545e14c82c2aa2b1bf439e53d980fe0a2c1a693d8aa274eec1275511809e4bb2a87c5d109ed54361808107289e1e8c0a5550ba86610d21f6c3ed07ca1c822abc5070aad4e060f0941727020832a84c6cb0e2d541e16782f2aa0b) (q (ReplayFast.packedGroup 6 0x1b7436d843882235b5c088806503ce399c2e085cb0b9e3c9c0328e692de1399e0f3811100ca5b747338f4d089e07a479e4e6782225b5c0f396dd0b7a170c733844f00ca575c0f48f1eade31c84b74c02300325a92733d6d70b8616f408881e700ca008c00c8e6729663c92b6ec1e7022201947a096dd08b607a479b56dd921e5b740f380651e423d1438a892f0dce1c14456885d0a82142c48956dd80ca079c0338ecf00d23c3c79096d71e861714779819301d63d1438a85992d895b56011801902755b1602d88cf125e243c49a86e727de22b4968885d0e561c9c2a0828f060212fc287939683cf5b5c088806900ce079c22e845f08a65aac36e85450af25b14956920b21f217148cf80e3032624bc48786e70e0a22b4968885d0a82142c4898599126a5bac39556c58b82173c935892f2daa243a0f3d6d70222079c2e096c503d25af492f56c582225b5c0f385c30b7a575e01180192d561b74a59d6a50e4149068c484572309420e8ca8457232d079e0f3908308ae07a4848d2a30ba24662841d29b03d314ccb5541e7804600640f390832535079e071806900ce1164b5585450a66243c467892f254e43cc9309205088a1104373853b0e0a22b40f381e90506422611a9240a10714cc09e5073a4be1704930504785e21c82812c5e10c09283645787ed2679044608880651d662834840846108ba039cb5f8eb900ca3acc84290650e2a01a4826892f204a153281bc8af10a61492812c8cf00b610ac487891f0dce1c1445788ad110a217435a85410bfa1434287803d03c2575ca0b4eb9920a138c4954a0d8222420c2e0968685ff407c81982ff1ecd044606780bd0222115c22c8a0d211e52cc8494a0dade22464088845308b2115c50685c120d21c542e2903501c601a482780672022243c467892f088a14ec29f84410e0a22b40f381e905220a3c8489073077a5ba2506d08d20fa174481b80e31d5e121424c8a0d2112409426083ff2a6e154c236883f0ef2505c8234eaf819e02f427d4a0d81c612142538f6d0c2f060cb6e4403a706228a17fc18311c504460328eb92dae01940348ea900ce3a8475680cf0b8a3a940c985c11d6e5afcb6284bb08aa03ac38a8111088a0bfc20081e900f6020403e8e8f1d6a3a8c2b29672880301940348ea905060c0e11a8eaa85ff01940348ea903c23a9a0f4c193280d079e0f481e70ec9044603280691d52019c750805b11ae282417f8303051e0c049da93cd2766004c0888113089a185c3098eae860701945068ebc85ff185414893b527661134009840308024f3418182ff1d5f1c143b288ac941b3abc1de873b14195bd627f8eb6ade720b49d992ff276a002c0a656f18b625b5ab4dc4511e754d8e497870926c61c2c37089250c72192cb4d56ef8bbe180a41cc839116d4ede03e93b6addb20f43e756eb851e510ab74c73b126918d627f908e8c6318d43658630adcf08d482f56e5a4d25b8e229925eadc3003c22656df8196008c00c814506e6050ab6ec039290e0242a69c18729a55b6eb6d9111030a3eaab6dc18703023e52b6cc79d02955b5eb60854eadab1b9c3858721115e22b417887ed10ba23bc17486bf0a815476255951cada71b8c39356d188fa19929cec301051e4e72b67c3d903b55b360f09680a7e34fc438556cb87fe11b2b64c1992c1154de0659536ac6358c43854e959d2a3a9474781831d453a56b648e95030a3b6ab64c18703023a4aa69c09129a604cab63d6bd1e415b160328ebb08aa3acaaa0c015000a5502b61c06700ca3b5c22a8ecea6371bd498d56c182925ad448056bfad7e115c22e9076ad7f0194759844f1d615af622b845d24b55aee3ba8763088d5ae637c833d2c815ade22b926aad6b2464b59c4e712555ac6a0b877504162202aa1c3fb2a855abea0d82b0ad5b0dfc19a56ab8046006409e56a9842a1e8c0a956a78a621c82b52c2f1027558be06580bd03a921e61a381da8f330d140a041498f32052448c89350dd616d443c92d10e4e19f449547998f322494329968e91ef505439547998292033c0658919126a1e64b5288f32d521d3c2d688f706fe5a9a47bc0cb017a49541c788f706e258bab54c8f31232052449a88fd07125a9e9a39415a82a232ab52c0cd019601a4033832b0df20cc4b2082d7077d1e660a489350e1e1e62b51c389268e5a861e49691903623323ccc06900ca594419f88fd11e60e24377872b119a206c3cc83c882931bd4b4887152ca2052448c88fd0386238a0a4c149019602f437a96910e2a59440ed80cf00ca13fc77b4799855208fa0a4c549017a1bd4b4887152ca20cfc06784ff0f320524480479980d2019c95c920f255e440c4799695060218d439d92928293147406580bd03b6019c22c845f21f2467c94c80e30a66246447e88f3121e42040e18149007604cc3cc9478ad3f5a3421c569d924a5a6eb46891ead330dcc3905697873e0dc41fa5695924a2404222890ead2756d417956918dea4c6c32c968f925619bc48f568d80d25a2e2ef8632ad131bc44309354ad0f033c05e84fead0b1dec4168457088e001c03756838cc2198c3164391832a0e420a8d38302a15a0614194068eaf1d5ca3153458332066c9a2567f8da21b540fa567d83c259ee1489462a93f13aca4f884aacf3208c41f466d8bce19b2b3bc0d30186076ab3ac6910bce) (ReplayFast.packedGroup 6 0x1c8403497072df608d447491b11f8209a48f44e738ece00fc22f83e90222032c80290090b62172c2e885cf2022038c0cb8e7320ca3a0c39096d525fa0dec0a296fb1d1244f40c18fde9ce7173c2e58023003239cc74694b3210939ce07185cf0b9616c406680cb00ce575c739900f2dbe1c8481d9047046a416c450944320e20bf41dc83732085411e73983e107a2416c8039070a08702f400c80991ece019c80796df01c60df47449443030641c41ad901ea077019c80796df1ce6038c06680cb2caa0dd411a905b1142510c17e83b920e1404601180192066461473e94b2a0135a1c802c76708be11741f4808d022216040339269210243e474592af03421c5411a9245141240142a7500786022282802c28301ca019c87c80cd0196400c8cf85d511421d443a4944305fa0f049435003add2526a744d4c928f1282601180190a6204f2502c77528f1249613480928ecf0fa4046811124b641dc7448767253211844928a05232a5ba4a934a05a4b64a7438a929920ee16040dd892f0a9a14c42ea87510e9208d447e8935125648f44ebc6a9078e0ef2492d2992c5e420c3ccc5b312311d9e06780bd09fe02341f4925b20ee008c00c8767123e24bc2a28798923f18e4322864b124a247c46dc5df0c011d9e04683e909b2496c94e84630e2a18d641b892f116a1c2a30bc235247d0fa6046845308ae04441f49713019e02f4033802300324374878900d09fe15ec2e7813b1cee411a1f4c45708a6023408880cf017a019c487853d09f643c2181c2fd273102e62e89182811b009c00c80b9086a14cc088808d019e02f4033830308ae13ec808853d13ae19c450243038032009c05c8065086a14cc046811100ce3a8429e89d7019e02f403284fb140a138c75b41e98506185446d940682a3019c032819703423b0205cc1e9090a044404684c70c2e079c2c080cb00d2016c05c83030af60fa429e81510c6a116484790510932129c2e885cf21163dbc81c87210102036cb86939d204e41d41ad952c8c6b1214263806900ca016c75b8ea91d7612643078eb511560ffc41484e9907a11ba0a8c111011a185c05c830307d214f420886390e2a05442348837116a1c2c50441518c2e044404680b906060fa429e81a1098e01a411a815109d2129c250904f20be1d9c84344e980d2016c7b58f5b1ebe12647b480812e110546263848507d2068411a853d00d2016c03d80db09d212648019049207e18d4a0b96b102a1400e06d803900f601a402d970928f240ec3bb82690f06024a31ac05b20ba40fc4559455282d13a631a905e87d3019424280671d42404422c84a70ba2404c7a99003032e0fa411a900887d3019c0328ea101b600e4034900700b65be48024303817202340888067060614f4b439010860702e4088808d098e185c03480670606116427496872022413c0d083e91ed61284843823520be1d9e040805b2e110fa6b4384850c6a5b9a1f0c3e907c118d606d803900d2413c02d96f9208913a606780bd0c690c0e03280cf017a5bd205cc111011a131c30b806700ca115c22a8ea11d7614f405c842b060616c497c430380ca410c753840100ce3a840d0848500b613a43b380ed06051d9e3b384ee89d313a475e504380f6020474784a11d693af603280691d52078420080671d42068402d879710ee164ca038723019e033403286090cfa1a7475e40b9811a115c30b845500ca3aec20087150222019c750853d034201a475484c7140a13a432d86092ac23a9c22681e1001e501a046c617022202340f480b921013ae62978720817301947598461210a5c648198eb900ce403c0328eb32dbe0684073805b090a02e47b384a120fe581c3ba9417208502e6033900f00ca3accb6f81a1097a039c02d807b00724e5405c96aaae3301947598461210a1c540f380cb017a153c2e98eb925b65c5e1f181d2ae2b0784106570f8942026ab6fc069209a0a0cb55c23520b527f633e861885ff19f41c495fe811b0444b4381e90b96079c2e787210ba2032c05e8023003240cc4fe809b1ece0bfc48288e302ee02341ba88e893fb01947598067201e06842c080cb090a1264253907f1ece0204261970d203e54b40328eb301c6019c8078069209a033405e805b06960dc41ba835b058641c482d83012a89185e0f380cf017a009c00c89fd2e1e5c5c21a8485094e5aac8328fdf09fe019479080db0ba2173c8c287212dbe185c89e56abae2a5c5cb5557158222019cb8a57178222019c29990652e2b402cb89c53d121d5c3e032970f0a665c46756906508ae41a2b87d70f03d241a2b87d71100ca115cb87571183d241924fec52f2e2227f4b559064ae230194297970fad563ab24fec027003214bc21a85772a6e127c252811100ce115c8709271228214f42aa89fcae1b038c30b570b819a032c3a8874907815c26072828311021e443ba800328f13a2e745845d1d115c1e011801906f604eab82c1e5280d4ee614493b8a90f039403491b11f8200f4134948711355c0e0cf9442a6ef0a0c0c9805b06020f1c10688d326ed230646093eeae0315ec21a56ff9dc65bf61ba8176adf30a0c0f082692df15bee05e801901315be69ca809308861e149e994629ccf0334032802504c2097c7338e9704c63a62b7bc6e92dbb4f1499e4e69906e11a2733c26504d23bf20f3c0270032)))) (q (q (ReplayFast.packedGroup 6 0x39e60c980e30076016c9c74e738302038c05e806900ce016c00c96db224644f4850914722a6026c0c984a1229a08d404084b9226a39963ed828326dd1e361f48111011a038c05e806900ce006438d871f0f1a17547328e7903023a0422e84611ce65b6c8919147013602642508271229a44b488c808109724284746c28927213a067fb85bf229d39e61f4878d0b62044404680e30076019c73c90f91cf7064c7444e79822202343c683e90e3e1c6c2ea8e650b62038c01d806708c239cca3c877b0f86071c0c98191214139ce2c0806900ce54dc2df85991f823dfc7ef8ff903261c54b624e65811a061c471478d87d23994088808d01c600ec06680cb00d2019c02d94790eea1e743d496b5241643e48a788a70302577ca28878d05fa0d2c1e283b9250d39be1f496b524d1399673281930222038c065806900465ad4905817706ba0d6c91192870512510a733c19301c63a22732c0672d6a43e22dfc0cb017a008c00c96fd01310fa606780cd019602f403383e9032606440ca819721be428487390fb0b7e54dc1e8835b077e166427f45bf87d2064c033819721f639e42df968687d3033c05e83e909fd398e01d945a9cc350143ed43e982220234071803b11ae0fa24b6c5cb1d19235ea2d87c087d316c4088808d01c6032c03480670046071c0c383e91f825b6c7bf817711ae0d6c1ae8fed2a1a3f2a46bc0cb0046023408883e92db605e42b981871cde3a321f4c181019602f40118019013615ec253849d07d2235c0bc80bd0032026c24e857b12da1b1c2e0856892db02f400c809b0af63a3246bce7b1d190fa605e801901320604071803b019601a4033805b004609c41ba8177229a44648969147224642841fe9417020e39843bb411180ca023406680bd1cca3c841f488d71de604447318f410b9625b406e80e91d3e3c6c74683e129ed25b62e585b100ca39944b68e8c9cc716c403280671d9e064c083814d0f421f043d388771cca032c05e802301d6071c4b6818703023a7c77181792a7a154c39085c31e8612f42c74a09830e2822730c07f03ca1d62504c0dd0121235e03280671d9e041c03480651e1e019c76780cb017a51dc0e981d51e860f9c1ec85d103423c6c7978f41050603b418084bd11ae4f324f0c041030a04ca3cdc1330f361eb24c2c0cb004624ae1ad81769227009c00c85792e0124262e685d30c690fa608883e90b9a174c0328f211cca18d606580bd2e2e1c821f4c0650c6a3d0408885b11e4202340948ef301d625b448485790a8a24bc37389850b861d247a18935125616341f48913082256ba484c0651cca1534484874d25b5261604680651e4204442d88ef30c6a3d04075896d1cca1c824b6c06500ce3b3c0c9810700d23c3c06680cb00b625b40e387c10f7e1e843d588a70a120bf479783d107720d2c1ad947d1dc525b603281871d3e032c05e8065004600640c096ff0131259e0c394dc8c6b18d40328f451e42259c497870f1256190c324969c9213242403280270032241421a84171e6d259e0328f450c9a24aa43cc04101ba534a31ac63900ca136479087150c6a119a3ccc6010ecf1b4429b411180ca044479043e98c9a1c1441c84648223019406580bd0a9e5b04b438f410f3221e4779408d819e02f408884ff07d2023403287671e423c7c2278f248ecf02341f48767022251b23b3c06508023cdc7a0845b1e8910064ff8f3f089e3d3a088c3e9011a044403287670802259c4b68e67130a3bcc8018eb2930b399c4b68065130a3ac48018ef0930b019422889850ba23bec4f082351dd927860328067130a1744760853d1d4a05442e784c71cce25b414187211d022824b028e60930b113c733896d00ca26148018ef692cf10041f4808d00ca3c8478f8eef089e174479244018ece16c41f4808d022201940cb84011cc63ab47908f1f098e113c1fd8f250b96259c4f08e9d1d023a324f0c78b019e02f4032805b004601ec06e80450f2e0a3c14484fb1e3a3c542428091030626f6b008ede92cf019479080671d9614f426380cf019a20c443b844d0b26182430a87230d3a3caa200c76707d20234088806512da399c2008f371d6639cc7a296e91d4206ec2c08e8d00ca3a7c79b85d51e821d4424884b5046a27844de827d1e360ab44b34ea180ca019c76781bb0b023a0474685d51e821d4425e80eb046a3c1478d81e126ee3cbcb8583392da93a362e787209d035c1cb7d4e7380ca116c7a085cf2de1100604683e90802399e01180190b9615e409e89848803044404683e90ece10044b687210b9e5c4c72ec06700ca3b342278ed293ff1154b4d498580ca5afc75b496d80ca008c00c86df0dba050472e440180ce01944b684012dd23a824b6c06508a2399a200c53d0b0206ec38f871b0baa131c0cb85b1017a00644b68e73046a026c24e89852dd2065c032805b1d4e10047558eb501d2020475e9370930b02f400c94a692db019475d8f090c0e0bc4b83896d130a07ec4ff4e739ce608d403296e91d5539ce074828314123982733d6e91d6139860658065004625b41ba837b2daa05dc7478ea300f65822504c0651cce0dccb6a8ea704d23a3a3b3c3e9011a01a4032802300323c3c7858ea91e1a113c78885cb0b9e5a9403280691cc21c821f4c06907d21d9c22e845f1ce647bc826920b1d024834b438a090b9e) (q (ReplayFast.packedGroup 6 0x1ddc3c1811108ae00ec06780bd11aa13e448c8485094e238c26e858102924c749b148e3a15e28247bd48d58ef61f0c04680670b62173c2e585c10e42137485790e3032e071c0c381811ef616fc84d44dd811a233c3ba879d0222041c26e918b11a306843c6c53d0299137604681070eea1e743bb803b022201a402d88a3114e064c21e853d08821d648fa84db840e22020e6c7750f3a044422b8453011a019c92f90dd020e07342e89073230614f445141cd8222114c22b968724bd04d6b2c8176822302340e68111026a00ec209926901ce28140e68111011a019c86f8107026a104c93480e709b6171493581a1097a13741bf85d30b9a3a0c0dd80bd00321e743d4814b05fa1e34afa834b0e4226141ba913d0132577c0c28fde8f1b01a403282a90475136e0e6806900ca08ec0e68111011a019c86f8107026a104c93480e709b649ac0d084bd09ba032c05e952889bb019c86f806923de016c195924f051e0c04468939689b71604b6b4415817a006404d4387817a0064253809a840709a404741cd8222023409a81cd082a104c26e87150076019c3c680e728f21dd43ce83870406435c083850911de48e21c3c1cd007601a48f4806700d2432407388cf00b651e43ba88ef23f60a140cf888109b612e4482948709424822101c0e7125e233c31c81bb0076019c14187db0eea1ddc3be879d104e1f1c3f488d50dd21c1445a88b91116206c47788f303c2518c10190e7020e582c2ed861907965722101c82705060784a3188cf00b60e1c30c85db0bb2582c101812b11c50e1eae484bf070e2202479c067217e4744083850891df032c05e949c91ab019c4799381041a0cec19c90bf002223f447785092be11e360888135082a104c26e8715125e18e420881cd00d2482c92284630506039441b88b50e0a4774374938089bb073406580bd293a1374034878d241a4abc923928b0506039cb81478d80d211849059245250e0a0c072970289bb019c87c846121f9105609a80cb017a0754088813508263a2c48443cf855a0f3a209c0cf017a507a124c24908ba117c9574249a532118494e41cd87ce032c05e81d2826b04440468135230a07348bd824909ba09cc20a84131cfa033c05e8461233e25b427c44dd817a006404e841589ba104e11a91a28493019c85a810700d245b401d805b004e00647d5807b01b6092420a8785012212148b1941703c21ddc3ac937d082604cc8ca851d086910567d580db1cc509267d580db00ce42d4034916d00765b6c1249191033e5baa124c023019605dc1a5960122e609241339162849301a48b681e50512036c9d38248839b02340338135216a041c034916d0222032c01187db05061dd49eb879d0a1246440e684151f565b6cb00817722e60d2caea4415811a044409a806922da1f6c3be87e90eee1f1c14180e5007602f400c809904c2105415844dd88c2117c8cf84a723291056034916d22c609840f0948c87d31d1c39041cd80ce42d4083806922da1f6c3ba87770f8e4df43c180e5007604cc28e81cd233e0fa48ca8417082a02447d591632c16020446a849d23390fa60138019086a121425380911f550736034916d01ca02f4013801909b2117484184350872458c24285f103c2024410094a71f5504d60468111007601a403380e307d204d43c684dd016602d40c9819521be432487c90d708ba1184b5987db21de43f43ba87770ef61dfc38a882726fa1f1c3e1884f039a39bc28e81330022042c106902f125d39be03380692192009c00c8435087242fc24285f103c213bc156820089bb044404680e3007601a40338e6f241643e4922810709ba1f6a737c111011a038c01d96b31d111e3609a811101c6023401d80670f1a5acc7378e7b21bd39be3c696b30222118409a808d01c600ec73d8067046a43f23c6c13507d20444046806721f2064c08380e3007651e426ece890eee16c49be81330a3a152209ac3e90222023407180cb017a01a403380230032061c0c08135241643e47fb914f032602640bb82610696137413791dd2446505c0f082892875137601180cb02ee0d2c03390f900d2482c9228e810fb6510c3ba928727ae5804ae99222826b02340c3811101c602f4034806700b6006422e84611ce604d486f90c91efe43bc87e809b01321284130823521ee435c740808109721f6c3ba877d11021fa40de82ae826b008c065808d022211742308e7302ee061c3c680bd00d2006409a91ef1f824804906809b013208d425091e92412020425c84dd06c646c48fd82852721137611a8274826b064c0468023022211742308e730302061c07184dd1fbe3fe411a8fd71d02510c7f69601026a3f2a46cc52f0869137e2bb84b089bb032c01181790f1a0fa4088808d025202f400c809b013215dc26e826f09be0bec7418e6f2d7a1c84b2d85c3094214a42b444df88c2117446c8e79094208d426f91e1244a02047464e7988c2117411a929c91b312f425c84df0942159494d44df846a4aaa26ec4dd1d0202f400c809b0196008c0bc85770326117407184a10aca3a2c91e929b0e4222842d984bd28860bf473c927d2e16236226ece81017a006404d80cb004605e42bb819302ee038c25681e70e423a7c73c84bd09ba12e426f92a90b86287274fc07f010248841b1944325093a060118283051e0a2491c96012425) (ReplayFast.packedGroup 6 0x1004033802501725a1c76996c32d6608d476486af1439054601284010222033c05e81510822114c27f8e5c82a302e4012962f00ce01942008111011a033c05e81511d823b34b5a8ed309f20e1c24284991d223b4402084c107fe28243c0881d08dd0546b1780670076115c22c96872206430485b80e3282e1dd43bb87830c26209c0338069219607841419463087e03347c185bf214a01f4084960a819b061c1014025880202e4088808d004a054422980cd12da079e03381e71ced03362e085d1019a032c034806703d202cc05283e1032206540cb90a721d643341ad83d10772430c17e938087c3019c0658023217206740d19095125642c20f4c45908a600ec2e085d100ce01a402d81e9216642ac85d90b9070e08d42638f73215a01ec06d8283271d07a622c84530b8201a4033805b01c607a475783e121e6431c87a8f7d098e08d42df90d5213e0a0c3ed807d26dd0f86033806900b60e1c24c8f871eea3e147c08235098e02047328f7883d3038c01d85b1030e3a220a8c0250b8217440338065080204440468e5f1d823b540a8896d07c214240f48e9087c3131c0338065017a00641c3809b0b7e3b34242849d1d7e0fec768810903021554236938b02d507a603380650802009408880b90ba2170476a8151098e3b042e585b1011a010406e818703d23b5c1f0826129b50f86032840100ce01a476281110c1e131c72f80b9019a02f476196cd1d920f8416141e980ca019c0348ec500b608d476482830f1e1e0c1018ec2804b019c2008065093e3b4c05c81110882079c48996c30e2a023411a8ec901da01a4762828308aa12ec06580bd00463b0c0f081e90e4200942e9965506ea0dec0e9817706923b0475f82fd030206449cc84451295174e200849f00ce019476980b92d8608d47648ec32df63a4413488e88a7f1e143e48200804b03340338065004a01fc03d807d1d8e3a4475f827106ba097a0f4c0ed0976019403380691d8a174c3a887490b863b0476a815103d21824b4088df11a623744eb88e083d3019403380691d8a033c066869d03d23b6224fc1110802110403380b908ae11648818715093e42dc0718401022211640338457220602e4497853f0c2708d486c453f919e1004033811108ae01a48658459011a00ec02d82830fb61dd441390c103c24e04a3186e9087e184c3828755115e043408588a4893f244c31a444180ce3974229845721e1100608887730802114c22b849f0a7e110484185c512124242220c0b902221004229845708b21dcc24f92a500d2480c046805b0882185a29fc53f0221127e20980cf017a127c27f44db8afa14da24fc08d0802233c088845908a600ec3b98107017201a402d85b10b8223bc0718909240a110426d849e92135c4c08848ef80d2016c8cc916b23360684263853d046a5c248bc44018222100429fc8ef0a9d10063b980b90222019429f892f0e2a100448785c10a7a3cf42288f508a7f1dcc088808d025201a4381891f121e5a542a6853d0a7e15e429b87050d9a1b44456863725a219ec393868f12691dce3b981112d2a1954b4749058a0e147a47ec85310f616ea479c3ed116d1dce3b985b10a9e1dcc2d8811111df5c4cb60477381720444013801912321dcc38785452d3e5a523b9c9190a9a1dcc215968e8ee704440348027003210d421b8545121e5a54497853d0a7e18c4b46867b0df624d43b9872691c701044b343eb8e4207761f581dc8c6b174c0f3863491b31dac38548d58b82229e2a985a68f9715940bc4759832603a43c8450980fa01ec03f80cb00ca008c2848e931d320d740bb450980fa020405e8065003216fc04d849d1dc9137636d9654893f064c083849f0f421f040e381871fea08d47ea44db81c60e1ca1c849f91a2422495344418326038c08387db05061dd43bc879d104e228c22284412abd10f628d86d687db21fc2dd42078d9a1b5419a40b980ca02e40338ecb02225c4c10380b900ca0fb47928f270b8a5ad2103c0b900ca0fb47928111097602340338ecb020e01a478580cd019602f402d8eef119e064c07596b31232127c3d08509114e053478e82fd087a14f479382070f261f0c0e581c7078a06041e095391dbd081e467806500ce3b2c08380691e16016c103875d008e3c0224fc06500ce3b2c0c980691e16016c01187c1276a071c147828903023c744de8f1487db033c05e84ff00ca019c05c8ecb0222243c29e85c11e4d04d62e884f8817304d407280db0222115c22980b9246248ac1c38fd2817304d407180db0222114c06780bd07da13ec27f849f094e02e224fc5d11f490fb608884572dca04d406d8fe3039a038c9208e85019a02f41f682c304e6526c0ee44158f9608020e6c027003212ac46c4135811a00ec09a947882930ffc23741358eea1e743bb811108ae02340348067039a052426d90e123e6041c284925309ba04d42e288d124e504d6046811108ae019c870810703ce4df43c1803b0196009c0118019093e10d420a851d0a5e3f8c4f08134893f032c0118485093e12847f18091030a04d60ee914107be04d226ec08d0222115c03390e1020e01a48f98775007649c404083ff2c16471a26dc1cd082605260a4808d00ce233c3ba879d0eee044422b803b00d2016c8c490e123e6229c0c98107029a10f422084db0eb10526046806703ce))) (q (ReplayFast.packedGroup 6 0x4aae30a9680a553134c2d649018032240294dd20506cd4a1637186e90dca33da91cc15906553e0ea0085831f05489626984d5216d488e1b4836b010e4812905c085010e0daa904c0c30b4d481616e82df0069259e4b391d0a40712cc07a84fea403197c36b51e982664dfc0e351d18e960e7c3a051b18b0e5054b6951998dfe08842ef86550c5d45e628186bf22f14646b5087289da7177c76943878b0e0e1a8bcd3510a6d0f360dd83cca2d7195c38b51538cae590a8a7c2d7075e0da28a6c2d7075e0d9a8a3c659263542de3a390b6a25b0c8c1b7503b8b0a40ea891c38927d14466114863097e710b425a4bef97e62fc49608beea20313842da4e0f8b1a383a87fc6d306cd43ee2f28602a1ef03a4b6650f38db20b5c37c86d69837142c60d476b8ed61c1a875c3c106cd43a698e93eea1cf1c7c25a4ebd883a3af286ec1c30fdd41fe0bc907f06d5436629e8f6ca1af588429250d5911e20ba866c5870e4d432e37c833d065943260b983b30ad61b343a04887910e22b2863c2c70de61d92861c37f26b1430610e832aa17f1bfc1984ed58a0a3b5499e50b9867e1c5a85bc6f50e7942d616382e6a167102cb3250ad86e252e2855c37105ae0e641b450a7825e3b62852c2a904e93b66b118ed88fdf0e243f7509f8f76206c0e1837526120d9c0b0837f2ace0f3404582a904f1424628c81750ad5259e3678966a1170ebc37e8740a1134d3c2915083a86e233283fc17929d924264848740a0e70b5c1d68366a0e34c241b381af02f14176abb95751225416e0979338a0a3070c57e504da5da08fa758c3791d61412635183c8a08f4d6c385492b811200d409d892aa087034c1e0503b8b0e381a817c33b065540461bc94b8a01f14dc804c1170275401606f96f8a007070c27385ba9fdb0e04a9f4fd58e8e3a7a7e0c3892a7d3e1e6de8e570c7e39427c2c1af077d3e0e43295909f0300c401081409eff1b64af14f7d8dde0e243944f75875e3dd27bcc74b0e793dd637e87449ee74cfca614f1b87064fbc99794c29e231bec31b4ea78c823b1475388c69e1f10443024f0d8cfa19041de4f05865e3bb60d6811d02f13b663848ed7915e1fb44298e889dab587c29047ef8fde4cf2769c6550c013b4620885229d9b194c2ef8ec29d93196430348db8ca6236a763c7151ddd3b16375867d0e4d3b0e37b862c9d8348c48bb85b324653afe0978a4e9d7b141cab193330a3d38462c68e10947304bc51c4eb981da50c2280c5bb0a021c2a75ac5870706070cae14eb1857609f247ec12f038623f49ab4eaf828e150a755c6550c05283650692ca9d5310bc3024ea791624fba752c67d2bfd3a8e0d280d69d434c9c99e41898386062274fc6f50e81050e08b81429d2719bc57641d9834a0762748c2bd04f93a361c793e31d174fec3944e89a69e148262cc6e30dd23162742c0e7293d3a0e37793689d030374a6d4e7d83364f62066c0e9019939ee06e88e293fb1bac4fe4e7981ce5a12186c0e7061939de0d0954e9ce71324a9947d981be1f62737c4bf27a916ae26c85aa924b010c49249ff88b227fa732c19d2cd9398e2bb964e9b6f18f46db4e6181c2530272fc2992bf939760d5960e9c97142cad848c381d6230a45fc0e9117d22f626088bc91670a3445948ab80c622aa454c0391151080e25c820282a306c40a84db983621f2a046c0f3011928260208a089b6315ecb0b4a1d834e0562502c1b328912786072960493af0e249a349bd836e52424c2c0f50135226e06d889a92cf0dc498948dd8e9623724a5c37b2c7d24d63a39336925f0a7496e492b880a14da48fc9131365246630a8634922701f403f956c921f135c15080d692131b3c1b348ef85760fd23b7c76f259d237e32c88de91d30b5c19648e18cae4c6a46fc347263523761d2966e91a7550410848cf8da618ca3edc0e50c691dce36a83308eaf03d404f473384c6500a31ad5410ead185e0f296628c271d243a045d38de21b9c3768e588b7f1924321864d1c9516ae22b82488a1318ec32486471b7112a66da95ef1b61079e01c81e6894b0784147820c893f03bca9d4441963a2c9c20e8b1e882714442b54401836205121f5c6d728660f862f58034870f1b8c98f872684070ff4243846c83d30f0c1e0837106d9079e06d948883bb012c22d85f9084107361df95150771054626985650b5504461bd9692819f17b423d86648197095c13a40b98cfa1ca446387f911120c1c35e861a811b09bc02dc0550131009e02892ec804b1854b3d401980ce019420080b9022200940a8805b0032397c760841303ba110476996c31d724be200cc067019e02f4013801908a6115c0f3808d09f2110485b843503ba3ae2046c0cf017a13fc2298457011a079c03383eb216d023606580bd00ce02340ea90b6811b019c20984a52165016e0a8802500ce100405c8111011a01a40f4803b08ae1164101848500b65a1c86591031f0608d45048e6121b1016e101805b039a12a4220405b819e02f427f848508a6079c071845908ae019c06780cb00d2016c22090cb2206128411a872121fe436404084c107fe0a0c3ed8775103a22042368195032e154c87491010e6616aa101c0e308b2115c01d8067019e02f40348027003213e422090cb220610dc2f88235218243640f094170eee1e0c3e380cd040252ac7c141e980ca) (q (ReplayFast.packedGroup 6 0x1ba3b7c76f262d590625c84ecaa130d14b2082f30e36542430156418da6180a755c37305f1224e449872a975b134c2414ba98b1e05ac3d5886e974f19f4320962896b715f425a4b5189fe11dc2594b3187460fba464c88b11912c965ad8b252e420d1c32c96410d96180a592cb3117562d6c5a88673164a2e7e15d80ca96635c7c5d39723175a2cc41de8b9f17552cc6b8f8ba716b62eac5cf8b310ce60de45924b9f8cfa2ea45a1c5e11d552cc65ad971f174e5c74457838f16865c9c5988bab05922eb419d837f115a4b4442988012da616043398b2505763ac43e88275048e0d540b0867116f61784302959f082212845c5856d120a2e7ab93c377066d5c962408568ae472eb45d5864d16d95c765d5971d0ce62c92b8ed71d2e432e9cb8fc66f17555c7615d837904ea5c6c5d693ef0c72180c2ef8ba90c822eaab8dd3a7068e1964b5c92c304790cde19b9506a66f160499b83caae33155488f57178c2a183493647db85061f6a996c6ef265a4d1a9cfc1a5010a03fc9cf545981da51623b0c3fd00961d829c6c1a9271950b602e942cae2700ec084818101c605acb04806e83bb121c0ee545f81f601940db945eae1b021c14e80d6ae1713041ff8446ae1304240c8816a83e7097c0f98664ae0f04746dc4757893a032c3ab43df87be0f5439054b7834252daa9cc0fb0b8254e2b81c0f5099a127404d802109055c062f08666adf75bec40a44138aea104a419c853106542ee38a90baadff179cab9454385ae0cc2287c1070a1e150a9d8c4c903c24ec2b7ec7030a9d5bee40096e8adf31c0c2a556f588fa5562b79c16728015bc6097933cadd30b241a853d181c607149e8806eadcf114c95256e5825e1492b6fd1ef2daf14f48fa56d58da61b2c19856cd85921d92b64c5750e415b1629e8e78ad870b341c08306ad831b7436b852b05f155be1ba956ead7f55cc12b90fe819b010406640cb86ea032a492c0df12493a7e3a38e9ea00b018c802420f8506083a9cec06127394e5e02f9396a68b06449a25545832a5512b5ac05f2de54ec630a93b100495ace0c995b0a7db117401f806e8fa71f4c3bd9479000a518a73cce7908ae4bfc451801300064fb2b58c07d2d910ade15f82b701ad5a1e3a485732d0d5ab602b931502793a7e37a873d054e3a7ab55c37b05e51a6e37d869b0e7d5a96097930aad430dec390569f80ae10d2b4ec59f0ba95a6e07f93e0ad2b0744b46557daafa1c1ab49c4750ad156ee3a495baad1f0a6cafc568d87520e9c06b56878b321752b42c585268d59ee333892f0c6d59b604180890965599604280890add598e18b86d6acb71b343678126ac9f10ac300563f8dfe0884319563781de0272b17d5c10add588630386030bc610d2b0fc2270669585e36986cb065d583e10c81f4ac131eac3bb56058c561b5a540c383150157fe0db83bea93f1bfc3194d8780ae050267dccfb1b0d174e2e9949eabfb0c7436b55f5a3963f9c133921cabe3136495d55ef8852144c29b55e384c6530a908c085010e0db28d9d2112c6e46caae0c0892b812f361c483831799577e3668632abaf0a5414d8666abab0a5412f44fd817e13f2ae9c1ad02b157269148fdb04d24702730c0451cc1570e0d792d6ab83101401a400983360022407c68b1022203aad8c1070299102e2058482ab4f0cc4a92832ca88702fca2152a9a55215baac9c6ef2b4d352629e96c899f735241c08cfaab230e0c1e55241a4823bba660c6ff2a761b5a657ccaf198132861c18ca0aaeb00ec03755678662557e09086d6aa9f030405f83beaa8311542308f20aa7b0b4c16a8034aa770b64a9d544580aa5112a9dc2db006954e626784f88e131b8c3844d0d854a0892660cd0d071e3302a9bc4e10b7554ceb2582f905a600d2a94c50b0b1a4d52745c6d5065934d61c18e8b06a532961c18389194933a667492c51a69549e53a858d14e5545627192baaa1b0e0c1a74aa187022a829bbd37715e6163457454f795f653b62c18af099ff1c0436b4cb399fe0e3c6594caf87120e0c65754db99ae34ac9628d66a9a71fe44634d039a06163468054c98df252caa60c11902361b5aa59c2db065952be0d483be9ee74f9c1c18f72a9570b241638ca69cfb079473e54a787063a92a4fc6e51c410e7639b86d687370e6c1ce549d8c8e0e241de549b8dc61ba467c5491852a08eaa46c65b047d522606080bf0781521e976823a9cab18fc72a41478dda051aa36d2850e09516e1c483c8a8930d0c1f94727ad221ca22acc6ed0b1a142c2ac8726a887030c2d74c1b8a0e306a2f4c4f509e6035a1f0c5e907c1051e42e92d10a1616342a1872b028e5ab2a1dc4250a6d50e69fb84eaa86f03b4354828726e1148eb0f8522a7f71bb4285858d0ab21caa6e3cdc70b1a37629ecc7471d3e4da42d353d5ab821caa9d3c34722a54e2e2c285871c154dfea57823aa6ef16142c38ae6a6df0a8449a53698e8e24d426b8e9ea6c7134c2d3451b8066146a9adc05302814b5606185ac8e134b543844ed18a0e0be430281291da14d66090815aa6a31bec39f44fd81a613f29a7c58315d94cfeac99316a673161c762533786fe3f5221dc36d08760da2999c6eb1b414c7e32c9650a63b13642c085b4a627007c0198434a5f3109c3025037a50a40dc38252dd8dde1ca205cc6ef01714b3e16386e9060d) (ReplayFast.packedGroup 6 0x2f6e1c4838319512f3e65e8389070632aa5e6caa1179e2f741c78bfc95432f345ed838117d12a4e5408aa1156d2a065408a92995f32bc67d4cb999720e3c6824a8386ea2a0abfbc675182d3afe75f8ae4afeb0df43904a5194b628d40978a50a0f757ac83d5087afea421c2458f6aafeb12442438f68afe70a14a1657f187f6572ab09c0db2c2559062439640a7ef4fdc27657ef8f225ad4984c013088d2a0e98481af06cd2a065408a829d7f3afc53f57ed8dae0d7c3354ca787060e2465357eb824605daa14c0fb2a21359e5238d2b8cea28f2650c3891941335e66b8d2b0702359a698cd3119be0e046b653338dda4cca0b4c10f0f0a1e043c387a10f521f0c420942902d15fa622b844f1e7d5f9e3018432a65f4b2c99792c4afcb15f4215966cadb741a4820905920aa03b49d14fa99f52275ab15c90d0052006c09e53358112020c25852118106021c38d827aa07f099c132903ea20b0dc49085029a66a1572336c089010e19b280fc6cf0da618b2124c63908b2092280ad62b20293e7e7cf9105030a40a27d0c0c9018a24342a285a68eb713043ad4eff810e021416b93089d3706147d04e97adb6407a4e9c9d31dfe3a5c1318e9a9dff09941338efe939f58d44e748cf8d9e233abf1c0bb00364bb2bf0cf590bf23d92befc5ad0ae615babcad4e3018e032434e8089010e19a2ad9c7b1108611caab5c089010e19aaa29c183038d3e9e29984389e27020c04388ed06f23e9a77ec3792ad5289e043808506e656ca455c8ab28a639924e9ce991dfa09a478949d18df6179cbca49cfa9c6274451389cf0c76274a513c63f0c86289a517d4e50cd1274651189d10c9228ba3b3c57d08561d9cacf50bba17642baba6c0310a2e5564ba6856896bf2d845b28ea516bd5f761ba826f05320db40d780d6afb711d42cb856885bf1784018825705be55cca6a930909aa05d424157d984ae0dd4065827b2faf03cc04d472786f609d2165c3830e4e5642095c2cb02560ba2beac4d529695f4ea02889a94d71604aca4a3794d62a1c0978a36afa31b6436e854caf9f1594979414f820e053a9e2c6e9278a42d2be6cb0b2f9719bc58a57c98cde2baaa2ad4552e155f1e3378b12aeab127407a9754af8b19bc6fc57c38cde5972be0c66f14f52ebe3378ae0964b2c945d757bf8506518abdec4a72aad2c9e594866f164d431e2ec90c6af77089411d57b9833e56c2bdbcdf90cde37d29f6c0e727d93a162448e84af6b1ba4abe57b382be00bc11254f794e629040978adaa6ef4ddca7b8b02af631bfc19a57af8bce199abd6d6192d1e2372bd5c57d29715ea68fb90e50602495abd3c1a510555e961a3956aaf47179cbd0c68f0ccd42961c092c50792091c852462fa74e1d1c32b90b90df6179c347978d0c5e199c39f821f06b253c2bcfc3b702b15e76a608034af370cb419881b32ace0562bccc74b06f20e94ab55797873e0fc2200d559080215a2bcac68f0c5952ee00f94baaf270394a0b579195fa19bc580578f81ee0752b47c4d72d1d5e3634790b6a1731be485c578b869208f2317c6fb0d1e18ba419c46310662412767c05d1d9d5e265fe8bf71d4a2fe2767c05f00c63b3a0e4c5b303915e1e02e80e505021e4aa07c3c7050a503aa0dd41b282d5b2636e96c8af0b42dca758934af07061c02080dd011e19e450448e3830e16c402097830b62061c02080dd2f0a065c47186791d015e169b381870a8a29328f4c107032647a2bc1c1951d02037433c88e2af0315cc0bc567987fa11bcb3c8420ac6f0134b1b5329a62e1414994577d871e0b341a7436b84ae0dac1b386d3024640e66dc866aa04f5df481390388237045c08d856aaa0f0ce4a83577f810e0a84b4d577d830e40e2745c18703023e2a6c0c6cd1d153426307972e997b3604684838f197924662648918aef7036c0374813a58a0e04409510f8e965a343a04fa9ad2259227c9cf93030a06047d44f939f26061c887501fa03e3d9a80bd0171eb55de6a68869ca05740740c19030a03f40cc0c1901ea02f405c0c1902aa0733e940c08f8ea04f06148854a2ba0723dbc0c19026932b061c0c2911492f328ac4bc81fb132914fe02182690a7e2492bbbc03d00dd5dd60e487e78f861f9abb9c02f02755dc63398a4aaedf00b421b414d821e0532bb6c10f02d55dae34982590ccd5da6b08825eaecf134c2b29670aecb06bc1b1952caec7423c22b9084aec3134cb38575f8072399abaec3ff0aaa11cabadd0930a7a4212bacc55302f15d5eb089324a837506c1575755899a13ea9c3c285270d235e46b81caa13b065484e4c038ce619bc6015753817e034c27d57518242057aba7c1772e830074ba04351859a0d42ba6c1b102ed5d2e0da815c9f1b01fc03e8f8cae931eac3df57478d525d1622a8ac2a747078c13193a2ae873d7c7ac943d1eb95d060188436ae7f00cc01882e128655cf60f98668a7f3064c9fc814aae77126427d4825904a1e2a5b8cb710c922ee2b9cc5df0ca6180aae9c11d2ba54c460279310ae6f013c0a0573582ba056c05f9733803a4bb2b98c60d2cfa1f5c4488650ae5f5584224972d801e5cae00a9406ae53161cb91caa903862902b90cab71606070c527571f899612fc2da468d89961a32185c05f00c20c2ab8ec077047514363d0875d0a1a56c2b69c5730b3215aab57c0e52d5e))))) (q (q (q (ReplayFast.packedGroup 6 0xa140718f59007a506c1318f5d25863d9c30486612aa63da2c0cce8f01c63d8cbf98f5f0d4e22fc3f298158ef2604ea0b8f58afe7089c7b0577f8d4e0acabbbc8d11ecd5cc6073942c80270a347b882811ebe004cbbb566b88b202dc053827f00d2273c1ff966b0c124b0c1128f5d005e3d64140803d1ebe01bc3ba8763088e5aa47a9853d2eee4bdc7b656a98366057ab35c0a72aa6572e01e8f5891a70a141498f5f1ee2040426894469123116430788d2905f03f4a33482d89720ff4237464f9eca0fecae54215845208c47af97471edd0846008804b845a3d82008cf6700963db4a418f650c9e3d6c67d8f6f139e03dc032860f08a20fec2638449105e4ecc9bc884b27723d7415080111ea6069ca33969b09aa3dac7b497fd1ebe03b4358964080233d6c67d8f6f0c1e520c7b2845107f6012c7b684c7089220bc9bc93b91eba20b497f864f00220c047b08f63046606a47ac82151ebd00461088011296d193ea418f712d523d9467d8f6f1eb618347ac97e12cd659f422d87d71ed622442e896fd0c9d5aa667d8f6f0d4e5ffab35cf592fc25cc2986c2351ec10856150808701ee0194bbf8f6b02ae035a006c19f00be0c0400693b5279a4f4c0088214801b002c00696a885631aa4076827f05460a7c7ad8f5d1eb24ee498682b0abd708543d1966a9d731aa475c430d9ea60c8c7b1401380fe3d9c03186271ede036406180bf018202ec0098e8f01f603dcc058f6b1eae3d7c25d86b10502098caf5937080273d9c3138f6f01b200f422c806f0eea4f5c00995cd1ebd004e0808f6b2fe603f47ab81011ed6036406180bf0f3a1d8c01e860900fe39ac7b38457061a2274c0080130ef61f0cc0980b305160a347b18f710c5218acc0a8f530a7a052c7b682fd0e7626f42d683c5302f16c40e558158646057caafc11f2abd604e02e939111023d4c0c881951eaa3d8c19195c6aeef04047b597f31ece03f47ab80f91d1e064c03f805d02023dac06c84571cf214f4bbb8f6d0eea1de44409803051a3d8ca638f70b0230f5c4de580f8ec65c149618f670c12189c22584591edd4b7e25e92deb01b06dc39d86612fbe16baa7cd4f91ec1602e03280f901ad602622b85c11ed5601e1a58176b00b06541428880b00701fc14593b4afe712ec7b3544d85060a247af944d1eb95ece268873b0b8216b2b83cf6106323d4a025d4831eca17147b380f725ce3dac7ac804b03b957ae0c7819303223d4c7aa9589823a0562a2fc45503bb33ec7b7415783c20a0c25d806301da030c26b84d51eda3da404081571eae065c2d98881108e077422780271ec9077625d84eb004e57aa0abc0810976018cbba81dd105e4ecc9bc93b5041a06840ce82fd1ea6055c7aa41dd87fe0774224860f1edd1626bba80631ebe03b401e806f0eea209c2c48f5b05060784a6f820d1ee20bf426b84d51eda3da4b038d07834206746838f528b135dd47af80ed007a01bc3bf884f0eea1d8c25b85890c1239cc7b884d709aa3db47b480812e1614f47a997b32ba60c8c7aa8f6303365fca9bdc2631eb9162625b80ed286a3da426a8f710d52162427850d981ee57a47479775007a600286ac03d2aa5223e0af8f528ca3131ca2f8f6c83bb0ffc260970b089207747b8861504623d6a0eec1dd111e3d4c0d38650911f03dc29e86a5a8ee3db2328c0f702b2574c0ae8863003a3d5417e829b054e0a8415292e11ebe3d8c7ae8f5b1ed603b40f2937a83bb034c26b8f6d0a7a3d4c0ac801d25dd012e1fd97750976273c35297fd0bf23d7c07686b121aa183c7ad82a50096111c32884d51ed25904ac481dc8ca303dc032946701ae3d4c0d590d8809717e402583fb105220840ee8f6910621dfc417888f2eea600474786a52ffa13547af86b12e0e1942c00c0e700dd5c1e3058f710c1e3d6c152806910621dfc9d989cf0976018c07695492e0e3a3c07b80d7031e06a49da82851ec5435686a84488d4b520c7b283fb1ee21a94ae557ff9ebe5ff61198f60aff703b435884f0aff3183ca31577588ae113c74794831ec95c1e0408f6900fe3d74ba3883b8cc23dc2158c26305611a2e18c8f608b13115c264889d286a112c3458f690b1220ec7b655cb8c163d94bf084512b96435686a8650ae0b0c4c7b0401580c21e5ca038843002a11cab19c07f2e09567600a8024a9bf03b414884571231517e26084bb1ed23dac044945ea86f1cec72e4895a98e3d8c0cd819f1eaa5c1c7a9483b8976537c44a883b2766211c2249459002a0fec24294371ec9537e14386a909761a22a1bc2870d5212ecbb085651eaa066c0cc8f631ea650dc7ad86150d12537ca3154378646350a345c3ff1ed20fec7b28013000e003c14386a901da12ec03187970f261e54a18884f10221ebc3ef848509e216c4344868b0c2a1c8c7ad959d1eda5d840a885531eaa05b47ac834b2b9a3d744978261286d567607686a9050e230c7ab9483285a3a3a739cf5f2b3a3dbc22b828701da3d6401e806f0eea20ec739559d850e03b422b89191eb6409e1178f609a87063c0ae4d07ab8e3d52682c0251ecd33ee11c8f6099ef18541fd84c9089932f6ace96e88c4b500c1e381952ee9188631286209977294433b965c9957409cb194bdd979a2f7433b8be8995332f46a1838119ed2fa66798d7d070234fa5eec67717b72f6c65d838f1a0d) (q (ReplayFast.packedGroup 6 0x225c3cb884307fe01840088e6b08e6154cba286d70cbe39f2ba2c7350b5d559e0e08303023a3d5403e911903361a2c7ad8061023e048444b879710863db4ba28f690aaa559aba2cf552e5701843308e7d9cfa3d7244bd8211cd63d9c44b84c11ed1225e34e865d0d1b1cd436b4303804600a400880d90efa035c2688f6a838304747aa819b0d163d6c88c8105004600a40088f71060603643be80d71ed6133c7b38f6d0c2a1c940e088970d1907063be8f6b099e3db42668f690aaa02a43d7887302d616442d881c126063d5a181c3031ee15bbeb95844c860704747aa807d2232066c3458f5b00c2234c3ca887506063db4b7786151ecd5bbe39291190d190c0e4698f672e961a2c7ad8615023a3d5403e911903360c0a345c68b24011d7e26482151d1e39cc22b822b0ebe182c7b7545fabf239ca900c01102b944660178e6b04fe4804a2f8f7122320894b778f53023e048431456ef805209fc011801128be3dc401792012232089434880d70c4e3dbc3478f67020a5bbcba29823802223447b685ad0b8a1704bf98102ae8b08a407d8f5f1ed61ac4ba256ef805209fc011801128be3dc401792012232089434880d70c4e3dbc34786091ece02dc0538031003a1e9c97f88310ef6581422a844908960ffc1fd8f6d1ed23d942d785630aca5bd4b778436ac0b3dac07d8e8f08b201ca88cd2012fe63d7c1429822a1ab3d9c1128609223208ac7ac8e8f21aa3dbaa2fd201050e6062732ce651ed14c060a993012e154fe622b945f1d1d18a63149604a4033d6c1448f5d051e3d8c900836327f20a447b88011304a3db4c13c73b301a14642d758259eb60a247ae82911ee219847b4828f1ec648041b18f55069602dc08285551cca1ec4ad9c8432acf11cc1ff8f66a4033d6c1418f5f002200a413f93f930163a3c1478f630046397c7ab80d7289a3dac1448f5d05223dc405b80a7005e39ac99282bf0772562c16d873b24023db40908f532d8a3d9a9fcc0231eb651347b582891eba0a0c7af828f1ec60a447b880a704fe04140088e6b09ae3db4c1295b307864e341df82fd05b63d5c1e283d70cbe16ccab3832727f23d4aad9c2911ee213547b48f6707fe135c7b682891eba0a3c7b180b7020a0d2c1b18f550aaa56cc732582585221a547b8544d85223dc400884d12899480639b9200b02b1cf43658664a5bf065c96f5463a8c6209c3ba9416abd70a4429e86152bd5234e2648f6690171c8c7ab819305fa036405d8f5f002201ac0818f6106263d8c46983c7072a605440557fd833e017c3be877500162204147828530323d6abf0c609113a3d9aafec2db024257f2b97c29b27c1446611b9118ad635ad422355dba6f2185aa01c6ab118522fe42784ea8efb039c075877c8f1b13ac2748848802300447b3439180fe0204bbf8f5c80230e447ad80111ea606cc7b1828f0f1a3dac0d38f5701d622fc7478457097618d430a8f710f1a3dac0088f53034e3d5c07584bb035a3d5403e818f07223d6c03081b31ec60a3c4408847036a3db42d988bf1d1e115c27584850f2621cc06980d10c121a7439185910aa615547b4942d2ce200fc7b248bf87223d6c030878d1ed600447a981a71eae03ac25d81ad1eaa01f40c781b31ec60a3c9da93d3117e0bf4b9a41dd889e5382008c78d1ed612ec1c88f5b031e00447ab80eb03ba14f47b681b703623d8c7aa95db051e0c0403e9396917f0e44a178f5a83bb1e347b580111eae03ac25d81dd1ec606bc7aa96b107223d6c1418f5f0f1a3dac0088f57097603ac73c940283bb1e347b580111eae12ec0758e791d1e0e447ad828f001a183c0ee40118f1a3dac25d83911eb600440d281ab03523a3c7aa8f6d1ec6039c29e88ba8f1b22fc7af878d28075ff474748bf81a602fc27f97530af60e447ad8283117e3dbc3c68e8f28ca4bb4bf08607006e3d640f093a928c61f3c3e3820104c63d7425986611ee218c43538e48a753183c7b348bf8f1a1f8667d8e8e8f1b3d9c3c68f63035e06a47ab80e3036e3db40d98f532bb6234497f877b30251e369d48f53034e3d5c07181ad1eaa01f40da8f6d07223d6c147878d1ede01840c78f611ece131c44087e1046a3d7ca018673117d4ea61c88f5b06020a3cb9793a91eae038cbc9d3811eb15cbe3d2937907223d6c180942f894a3d623c6c78d01c650bc7ab478daf260e447ad818f1ece183c22c972f051e3d8c3c6938300e55e4e054979330433db4c0dc4c71ecd5e4e1c88f5b031e06d40db8f532dd63d8abbfc6611ed15dde27f8f6aac0f126427e4391b0320e4441dc0e901ca1df67ab82111d1d0e46c0d818f1ec208b41178e8f1ede3d6402e979330421df47b687e9304a3d8c14296071ed20e447a981a71eae0f1c399977f10763d721c8cf61045a60941178f6f30423db4c0d879d07223d5c0d295db2eed6096c0d879d1ece1e360c781b3035e06dc7a995db0f1a3db2c0dc7752f26606abbfc2872efd5e4ec128f6f04563d7cbc98f58b04b6064072807308b23d9a9d4c1a7034a4ea47a95823ae0a3d8ac10c1b5036e06ac7a983911ead607e1178f5ab03b15e429b444b8a7a112ac0dc04b1d1d6066bf98f5eae87409c7b74391afe60e429d4c8411ea90e46c0c8f711d1e038c7b1818f1ebe0f1caa982fd275220343f4839128060d2c130892f2e85554e7478f63078e) (ReplayFast.packedGroup 6 0x1cec406c66103d30f0c90281e888e73d7c34582b31eb63d9c00a8f53004600a400881c11ec611cc25b84bb0ca2035caf48e8f11423d5a239cf5f03823d8c41d87e91ee200547a9819900fa3d9c88c8105279a14f41cad4c71ed90706345883b0fd23dc41598f5b002a3d4c0cc807d1ece017c88c802300520044455878f0f2a22ec9ba883d101a14f47ae8f6d0382035c3308f6907fe11cc2a994430b4e1c8c2e28395078e3d5a455cf67002a3d4c0118029002212dc25d80d71ed603ecaf48e8f200e3d5a345c83b0fd23dc41598f5b002a3d4c0cc8f672232041400882a705423d8c7ae8301069a1a2c9ba816d098e12ec2a98f6d1ed61a5c2e093de8fd30acc7ad80151ea606647b391190c2a13243f488ab1ebe20ec73b830124023d8a455c7e901aa3d9c1598f5b002a3d4c0cc810500220a5414c8f5d1ec607941a683012bd622cc73b8f6d0f9e1df43d58f6b11aa05b23f4cf6705663d6c30a80151ea60414011802900221fa49bc80d90efa20ec3af80d71ed63d7c18084cf099a3d8c7b08f6d1ed20f5ca5488aa800b00149c75379802a3d4c1598f5b1ece13240cc911900fa017c3ca93790c2a59f47ac4e779ece132400a8f530332446403e82b31eb618549cc47e99ece13241598f5b0c2a00547a9819900fa446417e93990ebf3d9c00a8f53020a008c014801101b21df406b8f6b099e13347b68e771ed10ace7b380151ea604140118029005e0044159875f01b21df441d8f6b1ebe0a5ca23972f28c208942668f711eda0bf41158f691ede182c73b475f82c20acc3af80151ea6066403e8f6722321fa47b88f61045e08b47b78e8f0c16509280fc4cf0b82169a3f4c07d002a3d4c0cc911900be0584159875f0f264bfc082802f054a089417e814a8ebf3d9c00a8f53004600a40178011096e132426384bb1ee23db47b582a52d36518411280d705b603ec0938e8f0a32202ca21444b8e76510a159c161002a0acc813901e85670acc7b5816127460a8ca4280151ea6066403e8f6700be446408280230052004431384d11ede035cb0280fb0eea1e7444084c730461cec7b642b384425fcc7af816127460a8ca428609002a3d4c0cc807d1ece017c88c84bb0ebe1e543cb8f710fd220c43138f6f08aa1ac422582b31eda0f144de5485802a20ec1818f5f0456407a9d1d3a32e854dd67b380151ea601f40cc810522324f3429e8f6d00be1e54406834d290a55141e293751ead4e8e0b08f67002a3d4c0118029002218e480f82a506064e8c25b84bb01ae3dacaf49605020203ec7ab87751ebe1e7442082fd2aa54e8e00a81610c72407c15283030c1200547a9819900fa3d9c88c8f61045a5094747501facb6407c31686d1024d480614c829f1ebe3d7441d96328097012c7ad4d05802a3d4c0118029002253ac0808f63288e0c047ad48d3a2324b0c7ae807f28591e8e3d18616912f5fcc7ad468b8f5a4f4c0f284718602083200ac01508e23dc41528f5b0d160a847ae944f05fa4802345c01508e23dc41528f5b023a3d541538f6305423d741a681e522325462238c68b0f9e00542388f5f052e3d6c14a8f5d03ca3412345c11d1eaa00542388f5f05323d8c14a8f5d069a0a5c7ad81e52232544a238c4711eb604747aa801505463d8c14e8f5d069a0304008868b078a0f1c0e98f568d1720ec9d18f5888e3234c41d8471023a3d5403e911900223d9c30a939905fa0572238c01501aa030408e8f552232008c01480a5033a06440cd8f6d1eae3d8c97b82111cbe0a8c7b88e8f1ebe3d6c7b3891929be6024bbb40159ece225c7b880290046004423880d701b200547b1868b1eb604747aa91190c2a1324ab38f570322546aab3c0d9042257a473ed77512323a3a44bce7d08e21a747358011023a047c09080151ec6225c7b486092ace3d9a44bc65d0cc2225c36b55678052008c008847101ae036400a8f630d163d6c08e8f5522321304a8d81911eae0844af497750c6a3a3aa8dc07d27320bf4a514e7d8052008c008847101ae036400a8f630d163d6c030811d1eaa01f4090811f223239ac39b873b0dae3db40ce865d1ed2130c2aa95b30f2d225e39b832703d111c623880151ec61a2c08e812100221df41818f6b099e13342b888971d1e03940718f5f1eae0f6c9d548979eaa1df47b584cd1ed2133c7b685551ee208447ab80e91ebe225c11b8630912f3d6c7b3861515ed11c600a8f6308e23d8418a8d4288e312dc3458f5b00c204747aa807d223200743ca93b50f2e4de49d9884303823dc423884cd1ece3dac30a959d0186227444b4471823a3d5403e9119096e1a2c7ad80610f2e210c0e08470912f4bb474744719ed23dc425b807d223201843cb8843276a4ecc3ca88752b2e11c42aa8f6d099e3d9c7b5861507fe1a2422484e308dd11c625b8031003a11cc23883fd090a10dc7b241c1896e135c26a8f671eda5d747b440158d163d6c030811d1eaa01f488c819b03820c0c00a84b709ae13543cb8f671eda3da4421975c802b0704181811d1eaa066c3458f5b00fa048408f9119002239ac44b86091ece546c7ae8e7d0cc23db47b484c70aaa0052a8dd11903ca546a73ec65f0cc21a3c36b97df2e89225e0e08303023a3d543458f5b0242047c44b8e7d2e563da273ec1c12ace3d9c181811d1eaa01f488c819b0d163d6c030811f0242))) (q (ReplayFast.packedGroup 6 0x76c7ad81e91eda05b47aa80230052084c0c9819f1eae3d8c10885c50d163a3c7b881d92aa23daca6f8f5f2bf20f6cb3b41d98b8a030406a8e5d074e0762109c1db1eb63d9c1098f63042a0a6414f82a71ebe3d747b8807f03ca4aaa10ac595072208547b84595802a3d4c0ed8f5b1ece017c88c93b50ef216540ed8f5b2232501c0f08f588b2b183c222807307af1f847b74213802a3d4c0ed8f5b00be446418082131ee20e449da93d3285d084e10981db1eb63d9c88c8615273208567b381db1eb6185433d81e91eda05b47aa80230052004403f8081124e3d747b484d30aca035ca2186631e21084e0ed8f5b03d23db40b68f551ece004406a821300fe02047ae8f69054215947b885af0cc6185478889268427076c7ad80151ea6017c88c93b527a6084c7b882a1289e3d72109cf672232185410941db83d23db40ed829d1eba01fc88c82971ebe20ec00a8f5300be0a8c7b1819f0f2e210c1e888810f7a035400882151eae0f1c0cf98170b4d0f460b68f551ece154c2b288bd1ed108560ed80c103d21a920edc3d103d23db4159816d1eaa049409180151ea64464082802f1cd6076c74782111eae064c10a8f710c520e4411282fd272d085610a8f6683b73d9c00a8f5307a207a47b682b302da3d5488c8105005e16541eb8193033e3d5c7b185c50ca23da43458f710e62030c0ed85a502ea4e3473941db83d23db42e2816d1eaa0494091802f002239ac39c86d70c46089446e81da8c473dc47b383d103d23db4159802f0c463dbcb82974721aa3d7a398cf670d163dc4011802928bd1a2e26b94368ca3134cbe745959ece115c0f48f6d02da3d540188011010200047b4806f09a61594241877f0b4e121442785b109d50f5e02f93970f2e504c17e8831000e0894304889c87a307a47b682b302da3d5400a8f532232008c01480111ed655442678f5701ae064c07d8e8f0b82169c2b28f6901020c0eae594128567008c014801101b21df406b84cf1ed507a61598f5b03d220ecc0c41e982da3d542c083d106060bf401782b31eb60a8c1128e6b024a048c31483d71eba01fc0f443d7ab8a4f943a5965686070acc7ad83d1054600547a981a11ece14f40b68f55024a048c88c8105005e39aca5b87a710620c0c9e6807f0102003c7ae8f69089a18241128663064a1b5a181cf6710760c0c3af8f5f0b2a3dc21e8c2b31eb63d9c011802900220f5c1e880d90efa20ec7b58f5f2e5e0a5c7b8875f0b2b182c1158f6e87a33d8c1e88f67020a00547a983d7296e1e9c41887a105663d6c0d0853d02da3d54091805f223200bc9e69803001e3d74226829d0c120e441128f71065e1bf43928a0e87a30f5c7b38105002a3d4ca5b87a710620acc7ad81a10a7a446411383d11ebe111c41d800f27990f5e1598f5b002a3d4c0d08f670a7a446417e97f31ebe3d8441d822d07a23a3c7ac803d00de1dfc469942d10621824b7043d1845e08b47b784591d1d0ace1598f5707a23d7c7b386511ee2185400a8f5322323d841eb80e30b290f5e0d0853d03810ace1e88f5f1ece19447b886150d1600547a9801107ae0acc3af82fd060253e47b1468b9ece00547a98105052a0a647ae8f6306021e8ca5b43d78ca23dc41e88f5f1ece00547a9810506960f5c14c8f6306020e5ca3794b687af0f447af80fd1ece19447b88615002a3d4c00882b30ebe0c047b18f6107ae074a328c39107a23d7c14d830303d116561198e8e88e718540e043d190760ace00a8f5303423d9c29e9119038218547b8839103d300547a9911903423d9c29e81050f210706ab0972d089905b67b380151ea6017c88c807d03320acc7ad84731ebe07a441d860902da3db429e84c70f2e20c4b77416d83823d8c01484731ebe1a2c011801110760f4406b87e91ee20acc7ad801502c23d9c7a98031003a1cec0b684c1097619447b495e91d1e3d5c45082fd101905b63f48f7103823d8c39d802908e63d7c3458023002220ec1e880d7002a3d4c0cc807d00be4464082878f0f56165417e83c3069605b42a994428b2b01f41598f5b002a3d4c0cc84731ebe20ec0f4860922324e620e0c4731ebe0acc7ad80151ea60c040e044738fd23dc41598f5b002a3d4c0cc807d1ece446408280230052004414d830307a2035c0808f6b09763d846a493971eda0bf418098111ec50f463f48f71002a3d4c0cc807d1ece017c88c84b709aa135c26887971ed23db47b5883107a107a63f48f71002a3d4c0cc807d1ece017c88c8f5f107622ac3cb883103d2135426b84d11ed23db47b583d187fe14f49fc844683d33d7c41d80151ea6066488c807d00be22ac3cb88770f1e4eec1598f5b08e63d841808f6305fa1a2c3f48f7102c200c400e8023005200444598f6d11763d740f482b31eb607947b380151ea614f43f48f710332446401880111cd61c8c39885950b26154c2aa8f690906093c1a583b907b20f447ab87210b66126c7b548bb9ece00547a9801102c21fa47b88f5f0d1611cc17e82b31eb60c047b18f6111663db429e883b0332446403e805f11561e5c43b878f0f56041445d87230b2a1554bbf48bb80220f0c330834b1cc922ce01480230062007439d89bd07860f44902982706d922ae00a8f5305663d6c23983011ec60bf47af868b0fd23dc40b08f670062007401180290022131c2608f6d1ed2) (q (ReplayFast.packedGroup 6 0x13443078459124e1f6c9d793ad1ed23db400a85c90cc23d749dc88270eea55247b2849909f1019e03880031eb60a0c0258e8f10760044a6f815708ae12ec7b886350c1205b47ae80870542035c0338f5303b2076c0e041d9833e08347b1416d80063d6c0258e8f00e20a0c25d883b08ae18d430494df1ee2055c006816d1ec60a9c0ec820d1ea653fc0428f55033a0a52106c1a1072907660018f5b00fe12ec0258e8f08ae01c4141883b03830174440877500e505b60018f5b03ca01fc25d804b1d1e01c4141883b00ba0034008816d276a4f4c108820c82db0034008819f0381054e0cf8f5305fa350a034d3d72b99000e001829d1eba0a947b880711076409c7b786a72a563d62001c0690022000c7b593a11ed23d9c0018f6b00d200440b68f6d099e035c4e781251ee2133c038804b1d1e13fcc0481531eb105b60018f6b00e2012c747800d0022076422c81251ee205b4143883b00963a3c02e955d0eea604a0f4c48508dd0766260808100063dac03480711076012c74781e9024a3dc414381d92b9650b20b6c16d0342223a0f4c07100963a3c00889cf01ae13447b8860b050e084c9d7400380d201c40258e8f0022409c7b789cf08c2035c1588f672e8e3dc40f484d709aa08947b68f6905fa05b4b83853d26025c2c00188310efe02a2158cf6f1ece01c4ba386911ee101c60388f5e8153115cc0040718152225c9d48901112e0ac47b8804b1d1e0a440388f6709920ace22c86348563273c0258e8f0022006414d8f6b01ae1df423084d51ece3da4a1a88310efe012c0398e8e853f0a1c9da404b80965ffa108c2fd0602223a025c04b1ed603ec67d8f6f139e08447ab806500223d9c14f82b11ee2134406b82a505420a9c7ad8f5d1ec64ee49e987e50e663d62158cf6700963dac67d8f6f0d4e5194327429f81f633ec7b789cf00ca0044307860b1eb63dc415293e08097012c67d8f6f05623d4c14f8f67050612ec22a860f2ff6212c9d993d329ad0ac6141883b19f63dbc1088f5703263d9c25d84551a110a7e1088f57001a16cc14ad40b1ed9085625d844f292d055e7b38f5b1eb2055c7b894df2e8e0f5a109c1a1014a3d4a0abc283055213547b484d71eda4fe4040877d096e035400881571d1e00f42c4942d032e3d5a0f4cf7109aa3da426b8f6d0102018c3be84b703d63d647ae828103b21e543ef95cc83b3341c0b6c1a103460c320a9c03d050e20ec48c806f1eb61dd403493d700220a1cae689191eba5c347ad41259ede02a47af8f6102a608bc7ad80fb1d1e3d6401e8283024a3d5c41d800d002205b47b381d900de1dd49eb81592b9a3d4c7ae939103b719840408f6883b30a0c41d800d0022076422281591ea64e44a0b800b080507660f082831076518a0e0c1591ea505b6006981b1eda0054a058f5282a73d847b7981f1ede02a47af8f6104723a3c7ac8283024a3d5c268800d09fe17047b6981b014a3d4c80393911ec6054603f807d1eba58047aa412581fe1344a0f40a9a61a3dba038c0711d1d0296006801102b101c60718f5710763d7c3be8f6b00223d841f393aa80330404b9740159eae3a3c05480b5016e005403480191eb63d7c7b080711ec6604417e87d480e302a405a806900475bac7ad40158046004400a829b28c1008e0448f6909823d9a00cc0a9016a00440348f5b1142401c00c82fd1ec601cc4de877b078a1f0c0e585b1004500567ab8e8f1ebe005425b801101ae01c47ad80a5024a202c2e084b7002216b2092cf63078e3a3c05480b72aa63dbc7ac862728364b0c9bd40a58b8200440114071815202d405b80111142401c17e8f63137a0f1401185b10396531c3e186090fa5008e39d84b70b59005615282a71eb6401c7b1400d9cd63d9c0b68f550246049400684c9098e130425d8f711eda3da47b5865d0dae1cd42e08150801b05b47aa80151ea644640828023005200440f48f6d03b200340528f710722135c06b80711ed657a4a348f570eb23d7a038c00d03d23db40528f7107220acc0ec80151ea6446408280711eae064c3c84071801a07a47b682b31ece0844bba8e8f00e220c43bf807280e33d9c0ed8f5b2eea00a401180a51ee207a47b6968f1ebe084474787db0c1200547a9911900be076400682b3072201c4b8588951ed1029600681e91eda008c0b68f55014a3d7ca348f6b1ece076c7ad86150566076400a8f53223207040c98f57042239f2052cf6703b63d6c30a81e91eda003415981d9002a3d4c88c8023005207040c98f570422554474794df1ed500360ec81db1eb63d9c00a8f532232084c05282151ee218540068f6305320a7c7af8f5d05624ee47b587d71062131467b8f690b523d92052c0d503b2076c7ad81e91eda3d9c00a8f53020a02943be883b1ed63d7c682829b052a054c7b88f5d0f4a1854aed421583b2076c7ad80151ea6446408282a705423d8c7ae819f0602515a109c1d903b63d6c0f48f6d02da3d5400a8f53223204142b28f690102084c10a8f71054e3d8c0cf943e842b05b47aa81e91eda15947b4855303b2076c7ad8f670c2a512a109c0d503b207a47b680151ea60414052877d10763dac7af8d0502a61e7c41e83d083b3076c7ad81e91eda3d9c00881d90efa20ec1598f6b1ebe03542e08d0505360a542d38f711eba185430b96ed07a107667b380151ea6) (ReplayFast.packedGroup 6 0x9740fa414180ae14cc98a8140937b26f46838c050c06300a4dec9bd1809341e60285e118053416a058fd499f71964b5c4cf784760a8e151822499b31964ab843f387e61d0265ad343060d2a561cf83f323a12a4e3a583712f2d2a0616688a4937b196460148d5897613b2412c045083e209404848d382a622f636896f49177589c9a648b3919a1caa315c2210c5618a40f682e091570b041fc48a3897639e244bc193038d1006288847d080214da44ac74f06ee512234cc6fb0b3a1a6439e43f38e960fcc1f8968f0e7d2246462888f900221949b2487782ee05f40d885689087015c7c084389083022c13291b2907700e402180451e05209e00f802f0279203615194f090170304a7a48098cae42e23f4ca4915be04bc53c47e180aa53623edc7512cb11f5e263853d08991f56a4c87408fa70e041c78d508f63130caf247a5815212ecb5d475b81021d6a16fc37504ae0b7c83847a3ab0e18123cacfaf0916466a3bec117034a05e23afc05301350a7e38f829f2b6a0be23acc6df2a7a1b5a39ccca5196916fe335827b09aa59ca011c0230b7e1ce432586451c911ce62df87391c9d1cee36196548e7317c42df8e548e6700cc12f82a1019d1cc602280dd030657840b546bb84ae0dd413d46a5af025202345d0b526823df2328c37b2a7a0be231ac42d09b516563378e288b131ba437386350b2a33643728e092332381c33785888b2b165431a464fa4ae48741a691448c6b1b8c3738e0c8c470dec17c461786f6541a2e4c27704fa1c7c33084b08b2b1b9c372868f1c11162635b8e2c8a6b00c4010813a8a13022426995f680cf019c7ec8fbb04c63f42262cdd10cea38ca254c5831c49129670485871c5511ce716938b1c7d100e1b883f287cf2c4c3388ad687af1c7c1f943d181c61aea1cac1b126c50e4e36686d5065d0e46ae9854f0df20cba186c5e70bc2196a181c74f2d72432c11583f085670a24b1942b1825e4d84292429f885210c429a9532853b1b7cb5042958cf65c02109c0e926e108460db85ac841b095c33541db9cc610940e0c0350bde09740a9c47d0cd5054609c82f8824b1b4c365832c817b12f40d18880816b0a9cafd40b3822e05e2052c0e9053d01c65408a9307120e3c54a4007897a0384244855502d61ec43d788430f0e11b4003809080cf019c90a8267237d019e13482652371012e0759502804712a46db85091b75005602a95c080271a7426a866a801b038cb62400588ee551a001c00500463d6c0018f63050a6062001c0231eb65fcc00682fd00463d6c0258e8f002a00140018f5f02060a1c1408f711eba3d9c09292c32cd618e431596831ed100360528f5300963a3c00a80050006036400680131ebe040c1438281050a3dc47ae8f631ece049422c80732c021dd4a458f548027008c7ad8005014a3d4c00180671eba004c7ac406780ce3d8c0528f5300963a3c00180d9001a58047aa95cb2845019e00181011ed602947a9804b1d1e001405b80b301b2572ca3c87752ffa5b62011cf61000a0a3c7b182911ee2000c05e944d1ed60a0c7af804b1d1e00547ab80d91eb2505c3bf884f046a3dbc23080233022500c7b64023800a0a0c7af82351ede012c747800301b23d64a0b8775104e02dc17e88911ecd0056002800301fa3d7c1428f6305023d741438f7105063d6c05b80a51ea6012c7478f67002a1dd4c07853d0d163db200ac0b5000500160028f67014a3d4c001804b097613242638f6b2bd23dc400a8f6c80230b447554005814a3d4c038800500e202947a981a11eda004403380231ece000caf4804b1d1e39cc3458f7080e30044033800301b2012c1818e8e80cf00340a84023814a3d4c00180fd1eae064c0808f6b01b2012c747805d11021dd403984571ecd00460528f53000603640258e8f1ec6067c011981900963a3cae580a51ea63d8c0cf804b1d1e017400180d9271e3d640528f531ec6000c0088f5700ce3d6c18084a5104e1dd4038406780063d8c03380111eae57a40258e8f00fe3d74007800101b24b0c7b0822f1ede118403787750ec65f82008c04b1d1e01f47aa80811ed2002c0528f53033e000c06c800d00220f1ca0b87750ef605dc6dc88090f3a1f0c1a58f6d1146072c2c3839280cf02947a98f63033e000c06c804b1d1e0bf40338f5b02a6002c0ab8f5882db1714328415782964e0ca0b415385fa02947a9819f000603640258e8f00ba4ed43d08153014a3d4c00180d900963a3c02e800d00223dacaf481011eae3d7c4209545300e3d520a9c0a51ea6067c0258e8f00ba000c06c88810eea1364bf98103016b3d64038d0d91ecd019e0528f531ec6067c00180d900965bac747400380063d9a002c1931ead000e0068011000602d40024003801a00440e082fd111e05b40e081531ec6012c747807100063d6c14180671ed6055c41d8635002206840c98f6d1eae3d84c0496ce83b31334b9d41c180063d6c0258e8f00e20a0c41d979282db0034008800582b200120abc6150c1e04947b8400580ce3dac03880031eb60a0c0258e8f10763d4c002860902ae3dc409282b3098e3db4a3b801482af01c40018f5b1ea6019c7b5828310761324239853d2a463db2002c07100063d6c141804b1d1e20ec02e81571ee218542648927000a501a0abcf5300ce3dac03880031eb60a0c0258e8f024a)))) (q (q (ReplayFast.packedGroup 6 0x1e563ca91a699bf1b9c66f5447a59214da685c38f1a15169ea2385a6a89b1b5c28bc5190a2e00d2a23c5af0e921cfa25fc4bf0d5213c2a1fc0fd07b60b0a59ecb3d1a9150ee32c90b8a85712acaab5403841a1354ab953f986361b5a78dc4451d2d2d861bc837b079a2d845e08b551e362cda886c533027d42c67c0960916c542762e180c3017e1cbc2d650958bde0954333419fa12a06640c9819f2219425684a8191033642c284ad09d21294fce9618666a7c3170427b538f86ea095c13c531d86f60bea487c087121d4b4e03e942aa10706bc1b097ea9c83039402e828709924e3a59fc0bf01a613fa3f3c7e7167e2d62707ce0f1c8140fe2c285831b4d3c3e990931d2b293ae636e94ee9cb30e7c1b8836698934b2c9698f7c80cb0194027979c988331043378c48970711fc5c14bc381be50f25dfca4b025e29ea5ddc4bf1d712ed681f80029737396472d863b1ca52e46a9d9662970715cc2cb856c96eb1cfcb47874096c700ec071947896af01fc14093b49693040427f4b3980fe01ec7e5495f84ae5c024add0831d49216e258805b0959151e2a38ddf0cf231022a3c6772fed0f365cd83cd0de24fcc5dd43cd879a4f842a343cd97364f845c88bbf16ea0de45b1850506f62ce41ba8b5705921c6c1e6837f07020e0c5a48bc30dfa59bc30985810d1e2eec33784452d122ed499485d71e1d0f369f08b9112b62e945cd943f170614141bd8b3906ea2d5c16483cd10b6241436088510bae4b449e4944d29862f0c12397a090b72dd49f08b9108364fe21e6d3e11722256c5d28bbf16ea0de45b18b9b177619bc5da83cd1067104481243cd888a190c38f871b120a4ca4419885b0b021364357881b079a17524adcbbf287650fc5c193e112b6257ca2385d71d521c7c1ba8479280611f40a992f504aa094c01a85e90a3205c4b7a544797364f845c8850506f62ce41ba8b5705921d9442895b920494f869f09446a8b309542f7960ea8af1bf42cc8612a8a709540fa53e1a84a4f82a26c6ed0e521cac33d858d174a512e23e9546a893142c2c19688a88f2e0ca1fc671177d50ee3378bb4a86f025413b4cb5996a0f2aa17c66f15b950962f0959ea83f19bc53b541b98d22cb40b38c5aa82f06c40bd54078cde3582a01c2710c0a56dc33553f996862ed29cbd397148d4fce5a193e1976a19bc5df53df8cde342a68acca11a294f6e3a0887f279b16049a54f9b8cde31524cac9951f5e06047cd53b980365dba9d7c66f15654eb63378d62a6c30e0c9b053ab8cde2f029d4cba10cde2e8a9d2c0950b914e8eb7d83caa72f19bc525450189ce1934280424b851207941255391a9aa5c0426a8482a71b19bc65653838ce231426a3c66f1a8d4dee0418276a6c30f2c9f993ee9bc319c43378de0a23b0dd41bc93ff22392d2e12397ae967b1a4caa347e7967e2cf2157c0e9055e1f9c0e54b3f96962cfc5b25259a62a361a59fc38f167d348669f86751a4148a69b0961aa2532b8c526812f14f9313e62d93e3189d06fe2658287032e06fc9b8511dab1609da884c38106a12d2e1c183811695426692992290d52496276ed1292212447484c88a11db9137e23e84dea6f319bc58453758cb2180a9b2cd2716aa04bc6314ea19d421eda9b1c09702754d0e0838878a6832b44986c66f15a90a3e147828b23c942be8bb90af230245a48b08fa508e30a0c0f08e0d08e14c06a14807709694aeeaab8276a5572c0455981c3149548569618225054a5c02700c1812b212fa670090a7176d2f6e5ed8be8a4030584acc51bf87065ba28dcc11f2d5121de43b856ea333048c0be45418a1616342a051018b0e440266fc6e90dc6337a3ebc1910fad39e607f8e78919318ec464512383225c4a88cc1b72f6511c61478470a19b1bb486650e988aa5fa223cc4792e990dae1ba836aa1b30de4bd250d580fe5e1a865c4bf28b1432626096ca905b121c4164e3f820238fa39dc57b0e75077625d81dc82a30dec0a85071820253ea813c57d2875401e2b997da9fb30cecbcc4fbb8bd65daa7d3c0392ef53e3614c938c9f030604b8445d38e06174a6d4c57b1b511a663a486989ee315d4ac24f6f80f63e320bfc1ad02fd3db632c95089ed703d4bde4f6981be4e922e9c6e30ba536ae2d190c89b531d44a5e4d9b9b3636ac2c38da89ecf03c4aab43958aca0e523ebc0dd28a505360cc814c841701847b387d704164e3a7b3c8310efe51e27b2c2832ff13d8e02a8405094210da7b0c1af2bb90f761e983dd0e413d7e22897f08ee71b343b94f5dad8e49a27add59127e64d3247bc58711ed3d662c391232b7e4d2a350c6a121d10fce3a583f29eaf161447b4eaf8a063abc1c94f55a5ce133c05f85ac9ea746ac38a91888447088c0fa4f118dda0e0c9fe96910e553c162bd94809e071bf48a782d7075e3c12755c221205d3a3e2bd957e9cfb0e041a881812a7d39e626880b49cef0a9412146198bb218fc30c4e7386f20aec13a4e6b8daa0b5c16c81772c5d3996219843900aa4bd272ac4e7257538fe26884fe9c570b5c09195309c1b1f3c9e987830fca249433887cc9c13065c0ca88c096bb2d743378b609c0f381c06b85a3221d381e2d086951ef136de34795469aa31bf4196979f066123262ec8ec5119227f26a4c66b0cca0a8434e48438a66210a6a1c07f27b5342602b8fa69a0f) (q (ReplayFast.packedGroup 6 0x336aba2c2c721af04bc86b573b8b325ceaba1c67914c91ade35b949aae77420c309572f8dba15e43ed564f8bbe593aaa0c42905a659f24ffc0f504f1092612489ff1e6e116c7a04e37aa823c9422c92689c3b38dc2c18e1cae5b1fac3fa9318ae5715cc43b57258a2e05c4aac57138ae60a72b86c9010af2153ab84c7030a995c1e0929508ae0b030c16156fbae02535434a8482addf530409e56ed848a0c4c11f56eb8c72181ab39d6732dcf18e4ab856e18ce619c46094acb8cf22b2ab45c2212d15179628b85688bc7178c2f2967cadb315e406984d703a61752b67c45908aa3adab65ca4903862bfaa9bc1c32a6d5b1e29486d6ad8b161c9a555e38dfa0edc2cf874091774d3445c881b115e20041c188bb2bc64ff2b5fd67f12015aee96a885aad6315cc3904e0f9c1e38a2b54d4f12e9e104ab50c5110aea21dc08b856ea5ab02fc96a569b8dba144436b5695809e14da660c6dd20ee3302b48c3b501ad5a3e1d583ad01ad59f609c967cad1b16b40d8856e8fc312b43f084b0ad1306dc06b5673ace6192cacc5685ac32135c46e56838cee2ca2b39d673160d59f609b8034acf7074419d82c107dd100e1cc8402ace71934acc566b8bce33028d8c703004502f614280bc8d570454198469f8d561a7c8d84c2b8ce630aa621c67318853c3e2088f0e9fdb0dd4b5f48ab83a222aa741c1170279084e143821291230e3cb42858502ce22422f9c5070be536766cd85850b1a36721a8c38f25a24f249a3858106a205842094d158af2595267ec38f059a1b8c62492cb1fda22bc45688b91d06065c40087f51036132cbbe830727fa03a41594cc58af60a72658c6910d26035a650c439080a4bd23e9cca1196232843e98cfc994334541c08ca11989168e2d18fd5035e104a0c5c18b0ab9598e12b909eacb7049c31a8034acb30ad415e80d6acaf5d4c2ea504d81820a9482647598daa1b4c81386350eb107363a181a90399594e2a281d6ac671bec3478744ac5f030c06981d2ac4f0c7c11d50cf921e1cfa85ecf7b217a099c867560f8e960f6c5ba560991da5782b02d53b066157ee12094e9047957e6120823d00a253a2afbc6dd043641dc3154e77853639daaf6c6d12c7d572eae58a3a904f209c17c545d85825172a23c1d101ad1a962cc86a492032404a23490f9202243a751c9011d455136480944c8a2f240428b4a9592022a525bac90116e92e464808b909cd724047354e79920239e27b0c9011ec1381e4808e0687e724041f9429f92020a7a328c9010ca11e8e48087a28a13240428443e192020f823acc9010eb14e8648093a0802b240400a40199202006205ac901016957ae48097dc99832404660545d92025172af4c9012f59443e480910eabcb2404bc2529b92024a6a15bc901056d5786480968cabbb2404b4a539f92024e7aae0c9012b810e6e480839aaa7b2404a9e45e9920217a2a99c9012a6554ee480953aa40b240490252239202488a495c90112550fae48083eaabb72404b29539b92024e6aae8c9012bf1556e48095dcaaa32404af64e5f9202397a97bc9012ab54b264809550a0fb240497b40d79202035a01ac901006941de48092c8a01b41dc83e853d2019572e0978a6c883b107455c55b98cde368aac1d5832a7d56d623e856ca0275d6c80955b3aa5a15b2ad7d109258a058412388d2ab4716642bb847d2aba56542b681530d9a5d943094db581e612c2603cdb50cee301aacec5e72cf536ce12386669807300c33786771809300e6018db2ab332b04ac8c66f15852a062838705115e214c2f9ca810be6241228dc02f0a354a8634a90b69b2336443398bfea2974a9c95085552295562e212842d038143fe12b90ff0419076e48081db085a398a050c0a12c8e014c29b5587ac8e4092732ce6526415616ac283632de9561623e81530cd2179ca635567ab2a1b44ab0c57708fa054cbb2856caabf240428b9725006955762b985990da21b2c2b4865d2a7d554e37a85110dba42dc7ea84131ee2197484186d68383240421b96f502ea0702aa4c6d728f72404a3d55458d1e5bfaa9fc5992ba147461d886970e7d259e2e290b6852b091c14a46a5a3a21b0c1b8896702ea05cc352551b8d1e595a9a4d3490b75055e0728156aa330d8c0bd551392024e3c12b820d0cd21b4c5418018aa13557c0ac441f87f6107aa81c7510af2568aa7fd28d05f153e68b091c90b66471aa7ac6dd2b7553c62ba95aea9bf043ca6f54ef8976111aa75c5530905537e2a9816aa147020403e90a2a51b1b5429b51ffa52e47fc307928ca9af032c1df53518e924d42a5ec381079552de3378420a9535b443689594a933144496654978dae0d94bb44a9586e20e7c9058a949bbb30fc33c8ddc8d6b217c35a548b8b8e199a2d5c5ab1e9e5b9c95750e98cca19ac15097688b5716ac8748f44a02b5d2ca518fd48f3310ac2be87989137122444d400da4ee49b4263926d231a49d4872800d1e513e7e7cf9014a06b522c0c281832069522e00181811f593a8e0428ea29f3f3e7c0c381811f1152168d58ffd2a96423aa37d46f1fc603b47e9546f81be03849184fb39fce061c8c64f7984c63eca1e1c3b91ef20f0aa31c0ed28c551a6bf7800f2d613e5e03d80811f2d158e2b184d30815518e075917aa26301fc03e9130a8c3462c7f281832285517e0628a27077d) (ReplayFast.packedGroup 6 0x247617d854c8f47550417942fb8f460bea48bd5c121d11e8e2998139026e1e8c44895990a661b7c47dc96d1e3d23d6229918491cf16bc2ea48918682075ca498a2728be607cb1588f5123a24e447d88e71122245ac0fc083010a01c47c888e6b0370354b82581985a254f43998e4eb02f00c42ba848110ed076e0ed8c10b027034405f82c2b0234aacc07c66f2e995b2eb658ab0a927524c2a457bb85865eeac06c92f0475524e1a082f305f64bf4169967d29260eec03885a524ab4ddc92a580989ee3c7ab50c6950e85524e24096a0a07740ec954c673292540eec028a649c9f1b4c710953c8c7b18f432086471c99129625284729c871204b954e3b8342450a710c47b0cd53876954856a9c1f379433a8e4e9bbb12d4608cddd0ce619c43378c109bbb377433a86771829129670784a50c7640ec70e44a5894a38ec2c18e209c1f390c31d8e0e9c8712947214c41988219cc33b8e4eb00f097cbf958058ce619dc58358018b063732a81d2ed009e0bea87ad0f5089e43f220cc41908363022843c47b29a941eeaea8666895f020c04484aea0f35854a3d50338cb612a2818cf4b04914076583841b15c13d2e29996ac9c6f15547a543779c6e0ddc229845d250d38de93f8f2d08ae49f255fce971d2a114c7c98003157e060c80e4dadace23522567d08720f641e255fd03108a640ca55cc03108710d0e6dd8d9309ca36b21a0c34106850f0e5618ab909ca2afa1bbcf2f089e3cc21a1c3c306ee2b3c71b82c101ee22ac1a1854e959f0f0c1bb8acf2a055ffe12495988c4f189c11d57f78c42551a567c53305f5225644a8b0109c62b3aa81d7f70786540c2a757f787860ddcbd58f6d0a8a13dcb1c5727afee3c2ab1ccf1f2b31225627084e715a9209e2be84b287870ddc36f8341078658e417d86cf0da6013cb7743f1846e08a446743c387860d041bb97ff2e4e209cbc3824507e2409432d43c386820ddc16082bb05725c9c41397872c724bf481286cf0da65754bff82250482196c2a483c3112a5fca9e3d731285a036c7f143c3a78e582434a83a90b3a0f0abffd3a70a99183ebff860d0c1e49babffd1ef0c1647e29e3d5d5278e52d433343f18e9e4e9c1f857fda04a5704a6a49bd937a366c7f291c904ce486a51eca4b0ce228f2bfbd1ef08ae47cabf9c0130ccd5fc60618d4885430a8412f57ef8cce19a4044947a86870ddc1a1874f07f15fa69e082faadc7015cb77522b8e6e1c0281fc05708713d7606d80e31f493c668d78fbf04ce4792729d22d2456114c78c4e238062008409e4dafa9ce0bea6cec0c101a207526cdcd9d1b3640fc6d74cf7807600e400145ab81c6072a124c2490b550fc667b83f09c37388c3248e1b1c6a16347294e239c4638f42c68e5a9c6f4bb409c82fa91571d4445544a99c6e12a278fcf5d1e3e5b8c79257e1885613dabdfc1e11c1a5efa254cf2924ea115c9364473895211cab5ec531297122563a7834306ee22547ea83f101fa51da207c6d3081d4e2e3218b049c2713846f244739c26391c2c6847289534e2c25484729e3f5af42278f1ea78f03549e356b7ad6e49cabefd26f23f2183c93d4d0980ae3424018813cafbb4c0ca38411182225e1ebc382faa2d71bdc1a2916a9d8f3b1c77d4887910e1c1abedcd170b06346abe7c3af28ad5ef637e953e9c0346fc700930aa97b0a9439f45f390a617ca5f0c57329012c7e58f8c1f17c2070ca5e52f985f25ef436992f8af7b252c17c86510da63aa2900d5c50e852da65c38b8d088a2da20c4d34b2402062294dc38122120604bda4623abc61b5a14fc29f12964a6c31195ef086254f2bd9c6711b115eb650f956912ad2a9e214953c947328e455357a58d9a184a5dfcbbf15c15e86a14979f88a63ca214bc29704495e763398c0aae3b09d413e92c32e39178eacf97e50bc61d9a94dc37b2c964a6c30286d302a15d365239051155d5cee36a974c84a300a412844bf81da12fa2a0c6ed0a81072607581c89147038c45155e38d9e5ceaa8cc1af2a3143fe1ba90fea87f0a64a1f44798aee11e286cc74f21b146e63a495e29f2f01f47cb5027864246e2286c513204d082e263820a8227044c2864e0d850638322dfc5bf0ccd0c0e19e83029cd70b6c735475b80c61d6abccc4d730192eee1438bbaabd7020caf54169833605a25d4c19d175140160219004841f078410747a588ae1e92420c2a9108110062bb8400af2f03a4c02404b832e012a312c0e90c49001e0ce800683b724340ed4919852224620e4c19703911d860408760853f252c14f529b92961e8a905d20b253531461668c50a6c7046c9b15793a4c649b42279274a1d70dd4875578780ae539abc2c6e30dd2526c3378cf29d230254748577f92da12d2875ca8321d55dee9458f3508a64a0abaec6d505da5d72b9dc6d52e765b4abbbc41b08322b22bbac07704f95dbe36b94330a5a5a7abb5c6d505ed517e063945eaecb1b54baed0272e995d3eb3e82faae9b0b4cb3e86352a7955461d983b12aa118f6728863d1cad5d1e1668354a20f441c6695223899e13441e15107a14e2d1a80bc1b503661d0274dd13924a23c7492a918120c232a62aa90b084a30dd4018801d2536488c128816f01ad2f3e5e78ca89c23405c7458e9b220d336e3728cda894b12942c28e10a837506c627482785a6209a66dc6e70dd2))) (q (ReplayFast.packedGroup 6 0xbc0be8b4507763e440dd94732cbe383c55b8d0306a65df40b38cb686ef179c2bc8011077653c429b94ff0d9a14541bd815b02fa304431b94e30d260ddc336c5c10cd9375e01583450a9933e61bd8c40972719bc67c466d8ba206e42f443e18056245c1a0834505da0bc42a683e10a561b7c31095990bce19b45c983bb0a661b7c4b6954106ed2e4e1dd85330dbe033c333896d2cfa09545ee837687c300ac1a28235045e1534295813702720bb436f8a270c420f8401582ed0196341c73b8b929a1b3044652c57b2efd3096a448ec309f52e4e513967d0021245e01583450a9d14b6296977a8c4f2e5c2228bb08a5b14b4796845924f914b622f84511e5d107655d841d15810c36a88829683e719dc3378c3a805700ac48b862703e60c342968f6d0682151421982f706f60dcc38f871b0dbe1b5436786d305a62e4a186c30d03e707cc8129598971b5364b15843283e700ac1b9834106f6189c6528f6d122e2e3417b86d50a8a1b7c38d871f03e61b3c36982d308662e4e8749807093211dc23e88e6971b245c65281f3005614b67b6837b06e61514296843283e7245c6528f6d0c4e0d04015837307760dec38f81f305ee2d4c36a86d305a62f74c0380c101a2575c0e99441184a1da47c88d0d0b8215ac5258a47249a106c5c68b93171216345c34d0d97ba0eec06880c103a612d46864b8d88362e32686cf91249a57242204b8d971a2e4c5b488c8984b57bc9f9823a83e7245c6528f6d0c4e0d04015837306f61c7c177854503e650a43b48f6d1bb907ce5ee83bb06ee30946868669125e52440f94d0dabde13442f78d48984b0eec5ee83771a1a5d542668c250cc64aa4532901d1fd530963338c25125e13ec080823a984b199c4978c249a1b197468695ee994b0c346524aa788622a9a186c30d0a9934363308013042e07d2296cd31207d0c3631386df1a1a0c3432d956b086210a4a9e82f70a5a33fa686c6271a1a14cc17b4ca5994a189c01583730682409432d80231a1a33f417b4d0d80560dec1b983410da60b4cc0380c12bae34349f9823c99fb0eec0948dd705f650a4bbd4ca580561c7c5a981370272189c1bd8341204a196cafd92c32fde34049768ca496a74a3417b4b45a4aa2d745db8b5319fa2d12313cb430c4e245c821854c9f773e4486d4c25ac9a5a0a473c0d11016239a313c02b0e3e3094a71976b0a6e0d041b985e707760dec36f82f70d9e0b4c16a976521d2591cae080512b3a189c349981325ca51040388f9114793096015871f06f60bbc1a086df06e604e4a438fbb04365d3c1dd96bb184a5c12ba7c3410a665a0ab82d4bb24993096015837306f63092b5dc02b02721b7c1b9837b05de521c10d8fbb06821c7c2088c112d0724e4b82823aa90f179ca7190772d06199c497825f2baa0304a4356838c521884afd562b88721b2c3995079aa425aea5e7c71f096a12cc59f80fb2741245e83c82f705a61b4c015871f122e58541bd8373068260645e7962b2bde601c33395d730192f3e3b4805100ea2f3a92ac66f2d0541e62a4962b0056245c1a0837306f6178c09c81370e3e58541dd947b20f22f74ba7876928524bb425892d508fa4952ba7c23b0a66575c49c57058ed250a425a5079a5861c7c83c97ef054a5fcab15c02b0e3645ac2a74bcf8e3e2d4425a4939aa020b0c08084b4922f00ac1bd8939122d1f4e3f387d30e723c6c5e74917ac560bdc16a82d30da61b3c36a802b06e60dec36f8c112ae219548129215122e601c028964dabae08eab15c02b05de1b7cb1595710caa178481287012edd58ae015921f86f630420f5c0d501865fcc16181eb0475473e28b856a91eb3bbc47a91829fd7487c8e782671fd53436a7d8d0d047957be68094fb2f760a9411d51818cde2c2a86dcf1d2302436cbaf8fdaaa072c4c8fdc67314cd410e3a6916a9d8703548214e77819e30423acc60d0c1647ea207c6d5081d0bee3ac82fb24fa116c9434759a5161d649494d798cae3b0a69ccfef252612449414d318bda1cce3998e2099db34e46bc838119d9340606080c30d39329673b869d2e0a091239ccd310e720e3c6528d00a06f32bc81b8ca2a52f3cd494984572515383e799928908ae4a426f0c65b00464a5a313c6270489377e33786751bc9375e5ed8caf1946192c20d852510b222dcbc2870499af37847284cb38dbe5ac2651ccd719660e0c1c48ca2852f091414b8240984b0d045ee42a18cd60a8433243439bae0d0a48bc91720492e6e48698172e9d29562b9909094a729545328a6914ae294c5d38cfc923b18f45cd48fb8a4a3092448ce0f018f19c43378dde805700aca818075018e36ba3acc44f25050bee22a845124fd0446741843a818f4bf4015950300ee03e413e82f30056540c36780bb00ea54f44488579018e1d64af78c10818f00aca8180c10daa03ec03b86df0d9e5da405d80752a7a0b5416988912fd25ff405f80c30a6630442bc84792c9a239a015d2fd0222252c1a081110776031405d81d3303e006c014813d0a66031c01582fb1da65eea17dc1110192006c01483410776031405d81d3303e04f429980890106566478f882709f5044617d891d2f0e044444886df11f656629a0d3410ce219d4583554197b6524e33786751992379c1c78d1ea8bf15ec7bf491d8dbe224448e874d25b6247449ccf6d1821) (q (ReplayFast.packedGroup 6 0x9121f0c333095907ceba681f307c11f2637d868f2b391dbe2cc857314aa557a328c72d019d07ce92a81c303e50f861f086730f910f865fc866f17e90dce6768ca71971085ebb18eba802300ac1a2821700222c4a012c5e103ea5ff2008c217162a0d040128b43250a55c431c8707115e200410b801115661dbc1de867b2e02091c54e92c51521085e0158345042e2c5c1a0802b068a004410b802516864094ab8823506e614cc14f91fa86e7104455a8caf0bc21b7c8fd837b04fa56dcacb867b1a02555c97c81292dc61b8439488c5119a2004429881b0a4a34a48528cd4842f0dcc10b8341004a2d0c94295710c721c1c45c881b002240941f08533053e239a1f0c373042e0d04015802516864a14ab886390e0e22e440d88af10a6200400882352c6a178481283e106f609f439395b700aa091cacb8d4929b6340406984d72aae50acad984272a7a3b4467443e191c619cc5504373842e0d040158345004a2d0cab88011046a0dcc8124295852a0ef21b9c3730a660a7c47d437386e6178432888fb06f60f8413e4651ac6a10bc213865111f719cc5294373a50a55c431c87071172206c2088129206e41241de421786822adc1a0802b004a2d0cab88011204a08d410b92852ae218e438388ad25a223ec14f837291f74a14ab886390e0e22b496888fb06f60dca47dc5e106e609f497c83e1ab6e5fc4aab4217868200ac1a2802516864a14ab886390e0e22b49688011042e40921b9c673179a5e2210bd5710c7214cc0948411206e3a94558401180560d141f08b1307c22c541a0802b004a40941b985e105a2085c1a28b430022015c16883732ae218e4b1a8a270022015c2f086df0cf6565cae0870129810f86012902500220d041b985e105a2085c1f095710c722d0c0158345122e3134339834100560d140128b43204a0f8400883730bc20b4410b95710c72245c52781290822311c5ec82ff118a214c3388c170bc623ea527c34100560d140128b43204a55c431c83e100220dcc2f082d1042e245c3398bfa922f015cb1a92850e0e22e440d8917149e29a401a84270ce619c460c4a6985a20dcc08b836906fe238a527c67317f9245e9428707115a4b4402b82d106e658d448b8a4f077a19cc7be837f06d219c408b8bd1084e00d2527d285122e1c1c45c881b00ae0b441b9867b2b2e570408b836906fe412248bc05705a20dccb1a8917144f0ef41bf8369022e00d42148e22922f19f43398bf691cf01c4471c3c9055a29a23e4c6771af51dbe1c1838919591ce66218e508b9f160433d94a889bf30f43398e4887c30b441a0825701960ad487542179a0e097410b81fe86cf19dc3378c4a85e3120c33542ed812e01620ffc3670782076e1b381af06d9044665187390ede32ba012c02b068a076c011865b06820b8c08882ed00ee08cc116801107760be40ff805117ba4bb494591d31fde48ec8fe8d0103c238340128de083ff0eec5ee91d320ea3fbc91d91fd2506012413481e103fe1f243c2849512490bb61a0802b068a076c08895990046196c48b86df20760dec00883bb00e225b494b4279a552292a10fc65b04910446015834503b60d0417682f1043e013c97680bb017e56641bb80230cb60444b25947b0e025b02088c11119f9087e01582f105da0d140ed865b122e0d0410f8227258609e402987272b3202641998d0104923d8c3344279a586008c32d86df04f2019cacc8377258632948188c2506ce2f34296421f80560bb41a281db0046196c1a0823f043e020ca80826f056a43acbf995990bda17bcb3e8d0919f9087e015834503b60bc448b865b0dbe566410f83778a66342210fcca512da40c20edc02b043e08b41198239122e0d141a0807703b60be61bd827c83b7076c467801100ee1b7c17c871b0e3e0ddc0289465171a4bb407b85290baa510cc0b84df086d0dde2f3854d2bbe14da0edc0770dbe013c17682f125da02fc0ed83770a662e321bbc6df1a19076e21d8e830166045c0ed421f922e1b7c10f88e306f625b210fc21f0bce245c6eb85790b9e0ddc01583450682238c1bd829d144e592c1dd9599195e14cc17c85290b861b3c3168633252e383c1138e1b0e4e1984b95421f922e375c2bc837700561b7c4739599043e0bc41f048e7922e1b7c1b98a2712da239a513c2d1144e179c065957304ae0af45418cb091cf173c1bb802b068a092460348e380560d1462085cf868200ac48b88e71bae566467c8b4506ee15e410f8d031ed60eec2e785d111c60a745ee48e3a0ea464c7f7818711c6293a681c341077601c494b421f8bce0d14a7885370d9a18cc10d821f29fe0deca719675125e5c3433394e500b2092424e840a99f3239c0084b458c9a192c58348e79bae14cc01582f12b320ddc48b86df07c325b4124437780560f841a28377122e375c2bc88e71122143421694e30ca23102473ccf929fd0dde48b83e11bae0d04008837717b6239ca4980110a1a10b4a71865117b9239e008857929fe0dec5ee437780560d0431c870b115e20046eb83e12b3208bc48b86df06ee14a45a2850d085a239ca71953d09325fda5a2d21f005618e438588af1002179c008822f046a0be416286cf25b230443938247069e3482473c5e70af2004431c86090dbe143421694e32a661944bb2871b0c42551c33396d1094211dc12388e704be) (ReplayFast.packedGroup 6 0x22b496888af0fda4a146058e051846334c6438d63071242d4135876a981719cc6054c1988fa5b446a48d01181f134442d4c0b97a62fb461082ff184d2fae553852517d62efa5ffcdd10cf230d25f2ce031bd611146cc402b80565c22397c70306910bc681285e126264c545f2869705e2097cbfe402b8bc24094015872e97df51b445692d117d719c4b70867318322fac17f8bd0805700acb7e476f8cf2187e5948c3b17f254dc60242f58ce219cc58e8beb181e400c5ff402b8db656ec2f0802b204a567c21884292c6a14a4299872717de5bec3b78d07040a187c17a8a648c3f5c0433d85e12b3e5b9c38588b51116336c33896e10ce6187c605844517fd2fbe12e835d024e00d2015c5e1204a00ac397c7030db61cb62948cfe80575b9c00890250bc2567c36d837d0bc210a420885290a5e1b5c3908bfd0e5a1cbc2359701048e1b6c1be95bb19b61c1445a8837115e21944008bef2df6091c0154bef882605845f78c172ada0d541668c54982f347c69b8d2f1a824af46894bef8e1622bc4008a472ada0d5416693828057291c60b802b0c2e19e49628bee982f19cc3388bef265e2f42601c70108792fee3a896b097eb15cc2b54be5ae02565c12f80d52ce1291e5238bdf0ce22f925cdc6fd1735146e28d81ec97bb58d45a94bd7876e5a425e6c5c10bd20ed43094b9b876e055419a4b95817e48225c4c5e70c6d2e1e04a84a116a619a25bdca8302f12d4e34b869501ad2a9e5538dc30cf2308a553c6730ce23022523c679127319cc68f469b8e960e9c34d47458ce219bc6ab461797ae19e466445078a0e2e1c2858b888bc737e43388dbe8a0f141c2828b948aff1b4c49c90248a8f178cb80437b875205da1a2c67114b10bd633c82cf8ce62b52032cc350ce23032015cdd51ba24b046e54011805601941a2916b0dee1c6c3a38011059e088485f82f5022a569a13cc7490d1e5ebca8d935104a6305a032c06516264de45a1802b8056185c2a341eb98062afc13c402b805607ac00887470a8e0dec75c8cc50a91152e5238b051e362baa2a3c1eb1eda40ea21bc5e925e90fa66f68df32de637ea14fd26d24c65e84bc941eb80ca2c4c0f5937884b3545c3a141eb84b200aa09bd0332b3100ae015829f25f900ae14f81370056185c608829f026e00ac30b81ea8673601c06a8dac85f3086410e980685df135439e42d589ce138c5bd42d38da217b421b853682731bf4197940b0e8104de09b85470e8a04dc2a382d305de1b7c09c857f07d2152a09cc137059e0a7c16982d50a8e04f4027805302720be415e82b505de09ec7118bdd0dbe1b4c36796e306821d245fa80d30672566209cc2d30a8e388c09c42d38a8e04dc1698745abc61522169c29f263a04dc16986cf0e8a30448128a69adf61014a6a4547826e0b4c36a829f0a8e2e6c2ba890d06f60bbc5a98aa71821151e09b86df0a8e1d1c53482ef2d4d29a614f85471eda4c746084547826e0b4c0328547126629a45fd454780ca04dc16986cf053e4c743a28547179a5bea09bc137189a388c14f96ab02732f746084137989a04e409b829f2d561b7c65186f50a561b5c476947a9947019414f96ab0a8e0a7cb5580651eda0542626c29f05ed311eba587d498873e4c8158002853f0a7c1a280652ae22242151c225054652f2612ce9708b23a5260bc59f0771301e0d487408e4f1c7c38d974b02ba069cb2b42f38e3e1c6c0bd81a50362595a14fc06505e60dec11a961d0e4e095414f8a69068a22425fec6cb0e5a19925fdc06511210a7e1a28065053e22425fac3b9219e1f5214fc2f3068a0a7c2a64a6994d240925eed69f20492f3621490248e8b097c99280d101aa1a5c2d387449543570c96b81b10e8505460a88a6685e3008400f86970d2a097c178494b8cce19a42f684828f475d2c3a0465182f606bc0d887408bc71c7c38d92010ad50bce1a280652a05054633c86731bc9019636f8aa10c2e0dec008894b00ca1a3c0a882f30f463c14067973b2df10196550837b02a20bcc16986d30d9e4c743d1861712961b7c32885e3052e013c0328e4f29ce11ec212826f104d1946550837b02a2185cb8e41518dbe2a8430b801106f61e8c78287030a962a8430b801106f61e8c4a5964b2eba0544a3d8bcd044e514c3284bcd95421e8c30b894b2eba0544008872704aa19461bd8eb92c965d74a3d80350ca25b025c6d7db1a312df6bec80530d75178e38185e30cb52256381865a8f474d042f1caa10c2e252c008837b0dbe4094ab885e10f464be42f18427085e54f4b55823504fa12ac2508b7d2ddd1e8e550902506f622545c6805712961e8c6d74b8d954255c4812894b046a1c9c12a8a6896fb565c3969580912b2df455043c3912a0f0a5bec29f2e110ce627d8f1e84b3178c2a641eb8dbe0b3c19c95a1204a1784bb786fd00ae58d41a096ad04b210a4b3e8dad01864bb40f54b45807a02a255bc67315c12a8681d8a270bc65c22534d6ad085259f252ad5e30aa1294e34b8742949f2ed481e4a27944e19c4ba14a2795aa19cc52c443da86610f249cc7490daa1b3c87484052bc6120cbb080d30fa9245e24197612d4123ee20b841b16f90966ad08137027251eca83871f059e4bf41a08511302e59f410c81f504b2239c91c832b036a54d42094733a8f61ccc01a48e79f0a57fc2b548e39272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c456885d25a222d441b8b6115a611142a082cf182a3034762858121212dde5e2867318fd2d865b08b698cf25b846224b6188222c7ea8a9742954f1c1c45a8837154a19e45fc951517ed2a166008a698ce6368a52aca552f3a372a52ac6790ce230b2506c2191a0d21166e68e151ada369ca9b8b9c85e30bc456482f10ce22b82178c2f100225b9c8128a4708221c2c45787ed10a64c5c50686711089291e0329024944f24143388dc9294e345a506cc8b1a5e5a945cc49059ad619c46aa484598f2429c5bc4295aa1a0e0c14a47db8a165b323e9ceed06d10bc6008902508225b9c38588af10a60bc455346af8a2215d4357969a8dc3069c195461f8ea215e4a2185d484470b64111457fa966502c195402b8e0600ac2a74339836a104a015c0250056187c19d8b43204a10a436d85790fb61d443908d150bc215fc17c8dad06721b84069802f07a648e22bfc33b074a15fa370c33b05f236b411d80c3004d187e012833b1686409401584312c6a10a4a9d86db0af21f6c3a887211a2a1784b4d86fd05f2187c37095d707a60b04817953508262e0c2cd80d68dc35b9c2f09025086258d401284292a765a6c3708705116a20dc5a186fd0676561c208801116620fbc1bf83a1300e00bc0bb84130b02230409d8cab177a2f045bb8b9d2a2a2e12393c1cf288d0bc63938bbf0a4900ae3a89025004a00ac15d833b06f209f47b383f880571b6c2f090252c6a00945a1833b262a1f4c01583a528ae0bc2015d31306760be419c980700560ae4028823a8fa71d443ed90ab0806073cbc043f3874a1bf41f9476faea605da397cc6518c20bfc62d4523825e588c76b8704892f04bc29196f086a31044af8408ba6ba5b741648cac804b1c0c04585510022289c5a180251ce60aec758808b0db60de45fd87510bc2409412b80552aae3d9cadb843501860fd4acb973f0e6e36b2045c7d3004a289c7588b431ce61cbc123808b2dce1b6c2f0902504ae555c06184110e1622bc4568801108a1dbc6d68d4908d60d4424b8de719925df468f4497892e1384561435199d634dc1a88e468fa71b6c0128a27168639cc81282570ede19c4542867115b22b4c5d38a968edf14bc983472f8db63452396d0472de11c9e55386710ce62c74b728bc48d5f5fac70e468dac225d5caea83ee8c3f0f942e3d483047515fe534874b122e565c34a857f07de0b049cd84fb2d3915fe0e781d117b9151e23e96d10aee08346a484d701a656ca179c37504ae16fa170c47d2da2054c12a80350a2e5564aca81230d19009601282afa04a10acb844189afa65312088c285078e0aba015d315262610d428b8e42804b409401580650e0600440c49313262a0b8492c8025077610442f096e70db62d0c380870b2a161b5c08888af00aa140c429851f04a6493c8308fdb17ca2da40c386712cbe354a0c4c1890aea144481285e100561c0c008802500ca0eecb1a96e70db62d0c380870b2d3622bc162880105e600bca608123242a104c2c085471c3a4b5406881ab2aae5fcc3e98247069e23047c88b588a8f104c9f0806507762e0c1a485c30b363974b6496590476127c013827719561f4c680824721322d82179c5750a220194170887704aa425423f8d010b8e4aea158d24f24a6115c78e4189804a409401580650e060044ab885e10db60624989931505c219546014189a04a10a49c8802519be0044812802b00ca5b9c38182b1048e1c1445788010a5e14cc2f095710ea65604138865519be0eec3818dad01a659dc0bd87d303123e445b042b18e06004401582550bc2598481284292c6a0d2401a802500ca16c481285330776178436d8b431b5a1cb4061962f2332047caab80270fa63eea135c71f04f90196bec80550d750096b84802b00ca5bf428885e12cc255c481296350db62f84af185992da63dc42a3847f0cc209ac13b822b2cb205c4012426b930a3d9cb434065aae2195403296fc84a7004439741898ce206241a794c318a106266878d1b171a1ff2032c02b0bc25984bec902508525bec00892c304a6098436d87030b6256ec1a4827104da0bcc393823b25c2009c05f80f7077214cc65590af00ca189452586af24a501967e990d32c7a552c82c402baae21954008902508221784b73818900560194605826a80cb00acb73946d115a4b44457885300224094208818917d500ae0c4802b0d9e1b54008902508221784b1a96e70db60194213842f240a0df48748f0508fa1c2c45788b91002214c40d857f0ce60ac430f8d6285631494482936517460ac4648461f99a6321c5c78d271cfa28322bfc57f17a62c7c5f6457f920a2f8c59182b1178d01960c4902500561044b7387030e1622bc429806514aa15fa30bc61f182915fe553890517fd0196b73870b116e21fc0c490250056104403295e305e9019638588af10a62a9c339890500c9062601590250bc258d4b73959f085210c490281890afe1c2c4568bef148e185c1a88de70cf2312a2bfcdad067203540f897f283131b6c01586d50bc24094218963508524814acf96e70afe30842ba870b115e22dc3da880110fe291c17a86170ede37545c08d5b1cfa0622610c6db0daa1b3c2f090e92df6120c06a9768981715dc60c426ba8da22b496888af10a609ac4828c0b17465b946484c0b920a19cc5f88bd518660bfc61c426ba8da) (ReplayFast.packedGroup 6 0x19bc5f786e90e0e22bc40081bd2f825bdc0458ab325362a720ded7c117de1ba404587070cee4f1445781f910021ba42f8866f16ba2d5496283812f6a1dac07493c282c70dd412b86bb012e02542f68083240a482c0ed955116a611dc334411381162e74089816304960d9a0b1c08b02262fbc0b186e901161c1c45687f5058e0c2c33b88b910364b445ce824b037e19bc5fc89750379092e1ba825701961aec2f68083012e48149058ec3120906fe33b86e90e0e22e440d88ad0fea4b445948b1a82c71ba438388b9103622b4968816317fe1ba438388b9103622b49688bcb0cde09846358991131e06f64eb945b1efa06fcb244163965a2cec59b945b1efa0bfc156867b166a5bfc58c411381161a4c13085f30d021ba416396f70e0e22bc45688b910024b443fa881b0d8a044c94d8d470dd20c2ca2d8f7d2c92275c98c80e90506132c0de866f136a4dc2089c6e90e0e22bc45687f52dee4f140fc81fd27be044c3378d848227200448982c70dd20e3c56c977d27c64b3c18485d70496058c45281130fb91b1604586e90e0e22e440d88ad0fea4b444578801278a09843f392cf0d8a0f2c1e480e90e5e4b1444c952b1d4a4eaa397cb5916aa250454046c58dd21c1c45692d116ca2d343628b5e8d0317cc340872f271a2e4c5f693ee8e5f19bc5a34681811619bc65f45f38d2609840458b9d18b21c1c45788ad1172200496887f510363e6c2f9872f117a4b1488483812d860b349a283cb079201840f2828901d2350c34081670cde3242340cb3b166e1a047be48bd8cde318a397c47d2b5e318c632949d17f61cba2f9cc6d18b6313c2f98ad902c222f2594cb2b12762ca4540c2ff17791b162f38ad88c971aec5f080972409173e7be85cf13ad17cea0d8c6c83ff095c0ff439f8a22562c990408b811609d632595908117004413a869301161b745ce857d260e5f2a045c693073e0de42f9874b06d619bc04586e9220d022e3378bbf011517ce5cf85f28d6f15ec6d896550d921b141cd45f384ea19bc702949b178204bc045439f8d260de4540874b0be60dae1cf836a8be72a043a586b706f22e743378c8718aa325c63186e90e0e22bc45b88530be621fc648933b19161b1c7879316950309d45ff46b7973a15ec6d896550d921b141cd8b9d04ea2ffcad1866f190e315435b8c63150232425ffc66f193d2f2e337867717952fee33d954697ef19ecb7f490988fa083487f86d112110e6e12b956f2806573c1cd427597de4fbc45788010cde1a4c1bc82bb019609d4123977d15392fbe3378a90969f348cb788b4e95b34fbc45788012c525df433d8db28d2719bc5c1459784ae5bfc34981fe85a30b4412b959b0b2e2a0c018817885bb0b7456c4bed915e22e43f68801103638025f5c2d717c12f963a491b90dfa2d4c39e966f0b3a5a425f1c6fd0d1e08845c44be1aade430c0654bdf825e0bac2fd90888c471b74288955d0c4509e6aa2827897a716041bf9632978f1fdc3f685f721692ef69e282c7293a564ca2d838913ae4c6434081a121ee5ed25dcc673178d2e7633a930c97370bc49a04ad195a22b7420b8ac0883b5ddc20e4b8d8d2e23725c2c33b04423aaca59940a970719dc5324b7b81f613ea5bbd65d16e719bc5df4b6985820ae478980d68e4f4bb4013804f29e10fd63a88f130e4e0fd25b0cc85267a334258fc7492d392b662f78d06954f1444c0b4939803a24e22f5c2db1735088e2f582228bdb17b4710420b8342082a552c0112bed2a8e286965a8c5700443154a9780225e2a089c05f0225295606196d8948f0a6c8264a2781d64b7a49cc0c52e492426ac2956691ef1bb447b473183221cc2482c0f32bd522ee29b80592d7d211620981452d510dae12b836b1211185e34793508bcb095cbec806516fa007401094f10b2e1b4c5bd959a8b2f0834a0184828a831b7468a44319e02114c8e24429854e0fd217ac085011215b2178cb4300490b3eae085e4852b165c23f8f70804b009414a86fd05e21b6cb1a90250bc210c4214953b2d8d0a5616790250ba65b9c0158707116e21fc45a883708220a5442282f50ce237646f18e551b290bd66f38dbd1cae4af47234295859e40942e996e700561c1c45c881b116e21fc45692d1116a20dc45788010f6a104400882f504c2291c14a86710a8236246c693391b1d0a5660b86172f5a0a547ad838327fa0b2470483bd01d20a1c64b898f2e3e4dc230bc9051aee353c8808d5a85eb174c38388b710fe295417a86170cf237546ad96c517010b3e1678b150ce22b62167d0250ba65b9c01587071172206c45692d1115e20043f6841100220b3c5238541154622ec49c86711a1e529c6c749399a2638045b948bb98ea3174a538c728a831c1c45c881b115a4b4445788010fda150455288bb1272347463e8e0116fd24e6a538a969177347c63f8e01170115062a087071172206c45a8837115e20043f688bb127219c46a08c9d1c022ee249cd51514f62a74164829491772acca8a8ab08a831c1c45692d1144e2bb2167d0250ba65b9c0158707115a4b4445a88370822004452a8541059e2c7c5b08aa716ee2da445d893896d33054a538bde96c3304c68e8c7d1176356258fd6e7163e2da2167d6e705e2409401285e12c6a10a4218953b0ba6150452a8579141a0b3c01a45419b2219c433c8c04859f)) (q (ReplayFast.packedGroup 6 0xb0442d42a18676088411d424f81520e641d1868d0ea2027c19d82fd03ca56f41508077049e0b0411b802325da46347f3801f003a013c992815920da57d4aa590e4849f093c19d865b04790a86127833b0cb60902127c33b0ea256f41cc83a1078a2814497824f00ee08a411880231fce463490e87e7246a43948e5828100be064c9b9424f87320cec50285b10dc20f141158023231a3ca487291cb01c600f40c988d683cb02a41ea868d0ea2173405bd7d10e4102a6346875106763bf404f83c50a9a15e4054840307de0ae43c486090dfe08845c28eab0be652cc19685d52ba6097c0ac9753031e1ccc1508037085a5d541f88f6f07ee3d7415980b7131e079490d84c72431079617e944f03ca22643e793bb049e445c1a68fdb04ce47024c7d1ef098e47d21fbc2fd1e163c7476f83f71e290ace17e898f27320acc1479216931f591478591eb051e50b23c4c33b07de0ae43a884030a9a3bf432d8023231a1f9c3c482291b02263a3c4c33b24ae1e2412047e7896e1a7493684c924f51e26497921d051601fc79491cb007a038c0ca94128153027c2a686dd0d1a59ec19d81cf0b8a17443c480a90dfe0884b838eaa8f134f049769483003a3082054c68d039e1d4419d8efd013e1e24a2e865b004612dc92b927703460904b978f2900ba49d4073892f243a472cc01803d0ef202a493647898676027c370c65b04891a3604f854e86070a0c9b942efa0d2418c2279064813f1c0c19d809f05120bba169cbbf1d7e19f43f442898e9e1f9a050c1272a91027e050809f0d19084697680272d29027e19d83a30a921be41818b650b4a0e849d3874f013e0aecade9011260651c497b978f0a5e1a74a378f1f1b3647d4793926b123249e204fc30307460cec2a486f916ca05ec2d283a10be65ae41e2932504220b041e983db046e5eac5ce84f7013e3c7c6cd91f51e4e486c7f291c928c20a2406d878884230c0c19d85490df22d940bd85a5274e0f1411d80772f1e5fcc36996d52b4e4c4400e8cab25da4b8459280d929f23b0461d943d23662caa072d23301ca30ea050c6f90d1a5ae4115823106060e8c1d0833b0be61d3c10893032b7a4c943a7833b26060fe438f95bd0a924e9c18186f9078a2d745cf84f7014251bc16984f70b4a05ec5ce8f1f1b3630ea108c68d2d7208ac1d183a10e9e0cec1088eb125ee56f2108c3a30742035c06c82110a920cec37c85f306060f149928c3b26ee2cc4422468d86060cec86c93a70df21b645c68b5917061b8409280d10d1a5fca5c6c21d274e0cecb5c822b07de4c0c34e941d060643644978549078a2e34333961728ce03649bb8c3ba466486ca1e91c89873418482a9019069a5b6a616c6530e2d2eae6218e97089e2db681a9113206a3e6481142d596da0b545d546a1a90a440a1c3c6a1070d309e2bb901098471b6c2f08ea905c1308650e839330392cae5918b210b1a2caa60bc6f90e9a1c5a60ad3eb1d89304e3a6943a981f1d44a1d942502a10bbe62082ef182130362bb847d10ed195637f86552d15302e1339212980b1784b684c038b0e2ffe2da95bf1d892b069c58ac097f71be4329968a954f1784b4d8aa72cc254ea5f7ca5117db19cc5df4be1884e10bca9d4bcdab8212c25e5c09502052ef61bc83f296a32d4427b4b5f8cf6512a59ac003176a09a482946e18dc22e0a42dc5e7196218da3f3d5bd0b9a4042177c6f90be65ae49d386d916520bbc3a8857b166a1c82177c6d90ea215ec39093a716520c0c5ae871f0fce151469884f305de16bc5af8da9003a216c06b4b9f818611dc607973c85f30be411d4b3188fa15dcaca856d0d9a1b4436a95d32ac20cba181c2d707320dc418142d38aea1abc598814502ee00741694b9d8b4a13dc0a083c326ee46a48ac908d28a23d325b2c57516ca1aba5c9c5350a192e3619c8b8d06550b6616c9458971b585c17c4b83a99248e25b2c6d12daa574c70e461f83a2187a58cc50d0c6a4bea42dd2ed163113ce061847709e6216a5afc1590b5e36a45af80d6966b0dc415c83d304560494c0342ef966a0bba5afc3a121812d7636882f916b1186620d861896b31be436c86d10daa5e6a19cd5d306722cc25aad5532642398c07a92e6966b1704aca439f8a222cd4aca96f50da64b54ae992e7065e0e7c9a94b4d8cae1cf611085e7293d186622286f1262e4ca442b85811116186439e4b4785ae55ba464c58711911b1637e86c496773404a7d4b318aea2cc21ebc71907ad0d0e1a18e451c2636ea59bc2d7075e55ba1f0c57d07c2209a59ad5952da2054cb7a92d50362243a598c5111c392cb6ae996f496530e94b4291b92cf62e3406b4b1b844242fa58cc21d04752b6623b968e85431bfc2f385f30541186633d8618941b0b5c5064a81812e24024c7d5f9048257ec027981c920b46e437e8bcc917b12d4259847716911f9e0e78b308fbb5ebc33586910815103e83b86dd006a5524212847b081d1cbe2bd9665200e035a362c3af11d11a06043937a8be700bc16c82192b4d01cea13807286cf0374a6e430b80fa2eea177c47d1cc909d628885a12d2507e628482ee81db03b471d909a81db06640ce90e281cb03b40728f2483b7033c333825d006906fea5d97410029022e008808a837b3f0c30a8ff882274a2c30a91fc811709d43378b9d0226022c0b18b828117) (q (ReplayFast.packedGroup 6 0x1c6438f8717046e09f2072c03d0a9215f4608403d8a9e15245ac803d0b4a075c03b86f90a3a14dc02892ed017e2e0caa782d72b4e0414ba084850271003601280090a9e2d642a4803d001a210c07285490a62153c120823b0e2207cc75c82731179039637c823b30262e0ca66854327fd00f637c83390aea0cacb6a8331210643cc9a9856a801b00f401281d70012153c5ac86f90be615242d281f3172618d401a953b29920cc4ae981b32b36553c1df80d5054e13fc006403d804a00242a78b590df2152401e83392daa08ec87998130d5d00f62d2802503ae153c37c85f300122d642a481f3172618d401a823b29920a6459d82c3020200361ac8d9b05410026012854f00120034acc931b046208ac185854f001a4c6c11582310a92566437c86d9004a2e4c01e83770a563c7c59f8b5527b2407c18f90b70dae2d4c32f9436807b153c0eb85490afa121498d8231166e098410e821901ca00f42d1827501ae0254c088eef03123e9201ec7470df2194401e40e58afa040a01ec42d0a5200d4a9d8125024d00369a0854f0df200f438b871b001a08a4bba400d8442153c01e85490df21c5c38d8719043a009407283770a56003459f821d048a3a4471f93a116a209bc334400d9726075c2a786f90e2e1c6436c82fd095212d4029813b201e54ec08281152982566cb0b839f077e57fc1c88d9b031e0034793926107a2438a072c03d004a566425482190a9203941228b4903ce41dc29482ec83cf12a42d281d70a92147424284db1632129c082813881cb153c37c839e807b153c37c821d004a08c411580e5027e14d42be803d167e5484a6681e700a654eca6b832e83cf53340eb826104fa44741ba8145072638749bb8f271fca51840f3403d804a0864118822b01ca0ddc29a813f0afa153c37c86d9043a12b425a8f1f00a641dc09d900f2a760454a60832f0cba198c065839f077e57fc6cd818f1e4e48cc8e4926b226249e401e8e4081cb152411882190afa0394081ca8107e103961158b930afa147401281d7046212142a786f90db2087410c842d20ee00d4a9d81050dae1c44065839f1d720d342d28127064603947b5813881cb16940eb810304e2128474d83591b3648cc8c583c701c90d662d293772d6e3c9a081c4b10cc609da004c10300123042081c54f2636040c2a4400980120d6403b854f0df21c5c38c839928520ddc25a439986b201dc2a785490df21c5c38c82190732240425a807516a10e662a78549172600940eb835900ee147437c87170e32121410c805128ca4bb401a84b125aa041423e813887234634252918a82734ddc09c43598a9e0d642a44009801215221acc57d043a00941ac837711c50d665c9802503ae1be42be84850a3a087410c8245058603cc08092d507e212a42168035020a0e7c6cd81388207088401282310456196c004959902060c2e27b8f1f2e82210c18581d709ee5c4417e924107863c9491891c721c2041c0c9815686170c8c68242f98862470a0aac4d1216d04e68358fe510f2462a092c32302aa4f62081c57d0e8e1b7408186d50a2a04e41d797f482071d1c75c837d075e43cc49a96170cbe040a004c0091822086483b82210cb608ac118821d024a10b424285110b4a1b7437c86d10e225fcc75c835906ba0e4ca8480d3031e2cfc34e8f1f1b363c9c919927324f2450c02e830a824b0884368822b04620be2004c125001230420f9c5a509ee0f0c9bb927282070b5cae9912c8013088432d86f921e608ac118821d043200941cf80090206198c1bb882700a60f82081c5a50afa12141bb810300a64e4c199936d201e340478f94cd01da366c767923324e649e48988bba82070ddc2d289bd03ae07cc47a40098cb61be41cf85a503ae15f4879863509b6103c38881051d72040c32f83590cc60d7474d8009066607cc9208d9b231500260eb84851956002492a974c801345dc8c2910b2316461c8c789e1050a13240044103820602642508d010cd1040e08184b10cd206e6268869c820711dc2d4810301ae5a3c0aa816f037104960928c10869b3e141c841258442196c012837d0e223ae2012c09f19f615341a6809f07320e8c32a857907e600940929429085601dc97541258db60cec11d80252b3e0f74092434d869a027a1ccc09f069a33ec1cc854c8747027c67d854d013e0e8c110942500490fce3b3802487e3016448043a3813e0d341ccc57909ba303a1a6ccfb0a9d0cb62bd84f285673834b8a42a19e4e462c8fa927924d6038c48c424f8e32406a054cb9b1121027e19d809f0dfa2ca446e83a52c3256642bf80a9045608a471f84a881530cec04f86fd152a3f641d296190afe24bc10e968507e61c7cacc8b29078a0fbc97981ab25924bdcbc7946f1e3e02a41c9832f1c5639ac01b805718720a845288635049d0a8617e89d3236642f4a119116849f296433881e58cea30fa054d5d302b2234cba0409f867602a41d1824f04420a8404f82c1046e4bb400e81592daa58fa04fc2a101520cec12786ff0be60e64346875103ca56f499282210746027c1fc871f056642fc3b9854d042201d407d861f302e54ea159c75106760fe438f80772b7a08841e282fd2ba60564a668cab003a4bb407d85d52886154c5938f192366445c5da944f0f9e1eac7c08fa50fb245da150c24f044202a41d186ff0542) (ReplayFast.packedGroup 6 0x1e0c4f08a05149e412c5408f0b00ba01ecb22898f0a665e5c1df91eb23ca46bc49287e3090a060c98a9601223d2a062e084f7090a29a649291ae8f97060c88f81170f95278626491f901fe45a407a8fbf140a293c4f0904a949f1ddc3c19782940b065c0ca91f5223247aa4f0d1ef0ef61f0c26491f901f63c2c02e80ff22d203d47df810123ce036405f89e10982263c8f885c122320e548f5911f078e54124f0c77500f65e5c8f5911923ea0e64a6690c4937b19848f849599f4e3c2a4aac36323c913268f784c90202479c14380fb1e1603d47df803900f60364a0980ff22d224ae0c881931233447c46dd5d321891bce73a87208bbf194c2ef442f8de60e2433e919082a740942f0815304aa56a421785168bbf1be436c88db0bbe10bc5f090fb2899243e37b854c91c7572c55d4127ac5e202c7519467024d2356ab885e111a9169eaad890f0b4d2356acf86590a99234e5ee869c917b1444606488f8b0a059c4474877893213dc2a2843290b7038c9c4480facba022c894480d995e1a7e0458bda85972a7c58b82cb15690e1e2c3869f070d1fce2c3941521991f9e2b28bac8fb30614020810900fa018c26482870f261e3c3d7878302d602442a9848509051eae26796888f131b4436981268ee714cc6c344e3850609a403d806309764dc427190048e331c643b990f522051dce228845521e11c6687e90f908b643ba388c52908711b8659a8a4e8d8b007cbb9460f80fe53ca305c60b046e08a430791cb23ee4ec493d460b9e56182c30a8f2904563c2a357c5530b491a36008963500490f562aa8ba88677004419d802487431d4438f83d50ba90cee34680110b46006c014963502760cecb1685a30d1a0e841d286ae8677020c04283a506763e3465589550cde2562357c0c90112021ca72973c8d57060c7f3468d8676004401280870052022406281592c2e19aa30fc65b004641b22d1c2d7220a165e00880248737473491b82691fd10e5e14984cb072e1c94407420d8bc23aa436d83751212095cab9820d210e482c90297d52b360e6c5418597259a59aa179c6f7185901962f08257204a0bcc0a980648aff1bbc18394d3268d150e42987ed17bd12ae2d18da30a86187c6a6857f0e9656e46cf83792b02368c3388d89204a12ac758457f9b46369c30f8d4d2b72367c171857f1b421a346cb8a851ce60aec75886ab2e361c643a88da51d4e0bc41f9858126c6366a355c68d1b2e368c30f8d4d06f23ae4bd9468d96d6368c30f8d4d2b72367c3398c011ce60aecb8d90a71b49187e6d1857f1b421a346d286410dca1c1c3398c01115e1fb4adc8d9f0bc2187c6d382f12b3e058c6cb8d112d4a2daa346d5b919b2367a32acb3703fd187e2bf8da10c3e1954688857f26661a348c88da305520ab40658c008d1b0e24661837f0caa34445348b47180119562bf93330706195439488cd094a2daa32ac57f1b42187e33e8da28bd70dfc5a345a3802231ba2bfcb431b4619bc6cf45438ce63002187c30f069113ce74c8fcb08ae3f3a252c81b0fe6201c700449b99ee01ba218c6cb0da6587cb0b44278c2a1324b40440f80c6020426093b483671bd43a3974b03663f52201cf231e4e155476f42b38566114422f8ef287f30dd43a5836a873b15dc2a38c1883ff0dd436d89090bc2257c12b8ea90bda482c90282a72b362a0c0ff92cd07390fc60fd83f087ef40942138b430bc2308c2a343f18022315a1eec49125c608521e8c0c1017e0ee20d9c1b3188d0efe06f8b56876f1bf42d743a38972121c9c2439f889e23521b0c3612bb10e663ce87630a7a131c98488d0872700fc03793ed01c645ba1c8c49b0e410d660d481ab1fa90d36b918ae886733f5449a859f16a50c8e2e2953117e90c2e3478b8885db24d440690b68567465422c8ef085431d346624299803a2ae213ad0b3090507ce14c893483cf3a545b684571d2d06fe7ef8e9d08a63f7209ccedf2282115c89e41259fbe3a7422b8fe2820701740318f20807b4194756845320c5003614182b280132b1c588844515e1001e00680070a9e1d1c4044007801a566400480070dfa153c01e804f00ae08ec78f80e59c7e5792003c00d0012153c08183b716b2152437e80e5000e53c42ba813900a25d047358d50800f153c98d80e5046e01dc012800916b21bf42f98125000e1c7c13e8c1082071bf42bf8fd4800f13dc36281d700ee1bf42a787470ca232ac98d86390a92566429b821100a25d0405f8b951aa2056449582c5000e5d340818a48800f32ac81690bb1f4a3d4c8c5910b230e041c003412580ee153c5ac86d90a921bf42be8b930c6a0844a9d92e1172a5e6c85b865d0961039600486c5004a075c2a78b590a921bf4acc81250a6e03942d181392e8221dc0bb8d67037e32aa09ccb930c6a54ec5968330824b15f4297980881cb153c3a3800916b2152437e85f30d8a009429b80e500aa0494beb823a824b01545c980351d7217ac1be8271170d03962a480090a9e2d6429b86fd0e8e1b14328802503ae566465580e509ee5d049208d512e9a292416281038bb2290c52294491481039636286fd0e8e2d642f98025172618d401a85eb1d720df411d826d057a59645a992250cd100f629a813b2a761aaa006c54f169a00342a786f90012009401e9311009e14d4b02403d80ee153c37c80e5007a)))) (q (q (ReplayFast.packedGroup 6 0x5802310c06b0ac645a48f7814901e6479c1df91f309760174bcb87750991162e009811f2815158e31091ed0176030c06095d123ce02fc97b8fbf01ee3c2c00980cd077e47cc7d3877527ae158c242848923e210143f3911f0b1622a40c2904b0232015c01a81f11409158e06685628c4302ec06180c12ba2479c05f92f71f7e03dc78580cd077e47cc24885638b16584a278c55309e1139600986d30d9e1b540608e7f04c2099427244f1840647c2272d49723c9132678584bf819a5062223d04b002204643b940b3877e124c8f940698f96412a025c0b3223d004e02591ef088e3efc009806923da0efc8f980f923ce033425f91f90d522b0a25fc063077e47cc25d8491099247ac25f844a899303dc8b480f923ce01ecbcb878114d112fe02283bf23e612441fd80cd0aa612fc88f856523e2080c41f88230843564421044bf877e47cc24880f722d2033406c81830e62209408281090a3a412c027813c80d3004c07b916901f2479c2238fbf00f60efc8f991ef0976018c02580d9018601440348485091247c420297610fce10d42a9911f0a6606448258f810fb21ebc8fc87e30f2501a600980f923ce111c7df83bf23e647bc06691af124a1e2c42790cb00d247e2009c4471f7e0efc8f991ef0096030c06080bb029245a4ae8801323ce46bc58b94051249004e2238f0b1f7e033454a804b088e0efc8f980bb018603048f7814922d257448f380cd1096004c236c4e51585004e24284471f7e0efc8f9804b091247c42b191ef097603340608e7f2ff612fc8fb91f90cba198431086d70e6a004a0a4cfbf1e1600e41df91f30976033406c89590f0a1f0441f884b08da47b40a484eb0fae1214244911f2ece47c20a4c3bf23e616c45ca85530926036405f8a09012243240a4446d89761244a97867309d9111e06680ef01e23c2c8b494190eea111c0668ac2888f1d8c02580ef01e20f748f6916901e6479c78583bf23e647bc25d8063019a39fc35486b123f247dc22391eb298e182431094350a5256dc8f8444786fe0f1cbcb83ef13750f76078916901e6479c0778f0b077e47cc8f784bb00c6033406c803f2a8601bc30487750efe1de440e884f07ba1aa48fc94c723d60654c01882d137a47921eec3bf23e603c48b480f323ce12ec03180cd01b2590427891f10b620e5488f807d032202945ab84c88097012c8f780bf0182030c1df91f323ea16cc8b492f71f7e03dc785803901fa479c06683dd23e2111c272846d23f20a1cb5791e70b1709a48d7444787ba47c405f80c101860efc8f985b322d24bdc7df807b01ee3c2c02e80fd23ce12f4066844704ca479433091f9050e1aa45dd8e6f0b1652b44264447817e030406183bf23e616cc8b492f71f7e03dc78580cd2c250f761df91f30b6645a405f80c101864bdc7df80f71e1612f41ff83bf23e61224066846f152a20fa025d1f523de111c7df804b22d203dc1ee8a8323e10f761ee846d81fa479c03d8063077e47cc25e80d9017e19848f2828113c24eec3ef878f2cd206748629589223d012e1ee807b00c60efc8f984bd019a03640cb846d00964ed43c7884712b24eec2758f0b091203e48f88a8123cd11b61ee83bf23e612f406686831e1603e48f38285050247ac8f2878d109621249d9883d0cc247c41ff84892e161ec4236853d223e154c862836302fd1e3606683bf23e60364275848913791a0e1df91f3097a033406c89591096124c27543dd877e47cc25e80cd01b20f748f883ff09121e321eed1f9113a479c07c8f0b01fa45a403180cd077e47cc48c83dd1572230a1eec89d23ce03f48b4819701f23c2c1df91f3097a033406c80c30cfe1a0c1ee91ed12b2212c43884eb0b2212142a9967092b3033454a4919a2d201ec1df91f3019a012c3ba8958913b01ec03183bf23e612f406680d9050e12fc423888125a6068448c4447a3de018c8fa80cd077e47cc07980f123ce45a444e91f10102111c8fc82870d52289a223d1f5019a111ca6a9598888f47c4078916901e6479c0778f0b077e47cc2238b179e162d148d7444787fe020403183bf23e612f406680bf1cfe1dd43b19797286a111c8f586090a7a340486287370cbe5422542c66123f122760789169032e03cc8f38063077e47cc25e80cd01b22a1425f91f90cc247941408b57162e4ecc44e4b1781e6479c03180d9001e1e3c9dd8a80913b03341df91f301e6479c25f91f9097a036427584850cba03c48b4819701de3c2c06180bf1cfe111c44e853d0c1243143308d0123ca1c8c86a88730b22154c20584830dae00c437e815e950b03c48b480ef1e160efc8f980cd01b22c5c5424b19aba6447a58bc0f323ce0a1c14084c9899247e255cc84b152b1de47d34a8580ba212c4238779009600040374a839e1600e41df91f3097a03347424149a0961f2c8f840cd877e47cc06c972723de03e407780f700c612ec22791e71f7e45a48f6807b019a1e0c03491f9050e24ac3c7406981f2479c1df91f3097603dc8b480ef1f7e03343c0881d27ae2a0c034814923e101a607c91e70cc2479403491ae95070efc8f9848923e22a063308a05a3ca2786ae691ae819b01445348485091247c420280cd086a14cc82540cd819a46ba3f1c281099319848f243bf81ea03ec7df8f0b298a13248fc80fb01fe45a407a8fbf0202479c3ba87770ef2) (q (ReplayFast.packedGroup 6 0x12740a18fbf0f0e03740c387c3030613fa0d5c4cd002613ea0c1c5b10b82071c0cb91f482ef00fc5b1904a828700fc8258485093a04f65048fbe8233154c2d440f98a7a236a066c013010e41f48fa803f209639e426891691ec203a40cb911f030215540e397491f0102ce01f904b036a06ac0d890c522d2447c0c0889680af4fb4a1383a2809f013c008813a807f004c05995111e1616c48f7803f23e65c9c25d80e7019a47b42998057090a13ac07c884a80af03348f680e7016616c400995572d3e3efc2028fa723e21dfc24488be807f00fc8f68f6b1f7e14cc02b80b30b8247d42e891690b963d2c741813d0932447c08d91f103061554521403f816617448b485c123ea065c00995111e16038c4c791ef00c616c4229803f00de1dd43bd877907321f0c86285ab022a4efc0ac94cf120646e48f593b507162b1a066c0b30b6203349f69427270904460098026821f3e9c06d94fc80e703ac03940a58026029414291f920fa47aa07cd46b1e150336009848509221d7c7df40bd858e5cb499e40b38a9202f48f980cd017a47cc29991ed01f2147400995111e1600fc05993ec81f3004c22e95111e150336299848f23d902f627b84852fba45a428e94290a663c2c8f6964501c600fc03780b38eee208420f91ee81270044012815c811f174459f81d480d303849fb809080972874862403980265ccc8258013004e447c0c08077235e3efc01c91f7046e479ca07952523d500e68d791ed0bf247bc228902516dd0056008813e8027012c7df80ef1e16017407991e7002a47d401c9169032e0efc8f985b300d212f400980cd01b202fc04991e5011e0984a0c81110eea1dec3bf91eb0f86213c1b081cb1186447c15592d2812701740cb84bd16ae1de4a0c408f80963efc0778f0b00ba03cc8f3801523ea00e48b48197077e47cc2d984bd00261b4c36786d501b2030473f81f104be525c1af911f23d601f41e39386809700548fa803922d20efc8f985b3097a033406c80b309d621243c1804b0122010c8d7404b811e412c01c916900d202fc0c1804a811f0efc8f9801523ea00e48b485b3097a033406c8041030e07148f6808f28720242047c069077e47cc0618485091259c48f84039802a47d400980c3017e030497b80fd1f7e479c047904b017a1eb401c826104ca13948f2911f033a07c412f81850212528201cc0bd0f0a02fc06080c325ee3efc07b8f0b007201a41df91f301b254bc44d809323da47c42429670817b02fc06080c325ee3efc07b89591e15023e034801523ea1df488f819d017e030406192f71f7e01ec07b8f0b007203f48f383bf23e600548fa84bd019a46bc7d393c704d21ddc14382810f0647e48f2889b137901a62a98069011e447c05e8fbf030645a407b80fd047502f600a80130daa154c04784130ae2447c03480bb01e245a40c0904b0232014c9ad84812a79023e1df91f3002a47d425e8013017e048c841817723d60d940d191e5011e3efc07780f301e23c2c8f3916921aa16cc1e387c30b55023e0098069024602fc0bb836523ca01fc84191eb051e00548fa81a3011e3c2c07b9169030e050c825408f877e47cc00a91f5097a033401c973080d30efc8f9801523ea004c06680d900d23efc03d80f922d203dc07e8f0b23ce017401c810f040643141c9976d223e1394190808f23d602f43c04393952a1eb2190d0830025080e08f8a1c821f00548fa8013033a06840d1911f218a47ac19095c681f301a47df83bf23e600548fa84bd0026033406c80bf0b66065c08791eb01f243140e291ed0406163c43887a12d66111a101c0152dbd072629e91ee838b1244a1c8e60821f00548fa8197077e47cc2d980691f7e03640e3801523ea065c1df91f30b6601ec25e80cd01b21ef43e2886d109e16442758725091247e48f88661051e220403191ee80d30efc8f9801523ea12f400980d9017e03bc07980f11e16479c8b4805d00d203e48f583c7050a07243de92d3163103e608f832102bd01a61df91f3002a47d407891690b6603bc06c90c5112e1f043bc84c8802b004c06683bf23e603642b191690b1600548f680f91e160e4c01f87750eee1dec3d487830f86071488f80691cc24f440e38fbf0b6203cc5ca91e70aa60f1c0b591eb021e12fa034c0691f7e00541ee91ec838b00548f680cd077e158c07c8f0b07261dd440e801323e602fc09181791b7213c2034c01523da03341df856301f23c2c1c98775103a45a400991f3017e060c034911f23e2048c0bc8553040503e62b19169002602fc0778fbf01f2060c0c3911f20965fac0a1c04f296103e600a91ed077e47cc0778fbf092203e48f380130ac645a42c580cd1cc21e043c587a9109e432c8fc8143204e420c22590c529be447a0a1c3bf23e603bc7df801523da39843c387c301f2479c009856322d2162c06c91eb078e071200ac56322d20054785805101de3efc0a180cd1475050e00980bf0306061c88f904b288214cc0a1458b832a064c8f584bfa04e4312034c18700d10526891911e802b158c8b4858b218a064c035805d00260efc8f980d923de12ec0a480f323ce12fc3bc8b5723ca07c4310808100fa47c488f812300291886009806b0ac645a48f7814901e6479c02e858b218a064c1df91f30976036425f877916ae479436a862123d602948fc97990246) (ReplayFast.packedGroup 6 0x4c1428281050e47ac8f291f9019a1344a6540a5a5fe1dec0bb409b814a431401f904b01220724b5987a10f82026c05980a7112e16c402591f1038a3efc25384f68167024405290c5039200fc8258107009647c4261819701021e4406e80e31f7e3c2c02684a71309029602591f10122130c0cb8081007e412ca328f0b0076038c052911f035a02cc2a9817f28260386042801304fe035c26891f905260a344aa91ea816747bca328f0b01c600fc825809b009647c45b187750ef620743e190c90306121427b40a59e1600fc825804b23e232a4048409b807e412c0c38f6b1f7d0246048809b00d205b4b93409ba3ea004ca914091a3ea00fc82580130122026c785803b01c601bc3bb8783014a133c2e084f9090a129c09e40a5807e412c8fa809b1e1600ec071806f0efe213c3ba87a90f3a1de4048804b23e247bc2608063010247cc0348fbf00aa02cc86281070326052c44080a5036206dc88f91eb071a51f2059d1f5012201a47df8055010647cc25591ef009647c426083ff007e412c04d8f0b0076038c03787750ec61124378877f109e1de40318081002639fc0da80a50322162c0ca911f23d60474ae3907d064e47e4a198611006a077c3aa810b021a218428740a58106012c8f884c107fe1d8c22480630102004c440827f014a035c8f384d723f2183c33f91e5033213b2034c03f2096061c034409b8026009c048c04b23e247bc1ff84c123da02cc22480e10262024407180e923ce38fc30540918262133c02591f123de13041ff91ed01c2026c3df879f007e412c0318081002624ac3c7827f026a4314083814b0122020c06b87ab036247ac88f8385279d02460098131099e00fc82591ed0092012c8f891ef09820ffc070809b0eee01bc7858063010224ac3c7827f026a431427c84851f7e061c0f88945012104d60da88628263012c8f891ef098247b48f98487007e412c024804b23e256642f8967881c347b402591f123de130401f904b0b6217048f980eb090e015c2758f0b10921e0c504816c8167012c8f891ef07fe130441493b31096026c2d885c123e603ac24384ea8137208401f904b0092012c8f88013013647cc26784f9090a108204dc821090e1082039d68d0b49012e0398fbf009645a401f904b030e01a426681430355023e03b8f0a80e747bc01f904b009645a4059911f032201f404d808f00e612748f9848501c247b40448013026209fc06b81b7033647aa098c44f09760fec03180eb00922204a18881f296d02ce04780130112026c0d880d70aca36e4a0b801d013209441d885ae813701cc24e91f301c247b422784bb009645a40758485007e412c8fa8135032e16cc0e384eb0302212c88f93b301f20772047c073093a47cc07091ed089e12ec025916901d6121401f904b09a611d48fa8135032e16cc0e384eb0302211c88f83991dda4312039c04b22d203848f6803f2096004c0d591f301d6023c06984b709a613548f791f5026a47e422781970b66071c0c0849f0136447c785801d27da550c03981790eea230c2a9886d0cfa1642047d1ef011e127c785408f835647cc25d80e123da0fec031808f033a1604025916901d600fc825804908d64fb4aa187750ec61ea40ee86f1016616c41ca911f00fa04240c88181026205aca3e8755257e142c16485dd265502ce0d591f301c247b49f6877b0f8612ec031819d009645a40758089007e412c00980b301ae09fc10a911f072a15943f385c30b5e00c4010840d16a62a84ab9809c842b01f40c8818110b506760259169035647cc07580e123da47d425e85b3093e3c2c22e80732a3d04d68f787bd011e03848f687c10ef24fb478593b323ea012c8b4803f03ba03e41cc803980724312047c0e104be47b2025c013011e3efc02584cd093a04d20cdc293150a0a3a025d1f323de03848f683211e164fb43bf884f0eea1d8c3bc80e700ba023c7df8013042a012c8628a1d06be069c0ae801d223e01f41b2819d033647d48f584d30a120ed472e4365897603848f6808900264ed413f80d709aa47e4307867f050e47941cf91e703331214b01404b8976012c07091ed06423c2c9f687750f3a1de4073805d002623448fa85c5072a142488f827f00fa06649da404b807e412c082810700950c86047816d80ee3efa047c013007e412c0b6911f030a023c034416d80f603848f6803f20960d7c862810702da47d40d08321273e09fc8f7898f11a214f43d387911062036c06f94e11e16479c228823723ed0c861af90c502da47d401f904b020e03848f691f323de080e22784bb11a214f43d3883129c1038601f904b06423efc8f7820323e601a40708187030a45a488f94831e165c9c24d877506be43141cc816d23e90d7e08e8a1c86430154009970e829304240c0879b28f9044601f904b034e06b40a49168821f5154037406980d23c2c8f9803f20960104b93810e80d30444034416989c211b2048c05f007e412c020801301224edc0b4827f2d1247aa034d1f323da01a412fc44f23dd01a68f991ed007e412c02091ef1cc21e14411849100d20feca5b4069897612442278068821f124c0874203893206aa0f8c03f209613648628193038a07c42428a091cf61e0440e8f83219247ba0f8d0c5038a43148f795392dad071601f904b2d661e7c3c1848d1411050e01f904b0026))) (q (ReplayFast.packedGroup 6 0x1a9409a80bf2b665a1c1a08da92aba03d407d95e30e92566409c813f0a9a03e421986d90dae159c2a58abf148228fc30c8a48827316644224135ab46049c27d9686824f1664352857301a6049cb4384cd2b65049e3a480d3018603542cc86a50ae656cc26a81f90e861b0c1ef41258b321a943a48573024a049c2b4847f0ae616643a486a5024a049c2b4962506f21c843618741007e54fc70395dd0cc20afc4ff96868263468c8cd84531df5049e366851906f61d02092c7490ae65b4c3639304816302c45ec4121ab3e0bc2088c011021b5f0453b88d50219043e3a5969682135f0453b8109284a0432084c109021b0434537410994e229fc53d8a730dda043c53e97c1021229dc38288af10a620cc98b410f94f6507c536973914f2043c5398a7b14fe29d4a938c152a51043e2f0839c821b19c453d410b8b46022a084c64d14d903e637a854c81c3238c3f4844529ed033e8a286ab2319033637586f11c4d02ce0928139030a5c42058c3f119e1029e38e86c906d9029636f9698813707440e7869b0d32035a048d4a30f45023e0d4978f0489021e96182a5044a00bc0f790388107252c7618fec80df070cb2f870b06fe4f6c45b406980a6402202bc66f002229dc3378add05c6597476c404d8dca221c30d404b9bf2012c3378cd91be9012e6fd804b009a022c6fa404d9bf60bc46fd804b199e013460f80571bfa1ba44f996e717161c1c45788ad10024b4403281531a4a37bc0b393e280af37ec0258ccf0dd2013460f8011190601a46fa86db00ae34940378b8b2dce5b7438388af10024a6c6af8379260e15dc6f781672ada091c13d84a329a901be0348df505e237ea034cdfb0096022a02bc04d00ca307a025c04b1bf659cc0348d5f00de3494041867b010e37f43478df70dca37e43388dbf0e0e22bc4328801009a307c4f982c90cde37d4047824707ee2e2c02b8354811f19ec0438dfd1bf21bf40268c1f13e65f146fa86db0bc2535423586711b7e17b46118ea9171637bca9d81670dae140c2ae408787061c22041cdfb00d2357c0378d25010637f40088c832f6e1bf42f1959708d65c0412385e10db627cc60280cf1d522e2c6f7953b02ce1b5cab685032051020eb39806f1a4a4d841c19367032e1c249f788b910360f2435189ef009a132c4f8821280df013460f967313e62cdc12b8b471bfa0dfc9f78709117219ec40d895f0cd20f246fa82a90cea4e3c6df809515b101a66fc866f0d1a37d202ec1a92f1d015e0b38dee809b19cc6fc404b8022320a024c57b173500fe2cc953f054e184a01cc0132e2e5f7a014c0c503621e2401a4013807245a402481a7007e004c50e80290242047c0498126809347bc01c916900264314024853d28ee47d2024c049009647c48f783ff0982013402591f123de431402483ff098200fc825810700c600e48b48081002656c40a788d1029a5ee40c782fd23ea447c8f591af008e11bc41f875d03c64794aed93e506c616840bd404d89d21e7a024c04923e6121401c950f22d10126242804b23e200e48b48489090e3efc7b391ec8073004c02480691f7e01348f68039090a555a01cc04900d23efc01c805d011d00e6048804923e603ac02591f10986065c040805700724ed202bc057218a01bc01cc04900d23efc8f7803900ee5c9a01cc04b23e20ffc3bc93b3009247cc075803f209653bc01c95751e1501be02480691f7e01348f68055010602448f985b301d6065c2c0804b23e200fc82580130f82212c0e381cb25e2060415580992856447c8f3826f023a3bb4167967f0ad1015e02480691f7e01348f68055007e412c009806f23ce015c043879f0f8e0264046826123ca46bc0f1948e810f00fc8258107010e024202bc03f2096041c024809123e616cc075804b23e2130c02b406f807e412c0838091009247cc2d980eb009647c4261806f00af13bc02b884a810f23448f7406f807e412c0838091009247cc2d980eb032e0aac0e587c100af47bc3d088d0809b01240348fbf012247cc2d9804b23e2015c0474049813647b402591f1007e412c0248fbf091628243c180a523dd012604d91ef009201dcb224049809a00fc825809b23da01240488197009647c4043840f27661de4037970b00723c2a052c04d009647c404884c3032e0204031878f010f0374071808f1f7d01360438f0b009a47bc01cc091007e03e429e8038810f01ac04d9645013647b404891ef007e412c02480a700de1dd413f804b23e2130c0099543073218248628087014a13444699598814b47e433f8ac2810f012c8f881ad2e320442026c0a7007e412c04d91ed0092012c8f8804d1e1647bcb22810e809b0134862803f2096021c084911f035a0384a9a4087809a431405291e7235e02c4053809b23da02440cb804b23e200fc8258013010e4794147828d03c647ac8fc8761281238fc3e18085010616c474581c6810f013486280a523ce026c8f6804b23e200fc8258087016647e48f780771f7e08dc24591f7141255547af40b3809647c404884c3007e412c00c8e3f035a16c488f818107a90296009828505020a1c8f591e523f2021ca04404d8162012c8f8809b23da0ff401f904b0092024426181970102041cb5994bf0f3e20f40528f0b038a3efc02680b323cd0136026804b23e246bc0f191e503d2580a059c04b23e2) (q (ReplayFast.packedGroup 6 0x1b345c4865a816702cc03b823704ed02ce12c8089016609dc7b180f1045e58e2078c379016609dc38d880b2c5e4bdc0d480f128ce1c7c0eb829d0476072c103981d0a6a014c12840b386f2202cb1781d706ea03f4139882f1cbe08d41158ea30cb60cac30b95991e3e02cc34f82b084df2034158425f849208d478f425986f251d2128c32b2a765ec419f865a842b18ec31f8ac28167151429980b30799084e0088a7a83f34c2c54c41f3802204920f8c7490b3e301c58f41ef853607ca0f5ca3514ae070c530418fa7ce2a6201fc671007d06063378d6e807f063c0c085e7007e566427387f303d319ec6bc4181830200fc0ccc66f1609063e01f838726f1060601f818f2b3100fe01f818107060e3c1c385870e4616c40ce84e7031e1fcc2da867b10f61fb440088652de606641a081e90bc2301433395971d9a16941238ce3191e55b419e930b030a49ccb818fe483d321943f68c0519265a9498583e902521d9a0ccc67b033230146ba41998cf630147668d7083030e1c2c386ed0e464fa446288cb0fda2004447887f269623dc9ea84e7018e06040088c6683030d0463b81dd18e1031eb748181261500fe0638eb5007d031e0638eb50e89031e0cc93a7018d00fe063819903d2352c273803f0fe507a69d38198818f031c1c389e70696161c2d88199068623dc2da838f070621ec6658d5d0fda219437f83412de632046e996a5154e3712063c387018d06662c381e91b1e3a9c0cc8d9283d307bc0f4834b0b0e1bb43fe84e7031e23dc4ef8b0f0b6a0e3c1c1887b198e35643f6866f0df20d046ed8c7d154e5a946e041e983de07ac0f441ef96fe063c5b341eb8b0e059cb79855910ca19f443d936b1b1d07a66e7818f1b15078e14081e32bcd077e2738bfe83bb1784ab886530739072654e81c919b206f20e5c011069107263378a9a838f59cc38341b78dd206da0e2c417033906f654f81ad835a051454d41b791625b9c38341ad8cde2a720d5c33f034f0044003419d8222066456295991476178409090a71575066e10683f90ca9066666c9598832b0e3c96e41918bd60f2a0c7c4e7180504c615981308307101c388417f8a821ada0bbc5ef141905460698150819b1b94066416d805e24e20b5c1af06c10016348800482a30354911414f89a229520a6d6730e15052e0948b4307e5051646a82f082870de4bd54139867a2ef209bc2bb2e3639ca093c167205256b2092cc970cde325433888d518f502d623c82e0814b075c2e88248809f1c54834403f8cf63b3200ac7490b32546c00a402b80ce1b84b2e8649177d00562cc803f1faa013c2b986f52d0e00ac3a48127016a0054052835b067e1f52052c0f9007d005601f85730db21d24390804f007e15cc2cc802b2d0e00542a29625014a55747ea81271d3e17a406b80fb016a049421980f50db21bd43a4835b0faa17ccaf180592899049637a8fd50e923dfc1ad8c130fa902d605a803f0b32013cb4380a50ae615b400a96251d3e3f5409380d701ea5b4c07d85e92aba00642a28125271e04dc32c88772b32152c55f8d2a826f5694bf381ea826b04d45b88bb0826b18fc3218bb2824b15cc01f80b50b32013cb4380a50ada3dfc33096d30daa0054b128e9f1faa049c06b80f50dea006401587490faa049485c4127835e56d4ba9403f802202d40279687014a00acb12812723721bf4a2b8019007e557406b80fb0a9a5a6c1879626824f00ac00880b5002a013cb4396250b320d2409a854d024e53c400c9465048904d609a80b5054a08940f792c3002200ac1a4804f2d0e08ac32d854d29aa0484baa8b0f04ee2ad45778b13158a299c22282ad245904d6008802b069202d400a804f2d0e58942cc854d024e53c400c94650475049e05f854d1ee20764a78411b837a4002052c5990ae613342689582802b166402796870ae6046cad180a5002a1dbc20940a5814a144400a40a5aaba578c05286d90dea1b5a052c7490ae602d42cc80a5009e5a1cb128dab00321a5cbe7955d2852046c2a6813b003e5984112948c816b1664015955d0e925ef4a9f87430d9a5b4cae28666809f15cc2cc81390d9602d409381350022046c027802b0ba20d2409f87731e3e04dc0908ac4827302d40088623027d04d62a28014824f166405a87492372422c0a28413002902d605a86fd024e188c2a64127816a1bf401f85d128ae5ef42cc8749211646e401596250ae61514aae869516a6568c72f92f701ee578cad986611efe0494bf386032ffd049638a82f704ee0df207cc5731efd02d605a80f90b321d243a186130d9a5b4c0d2962516a503e605a85991faa004407c802b01fe03dc1a48136816b03e405a802b024a03c41e895a3271e304205ac02b01fa508405a4125835200ac0e940b581fa16643a485730c261d0c366829b0ad2135405a40f9805616643a4857301f203f4092958106ea57cc3a1829b2c5e02d2092d4fb04b103e636d802b0b321d242b980f90ada15a40d286cd0e821f541ad96b081f3166407c802b0e921d0ca9f86cd2da65714b8040f989aa198434b85e1016a03c49ba95a305e2568c13b8150816b58942cc8ea3016a5e94b69402bac4a16643a481270056073caee81d114a6035a015c5990e92546c07c81350b3236a40928139005504f63208645158500ae01581508273237c07cc5990ae6) (ReplayFast.packedGroup 6 0x1fc47295690f664f24ad6825904fe278c33a89b500ca289213fc25900fa01fc07c88e52ad21ecc9e495ad121226d212cc07d00fe03e447295690f664f24ad692d10e4624c403c86710cde07a448485cf136626642f085df0a8d07a64d5806513b903e649886d9014e01f403d80f91286271c3a685732afe0a744d4897f122620143dc95770a8a270207cc93103d20dd4484806501f2276c33a8a1a83d3072403e807f2b5a096413f891b00fa01fcad68807119a529c49385e712620a044a686ed03d234d2140c07d00fe56b440287b9126201ecabb8545121509fe03e807f2b5a201c46694a7124e24c40f9874d0ae60a744c386ed0ce234d45af898084b320143dc893104b209fc4c89713143d09fe498807d00f6255c50f95770a8a27da138c0a700fa01fc4a095ad128509be49880a7135226fc4e38913054225fa12cc74d143d09565fb892684a349448c383c7245d09368af91270c2a4542114c6151f2903be03c80d705fa01f403f8f6f22564bdc07780f3062a0c4c76e421183f2272a103c01112fd07e633889be83e301f403f93c903e2271450c95ad136107c69e4933100fa020403f958f0aba56344dc41dd940219bc50341cd92e619cc512413983e22582053c139014e1514485834111ca05fc3db932710aa04340978e8882ff01f403d95770219029e103895d02721d4403d807f06f215044fc81cd100a07744db817f04ae07e4b5886df014e39b44c9817526b604bc73841f993ca257403e808100f6285cab1886b0f7655dc4c982d10bc219d451441dd86f201f403f891306aa264c1668337134d07364ae81390ea201f4040807b0f7221a4abb9563132632cc50b41398272246c498807d122a24440ce850b0b065004433885f26aa08a209cc13903f2073400888e506e21d3c85696c90aee04340ee89d50cf219d44b5806513e9077603e807b025e55dc3db88550a4a071448341cd802208440e681dc84534e9c49341dd8ce619c44b18c271355073610881dd021a01f403d8913100a1ee4abb81cc83bb084433881dd120e15d4808851108fa22f4aca96f502e241e20eec21113aa19bc61381dd0ce625ca0e6c6730ce20732108c0791466287c4da82110b2e2692108c07d00fe0b341c78357100e23349f48a0683f325740fc8011132507e60fc820792ee19cc51841f9840e07e44fc420780fa01ecabb87b32792244c4db890913ca19d40328a2883f328c433889e512121004215866f145104e603e807b002204e44c981f9136e244c40287b912ba55dc0c689f9025253c410386dd0aea4c1c4bb42078cee28a433c842b13c907e63a5801106e2282c4ae899300fa01ecb64905b13f104e6008813903f2258461389810ce226420fcc01103e319cc4c8413982721bd433b931f124107364a38c27127504e609c893b184e251c3388956827304e42ba901111d504e603e807b039a063409c87b6839b04bc4b58c2713aa19c44fb413990aa4c9c03c933d05d21afc290899f027225aa0ddd5691279068e086930b039106660fc812481fb08fc188824481e34f0429b405d8fa2017412740cd81825032059c43900aa09f2054c199161902961bc81d70a8a02cc46a80b3014a02a46db837903ae16c4405962f04c21c7c32d825925ea09c497b81a303e102ce5cd83e681530de4b17880b014a28bc0eb8259016609c497a8b9b161e2d0c0eb92f5015102ce0528379101658bc304869d0cd209c40eb80b30ba24bd2059c0a506f258bc3048d490bc202a2052c37906ea02948128145168623545878b1303ae58bcb388015019a06ec059867d059502ce3388de8814b02cc1bc81d7040e08a410880a5039656642e884a8814b081c1148211039a03c4059808906f2202cb1780a506f20dd4a57882f086203f2108d3c101ee18d497640a586f208a404482110dba091411f83110dae198c13b8f630149090669f87db193508461bc880b2c5e1b2c38080fd05b20842114c71b06f258bc0eb83750e3e0a7411485c50646104c0b8884484231b3c120831b063a084411f42418d9e08f4122832904234f0407b8ea31545073607880b306f2075c2d8880b2c5e09840e686fd03464b0c0e5826d0479073638d83791016075c1ba81cd042108a6b3884830a6a60720d1c7230d961bf4333947f039648ac39a802324da495c90e927721ca018c145807f098e068c29e859310de21cc9dd8793049a0364751864e84231c6c38f837903ae0224405962f0421081e07880890e360de4405962f03ae0dd438f86cd0a22102c10381cd0423084410dce5f16e9084613b92f72eaa07c20e6c6610b8a0732103c6d106f2202c0eb97f304aa09c483b842d0ba24baa052c0a52b3103f6136948a81e302cc0448379101658bc0eb83750bce2744a5780f10cc2084407e95d11d46104c10386cd0a2a57b43ee8633154a08a4acc880d085a14b2103c207293e072c12095f927826072108c0b313a203c4330837910160dd4a5785e70112075c108821b040e144483b87dd012e09da108d49f152d081e36e82210c56072cacc801d0ba24bbc13740f18bce0de40eb86670c5a09b436686ff039609149e080f725da0144c0e40b386f2075c40580b30cc203c41ba8207045e196c110959904f252bc40685d10561081e1bc866101e209b411d81cb0cb606a637f8b8881e31c7c07b82110462))))) (q (q (q (ReplayFast.packedGroup 6 0x59cc05686d7066a198c1178ffa815f029c1e28253007d02b601f87032ce61bf437f831b0a9e249c01f870300f60cb434e865b0235028e05a857d0fda0ba40948537021622b40bf807b010201fc7e687ed014e0ba4094857d0a6e01e40a98767038216a47b78fc7014651ec01a817903ea06bc0d282271f923e8c1e38fc4814701fc03d8f6f1dda3ddc59c8fcf014e0f140b780a31f46074c07b84f30339028e03f807b1f8e219403e8081014614f4abc8914814700fc051800f015e02ac056807b00fe5ad44519469089a3a6432282391fa105fe01f807900fa020403f84a1288a44bc33592272cce175c2f3947b22ea249c08e86e524421da486887651e2e14ec45141538daa0b1417481290a1a18d4902410b814e22e440d807904ae042c2f6864a824f01f4040855d142502d64008079036e020c05a89d502a626b44848127033627d20a9c9130515049e05a80831172206c0bf828a816b22b496881b7010621943da807d010201ecab180b50316054c00881272aee253a0c5c07d0f6a01ec00889812aee251a0bfc03f014e0b8c0c58beb0115054e484801103225f044c640b58106200401f80790db61784008817f1d5201940c58191016a054c4cb417f802217c44c0891303d1020e0bf80830ce6004403e87b500f606344c8417f92d619cc4fb4083810601f43da807b02fd06de242810b973600fa07cc01103b9029e01f814d014e22bc40080f9036e042a0c8c8010f6a01f403d89130321077648f898c83172194400807d0102049c0ee8913031507764328801135a244c093410b807e289408589b51226084a0dbc011115e1fb43da868d007e01f403d8991134a4cf40948b4307e627dc0c6d57712ad062eab189b0824f01f4040812681f322bc40080a7007e03e4045818b031a00440ee83f90bc2200403e807f036e25ecba3897c83bb00444c6891307f226ca0c6c8af031600fc0458801031a268c51681f103ba26ca0cac7291d4a06520f8c07d00fe55920eec953115e21943da803f00fa020403d8011131a55dc4fa85411736286c484958f1425065633d97af124d06360c588ad25a201e4008818d0cf607744bd8997032a25f40cd8671130107762f0818b115e01940dbc80112261ed401f807d00f62504abb8121135906362f0818b115e20040ee88af1002244c3da807d00f619c40db9577031a04a4ab989ab0ece26b20eec01100fa01fc4bd899712be55944be41b792be25020c8d5771281062e03e803f011622bc3da807b0ce625cc2f08011024225844b5817faaee24ea093c9832ac6262207cc0a70cde22bc34688010022263448985a31365029e4e5812701f2272c01f817f115a4b440c589cd014e2d1c1bf87091d4a0952053c17f115e2004053418b82fe22bc40080f900222cdc0c8417f829a00fa07cc207139603e4093c67312c903e6171899b007e272c03c80f9139206dc401819103fe07e207cc08b007d029e0088190810700444b0403f810600fc47540838ce624b2025c7ff27f900fe4988081007e012c008874701f2020c053894f12a224f44a692c110d6201c489894106ea3ae42f240a7809624c404180f90e8e004401f80a7024e05fc50889c52ad21ecc9e4891313620dd475c89d90ce228520bfc0a711fe012c07c8931123601f4040956903861ecc3dc933110324cdc2ad412780fa020403d898912fe04944c381c30a16062a07cc9310a8a020e03e808101061edc3d9932726624f2407c95630aba142c4f540f99262012c008803f129e26244f68913025e26c499e837513420cfc7814083802223940bf890a809724dc025891b1262336401f89150106012c07c81270cea2802093c0a704fe01f4040850b00fe049c9fd855906fe19ec7f681c8832325fc48989a881f324c4053807d010203e44df945f06ea09bc4e1880510d2392a07cc07d00fe03e443588072b5a06441ba81c8832324c4a2f890681f301f40408e4b03b9020e0258951032221a407c8082832300fc0c8894e810724fc0258951014e250c01f8931100a232c1388f7d06ea095c33d945f010503e601f894f032221a407c419180fa0204725894c81f324c43a6803f129e1b6403e8081100a09c41ba82d72afe517c2bc894705be252475e895280972394053803f00fa020403d804b143227340e1818b0a16283a025c03f002201f404080a701f255a43d993312b1e26243dc881903e2070c02589ed025e43740c889a0809700fc03c85e5041a28543378a12807f00fc0258281009624c40538011002a24f44bf82110249012e0258931014e01f403d88e504b20a3c3a3828d13520dd4b6489c12aee04bc750428d91ca0a34498828f042355a40e187bb0f72220c40c83cb06fe0842146c28d051f00fc49b4259809600fc12c89b9146619c448489e884b3012c47c89310e8e1b641ba957f0aee09644ce8671134909668a785612115012e472803f12620964025828d0a8a2882146c0151235012e12c807d00f60a340088015024a4174025428d807e01f403d89fb051a20143dc957705010a3601f89130501096601f80f9126201f403f95690f664f24489835306fe0962145c0111305096612c82818022265a12cd5690f76220c108d3cd1fa903e605388fe807f029c07c82591286272c1088909135200fc4e1421184b2029c108427f8cea272212cc0f900fa) (q (ReplayFast.packedGroup 6 0x4b0c1128e59003e00bca98809d0c9e57d45f3410fa8fe5ea2059d31b004501f68d9807d1ef23f4a02bc14500ad02ae2ce85d481371d0426b873e80af1d2c81d837906d6004481d8b9b0e960de475c809b11ba022c08787030046015c5d98a7b0a4637fa04dcb9b20760aec81d80ab06f2587404d92e909a203fca38873b221d026e81d8fd9207602ac08787030046026c34a81e90e960de475c80b307ea15420f4c74b06f23ae400880c101a20754407813f0af61bca059c3792b32004439b83d91d0e5e4cb9f80b281572e6c34a903b03e207a43a5837903ea07e415b80d7012a02aa0fcd411266907c63a5903b06f20ea447741e98e9640ec1bc81f509a207c40f4859f07525d4c39d874083eb0a6c21441f189a23c4c0f485e9173507a681d8379169213fc07a827c83bb022c583410f93a2026eb7e8b9b1e261c0c44a857b0d32026c0ee8b1f0a9a2da436e810f260e1f220eec6990d361bec27a85e90b3e443a0edc6fb0615044e08991fe83b3420475984612109073617a91ce818b031406485ac831f063c09241c18382385c0e681d905e22c3a0ecc1c11c2e55c40e086591c2d07360e088d51c2d071e19f8545000d07063378e1e82271d6408941bb9ac6501c0dd8cd91ac906ee9d681451ac106de0db8bc8837315ec26e41b78ce629ea000c001084d06c60008e40835f000487b41a58002082a0cac00128250646000939c831b0004b34418b8002582a0bfc0010ea905de0008796802f000400b416f80024dc20abd2632f3e49b209ccd01037213440ec8b3c824f16742d341219a16361208ec1af03623f5208dc7151e3d006600c95e482171c5492340fd95f61bd405a931f15e903e60098715241903be3398a5e816b19bc57c40afa14e37c2056cc350cee38ca055c5c91735029e3378e34814719bc61840998ce630da046c67317a9020e3378673186102063378af480ff099413491b480fb46cc4208267237501ee5278b6280f319c46e94053848a03f49fc404d8dde3a3201fd7c7161240942088a4d0022043401f81c905921784589867115ae567c86b8ae2807f0f9c5899379162624cc0cd91fa801755bc12b837f213e22ca000c03f000222bc0a640018022002c000803f009a014c59b934d038e1b9c50740538016013401f8b9b014e0f140b1824a809b0004400803f038e1b9c4c38913135d002e0418011009a000401f800b00a625d44b986470e0e1b9c4b740538ce626440fd8a248017013400586730cee2892026c00f007d002e00087ed007e4b1c4b040018022002c00081388017002c00080b5115a4b443da80a7002201340dd8124809b0dd412b80a7007e53d44c38a7b132e1b9c0ca837f07122d1c4bd400b802202d4400803f001603e4007c5e10241002ebe080018016000417180b51002003ca1281dc801f000440089130cde26d2005c0011002244c01f82e3135619d417881dc80030004085803f05e2002c33b867512d1002e4b9867913b9000605a857d02161fb4000842d204a45e4007847d10ca01f4040800a801f15f43f6842d22f2219403e8081104e014ca78800b824e19dc2ae8970800302d4085800108f610941f0400180f21fb405a803f02a615f40858801122622d44458865110a01f4040807b01461af435f82c7009a097483b80010ece240420896730382002c00182e50bfa3ee47c48973142619841b186730abe3ef41cb8fb4801715f403c804d04ba240483b807d01020234250902105ca446a000c07902a6013412e803520ee0b1c00580ab00fa02040948117022a0bacb7a807f26be0ccc04c87692a024db4061800121463b940ab91368003045408b86dd007e003c000807d0cc2198c2508121298202bc37f83b72ce6249c08d824d01de02b48ae90a922aa3bac29e87a481df1ae435e80ef0c39046e053807d06360c948859139078e44ca077c00b00fa093484b912104064492056c6151dc6444485088a1226901fe03c825d006a045c36e80a7078a00fc381807d00f63e5c7c786610cc6072c7ce8cc12982249c18d82291f15013616386bd007e01e4056807f01de3dbc08b947b006a048402680ae80ff01e403e808100fe44bc335811728f503be03c847709424094057804d006a045c04c936d06de030407740af823600fa056c2c70d7a15f401f80790ece02b405784a11202013408dc08b134502be040807f236e0b9482b40ad80f601fc7d882e50005013601f967300f200bc16e85ef0446076c10289270cf60132051c10b016a1fb403c82e902521d9c051907702ee00fc04581cc814702d43f680a7007e0ba4094876700f2054c2be810b0dba0f14381807d010214dc05180ad0942046c04681cb2ce659ac32d9156811b01e412e80350942046c12d86dd014e00fc040835d2cce0d8c08e8eb900b6023405796732cd605bc3658335045e492494783c7234d05be06186d70cca2ff434e411b814e01f4040913f2cce0d8c0468250815b01e412e803504b615f43f6803f05d204a429b81c102a61b7403e808100f602b47f08f8f0cc2198c23b835d06c605bc08e8fe90dae035c7ef8eb91fb63dec84e8fe50e4a14f408d808b1401046e7818a0e815b01e412e80350fda029c01f82e90252054c36e83c50e0602b45518f970cc657f40e540ad80f2097401a825b0fda00fc0a986dd010201ec1b1811d015e) (ReplayFast.packedGroup 6 0x2e005806f007d020e20d819c80175c2405a8011021a002c2d8858915ea020c04697e508561d9cb758129277a066c0e4408d959a19c457c408381de2be2032c0cb06ea058c12b824b20e65962007c0e902dd002e57c800b001e2aaa005caf30022019459781c30016317c0418afb157a14042738c93016a1d1c646808d070250ec629408d80222cbc0e19348810701940088b2f0016317c579866f191a070c1c1895b1686323a032c00b15e6290c0e1866f157a14040328e351a6619c46e9808d09ce070c98583ed0fe1002e005806f816a019666c8af4801701bc0058af9001e00440328c691aea32dc85380c7037604f40a54065957a01946708ce703861402032cabd001e020c03280c7014d020e0088c93024a1ba432687070386139c4794065957a020c032809881075c24326814a80df002c0078b41174601bc5d280c700ca02b2037c0b519b22e82005c06f001602b4032866f174101be005800f0ce601bc5f88065030101be005806f0b2a002c339806f00ca30ba037c06f0106002c3398afb014601940e18c37015e0dfc4ad8bfb186502be2f886f905ae03f419f871b0fa60cba051c0a32fa23bfc1ba81c315f60b5c0078b472b36095c1bf83ab075a41fc4ad92cd0cde0074018966b1c61002e0058c35001e35cc7168ba3038601bc71e808315f611cc70586ed0b6e4f5443e867706fe217c71985e121e60cfc757400b80de38f416b833f00162c6c776959a8017020c57d8e390dd6003c6b98e2d17460b5c239800a81072be403780831c5e1d1c05a943b1c51020e0378083075e02bc0e1810f168e0262087cabd09ce0ebc3a380b51faa16042dc888310360f3c59b80fda87630c2057cba50e8e02d4a1d8ba0815b19cc5914083801e35d43a380b5287635ba037c083166e020c55e86fd2e12053445b887f001e59cc0578d731c5a2e8c05681c32a6e16dc2dd806f1ba2160426c871b1eea4c8c330914c815f2af40a688b710fe003c3398bf1185e400c591408381fa020cbe8800f0e0605343a980fd275222e416b80112afe043c2628a7b0afa02ba087c00f0cde35bcb318e2881fb019457d80fd185e30d41c38c2881fb2bec00780fd0ce62e8a07ec0fd029a22dc43f86731ae6070cad58e0a81fb19cc7164081afa23a3a03cc0971981003e19d808101fa003c0538081001e03f446a8078811b04a409787671be5003e0a9808d00ae2bec07e8011001e262c62982f103364d3462f88af059a0e3c5d388010e120d3c647867b1695003e0a982f1001e02341bc815300ae2bec07e813d2c6a4fbc45788010fda1784812819b0b7e091c087977d169d043e5a085231999003e0078152811b03f4046819d0c9a043c3398bd516461cb460e408d82a603f40ce864d021e052c046415381162bd209ec64d033903f604080fd1c7a022c71940fd810238f407e8ce517465b9c0a580ae81fb0044648408195f2020407e8671159a06e407740fd95ce03f45798587033a4e9c57b81df15f1031e17e80c701162aba063c1530e06182432d82fd02a604f400880c7011605dc64440c78dd20bf40458153018e2e6c09e8707115e2004b7b818d1c322e5c94d8d2d02c630aa0c6c153027a0bf40bbc703033a11140e5926c818f2e6c0bb81530c121ba4381891d0e0e22bc008817705fa022c64d818d176e054c30486e90fda20041258bdb1a7e18f4063957c831b0bf404581770e71054e0bb82fd0116063439c8261036e0bf40458177031a054c008824b041506de17e808b02ee335c0c6c1530c7227448d8415382ee0bf404586e90e0e22bc400818d2dee2e6c0a98bb11c9a4a6c69d816309bd054e5cd96f702521ba438388af10021fb40db97092f46091c96281c92fa25e8c37d94e30bce054c12e86d720ee14a46db819d13a2076c118822f045601643ab8f1e836f0bf45cd96f70dd2022c38388af100205dc5db929b1a7e092c39c418d85fa05dc008808b19362ccc64c818d039e04920c6c279036d05de37483890422063438383bd118255f445688b90996065c3fa881b07921a8c14380e902ed06360c6945b2af6205a0c6c21107124b2c62493671f8222b43538287032e132c07487f502ef1a24408887502ee0634030830484230e2478682fd03b90836074819702dd082e5ed8c9b1ca235f46798d3f0c821ab440983c91132205c3fc92ce840f5accaa68a08840b59cc0a6883908cd080e22b819c83ff11640ce41f988be06720fac453033907c6a5384a51199052e0a596f683b3085cb6781d883d32ebc56e41d18472180a0e7c1c32cbe2f4c9f8411b80225f02041c0830159043e0088bb8802f17742ed8415002d02cebb88a348163146c151409f8236092204ecbd1178a302424b8b1c807300e49d3809c807300e41a3809d80ae00fa01cc039013a027c37a81d10512171447692a1221d027e37a874b007256641ac801109ee5e3c78f94bb2772027cb0782a30475027602b8890807300e432c809d03a2153a04ec0390cb21a343a5809d0a9e00540e78bdd2e024094acb92c3080a08ec1ed8916813b17840138604807355c402b931b161e1d2c04e83791fb20aecb0e8efd074e0ea412280f716a642541128038813b0f14059809d152648d4122823d239658dc4978fe71786487204ec0b32636015c00882c105720f6c8e589792bd2583c05886cf021e))) (q (ReplayFast.packedGroup 6 0x17c37a80110e9a031c8e88339074e0df2019c545004258ec00a859f0b3a035c2de805f19b200cc38a8031002204fc0ce8cbb2e2100ce008854519b20084b1d80150b3e167406b85bd033a00c409f8b7703b100c603b8075194212d200ac0150cb2181c00a8659004206742a2805f002200c42bd85cd262a0504b2380b500660144b10403383ce02ca018c0150cb200842a2805f0e9a1754a41819d0057004409f8bef03b1005600a90b70dea184c1d4805f11da00841d0834711562d4a00ac03300621bd430980210a8a017c00a874d005610cc2bd85d5287e520c11f978d016100ae010819d00be00ac3b4809e8057017c0088545027e00cc98d8031202a42dc37a86130042067400a800b0e9a5ffc38c823327ba08b42ea857b007a01f4015865f2b8a18cc5d580ed16ee2b3cbad8b7880fb004409f8a511836298c5678419013900f6010874d26361bd430997ff27ba17542bd82330a8a004409f8031202a42dc0ce805f002a48940e7866102d600ac5d58a51164211048064033804206742a280110e9a1c5401985d50af610cc09f8b7705dd00ce00a87150e9a151437a80310cae02c485b86130042067402f943f0b8e027c07b97e306b22d4a018c33f216e00c498d86d30dea00840ce85450e9a50ec0198231013e10cc2bd865d033500ce01886d32372151437a83311aa2533414c803280631bd4309874d0042151402f801500620cfca1d8433053215ec0db85d5063e520ca1f823a8063004437a8545004200c419f80338042067437a8613013e01dc02f874d211600442a2931b05de08dc019807d14a100ce4978b5902a500c60ce814b1b0e5cdc04f40218a8a004409f80210a8a00445f68011021a17043a68031267a068c8458673152100c600a854500161fc442c961b156d008602f8021006255c453140318022151402f8a510dea17043098021263652940ce8a6514ba192480940218b8242dc2688e9f0dea184c02f801100425f8c5bd80fb0bd20604b0480308043170437a90b700be184c01084d10202582483840218dea004402f85450e2a008432b819d002a1d34729803d11e22944019823b00b202c448280f480670ccc0df826905f1008637a85c10c26151402f80150b52008400a85a900be511437a85c1216e134474f86130a8a004432c8433087213d400d8181086e5784018c3b306f9008637a8033005a00c401084070812196421981630e65049e8ea82691fe102d600a811d02f102ae77085551e71017e02f82bd00be02ac2de85450af6172c85b871f033a049c13d865f26ea10cc05a825e824f067403b942b013d02ae09380ab04e60562093c6f50e9a0324069859d013600647bf85d5074258ba055c19d0a8a02ac00d802d2fc636c421a84fb013d02ae0f786f50e9a035c10d91b90b3e2c7c08e861309b213ec1d980b511aa00442a2813f202a02ac0ce8261024e104409a81db184a5e8c07641358022151409f8485033a0054005863902de0554b0d800310ae062473441278022151409f9015033a2afcbc680ed03b61c540aa803c81db04d40ce40b5846608dc98d40ab84da056202fc6f5015609dc02f80b525421a04055826b0dea09dc02f80b50a8a42dc30980150e9a074caed8bd7163e1984bc684fb016212cc013937e816b00542cf812680bf02ac34080ed01f606349758681015603b4135818d1d9203ec3a680f70baa16040358545033a098400a86f5002216c40ac8145016a194409f862f1756141c02f86390e2a05bc47d851f10ae20dc2328627002204fc5b982ee82df15140f4405f8a0e1bd432880d9017e030485c901507721c640cf82fb00be28fc00588fb0a3e2144998855703ba12e40ef8625050a466c358816e83bf490c22a923c83bb48fc3129196831b01d42a2818d08661964b10418d817e030446a843708f610e2076c5450156077c076843309ea2f2c2e4896681db02ac1358545033a09dc00a86f50b62027c2e085d10c265464008813f157e42dc05f80c104c21bd432f86bb202206341dc833f037e23d4076883b1d01074e06b955b26dd02ae0ce80ab0b9615ec24f857903be074a055c0ab0a8a01dc0ef80f503b9077e00a86f50e9a19646098b43016208fa0eec19d00ee074e219809e81571a043a68145012a02d4055835903a502ae03b8545002a1bd43a681dd0e2a195c11d80b12372087448280ab01ad07762a28077002a1bd43a6823f217202c434782ec83b700442a2813f002a002c08681c902aa48a48098ada82ab15145bb40f58b8203d40aa84fa81635f440584053afa2014a0e7d7d104e90736be8951c83975f441c840a1afa202820e1d7d12cd506e6be89548836f5f4421e419bafa21f820c6d7d12a110606be88f0482ef5f445c84171afa218a20b1d7d12fd90566be8948082a75f44bab414bafa253020a2d7d12afd04f6be8896c821f5f441f540fdafa25952077d7d103d9031ebe892da816b5f4498340afafa21b5a056d4cd02b2145429b4049828a0122053c577001501260458a8d018e40ec5cd8057011601240538341033a2c2c57e80af015a002a057d3f503b902b637180af0a2202b40ee40af80ae022cb2e8be9269a22bc3f6885316c24d5c8538b96815b29ac3fe4049afa21d441bc80490e41029e1a0810c814743ec90a40998b3605c40e6408d9e3e0672037c6430339) (q (ReplayFast.packedGroup 6 0x5f840b5816305fa2cfc4e7863907123e1c00cc6f500321d1c294946502db016411f416b9afe08546bd4165a9123b0c27f416382b2055c0b197e119de08540ac8cf502c7055c4e784f7085606aa0acc15700de03d427b842b1609055e2a2803e82a7080c93a414f8a9a1d340a6c54d121e1c5a0a3c4cf114d02ce34a80b3014a60520a0c465033904f6231819c827710fc0ce413588860672098c44f0339049e22a819c823711740ce411588c20672085c45b033903f6228819c81f3139c0ce40f7888a067207ac649033903be2a9817a801715ac00540eb8ada002a067c56f0015032e2b8800a818f11d400540b588fa002a059c47f001502c60b9800a814b168400540a182ea002a04fc575001501fe2f8841c80af015c03f8fcb04c63f5a03fc07f1815025e38a9184812b04c40ce4079aa2214dc2a4405981de0a8a02bd1b51f6e09948de4005800a2c2201fc005007d014e0028c40809700146ef4049800a44a201ac0051b0500a60028e5a804b3514002d7091736509481d8b9b2e1215f403c8145055e053445a8837115e2194b39819d090a0984012851d000a1c0c02b80350052007401b842d012e153c25a84b309b213d4a3a846b0cb60124025806b2a221c9c1028635001605f431383fb0a063e7c06784230aba08b440f816503163842025d709085a053445787ed0022016409481a2809311a40c48ff4806b59b4501933506a2288a014d709009215f403c80110e062e4c2a780350096014c04a94e91d7209b413988bb013e12c405285d509a6596416c8667036a00a204fc4990cd1025638182af00ae5c2432d8035009200445c9953b0a9e15f403c823f25de4bb403b80bf018613d425a8277096217540c1847d076e198c05740538e060abc02b97090cb601242a78079004a291c0a7869d23722f9448296592749012e3818057055e196cb8482af06ee15f49809709006a57ec008813b022e045429582af06ee01245c9953b0e06153c2be8079028a59cc0ce8025000a08fc12482a9056a241433688e706fe0c5c0bb800b11b2175c0598d68806b5c2402487030a9e00445c98057055e59cc0ce8219043a00d4029804b06ee045408b829f045a0c4c336821e80a70abc44a404bae12012410c804b0822015c157814d116a20dcb39819d000a014c03592ef00ee08b4232918d1fce41b40c3862680a702c400897091726012410c803520ee0874a9d87030a9e015c2be8079028a0abc0a688ad10ba06740028053048a1b2c18c80950142002c328809e81635c2402b8079055e59cc0ce8025000a1c0ca74822b044e12a49368157039a51d431385331f66187a02bd70900920044a7180b100ae2e4ca9d4057ae12012405886d30daa0534157857d00f2051411086ff116a1db4b39842d012e18d425984b5025218dc26c80570cf6198435982a904ed02c6b8480490afa538c11086ff0162007421680972b4e12cc0d4873d0cc208d413b40b1ae1201240088b9301620b6401a40b1ae1201240088b930a2a070a03cc0b12e1201e4212842d009248441578183038502ce0a688ad002200143738147048102c6b848079085a1c6c157814d115a21740ce80050e06060c2a781810b865654005809f960a2baca948b0a80f30abc38d970900f215f40ce87032dfa04f404f84b480f3012416c92110e3600943818be30bce1d4cb8480490afa004409e84b5172601e204fc077043d0266288800a80af00140088d3d2c6229ea012c04900ae0044bca80248117132c14381a1001d001633a866f00090196a78800a800b001456a404b8afa59b44804005811659cc349809f00963bfc59b8b4700ca032c1bf80050552174c3b593ae809702cc04c890d0016012c0e440998e0606f438185f102360b8c0598b930116026400e85150386196c16d869305b215f42a7804b001611f414a955902da02c404a95352cb2030410e87272dda0cd2025c14d115e1fb408d93e7115a19bc2fa804b15d9026608d82e301662e4c045869305b206740a688b5106e22bc3f69673006a025c216809909b206b49f3930b0252016403585fb08d102ce08d82e316e62ebc76c811a81631b2c37e839c813315f45f94095803a11f428b8099086e0254397409f8676022a03ec5690015017e209800a80971b9c3ed403d80723972019c04b237d00ae2bd80fc8043498492e8555227500560ce80210056027c00a859d0b3e5f8c01981ef301500ce01986590e2a00ac010819d0a8a017c008813f19760bba019d31b00ee00ac010819d00fa00f4019854500be067420c802b14b2105c8128adc807b00f40ce8021005601dc98d807d00be4a9494c80b114ba11144e88607187902c63248a64807b151402f819d004200ac03b931b00fa00542e2803d00661d3405881df01662964358902503c902ce03b819d1fea476c94e80eb263642e41169015240e1c640c984e28163116c20c844f1ff2478408584910a7e078411680f880fb01f4058845b089e3fe48f08269021502c60ef812708aa3fd413491da80fb01f404e8451247e475c1348ff2813b492c8f182691ff901f67fb924504d2477201ec03d233e3d4c2289196807b00f48cd8455232900f622d844f234500ae2a280330042017c0158409086600f432c81d1263500ae219819d086a0144015403d833a00ae32c802a806700cc06080212c76) (ReplayFast.packedGroup 6 0x210a0b3c01124ea03f4886925e829700fc38685ff0295058e00f81d6813b0274350405d81a6030c06a84cf00b9054601f80950c721c5404b8ec703ea460a095c01f03ae04ac58a8b1116864602095c01f2e4204ac3048008825700fc58a806f0255050e01f801f2ca504b601f80f70257025c8d140b98a9202040a1803e802f0e2407b82ff0cfa19cc05c88c5118e1a2c03087ed11124cf409589fd025a176400b4081802204340a88ae1150e020456f8b43285d020600f803f0e9a06ec21781f1055a072452d867101022b220a8cae1007e1524609942e828700545724139867e00fa081cc431d2e03f44ca8a2a81df00fc37a815126d102ce8a3803e812702cc0bb408f8cb200fa018c0f91805007e00f80310a9101b6756820320c900e607d8b50803f00fc1a3803f003e14bc2a2803900ee3dac049964700b6128405f90ad00da4b54a96804b00f901b601f801f0a5200e4049805b00aa599c07983ef1ed601dc0d6870d00da1d3c1d2808e812700fc00f852f202100e601f801f0a5e404401c406da2a600fa01cc03f003e00e4a328103000a14bc29983410a8a14741e297e12fba13dc59f90ad10ee1214b0a8093021a01b4763902d217646148b08fa5230e33dc08394c503120ffc3ba81f702fd01b60368ead1d3a4d0c765406d99ee3d74a3c87750eee20743c1813920ca000c833806d219203bc80c4139a8a228247c78fdf1fc203bc86440398072299401c801f207610ac1a24039807e00e467d98048073007c01c842b300900f601e8b07042a2c3201ec0f5158100e601f93a7003e14cc2a2814326063674a41803d00720f0c51e81630cb252ec112823b2f4e04e20b1c03f003e520c2a2874f0e2e091436783e507b65e9c1b4805f0392067c0b39158828700fc00f93a70a6615141e18a3d0286058c07b8aca82c72c343388ad2828742047fb8187233d007e01f801f0cb200fc9a08143207503c69a78b0081cb039401f408f80b208ea02ed3a100f9007e01f83412d720d1c9d3965126361b3400f805d07de093c8568537113e1b14186405d807e5944366834726361514160805d29d2544431a80650d5e13dc1e1819f24e5017601f96510d9a0d1c98d854500ba019426d86af09ee0f0c0b1405d807e01741e996bc80bb00fc00f96510d9a4e9c1a396b906820f5c29b86c5052d007e01f808f2ca21b2c3678347274e151402e882b07ca0f6cbd38b3f06d2023401f8d9d26064c6c34e94e9003e41ea02ec03f0a8a59443668347048a0174078408f807e0d1c2a2874f057656f40478efc82ef480c27b4163833e05da09bc1f901fa3d02098c131022a042c0938f36826306d479f81311e8903fe95781f51e9d02ae07f8163015606dc0fc81371dcd06de94f8555229102ae08a810b0155058e0b1811502163cf20b1cf4d03f24a8a07fc0ff2296046c0b141b58236080c94e4177a5464ae40fc8f4c804305dc01041ad82a63c840d1c153034649b20d5c37503d506a658885870381067e0cf94ed1605067e2c6819e834704549344177880607d40bb419f8b0a2ba20cec7d501365254453419b8cae00fa091c08502450636376872b0b02163402f418b9e2200cc2c0858d02c2017a0c2d20503710606357927282fb02d403ec09900f905ee05a84b08137229c04d86ae8097012c0bcc403040605de935913d0aaa499a0a9c15303fe049c792415382a63ca20bac13102363c820b9c04f20c505be16386ef196905ae92681f5249d058e8ad92b90aaa4ada0acceb7211e07fc84041399fc645040c29068826f3d242aa8f4c82470224067404b809649c208bc1172eb1002e9ac800a806300c401f407f9e5649940fa926e809301fc56840318a8a0d1c00880490062196409f8119823241b2027cead03ea4192018c545068e00440248751078a04fc08c906d0062418c091804f0b82174483595bd205a4194263819700c607d47568769046e08c4001905920820c0c009412382624192018c545002204fc1a38049023241b4219857b20ca048c02782031d5a00c401341238a8a0d1c0248011027e0f142d885c10ba251947b5906b205a3ab400180dd032e33dc46b41198232418c83281ff024e3ab4a329068823303f483240498022055c5df8bef0022055c02481372f8503fe7a88e371dd1015e02b919f235607fc77b405780ae080c0938efa80af3bcc08a91a280a73f8c9188269238d012e93985552281001600285452fc20062015c9d303fe015a014cf3303fe4a2200cc0050a5e14a400c84cf0a8a2cfc43b88a70052033a00cc639000a00642a2802b009615f40eb964307c652e2025c0ff09fa0752015c02b000a006437b86392ca200142a28024805700a4a32805f023200ac02581ff233a1554888404b9db6155477a4029800a006437b8545167e52640149759024600d62f380ae80573be40ff91a0805318e400280190a8a2cfca4c887700fa2744a904025ae9a03d49554005800a2d0c00c4005800a153c00c89cf0bee19bc02580530932129c2f3866b1b6e544c0158247005200941098f73006901f604f807c80471b4431940198032055cbf080228033055cbf088770c720064b2886cb0dea04e4332401982d600640b1815902ae5f847c386ef09ee15f443b8b3f09b214a4a90807d1eae2c0200cc16305fa055c59f89cf0c7200620b5c15902ae)))) (q (q (ReplayFast.packedGroup 6 0xfe018800102ae079c1148049006200040f3822902ae10cc008813f16ee418a01ec0010062055c0f3822903d1003600082fd20b2000c00690408063012c022803f0be200040088031000e00f404280892fc605e2040c00100225f8c003404b8a9200fc2f88001002213dc2be9615000d00fe09a8923034e000201ec5490002004402f8085000d00c60008011018a001a00cc1650101005e05580ea8013012c065400180025cd40008009003207b40ec90172b8e06cc0af811f2b35002600480010022005c0ab93bf2946056c14c8173046a05aa00bc009000251fc0ae80bf167e011400b803f005f02a41174019800200640f3973502b6057401780d1048200c41228225011e090a018c0010032056c9df973502ae004414c8cbb02e5006600097350032077c9ac815b02ba047c59f808d015e17fc81d401980025cd400c803102ee2d240d640318002057c08f97512076090c0188171041500c681d80a30485006659f81ac802f054c0228175034606aa000c0010013023c5a190fb0c0e57e414b82250182009a000c00900320004008810d014e005c0e081bd15fe3d645244017814e00f400b8b0715d600c457e4017817202f45808ae9002e291205ece9301ee3d644648a4a814f2a445448a8d151e029c54540b983ae06f40e181bf014f03dc464400980122bb400497c881272bb407c8ae880135f341008639012600040048163025901ae0b2817a801300042a48009090a1474035809301ee437c0539065020e21e47ef80771e4200ec5b1877726fa04cc82880a98cde089a053c0010a925f340048019040207b40ec8011029614ac2578059014e0234072823a814f0044100814b03da01dca148097a1ce3ae2049c0190151020627b80a703da02d4049406b839a070a020c10103a10066035819b0402000400880df0032010405e80b90106020499f8c8b17325d1466e4081978206d464f88fd1c490106000819b00d600640228201012e08040088041046a0204b2e4019808a5f7459f82012a42038407a822f003103d607a8201231a49dc071c21f04350386bee8227003346348c2801901fa460a06fc0f902c6089c8c68127230902f60e98bb319de38647ac8e50810303d492b406b80025e42020c01102c604fc83680252059002627b83c3008900060a681570022000400a8ebf032216c4004804102120384790924f0076086412691851cce04bc04040418002055c00880e121bd00260ab8011000206440708157002a16c486f807700d6493c7ef8219008209340d59185030e064c51f81c506cd00060c8801102ae04fc00a90610232402c11e8219049a41948168193001201dc11b82310006410482c801301be52d40f0800120dd00260088157027e06448308015043209348169065201601b40b98ead008a038c08480090b823dac8358cf70a7a075c0e08a89017a04ec0d24191802200540ab8235027e046480582531d5a41940b9806d008a17042e88f6b20d640b47ae853d098e042400481d71512064405e425380ee000c11b8231208241642388012846b3afc51b8389046a04320a6c157029905ae0b58f1c839b19bc0e6425180a201dc5e641aba4b6009c790417b814e05ea0b4c2d502d203e45c0403f8c720944101803e826f163409540ff835604dc07f41ab9e764a940ff9298833b01140dc91e2803f007c0d54165803e067204bc01f02c9009600f8024807f025c01f42519d8e00fa00ac015007d05560aa803e838f071c01f424f803e5b2a08ec11d007d048600f8120849b007ca1041eb803e07aa125c877007d06ce01f801f0365092600f834c848f305c01f424585e600fa120c01f302508f600f8ec28473007c1b94235803e28e2117c01f2e9908a6a1d803e844f007c9554223901200fa038c01f00e108867d0803e843f007cb94421b803e5c8210cc01f2911085e912803e8427007c21d4211a16e00fa105cecd007d08167ea803e84034c6c01f41f7803e53ea0f8c935007d07be00f837c83db1d1c01f41e78e9a00fa0f2c70f007d077e386803e83bb1be401f41db8dee00fa0ecc6f5007d075e00f8aa88377007c0dd41d5803e0eea0e9c01f1af5074600f82c2839f007c1e041cd803e2aba0e1c01f156506fe00f8aac837b007c55841b98e2a00fa0dbc01f17f106d600f8d8482ff1c4c01f4159807e01140ac8715211d056631c8159008a08b4827904503c205fc82f82830472423c03b800303023d948404181808609a43e793d30f8e1f9410080f50f9905fe0228235046605620bbc01f303502e605c8b8e82cf02e451f400b807e0cfcae3974b0015053e07b806f255d04d666c803e80a70a0c3ad4045803e0044022906900a604d40eb814d01c249a20a6c03f0cae053a09ac03f026a1d34029804520d200445df816724ea053403787e882cf00fc32c8154826b462409a801f007e0044022906900a649d45df802500de5ce43f44135808a41a4029803f003e004432c980f177d014e01f801f0a8a075c01f801f00a649a42a29189069a03dcb6540d9803e0d3407b8a4880a700fc00f854500a6066c93a8b4324d2054ca4180252311014e01f8545008a0194470819f03010116008926900c6059c0a5925f011a01dc9e093112a2208dc7f182312312438406c91c700a648c4022801303260a0cbdf8135092a4e520a5c7730296) (q (ReplayFast.packedGroup 6 0x1b3403b852b2932149c29480ad0da21804027800702ae1b5400080d50012019c0e782130046439c08180ed02d2005a003c04900961b34293852b02ae026429486d10012024400c807700ce013c3008633005a001ca4c80c3042e040c97680ed006e00342568169220646ac90792af1ffa492c847809d256e041c0c980dd049e0824029400d828e0032016c04b0da21b34004801900ce18cc02485290c02013c03b80910a56055c36a800101a204741d9810306d203b45e78169167e005e881920f013a0c0494940078d9a019c00b80990002001c1d880d705ba01d483b4019809614ac0ab852900060254015802e802f012c29381570a5202ec064822109fe005a00ad1d91e0e07d48ef4001826a000400a819b13a100560008009009600540ec8049268200642948059005a00c40778b49047d00c60b1802f00ad00b60008009002a0764024807728ca009c05f806a80330064001807716b500660008009002a07640248b3f003100ae3cc84f680531abc04a8249026e4acc95381f51ea1006e00d802b255a04547a1401ba5723d4410192b280030024000801b0b62058a000c01b0b620754025802d00620004a14946500ca01c40cf8046800300b401e80050a6600c4008804b003616c40ea80710392042400080292516464c83a8f3503ae2a24578819f032e00ec85880330362013201ec031009607540a880710052006c2d880e2805300a494a4031805a006c2d88f54805b006c2d8802d0d5e4b5404f80990062009c03c4031803616c402581d500ae01c403080f9044d00b6025801b0b62075401885290a564d6404c8071005a01dc01e8fef1a724a548c990ed20ea04dc103403180960754018857d0a5e01c4016804f00ee09ac3038c10806300fc0388030808b016c03394d08063182402d804b00360754022804f00ee019c0188631007a019c01380c101865de2022c06300ad00fe025801b03aa00fc29b804500ae01c4031c0610b664a54015928880c34a1c94981ff1e61011602d804b00360754027802700ee019c06080c32ef201c4089803103524a440939288807f016c025801b0b6207542998003009e01e403b80670182030cbbc8071022600fa00dc01b02ae08e200dc15715d2006c0ab8a9903aa0044095812500960004022812900ca1abc09b8047a5024a5407e9288808b32f498581610fd64b440c640018a5e14a4002928b008a4a5409b853d000243b2022c4cf2a42581c039401b82ae07cc0ab804529562a640ea804b02561bb40df818b00361bb4285813711264a54948872b024e1ad4463401b82560b8c54c805f02c2006c9d196e91006201c3fc88cd0e521cac265800f032e06bcb618a8a808b06fc54c94ab0b020b8c28e812b0dda062c39588c5119a1fb440d84a5031e06641e5804701d247a49968a8a80171abc8d687950015003e00780090cfa2a42007c00f00221c8c084400f801e020433e87230cf6020c00782c70dd601143fb88c50612075c03085390e550186007806d008a231437582c703ae176486387eb05ce17ec9f486c10376055c0df404580da003c37582c70bb222943048061008a06ea030c1570171011628281d6801f011430a860d00c2020403686850cfa1a1c375838900c6564c03f800f0342205440b87ed106a42d40fe85fb027a05040738194808b020403682c70d0a19f4343808526322f1c022408580da085404085d9058e19f437587230cf6075c07b861d111a1dc4183808386fe06dc7f68120810319dc036400f8796003c1e4406d8cfa01b203fcfa9001e5a8a036c135160d003e0c9800e80c71dc43fc88cd102e1cac1e5820d079101162ec82c707121bac0b783070afe065c3fd87f91116205c30e83c900c6003a005c0451b8d0006005800080cf08b4000405b83ca0002027c2330001012e0dc8000809305fc00040458b0a600201fc031007b00f408580fd250d00f693f812724f900c68fe8fef23a65efc91d402d805a00c4085811b1e6900c679881f9252500b693f8f2d022a4a0a00bc08501125f8c00b402b824e07fc7a640218056019a00dc12504724f2c54c4007802a07b4003400982720002003c09b0409000e00081b9026203fa000c0030402023c0018013000e000400881c6800f001c0018015010a006c01680890176032427f8021030610e41108081001100860598002800f001c018808501120884bf1802100f9001e001801503da00040088229000d00c60018013802a1522006c4d10421000e01f80010062079c1148c11007e00c40f3800104460774008857b000602dc19681ef296a1a7410e88e880070044018800102ae091c0f3822916ee04fc0068013045641648208045000609a401e404582e601b425380448027003400880310002055c09f803f03ce088c009823b01e6016c02440138002004c00680110062055c09f81e70452012c5bb906e80970044018800102ae04fc0f3822305fa0b4c14880031d5a410406d9380809305cc169807e801b0044018800102ae04fc01f81e70446091c03b82370462004c0068a5105a60e6a01fc261000200c40f382290022055401ec031007a079c000803f0af601240ab8229090a004409f81dd0be6418c14c804b1d5a01b40228f6b0312000a025d46504a10126008800102ae04fc0f38229048e020cb2e804f00ee08dc118800d0025) (ReplayFast.packedGroup 5 0x76c0038051002a043a001c00f000a076c003852f000600d400ac04b000a019c467400f801600140ed81570022001c00084f70afa2e4c31a9615001b481401a400b800a012c022804b000a14cc0058ed30002055c0a18095045e19dc00f400b809214c405b400582ae002c002800f009e0032007c007285203eca3284db09f10036002807700960004024800f0492093c00680f723c23fe4923826903d609ac0a2400f800a01dc0a18015002e45948be919f1f5a019c0074017800a01dc0a180010696049c7d5916322f6518c02182690d62019c8b6820f050607840f18f69261e45cc8ce86612349005600280770286012c8d591a322fe459c7d7806722e25efc07b8092801f45bc14181e103025fe2005c0050286001c02580010696147406180d325da009ca8880770c0e007401b863500ca5d6408184f702d203b40ac915b029246aa002c00f0096001400185330286015c00587990786005400d80f10492053c127400f800a000c024852f0002051481d400580b6001c0258001009213dc066857d028a0104002800902d9001627b857d090a2cfc00581430096003c002853300520254127800d80de089a002c4f70afa002c59f81470286001c025802b0a6e092c002802f0019003e0a38143000e012c28e81172eb214dc08280051ed6067c7ff91ad10f2424a006d1ad234e155488a400b801601f4000805f013e050c0258049002200340078017003202540348023028a072c0f5835d16920082011c01700220064034804b0286025400080492c1a2df405b81eb06ba008200cc49909ed005e003804b0a6e00ac125400f801601f4000805f0142001c04f81230286012c001805700b614cc124824f01ee003c00b817d0785005e0ac8f4100f63fda007c405000e000402a8184801b002c03e814300960174063800c8017050c025800b00ba029426b80570492086c12780f7001e4ad495881151e8d002e04f80070016033c05a8014801700040058375000e027c091804b014202c41ad8db90b5a00240f88087002a08fc0728db503ed00560a1804b27c2003602b8249044e093c07b806f07864aba005c09f009202da003c15702c6012402585270a5600440ab80990a52000400386af001600340158095045e09240a2813703d600540fd810c801b002c29480028017002c069804b0d9a019c011800d0da2001c04c8513002e53ac6a4400d8016055c59f400b80ee149c0ab85290072012c366800b00ce008a005c04b00ee14ac0068017293214a408186d10c0203b40054017809201dc29480968017012c29594990a52040c04c8157000e144ca75816900160364957400d8096))) (q (ReplayFast.packedGroup 2 0x600797e3000a076c003800b0006000431a801117260032007c003000a012cb278001009215f40a2800f02ae050c02b822f022200940f581fb033a47841018f088007000c5a180048007001c00580030a6e003c024804b02ae050c0009741277202dc00a8057045e0444012801f078607ec0ce4015800a) (q (ReplayFast.packedGroup 1 0x24a458386770a861fdc40a88c500122a441c487ef2b263df44eb808b07910016008939700120004086812f0cde2a3476a8aea800300040b340038026) (ReplayFast.packedGroup 0 0x135000600440868001272e04bc0028b150386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39072 : (runProg 6 (evenMask 217) (s39072,get4 s39072 0) p39072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h78 h82 h84 h99 h100 h107 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,Z7036,(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z4599 u107 107),(R Z7605 u99 99),(R Z887 u20 20)⟩,⟨(R u1 Z1674 1),(R (R Z5249 u100 100) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2607 u118 118),Z5778,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R Z7153 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4799 u12 12) u76 76),Z7773,(R u7 Z1132 7)⟩,⟨(R u117 Z1914 117),Z5371,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2833,(R Z6422 u99 99),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7284,(R u71 Z370 71)⟩,⟨Z1358,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1358,Z1358⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5512 u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3069 u107 107),(R (R Z6796 u28 28) u82 82),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z653,Z4271,(R Z7444 u28 28),Z653⟩,⟨Z1554,(R (R Z5009 u78 78) u120 120),Z1554,Z1554⟩,⟨Z2401,Z5646,Z2401,Z2401⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,Z7062,(R u65 Z23 65)⟩,⟨(R u84 Z952 84),Z4671,(R Z7667 u99 99),(R u84 Z952 84)⟩,⟨Z1735,Z5272,Z1735,Z1735⟩,⟨Z2640,(R Z5810 u107 107),Z2640,Z2640⟩⟩,⟨⟨(R Z298 u78 78),Z3830,(R Z7181 u99 99),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z4825 u12 12) u76 76),Z7806,(R u71 Z1171 71)⟩,⟨Z1957,(R Z5419 u100 100),Z1957,Z1957⟩,⟨(R u54 Z2881 54),Z6731,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4027 u12 12) u76 76),Z7324,(R u65 Z428 65)⟩,⟨Z1379,(R (R Z4928 u78 78) u107 107),Z1379,Z1379⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5541,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z6841 u28 28) u99 99),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4339,(R Z7471 u99 99),(R u7 Z723 7)⟩,⟨Z1584,(R Z5030 u78 78),Z1584,Z1584⟩,⟨Z2441,(R (R Z5675 u100 100) u107 107),Z2441,Z2441⟩,⟨Z3425,Z6933,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R (R Z7085 u28 28) u82 82),(R u1 Z40 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R (R Z4742 u12 12) u76 76) u78 78) u107 107),Z7709,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨Z2671,Z5842,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z321 71),Z3880,(R Z7210 u82 82),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1990 7),Z5441,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4067 u78 78),(R Z7357 u28 28),(R Z490 u76 76)⟩,⟨(R u84 Z1431 84),(R Z4958 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2210 u44 44),(R Z5578 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3260 u125 125),(R Z6864 u99 99),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z773,Z4431,(R (R Z7522 u28 28) u82 82),Z773⟩,⟨Z1604,(R (R Z5055 u78 78) u120 120),Z1604,Z1604⟩,⟨(R u108 Z2485 108),Z5712,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3471,(R Z6964 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R Z7128 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z4777 u12 12) u76 76),(R Z7745 u28 28),Z1076⟩,⟨Z1837,Z5335,Z1837,Z1837⟩,⟨(R u117 Z2761 117),Z5978,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z338 7),Z3971,(R Z7252 u28 28),(R u7 Z338 7)⟩,⟨Z1282,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1282,Z1282⟩,⟨Z2041,Z5481,Z2041,Z2041⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4191,(R (R Z7401 u28 28) u82 82),Z599⟩,⟨Z1485,(R (R Z4988 u78 78) u120 120),Z1485,Z1485⟩,⟨Z2325,Z5611,Z2325,Z2325⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R Z4542 u120 120),(R (R Z7550 u82 82) u99 99),(R u1 Z814 1)⟩,⟨Z1643,Z5225,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5742,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3545,(R Z6995 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3606,Z7042,(R u1 Z11 1)⟩,⟨Z932,(R Z4614 u107 107),(R Z7612 u99 99),Z932⟩,⟨(R u65 Z1695 65),Z5258,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z5791 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3787,Z7160,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z7779 u99 99),(R u7 Z1141 7)⟩,⟨Z1928,(R Z5384 u107 107),Z1928,Z1928⟩,⟨(R Z2848 u53 53),(R Z6602 u99 99),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4010 u12 12) u76 76),Z7295,(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R Z4892 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2091 57),Z5516,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6804 u82 82),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4283,(R Z7448 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1560,(R Z5013 u78 78),Z1560,Z1560⟩,⟨Z2408,(R (R Z5654 u100 100) u107 107),Z2408,Z2408⟩,⟨Z3378,(R Z6918 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7068 u82 82),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),Z4687,(R Z7688 u28 28),(R u84 Z1002 84)⟩,⟨Z1746,(R Z5277 u107 107),Z1746,Z1746⟩,⟨Z2652,Z5817,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z3840,Z7187,(R u7 Z306 7)⟩,⟨Z1182,(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z7820 u99 99),Z1182⟩,⟨Z1965,Z5425,Z1965,Z1965⟩,⟨Z2888,Z6735,Z2888,Z2888⟩⟩,⟨⟨Z440,(R (R (R Z4037 u12 12) u76 76) u120 120),Z7332,Z440⟩,⟨Z1387,(R (R Z4934 u78 78) u120 120),Z1387,Z1387⟩,⟨(R u108 Z2164 108),Z5549,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6846 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4371,Z7480,(R u71 Z739 71)⟩,⟨Z1589,(R Z5037 u78 78),Z1589,Z1589⟩,⟨(R Z2450 u107 107),(R Z5680 u100 100),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3441,Z6938,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7096,(R u1 Z44 1)⟩,⟨Z1044,(R (R (R Z4746 u12 12) u76 76) u78 78),Z7721,Z1044⟩,⟨Z1788,(R Z5310 u120 120),Z1788,Z1788⟩,⟨Z2678,(R Z5854 u120 120),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z326 71),Z3884,(R Z7220 u99 99),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R (R Z4849 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),(R Z5461 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6753,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z509,(R Z4083 u78 78),Z7372,Z509⟩,⟨(R Z1443 u76 76),(R Z4964 u78 78),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z5586,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3293 126),Z6869,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z782,Z4447,(R (R Z7528 u28 28) u82 82),Z782⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5202,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z5720 u107 107),Z2489,Z2489⟩,⟨Z3491,Z6973,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R Z7132 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z4783 u12 12) u76 76),(R (R Z7749 u28 28) u99 99),Z1088⟩,⟨(R Z1844 u44 44),Z5344,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6018,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3982 u12 12) u76 76),Z7260,(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2049,Z5487,Z2049,Z2049⟩,⟨(R u57 Z3022 57),Z6777,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,Z4211,(R Z7413 u28 28),Z620⟩,⟨(R Z1496 u125 125),(R (R Z4992 u78 78) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),(R Z5619 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z6895,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z827 1),Z4551,(R Z7581 u99 99),(R u1 Z827 1)⟩,⟨Z1650,Z5234,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z5752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7000 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7048,(R u1 Z15 1)⟩,⟨(R Z941 u20 20),Z4623,(R Z7633 u28 28),(R Z941 u20 20)⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨Z2625,(R Z5797 u107 107),Z2625,Z2625⟩⟩,⟨⟨Z269,Z3800,Z7166,Z269⟩,⟨(R u7 Z1148 7),(R (R (R Z4810 u12 12) u76 76) u120 120),Z7788,(R u7 Z1148 7)⟩,⟨Z1937,(R Z5394 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2863 117),Z6714,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7300 u99 99),(R u1 Z401 1)⟩,⟨Z1369,(R (R Z4897 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u121 Z2115 121),(R (R Z5523 u100 100) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3114 108),Z6813,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4303 u120 120),(R Z7454 u99 99),(R u7 Z707 7)⟩,⟨Z1574,(R Z5019 u78 78),Z1574,Z1574⟩,⟨Z2425,(R (R Z5660 u100 100) u120 120),Z2425,Z2425⟩,⟨Z3385,Z6923,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7074,(R u65 Z32 65)⟩,⟨(R u84 Z1006 84),(R Z4723 u120 120),(R Z7692 u28 28),(R u84 Z1006 84)⟩,⟨Z1758,Z5286,Z1758,Z1758⟩,⟨(R Z2662 u99 99),Z5823,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z312 7),Z3860,Z7193,(R u7 Z312 7)⟩,⟨(R Z1205 u20 20),(R (R Z4833 u12 12) u76 76),(R Z7826 u99 99),(R Z1205 u20 20)⟩,⟨(R Z1974 u118 118),(R Z5431 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2897,Z6740,Z2897,Z2897⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4043 u12 12) u76 76),Z7340,(R Z461 u12 12)⟩,⟨Z1391,(R Z4945 u78 78),Z1391,Z1391⟩,⟨(R u108 Z2175 108),(R Z5558 u107 107),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3246,Z6851,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z746 71),Z4391,(R (R Z7494 u82 82) u99 99),(R u71 Z746 71)⟩,⟨Z1594,(R Z5042 u78 78),Z1594,Z1594⟩,⟨Z2454,(R Z5693 u100 100),Z2454,Z2454⟩,⟨Z3449,(R Z6947 u82 82),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,Z7105,(R u65 Z65 65)⟩,⟨Z1051,(R (R Z4768 u12 12) u76 76),(R Z7735 u28 28),Z1051⟩,⟨Z1821,Z5316,Z1821,Z1821⟩,⟨(R Z2689 u20 20),(R Z5861 u120 120),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z330 71),Z3915,Z7232,(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R (R Z4853 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2013 71),Z5467,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z6758,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4095 u78 78),(R Z7380 u99 99),(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4972 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5597 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u126 Z3306 126),Z6881,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z804,(R Z4496 u100 100),(R (R Z7532 u82 82) u99 99),Z804⟩,⟨Z1633,Z5211,Z1633,Z1633⟩,⟨(R u108 Z2498 108),(R Z5729 u120 120),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3501,Z6980,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3753,(R Z7138 u99 99),(R Z164 u20 20)⟩,⟨Z1110,(R (R Z4789 u12 12) u76 76),(R Z7754 u28 28),Z1110⟩,⟨(R Z1895 u53 53),(R Z5355 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6122,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3988 u12 12) u76 76),Z7267,(R u71 Z362 71)⟩,⟨Z1326,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1326,Z1326⟩,⟨Z2055,Z5497,Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z6785,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z638,Z4223,Z7421,Z638⟩,⟨(R u126 Z1530 126),(R (R Z4997 u78 78) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),Z5627,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,Z6900,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),Z4563,(R Z7591 u28 28),(R u65 Z854 65)⟩,⟨Z1654,Z5239,Z1654,Z1654⟩,⟨Z2560,(R Z5765 u120 120),Z2560,Z2560⟩,⟨Z3569,(R Z7009 u99 99),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7058 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),Z4647,(R (R Z7645 u28 28) u99 99),(R u84 Z945 84)⟩,⟨Z1724,Z5267,Z1724,Z1724⟩,⟨Z2634,(R (R Z5804 u107 107) u120 120),Z2634,Z2634⟩⟩,⟨⟨(R Z294 u78 78),Z3823,Z7176,(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z4819 u12 12) u76 76),(R Z7798 u99 99),(R u71 Z1163 71)⟩,⟨Z1951,Z5403,Z1951,Z1951⟩,⟨Z2868,Z6719,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4022 u12 12) u76 76),(R (R Z7313 u82 82) u99 99),(R u65 Z421 65)⟩,⟨Z1375,(R Z4921 u78 78),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z5534,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z6829 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4315,Z7465,(R u7 Z716 7)⟩,⟨Z1580,(R (R (R Z5026 u78 78) u107 107) u120 120),Z1580,Z1580⟩,⟨Z2430,(R (R Z5669 u100 100) u120 120),Z2430,Z2430⟩,⟨Z3413,Z6927,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,Z7080,(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z4738 u12 12) u76 76) u78 78),(R Z7698 u99 99),(R u84 Z1016 84)⟩,⟨(R Z1762 u100 100),Z5291,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2666,(R Z5829 u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),Z3864,Z7199,(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R (R (R Z4838 u12 12) u76 76) u100 100),Z7846,(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),Z5436,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6745,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,(R (R Z4048 u12 12) u76 76),(R Z7353 u28 28),Z486⟩,⟨(R u84 Z1422 84),(R Z4950 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2202,Z5571,Z2202,Z2202⟩,⟨Z3256,Z6857,Z3256,Z3256⟩⟩,⟨⟨Z754,Z4419,(R Z7510 u82 82),Z754⟩,⟨Z1600,(R (R Z5048 u78 78) u120 120),Z1600,Z1600⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5700 u100 100),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3456,(R Z6953 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3713,(R Z7118 u28 28),(R Z87 u82 82)⟩,⟨(R u117 Z1062 117),(R (R Z4773 u12 12) u76 76),(R Z7740 u28 28),(R u117 Z1062 117)⟩,⟨Z1828,Z5326,Z1828,Z1828⟩,⟨(R u84 Z2707 84),Z5868,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z334,Z3947,Z7243,Z334⟩,⟨(R u121 Z1276 121),(R (R Z4858 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,(R Z5473 u107 107),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6763,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4112 u78 78) u120 120),Z7389,(R (R Z541 u76 76) u107 107)⟩,⟨Z1475,(R Z4978 u78 78),Z1475,Z1475⟩,⟨(R (R Z2318 u46 46) u61 61),Z5603,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,(R Z6887 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z808 u78 78),Z4523,(R Z7543 u82 82),(R Z808 u78 78)⟩,⟨Z1638,Z5220,Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z5737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6990,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3758,Z7146,Z194⟩,⟨(R Z1126 u118 118),(R (R Z4794 u12 12) u76 76),(R Z7767 u28 28),(R Z1126 u118 118)⟩,⟨Z1902,(R Z5364 u107 107),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6206 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3995 u12 12) u76 76),(R Z7273 u99 99),(R u71 Z366 71)⟩,⟨(R Z1339 u82 82),(R (R (R Z4880 u12 12) u76 76) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2078 u100 100),(R Z5507 u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3048 121),Z6790,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4248,Z7436,(R Z647 u78 78)⟩,⟨(R u126 Z1541 126),(R (R Z5003 u78 78) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),Z5637,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z6906,Z3353,Z3353⟩⟩,⟨⟨Z873,Z4583,(R Z7596 u28 28),Z873⟩,⟨Z1658,(R Z5244 u120 120),Z1658,Z1658⟩,⟨Z2576,(R Z5771 u120 120),Z2576,Z2576⟩,⟨Z3575,(R Z7020 u99 99),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7038,(R u1 Z5 1)⟩,⟨(R Z888 u20 20),(R Z4600 u107 107),Z7607,(R Z888 u20 20)⟩,⟨(R u1 Z1675 1),(R Z5252 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2608 u82 82) u118 118),(R Z5780 u120 120),(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3764,(R Z7155 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4800 u12 12) u76 76),Z7774,(R u7 Z1135 7)⟩,⟨Z1919,Z5375,Z1919,Z1919⟩,⟨Z2834,(R (R Z6542 u28 28) u99 99),Z2834,Z2834⟩⟩,⟨⟨Z386,(R (R (R Z4003 u12 12) u76 76) u100 100),Z7285,Z386⟩,⟨Z1361,(R (R Z4888 u12 12) u76 76),Z1361,Z1361⟩,⟨Z2083,Z5513,Z2083,Z2083⟩,⟨Z3071,(R Z6798 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z654,Z4275,(R Z7445 u28 28),Z654⟩,⟨Z1557,(R Z5010 u78 78),Z1557,Z1557⟩,⟨Z2402,(R Z5650 u120 120),Z2402,Z2402⟩,⟨Z3373,Z6912,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7063,(R u65 Z25 65)⟩,⟨Z958,Z4676,(R Z7668 u99 99),Z958⟩,⟨Z1737,(R Z5274 u120 120),Z1737,Z1737⟩,⟨Z2643,(R (R Z5814 u107 107) u120 120),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z302 7),Z3833,Z7182,(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4826 u12 12) u76 76) u100 100),Z7809,(R u71 Z1172 71)⟩,⟨Z1959,Z5421,Z1959,Z1959⟩,⟨(R u54 Z2882 54),Z6732,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4028 u12 12) u76 76),(R Z7325 u99 99),(R u65 Z430 65)⟩,⟨Z1384,(R Z4929 u78 78),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z5543,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3211,(R Z6842 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z725 7),Z4347,(R Z7472 u99 99),(R u7 Z725 7)⟩,⟨Z1585,(R (R Z5033 u78 78) u120 120),Z1585,Z1585⟩,⟨Z2443,(R (R (R Z5677 u100 100) u107 107) u120 120),Z2443,Z2443⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R (R Z7088 u82 82) u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),(R (R (R Z4743 u12 12) u76 76) u78 78),Z7710,(R u84 Z1021 84)⟩,⟨Z1771,Z5302,Z1771,Z1771⟩,⟨Z2672,Z5846,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R Z7212 u82 82),(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1992 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z6750 u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4071 u78 78),(R Z7359 u28 28),(R Z491 u78 78)⟩,⟨Z1433,(R Z4959 u78 78),Z1433,Z1433⟩,⟨(R Z2212 u44 44),Z5580,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3261 u125 125),(R Z6866 u99 99),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z774,(R Z4435 u107 107),(R (R Z7523 u28 28) u82 82),Z774⟩,⟨Z1605,(R Z5056 u78 78),Z1605,Z1605⟩,⟨(R u108 Z2486 108),(R Z5714 u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3472,Z6969,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R Z7129 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R (R Z4778 u12 12) u76 76),(R Z7746 u28 28),Z1077⟩,⟨(R Z1839 u44 44),(R Z5337 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u117 Z2764 117),(R Z5990 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z3974 u12 12) u76 76) u78 78),(R Z7254 u28 28),(R u7 Z339 7)⟩,⟨Z1288,(R (R Z4866 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2042,Z5483,Z2042,Z2042⟩,⟨(R u57 Z3019 57),(R Z6772 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z602,Z4199,(R (R Z7404 u82 82) u99 99),Z602⟩,⟨Z1487,(R Z4989 u78 78),Z1487,Z1487⟩,⟨Z2332,(R Z5614 u120 120),Z2332,Z2332⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z817 1),(R Z4543 u120 120),(R Z7559 u82 82),(R u1 Z817 1)⟩,⟨Z1644,Z5227,Z1644,Z1644⟩,⟨(R u121 Z2541 121),Z5746,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R Z6996 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3609,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨Z935,(R Z4615 u107 107),(R Z7613 u99 99),Z935⟩,⟨(R u65 Z1703 65),(R Z5259 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R Z5793 u107 107) u120 120),Z2619,Z2619⟩⟩,⟨⟨Z247,Z3789,Z7161,Z247⟩,⟨(R u7 Z1143 7),(R (R Z4806 u12 12) u76 76),(R Z7780 u99 99),(R u7 Z1143 7)⟩,⟨Z1931,(R (R Z5387 u107 107) u120 120),Z1931,Z1931⟩,⟨(R Z2849 u53 53),(R Z6634 u99 99),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4011 u12 12) u76 76),(R Z7297 u28 28),(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R (R Z4893 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2095 57),(R Z5518 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6808 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4284,(R Z7450 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1562,(R Z5014 u78 78),Z1562,Z1562⟩,⟨Z2411,(R Z5655 u100 100),Z2411,Z2411⟩,⟨Z3380,Z6919,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z7069,(R u65 Z29 65)⟩,⟨(R u84 Z1003 84),Z4688,(R Z7689 u28 28),(R u84 Z1003 84)⟩,⟨Z1755,(R Z5279 u107 107),Z1755,Z1755⟩,⟨Z2657,Z5818,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),Z3854,Z7189,(R u7 Z308 7)⟩,⟨Z1191,(R (R Z4830 u12 12) u76 76),(R Z7821 u99 99),Z1191⟩,⟨Z1968,Z5426,Z1968,Z1968⟩,⟨(R u54 Z2890 54),Z6737,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z446,(R (R (R Z4038 u12 12) u76 76) u120 120),(R Z7333 u28 28),Z446⟩,⟨Z1388,(R Z4936 u78 78),Z1388,Z1388⟩,⟨(R u108 Z2166 108),Z5550,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4379,Z7481,(R u71 Z740 71)⟩,⟨Z1590,(R (R Z5039 u78 78) u120 120),Z1590,Z1590⟩,⟨Z2451,(R Z5686 u100 100),Z2451,Z2451⟩,⟨Z3443,(R Z6939 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7097 u28 28),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R (R (R (R Z4748 u12 12) u76 76) u78 78) u120 120),Z7725,(R Z1046 u53 53)⟩,⟨Z1790,(R Z5311 u120 120),Z1790,Z1790⟩,⟨Z2680,Z5855,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),Z3885,Z7222,(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1997 7),Z5462,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6754 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4086 u78 78) u107 107),Z7375,(R Z514 u12 12)⟩,⟨Z1447,(R Z4965 u78 78),Z1447,Z1447⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5587 u100 100),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u126 Z3294 126),Z6872,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4459 u120 120),(R (R Z7529 u28 28) u82 82),(R Z783 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5205 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2491 108),(R (R Z5722 u107 107) u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3495,(R Z6975 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z7134 u28 28),Z141⟩,⟨(R u54 Z1089 54),(R (R Z4784 u12 12) u76 76),(R (R Z7751 u28 28) u99 99),(R u54 Z1089 54)⟩,⟨Z1871,(R Z5349 u120 120),Z1871,Z1871⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6030,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3983 u12 12) u76 76),Z7262,(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z4870 u12 12) u76 76) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2052,(R Z5491 u120 120),Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6778,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,Z4215,Z7415,Z621⟩,⟨(R Z1497 u125 125),(R (R (R Z4993 u78 78) u100 100) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z5622 u107 107) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,Z6896,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),(R Z4555 u107 107),(R Z7588 u28 28),(R u65 Z849 65)⟩,⟨Z1651,Z5236,Z1651,Z1651⟩,⟨(R u121 Z2548 121),(R (R Z5758 u107 107) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7001,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7051,(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z4627,(R Z7636 u99 99),(R Z942 u20 20)⟩,⟨Z1713,Z5263,Z1713,Z1713⟩,⟨Z2629,(R (R Z5799 u107 107) u120 120),Z2629,Z2629⟩⟩,⟨⟨Z270,Z3818,Z7170,Z270⟩,⟨(R u7 Z1149 7),(R (R Z4812 u12 12) u76 76),Z7789,(R u7 Z1149 7)⟩,⟨(R u54 Z1940 54),Z5395,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u117 Z2864 117),Z6715,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4018 u12 12) u76 76),Z7302,(R u1 Z402 1)⟩,⟨Z1372,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1372,Z1372⟩,⟨(R u121 Z2117 121),(R (R Z5529 u100 100) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3116 108),Z6818,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z710 7),Z4307,Z7459,(R u7 Z710 7)⟩,⟨Z1577,(R Z5020 u78 78),Z1577,Z1577⟩,⟨Z2426,(R Z5661 u100 100),Z2426,Z2426⟩,⟨Z3386,Z6924,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3653,(R Z7075 u99 99),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),(R Z4727 u120 120),(R Z7694 u28 28),(R u84 Z1013 84)⟩,⟨(R Z1759 u100 100),Z5287,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2663 u99 99),(R Z5825 u120 120),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z314 7),Z3861,Z7194,(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z7830 u99 99),(R Z1207 u20 20)⟩,⟨(R Z1975 u118 118),Z5433,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2903 u64 64),(R Z6741 u99 99),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4044 u12 12) u76 76),(R Z7343 u28 28),(R Z462 u12 12)⟩,⟨Z1392,(R Z4946 u78 78),Z1392,Z1392⟩,⟨(R u108 Z2177 108),Z5564,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3247,Z6853,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z748 71),Z4399,(R (R Z7502 u28 28) u82 82),(R u71 Z748 71)⟩,⟨Z1595,(R (R Z5044 u78 78) u120 120),Z1595,Z1595⟩,⟨Z2463,(R (R Z5695 u100 100) u120 120),Z2463,Z2463⟩,⟨Z3451,(R (R Z6949 u28 28) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7107,(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R (R Z4769 u12 12) u76 76),(R Z7736 u28 28),(R u117 Z1053 117)⟩,⟨Z1822,Z5319,Z1822,Z1822⟩,⟨Z2694,Z5862,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),Z3923,(R Z7238 u28 28),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R Z4854 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2018 71),(R Z5470 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R Z4099 u78 78),(R Z7381 u99 99),Z519⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4973 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z5598,Z2295,Z2295⟩,⟨(R Z3315 u120 120),Z6884,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4504 u100 100) u120 120),(R Z7537 u82 82),(R (R Z805 u76 76) u78 78)⟩,⟨Z1634,Z5212,Z1634,Z1634⟩,⟨(R u108 Z2499 108),Z5730,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3503,(R Z6982 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3754,Z7140,(R (R Z166 u12 12) u20 20)⟩,⟨Z1116,(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z7760 u28 28),Z1116⟩,⟨(R Z1897 u53 53),(R Z5358 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6142 u99 99),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3990 u12 12) u76 76),Z7269,(R u71 Z363 71)⟩,⟨(R Z1336 u82 82),(R (R Z4876 u12 12) u76 76),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2058,Z5498,Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z6786 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z641,Z4231,(R Z7427 u99 99),Z641⟩,⟨(R u126 Z1533 126),(R (R (R Z4999 u78 78) u100 100) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),(R Z5629 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z6902,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z856 65),Z4564,(R Z7592 u28 28),(R u65 Z856 65)⟩,⟨Z1655,Z5240,Z1655,Z1655⟩,⟨(R u54 Z2566 54),Z5766,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3570,Z7011,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7059,(R u65 Z20 65)⟩,⟨(R u84 Z947 84),Z4651,(R Z7649 u28 28),(R u84 Z947 84)⟩,⟨Z1726,(R Z5268 u107 107),Z1726,Z1726⟩,⟨Z2635,(R Z5805 u107 107),Z2635,Z2635⟩⟩,⟨⟨(R Z295 u78 78),Z3824,(R Z7178 u28 28),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z4820 u12 12) u76 76),(R Z7800 u99 99),(R u71 Z1165 71)⟩,⟨Z1952,Z5407,Z1952,Z1952⟩,⟨Z2869,Z6720,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4023 u12 12) u76 76),(R Z7314 u82 82),(R u65 Z422 65)⟩,⟨Z1376,(R Z4924 u78 78),Z1376,Z1376⟩,⟨(R Z2131 u107 107),Z5535,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3203 126),(R Z6832 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4319,Z7466,(R u7 Z719 7)⟩,⟨Z1581,(R (R Z5027 u78 78) u107 107),Z1581,Z1581⟩,⟨Z2431,(R (R Z5672 u100 100) u107 107),Z2431,Z2431⟩,⟨Z3415,Z6930,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7082 u82 82),(R u1 Z37 1)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R (R (R (R Z4739 u12 12) u76 76) u78 78) u100 100),Z7703,(R u84 (R Z1017 u82 82) 84)⟩,⟨(R Z1764 u100 100),(R Z5295 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2667,Z5831,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z318 71),Z3866,Z7200,(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),Z5437,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6746,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4055 u78 78),(R Z7354 u28 28),(R (R Z487 u76 76) u78 78)⟩,⟨(R u84 Z1425 84),(R Z4951 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2204,Z5572,Z2204,Z2204⟩,⟨Z3257,Z6858,Z3257,Z3257⟩⟩,⟨⟨Z758,(R Z4423 u100 100),(R (R Z7512 u28 28) u82 82),Z758⟩,⟨Z1601,(R Z5049 u78 78),Z1601,Z1601⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5705 u100 100) u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3458,(R Z6957 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3715,(R Z7121 u99 99),Z88⟩,⟨(R u117 Z1064 117),(R (R Z4774 u12 12) u76 76),(R (R Z7741 u28 28) u99 99),(R u117 Z1064 117)⟩,⟨Z1830,Z5327,Z1830,Z1830⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5872 u120 120),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z3955,(R Z7248 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2031,(R Z5476 u107 107),Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6764,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4114 u78 78),Z7390,(R (R Z543 u76 76) u107 107)⟩,⟨Z1476,(R Z4984 u78 78),Z1476,Z1476⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5605 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩,⟨⟨(R Z809 u76 76),Z4527,(R Z7544 u82 82),(R Z809 u76 76)⟩,⟨Z1640,Z5221,Z1640,Z1640⟩,⟨(R u57 Z2521 57),Z5738,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,(R Z6992 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z7147,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u82 82) u118 118),(R (R (R Z4796 u12 12) u76 76) u120 120),(R Z7768 u28 28),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u117 Z1903 117),Z5366,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,(R Z6266 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3996 u12 12) u76 76),(R Z7275 u99 99),(R u71 Z367 71)⟩,⟨(R Z1340 u82 82),(R (R Z4882 u12 12) u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5508,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3055 121),Z6791,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4255,(R Z7437 u99 99),(R Z649 u78 78)⟩,⟨(R u126 Z1544 126),(R Z5005 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z5640 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,(R Z6907 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z882,Z4587,(R Z7598 u99 99),Z882⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2579 54),Z5772,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3577,Z7025,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R Z7039 u82 82),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4610 u107 107) u120 120),Z7609,Z917⟩,⟨(R u65 Z1692 65),(R (R Z5255 u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z5787 u120 120),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R Z7156 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4802 u12 12) u76 76),(R Z7776 u99 99),(R u7 Z1137 7)⟩,⟨Z1924,Z5376,Z1924,Z1924⟩,⟨Z2842,(R Z6550 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z387,(R (R Z4006 u12 12) u76 76),(R Z7293 u82 82),Z387⟩,⟨(R Z1362 u28 28),(R (R Z4889 u12 12) u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2086 57),Z5514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6799 u82 82) u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R Z4278 u107 107),(R (R Z7446 u28 28) u99 99),Z657⟩,⟨Z1558,(R Z5011 u78 78),Z1558,Z1558⟩,⟨Z2404,(R Z5651 u120 120),Z2404,Z2404⟩,⟨Z3375,Z6914,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7065,(R u65 Z26 65)⟩,⟨Z969,(R Z4683 u120 120),(R Z7671 u99 99),Z969⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨Z2644,(R (R Z5815 u107 107) u120 120),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),Z3835,Z7183,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z4827 u12 12) u76 76),Z7810,(R u71 Z1174 71)⟩,⟨Z1961,(R Z5422 u107 107),Z1961,Z1961⟩,⟨Z2884,Z6733,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4030 u12 12) u76 76),Z7327,(R u65 Z431 65)⟩,⟨Z1385,(R Z4930 u78 78),Z1385,Z1385⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5544,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3231,(R Z6843 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),(R Z4359 u120 120),(R Z7473 u99 99),(R u71 Z733 71)⟩,⟨Z1586,(R Z5034 u78 78),Z1586,Z1586⟩,⟨(R Z2448 u107 107),(R (R Z5678 u100 100) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3428,(R Z6936 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R Z7090 u82 82),(R u1 Z42 1)⟩,⟨(R u84 (R Z1022 u82 82) 84),(R (R (R Z4744 u12 12) u76 76) u78 78),(R Z7713 u99 99),(R u84 (R Z1022 u82 82) 84)⟩,⟨Z1773,(R Z5304 u120 120),Z1773,Z1773⟩,⟨Z2674,(R Z5850 u120 120),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z3882,(R Z7217 u28 28),(R u71 Z324 71)⟩,⟨Z1235,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1235,Z1235⟩,⟨(R u7 Z1993 7),(R Z5453 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6751,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4076 u78 78) u100 100),(R Z7360 u28 28),(R (R Z492 u76 76) u78 78)⟩,⟨(R u84 Z1435 84),(R Z4960 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2280 108),(R Z5584 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3263 u125 125),(R Z6867 u99 99),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z779 u12 12),Z4439,(R (R (R Z7524 u28 28) u82 82) u99 99),(R Z779 u12 12)⟩,⟨Z1606,Z5197,Z1606,Z1606⟩,⟨(R u108 Z2487 108),Z5715,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3475,Z6971,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R (R Z7130 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R (R Z4781 u12 12) u76 76) u120 120),(R Z7747 u28 28),Z1079⟩,⟨(R Z1842 u44 44),Z5339,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6002 u99 99),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z3975 u12 12) u76 76) u78 78),(R Z7255 u28 28),(R u7 Z340 7)⟩,⟨Z1296,(R (R Z4867 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2044,(R Z5485 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3020 57),Z6773,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z606,Z4203,(R Z7406 u82 82),Z606⟩,⟨Z1490,(R Z4990 u78 78),Z1490,Z1490⟩,⟨Z2336,Z5615,Z2336,Z2336⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),Z4547,(R Z7568 u28 28),(R u1 Z823 1)⟩,⟨Z1646,(R Z5232 u120 120),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z5750 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z6998 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7045,(R u1 Z13 1)⟩,⟨(R Z938 u20 20),(R Z4618 u107 107),(R Z7616 u99 99),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),Z5260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z5795 u107 107),Z2620,Z2620⟩⟩,⟨⟨Z267,Z3792,Z7164,Z267⟩,⟨(R u7 Z1145 7),(R (R Z4807 u12 12) u76 76),(R Z7781 u99 99),(R u7 Z1145 7)⟩,⟨(R u54 Z1934 54),Z5391,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2851 u53 53),(R Z6646 u99 99),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4012 u12 12) u76 76),Z7298,(R u1 Z396 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z4895 u12 12) u76 76) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2097 57),Z5519,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3105 108),Z6810,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4291,(R Z7451 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,(R Z5016 u78 78),Z1564,Z1564⟩,⟨Z2413,(R Z5656 u100 100),Z2413,Z2413⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7072 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),Z4691,(R (R Z7690 u28 28) u99 99),(R u84 Z1004 84)⟩,⟨Z1756,(R (R Z5282 u107 107) u120 120),Z1756,Z1756⟩,⟨(R Z2660 u99 99),(R Z5820 u120 120),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z309 7),Z3858,Z7191,(R u7 Z309 7)⟩,⟨Z1197,(R (R Z4831 u12 12) u76 76),(R Z7824 u99 99),Z1197⟩,⟨(R Z1971 u118 118),(R Z5428 u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2891 54),(R Z6738 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z457,(R (R (R Z4039 u12 12) u76 76) u120 120),(R Z7336 u99 99),Z457⟩,⟨Z1389,(R Z4939 u78 78),Z1389,Z1389⟩,⟨Z2171,(R Z5553 u107 107),Z2171,Z2171⟩,⟨Z3242,Z6848,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z742 71),Z4383,Z7486,(R u71 Z742 71)⟩,⟨Z1591,(R Z5040 u78 78),Z1591,Z1591⟩,⟨(R Z2452 u107 107),(R Z5691 u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3445,Z6941,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7100 u99 99),(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z4749 u12 12) u76 76) u78 78),(R Z7733 u28 28),(R Z1047 u53 53)⟩,⟨Z1791,Z5312,Z1791,Z1791⟩,⟨Z2683,Z5856,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z328 71),Z3886,Z7224,(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z4851 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z5465,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6756,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4087 u78 78) u107 107),(R Z7377 u99 99),(R Z515 u12 12)⟩,⟨Z1461,(R Z4966 u78 78),Z1461,Z1461⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R (R Z5589 u100 100) u107 107),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3302 126),Z6875,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z784 u12 12),Z4467,(R (R Z7530 u28 28) u82 82),(R Z784 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5208,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u108 Z2493 108),(R Z5724 u107 107),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3750,(R Z7135 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z1104,(R (R (R Z4787 u12 12) u76 76) u100 100),(R (R Z7752 u28 28) u99 99),Z1104⟩,⟨Z1893,Z5351,Z1893,Z1893⟩,⟨(R (R u117 Z2771 117) u125 125),Z6054,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3984 u12 12) u76 76),Z7263,(R u7 Z344 7)⟩,⟨Z1317,(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),Z1317,Z1317⟩,⟨Z2053,Z5493,Z2053,Z2053⟩,⟨(R u57 Z3030 57),Z6782,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,(R Z4218 u107 107),(R Z7416 u99 99),Z625⟩,⟨(R Z1498 u125 125),(R (R Z4995 u78 78) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),(R Z5624 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,Z6898,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),Z4559,(R Z7589 u28 28),(R u65 Z851 65)⟩,⟨Z1652,Z5237,Z1652,Z1652⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5759 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,(R Z7002 u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R Z7054 u82 82),(R u1 Z17 1)⟩,⟨Z943,(R Z4639 u120 120),Z7641,Z943⟩,⟨Z1714,(R Z5265 u120 120),Z1714,Z1714⟩,⟨Z2632,(R Z5801 u107 107),Z2632,Z2632⟩⟩,⟨⟨Z289,Z3821,Z7173,Z289⟩,⟨(R u71 Z1158 71),(R (R Z4813 u12 12) u76 76),Z7794,(R u71 Z1158 71)⟩,⟨(R u54 Z1943 54),Z5397,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u117 Z2865 117),Z6716,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4019 u12 12) u76 76),Z7305,(R u65 Z415 65)⟩,⟨Z1373,(R (R (R Z4902 u12 12) u76 76) u120 120),Z1373,Z1373⟩,⟨(R u121 Z2119 121),(R Z5531 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3117 108),(R Z6819 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z713 7),Z4308,(R Z7461 u99 99),(R u7 Z713 7)⟩,⟨Z1578,(R (R Z5021 u78 78) u107 107),Z1578,Z1578⟩,⟨Z2427,(R Z5662 u100 100),Z2427,Z2427⟩,⟨Z3388,(R Z6925 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,Z7077,(R u65 Z34 65)⟩,⟨(R u84 Z1014 84),(R (R (R Z4734 u12 12) u76 76) u78 78),(R Z7695 u28 28),(R u84 Z1014 84)⟩,⟨(R Z1760 u100 100),(R Z5289 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2664 u99 99),Z5826,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),Z3862,(R Z7195 u99 99),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R (R Z4836 u12 12) u76 76),(R Z7832 u99 99),(R u84 Z1209 84)⟩,⟨(R Z1976 u118 118),(R Z5434 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2939 57),Z6742,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4046 u12 12) u76 76),(R Z7346 u99 99),(R Z464 u12 12)⟩,⟨Z1393,(R Z4947 u78 78),Z1393,Z1393⟩,⟨Z2180,Z5565,Z2180,Z2180⟩,⟨Z3254,Z6854,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z749 71),(R Z4411 u120 120),(R (R Z7505 u82 82) u99 99),(R u71 Z749 71)⟩,⟨Z1597,(R Z5045 u78 78),Z1597,Z1597⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5696 u100 100),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3452,(R Z6950 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7108 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),(R (R Z4770 u12 12) u76 76),(R Z7738 u28 28),(R u117 Z1056 117)⟩,⟨Z1824,(R Z5324 u120 120),Z1824,Z1824⟩,⟨(R u84 Z2696 84),(R Z5866 u120 120),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z332 71),Z3931,Z7240,(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6761,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z531,(R Z4100 u78 78),(R Z7382 u99 99),Z531⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4976 u78 78) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z5599 u107 107),Z2310,Z2310⟩,⟨Z3317,Z6885,Z3317,Z3317⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4515,(R (R Z7539 u82 82) u99 99),(R (R Z806 u76 76) u78 78)⟩,⟨Z1635,Z5214,Z1635,Z1635⟩,⟨Z2504,(R Z5735 u120 120),Z2504,Z2504⟩,⟨Z3505,Z6984,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3756,Z7143,(R u84 Z179 84)⟩,⟨(R (R Z1124 u82 82) u118 118),(R (R Z4791 u12 12) u76 76),(R Z7761 u28 28),(R (R Z1124 u82 82) u118 118)⟩,⟨Z1899,(R (R Z5360 u100 100) u120 120),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6162,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3992 u12 12) u76 76),Z7270,(R u71 Z364 71)⟩,⟨Z1337,(R (R Z4877 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2071,(R Z5500 u120 120),Z2071,Z2071⟩,⟨(R u121 Z3045 121),Z6787,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z644,(R Z4243 u120 120),Z7428,Z644⟩,⟨(R u126 Z1535 126),(R (R Z5000 u78 78) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z5630,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6904,Z3351,Z3351⟩⟩,⟨⟨(R Z859 u82 82),Z4567,(R Z7594 u28 28),(R Z859 u82 82)⟩,⟨Z1656,Z5241,Z1656,Z1656⟩,⟨(R u54 Z2567 54),Z5768,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3572,Z7014,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7060,(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R Z4662 u120 120),(R Z7650 u28 28),(R u84 Z948 84)⟩,⟨Z1729,Z5269,Z1729,Z1729⟩,⟨Z2637,(R Z5806 u107 107),Z2637,Z2637⟩⟩,⟨⟨Z296,Z3825,Z7179,Z296⟩,⟨(R u71 Z1167 71),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z7801 u99 99),(R u71 Z1167 71)⟩,⟨Z1954,(R Z5409 u120 120),Z1954,Z1954⟩,⟨(R Z2876 u120 120),(R Z6721 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4024 u12 12) u76 76),Z7320,(R u65 Z424 65)⟩,⟨Z1377,(R Z4926 u78 78),Z1377,Z1377⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z6839 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4327,(R Z7468 u99 99),(R u7 Z720 7)⟩,⟨Z1582,(R (R Z5028 u78 78) u107 107),Z1582,Z1582⟩,⟨Z2435,(R (R Z5673 u100 100) u107 107),Z2435,Z2435⟩,⟨Z3422,Z6931,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7083 u82 82),(R u1 Z38 1)⟩,⟨(R u84 (R Z1018 u82 82) 84),(R (R (R Z4740 u12 12) u76 76) u78 78),(R Z7705 u99 99),(R u84 (R Z1018 u82 82) 84)⟩,⟨Z1767,Z5298,Z1767,Z1767⟩,⟨Z2668,(R Z5835 u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R (R Z7205 u28 28) u82 82),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),Z5438,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6747,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4059 u78 78),(R (R Z7355 u28 28) u99 99),(R (R Z488 u76 76) u78 78)⟩,⟨Z1427,(R Z4952 u78 78),Z1427,Z1427⟩,⟨Z2207,(R Z5574 u120 120),Z2207,Z2207⟩,⟨(R Z3258 u125 125),Z6860,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z761,Z4426,(R (R Z7515 u82 82) u99 99),Z761⟩,⟨Z1602,(R Z5050 u78 78),Z1602,Z1602⟩,⟨(R u108 Z2481 108),(R (R Z5706 u100 100) u120 120),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3469,(R Z6958 u82 82),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,Z7122,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1067 117),(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z7742 u28 28),(R u117 Z1067 117)⟩,⟨Z1831,(R Z5328 u100 100),Z1831,Z1831⟩,⟨(R u117 Z2757 117),Z5958,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z3963 u120 120),(R Z7249 u28 28),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R Z4862 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,(R (R Z5478 u107 107) u120 120),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6767,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4115 u78 78),Z7391,(R (R Z544 u76 76) u107 107)⟩,⟨Z1481,(R Z4985 u78 78),Z1481,Z1481⟩,⟨(R (R Z2320 u46 46) u61 61),Z5606,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4531,(R (R Z7547 u82 82) u99 99),(R (R Z810 u76 76) u78 78)⟩,⟨Z1641,Z5222,Z1641,Z1641⟩,⟨(R u57 Z2522 57),(R Z5740 u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,(R Z6993 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z7149,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u82 82) u118 118),(R (R Z4797 u12 12) u76 76),(R Z7769 u99 99),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u117 Z1905 117),Z5368,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2830,(R Z6322 u99 99),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3998 u12 12) u76 76),(R Z7276 u99 99),(R u71 Z368 71)⟩,⟨Z1341,(R (R Z4883 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2080 u120 120),(R Z5509 u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3057 121),(R Z6794 u82 82),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4259,Z7439,(R Z650 u78 78)⟩,⟨(R Z1547 u78 78),(R Z5006 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u126 Z2391 126),Z5642,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3357,Z6909,Z3357,Z3357⟩⟩,⟨⟨Z884,(R Z4590 u107 107),Z7603,Z884⟩,⟨(R u1 Z1666 1),Z5246,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),Z5773,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3579,Z7029,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7040,(R u1 Z7 1)⟩,⟨Z928,(R (R Z4611 u107 107) u120 120),Z7610,Z928⟩,⟨(R u65 Z1694 65),(R Z5256 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z5790 u107 107),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3784,Z7158,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4803 u12 12) u76 76),(R Z7777 u99 99),(R u7 Z1139 7)⟩,⟨Z1925,(R Z5379 u120 120),Z1925,Z1925⟩,⟨Z2843,(R Z6562 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4007 u12 12) u76 76),Z7294,(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z4891 u12 12) u76 76) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2089 57),Z5515,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6803 u82 82),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R Z4279 u107 107),(R Z7447 u28 28),Z663⟩,⟨Z1559,(R (R Z5012 u78 78) u107 107),Z1559,Z1559⟩,⟨Z2407,Z5652,Z2407,Z2407⟩,⟨Z3376,Z6915,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,Z7066,(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),(R Z4684 u120 120),Z7673,(R u84 Z1001 84)⟩,⟨Z1744,Z5276,Z1744,Z1744⟩,⟨Z2646,(R Z5816 u107 107),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z3837,Z7185,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z4828 u12 12) u76 76),Z7815,(R u71 Z1175 71)⟩,⟨Z1963,Z5424,Z1963,Z1963⟩,⟨Z2885,(R Z6734 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z436,(R (R Z4031 u12 12) u76 76),Z7329,Z436⟩,⟨Z1386,(R Z4931 u78 78),Z1386,Z1386⟩,⟨(R u108 Z2163 108),(R Z5548 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4363,Z7477,(R u71 Z736 71)⟩,⟨Z1588,(R Z5036 u78 78),Z1588,Z1588⟩,⟨(R Z2449 u107 107),(R (R Z5679 u100 100) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,Z6937,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R Z7092 u82 82),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z4745 u12 12) u76 76) u78 78),(R Z7716 u99 99),Z1023⟩,⟨Z1787,Z5305,Z1787,Z1787⟩,⟨Z2677,(R Z5851 u120 120),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),Z3883,Z7219,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z5459,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6752,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4079 u78 78),(R Z7370 u99 99),Z493⟩,⟨(R u84 Z1438 84),(R (R Z4963 u78 78) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z5585 u120 120),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6868 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4443,(R (R Z7526 u28 28) u82 82),(R Z780 u12 12)⟩,⟨Z1614,Z5200,Z1614,Z1614⟩,⟨Z2488,(R Z5718 u107 107),Z2488,Z2488⟩,⟨Z3489,(R Z6972 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R Z7131 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z4782 u12 12) u76 76),(R (R Z7748 u28 28) u99 99),Z1082⟩,⟨(R Z1843 u44 44),(R Z5340 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6010,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z3976 u12 12) u76 76) u78 78),(R Z7258 u99 99),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2047,Z5486,Z2047,Z2047⟩,⟨(R u57 Z3021 57),Z6774,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,Z4210,(R Z7409 u82 82),Z609⟩,⟨(R Z1495 u125 125),(R (R Z4991 u78 78) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z5616,Z2339,Z2339⟩,⟨Z3326,(R Z6894 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z825 1),Z4548,(R Z7578 u28 28),(R u1 Z825 1)⟩,⟨Z1649,Z5233,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5751 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3548,(R Z6999 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3612,(R Z7046 u99 99),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z4619 u107 107),Z7625,(R Z940 u20 20)⟩,⟨(R Z1706 u99 99),Z5261,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2623,(R Z5796 u107 107),Z2623,Z2623⟩⟩,⟨⟨Z268,Z3799,Z7165,Z268⟩,⟨(R u7 Z1146 7),(R (R Z4808 u12 12) u76 76),Z7785,(R u7 Z1146 7)⟩,⟨(R u54 Z1936 54),Z5392,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u117 Z2862 117),Z6713,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7299,(R u1 Z398 1)⟩,⟨Z1368,(R (R Z4896 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u57 Z2099 57),(R Z5521 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3107 108),(R Z6811 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z705,(R Z4301 u120 120),(R Z7452 u28 28),Z705⟩,⟨Z1566,(R (R Z5018 u78 78) u120 120),Z1566,Z1566⟩,⟨Z2423,(R Z5658 u100 100),Z2423,Z2423⟩,⟨Z3384,(R Z6922 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7073,(R u65 Z31 65)⟩,⟨(R u84 Z1005 84),(R Z4700 u120 120),(R Z7691 u28 28),(R u84 Z1005 84)⟩,⟨Z1757,Z5285,Z1757,Z1757⟩,⟨Z2661,Z5821,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R Z7192 u28 28),(R u7 Z310 7)⟩,⟨(R Z1203 u20 20),(R (R Z4832 u12 12) u76 76),(R Z7825 u99 99),(R Z1203 u20 20)⟩,⟨(R Z1973 u118 118),Z5429,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2894 54),Z6739,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z459,(R (R Z4042 u12 12) u76 76),Z7337,Z459⟩,⟨Z1390,(R Z4944 u78 78),Z1390,Z1390⟩,⟨(R u108 Z2173 108),(R (R Z5556 u107 107) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3243,(R Z6849 u99 99),Z3243,Z3243⟩⟩,⟨⟨(R u71 Z745 71),(R Z4387 u107 107),(R (R Z7491 u28 28) u82 82),(R u71 Z745 71)⟩,⟨Z1592,(R Z5041 u78 78),Z1592,Z1592⟩,⟨(R Z2453 u107 107),(R Z5692 u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3446,Z6944,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7102,(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z4750 u12 12) u76 76) u78 78),(R (R Z7734 u28 28) u99 99),(R Z1049 u53 53)⟩,⟨Z1819,Z5314,Z1819,Z1819⟩,⟨(R Z2688 u20 20),(R Z5860 u120 120),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3895 u12 12) u76 76),(R Z7228 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R (R Z4852 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2012 71),Z5466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z6757 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4091 u78 78),(R Z7378 u99 99),(R Z517 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4971 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R (R Z5595 u100 100) u120 120),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3303 126),Z6876,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z794,(R Z4492 u100 100),(R Z7531 u82 82),Z794⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5209,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),Z5727,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3500,Z6977,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3752,(R Z7136 u28 28),(R Z163 u12 12)⟩,⟨Z1105,(R (R Z4788 u12 12) u76 76),(R (R Z7753 u28 28) u99 99),Z1105⟩,⟨(R Z1894 u53 53),(R (R Z5354 u100 100) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6074 u99 99),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3986 u12 12) u76 76),(R Z7265 u99 99),(R u71 Z361 71)⟩,⟨Z1320,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1320,Z1320⟩,⟨Z2054,(R Z5496 u120 120),Z2054,Z2054⟩,⟨(R u57 Z3031 57),(R Z6783 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z637,(R Z4219 u107 107),Z7418,Z637⟩,⟨(R Z1499 u125 125),(R (R Z4996 u78 78) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z5626,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,Z6899,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z853 65),Z4561,(R (R Z7590 u28 28) u99 99),(R u65 Z853 65)⟩,⟨Z1653,(R Z5238 u107 107),Z1653,Z1653⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5761,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7007,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7055,(R u1 Z18 1)⟩,⟨(R u84 Z944 84),Z4643,(R Z7643 u28 28),(R u84 Z944 84)⟩,⟨Z1723,Z5266,Z1723,Z1723⟩,⟨Z2633,(R Z5802 u107 107),Z2633,Z2633⟩⟩,⟨⟨Z292,Z3822,Z7175,Z292⟩,⟨(R u71 Z1161 71),(R (R Z4815 u12 12) u76 76),Z7796,(R u71 Z1161 71)⟩,⟨(R Z1946 u46 46),(R Z5400 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2866 117),(R Z6717 u82 82),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4020 u12 12) u76 76),(R (R Z7310 u28 28) u82 82),(R u65 Z418 65)⟩,⟨Z1374,(R (R Z4903 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u121 Z2126 121),(R Z5533 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3119,Z6823,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z714 7),Z4311,Z7463,(R u7 Z714 7)⟩,⟨Z1579,(R (R Z5023 u78 78) u107 107),Z1579,Z1579⟩,⟨Z2429,(R (R Z5663 u100 100) u107 107),Z2429,Z2429⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z7079,Z35⟩,⟨(R u84 Z1015 84),(R (R (R Z4736 u12 12) u76 76) u78 78),(R Z7696 u28 28),(R u84 Z1015 84)⟩,⟨(R Z1761 u100 100),Z5290,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2665 u99 99),Z5827,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z316 7),Z3863,Z7197,(R u7 Z316 7)⟩,⟨Z1210,(R (R Z4837 u12 12) u76 76),Z7835,Z1210⟩,⟨Z1977,Z5435,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6743,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z476,(R (R Z4047 u12 12) u76 76),Z7347,Z476⟩,⟨Z1421,(R (R Z4949 u78 78) u120 120),Z1421,Z1421⟩,⟨Z2187,(R Z5569 u120 120),Z2187,Z2187⟩,⟨Z3255,(R Z6856 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z751 71),Z4415,(R Z7506 u82 82),(R u71 Z751 71)⟩,⟨Z1598,(R Z5046 u78 78),Z1598,Z1598⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5699 u100 100) u120 120),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3454,(R (R Z6952 u82 82) u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7112,(R u65 Z70 65)⟩,⟨(R u117 Z1058 117),(R (R Z4771 u12 12) u76 76),(R Z7739 u28 28),(R u117 Z1058 117)⟩,⟨Z1825,Z5325,Z1825,Z1825⟩,⟨(R u84 Z2701 84),(R Z5867 u120 120),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3939 u107 107),(R Z7241 u99 99),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R (R Z4857 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z5472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6762,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4111 u78 78) u120 120),Z7386,(R Z540 u76 76)⟩,⟨(R Z1473 u61 61),(R Z4977 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5602,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z6886,Z3318,Z3318⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4518 u107 107),(R Z7541 u82 82),(R (R Z807 u76 76) u78 78)⟩,⟨Z1637,(R Z5219 u120 120),Z1637,Z1637⟩,⟨Z2507,Z5736,Z2507,Z2507⟩,⟨Z3506,(R Z6985 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3757,(R Z7145 u99 99),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z4793 u12 12) u76 76),(R Z7766 u28 28),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u117 Z1900 117),(R Z5361 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6202,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3994 u12 12) u76 76),(R Z7272 u99 99),(R u71 Z365 71)⟩,⟨(R Z1338 u82 82),(R (R Z4878 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5502,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3046 121),Z6788,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4247,(R Z7434 u28 28),(R Z646 u78 78)⟩,⟨(R u126 Z1539 126),(R (R Z5001 u78 78) u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),(R Z5635 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z6905,Z3352,Z3352⟩⟩,⟨⟨Z869,(R Z4579 u120 120),(R Z7595 u28 28),Z869⟩,⟨Z1657,Z5242,Z1657,Z1657⟩,⟨(R u54 Z2573 54),Z5769,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3574,(R Z7017 u99 99),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7061 u99 99),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),(R Z4663 u120 120),Z7652,(R u84 Z950 84)⟩,⟨Z1734,Z5270,Z1734,Z1734⟩,⟨Z2638,(R (R Z5808 u107 107) u120 120),Z2638,Z2638⟩⟩,⟨⟨(R Z297 u78 78),Z3829,Z7180,(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z4824 u12 12) u76 76),Z7803,(R u71 Z1169 71)⟩,⟨Z1955,(R Z5416 u120 120),Z1955,Z1955⟩,⟨(R u54 Z2879 54),(R Z6724 u99 99),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4026 u12 12) u76 76),(R Z7322 u28 28),(R u65 Z427 65)⟩,⟨Z1378,(R Z4927 u78 78),Z1378,Z1378⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5539 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z6840 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4331,(R Z7469 u99 99),(R u7 Z722 7)⟩,⟨Z1583,(R Z5029 u78 78),Z1583,Z1583⟩,⟨Z2437,(R (R Z5674 u100 100) u107 107),Z2437,Z2437⟩,⟨Z3424,(R Z6932 u82 82),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7084 u82 82),(R u1 Z39 1)⟩,⟨(R u84 (R Z1019 u82 82) 84),(R (R (R Z4741 u12 12) u76 76) u78 78),Z7707,(R u84 (R Z1019 u82 82) 84)⟩,⟨Z1768,(R Z5300 u120 120),Z1768,Z1768⟩,⟨Z2669,(R Z5836 u120 120),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R (R Z7208 u82 82) u99 99),(R u71 Z320 71)⟩,⟨Z1222,(R (R (R Z4842 u12 12) u76 76) u100 100),Z1222,Z1222⟩,⟨(R u7 Z1987 7),(R Z5440 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6748,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4063 u78 78),(R Z7356 u28 28),(R (R Z489 u76 76) u78 78)⟩,⟨(R u84 Z1429 84),(R Z4953 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2209,Z5576,Z2209,Z2209⟩,⟨(R Z3259 u125 125),Z6861,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z772,Z4427,(R Z7520 u82 82),Z772⟩,⟨Z1603,(R (R Z5054 u78 78) u120 120),Z1603,Z1603⟩,⟨Z2482,Z5710,Z2482,Z2482⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,Z7123,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z4776 u12 12) u76 76),(R Z7743 u28 28),Z1070⟩,⟨Z1834,Z5332,Z1834,Z1834⟩,⟨(R u117 Z2758 117),Z5962,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z337 7),Z3967,(R (R Z7250 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z4863 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2036,(R Z5480 u107 107),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4116 u78 78),Z7396,(R Z545 u107 107)⟩,⟨Z1484,(R Z4986 u78 78),Z1484,Z1484⟩,⟨(R Z2321 u61 61),Z5610,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨Z811,Z4536,(R (R Z7549 u82 82) u99 99),Z811⟩,⟨Z1642,Z5224,Z1642,Z1642⟩,⟨(R u121 Z2535 121),Z5741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R (R Z6994 u28 28) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R Z7152 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z4798 u12 12) u76 76),Z7771,Z1129⟩,⟨(R u117 Z1911 117),(R Z5370 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2832,(R Z6410 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3999 u12 12) u76 76),Z7278,(R u71 Z369 71)⟩,⟨Z1355,(R (R Z4884 u12 12) u76 76),Z1355,Z1355⟩,⟨(R (R Z2081 u100 100) u120 120),Z5511,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z3059 121),(R Z6795 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z651,Z4263,Z7442,Z651⟩,⟨Z1553,(R Z5007 u78 78),Z1553,Z1553⟩,⟨(R Z2396 u78 78),(R Z5644 u120 120),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3359,(R Z6910 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z885 u20 20),(R Z4598 u107 107),Z7604,(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5247 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,(R Z5776 u120 120),Z2589,Z2589⟩,⟨Z3589,Z7034,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39072 ok39072)
