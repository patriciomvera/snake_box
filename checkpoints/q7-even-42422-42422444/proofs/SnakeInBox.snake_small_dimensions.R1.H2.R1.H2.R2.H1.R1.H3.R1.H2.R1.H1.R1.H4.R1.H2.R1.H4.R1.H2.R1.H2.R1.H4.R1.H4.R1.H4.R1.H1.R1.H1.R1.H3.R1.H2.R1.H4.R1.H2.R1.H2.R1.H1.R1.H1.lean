import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s24807 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328596012) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 1026919677798334516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044291) (lf 738672804676943880) (lf 127008023044291) (lf 127008023044291)) (node (lf 827437) (lf 8560226086891635212320) (lf 827437) (lf 827437))) (node (node (lf 9887652997285959254020) (lf 125353654517832) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846773498580123812) (lf 954863183674900534) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513262256791076940) (lf 891817184522125320) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 1810621)) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 8043735284817523802176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 909828289194442764) (lf 1794139) (lf 1794139)) (lf 3293473)) (node (node (lf 1302559) (lf 1026906484061798428) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8412724220483030745172) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 6493974572352735019030) (lf 15369789603) (lf 15369789603)) (lf 3490135))) (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1116991671688036404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 738678302235164680) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973810384) (lf 882806693443436586) (lf 15973810384) (lf 15973810384))) (node (node (lf 1302673) (lf 136348502523980) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 954868679756480570) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1044946171204288520) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 12282224791) (lf 954848888547131420) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 8191029990041315360788) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 12819095707) (lf 1035922479140782124) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 8412724223781565628506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 6494019608349008805910) (lf 1892455) (lf 1892455)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 100064618692662) (lf 1409392645) (lf 1409392645)) (node (lf 15637815461) (lf 8265123228703135580212) (lf 15637815461) (lf 15637815461)) (node (lf 42336231399437) (lf 936838887815544840) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 909831590682116158) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1035945571368353878) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 1026937269984591930) (lf 1450159) (lf 1450159)) (node (lf 52232641470535) (lf 7305577262904345001996) (lf 52232641470535) (lf 52232641470535)) (lf 3293453)) (node (node (lf 85232590957989897410068490) (lf 954848888547246108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 1026938369496236104) (lf 12953526453) (lf 12953526453)) (node (lf 15101321435) (lf 7231871355800711905300) (lf 15101321435) (lf 15101321435)) (lf 3244351)) (node (node (lf 15100813471) (lf 94565114150956) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1103463281961631756) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 8560289131788860375062) (lf 131407143297191) (lf 131407143297191)) (lf 3449251))) (node (node (node (lf 1368199) (lf 954868683179196480) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 954863182198292534) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100949364644900102929465414) (lf 936842186350477320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130791) (lf 1044949475108126800) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1117018061242564708) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 1117018059967332410) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 7453178237092054122508) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 1279039888305635340) (lf 8412670146501176623132) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 1026943867054456908) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457250336) (lf 8191237155624174780436) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457353)) (node (node (lf 2886000675) (lf 819754092120686644) (lf 2886000675) (lf 2886000675)) (node (lf 116561454579844) (lf 936825693675814920) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257893) (lf 7231871362397781671968) (lf 15638257893) (lf 15638257893)) (lf 810733704162213916)))) (node (node (node (node (lf 286727) (lf 94567328743468) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 864790089602433076) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 882787994900283400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 936849888569327652) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 9329000520) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580074636) (lf 963870382929657910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123159329751184) (lf 891820483057057800) (lf 123159329751184) (lf 123159329751184)) (lf 16040845503)) (node (node (lf 14295408773) (lf 8486313007608072929308) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 954868681233039424) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 7305793435686459179020) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227941)) (node (node (lf 6375612447) (lf 810742496027377708) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 8486529211176512684116) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806341) (lf 7305631311597431685142) (lf 6778806341) (lf 6778806341)) (lf 3490139))) (node (node (node (lf 1204363) (lf 98965106786356) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 1026919677798481972) (lf 15503515811) (lf 15503515811)) (node (lf 50033081278531) (lf 855771894291628040) (lf 50033081278531) (lf 50033081278531)) (node (lf 15570960560) (lf 8560181056392919564330) (lf 15570960560) (lf 15570960560))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 5100863546) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 1044957166320730120) (lf 186922681647172) (lf 186922681647172)) (lf 3547567)) (node (node (lf 1237141) (lf 1035913683047759900) (lf 1237141) (lf 1237141)) (node (lf 135801968320663) (lf 1116998268758081600) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 7305604288900155785236) (lf 14832803997) (lf 14832803997)) (lf 3326257)) (node (node (lf 14966841503) (lf 8412580083304722071596) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 9150612001129799385178) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808136231) (lf 891813891356016662) (lf 61029808136231) (lf 61029808136231)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 9060286522) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230564) (lf 9150566944242804670516) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436448781) (lf 855775192826560520) (lf 5436448781) (lf 5436448781)) (node (lf 2040053) (lf 936856486981271620) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1035947770123173978) (lf 1204243) (lf 1204243)) (node (lf 1450157) (lf 1008923970718318650) (lf 1450157) (lf 1450157)) (node (lf 52232641372183) (lf 8559955859918876213260) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 120407194820755) (lf 85769021095964) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 1117018059967332424) (lf 16711622837) (lf 16711622837)) (node (lf 15101321375) (lf 7305676346494193844244) (lf 15101321375) (lf 15101321375)) (lf 3408193)) (node (node (lf 106113677893777) (lf 9150539918246993887276) (lf 106113677893777) (lf 106113677893777)) (node (lf 42336097181763) (lf 1103490771094913056) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 7305631313796454940698) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3187075))) (node (node (node (lf 1188989884648439812) (lf 1116998268757737479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 864791191127326774) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 891809487940616200) (lf 16040730831) (lf 16040730831)) (node (lf 2023607) (lf 7453376426261984362564) (lf 2023607) (lf 2023607))) (node (node (lf 46732801122323) (lf 1117019160754192486) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 981890277923422272) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 7231844329804901122060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 103914654638235) (lf 8043744272225569259548) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 125351439925324) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 8191246162823429537812) (lf 15101321377) (lf 15101321377)) (lf 3342667)) (node (node (lf 11476967587) (lf 7822239241346715402292) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 747678904554258440) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 7674638256163890004000) (lf 1908965) (lf 1908965)) (lf 85770967285788)))) (node (node (node (node (lf 286739) (lf 1008900883591462956) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 864790091615698996) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 1044917583901540360) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 882806693175001126) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907479523466) (lf 117656804573260) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 981884781439172662) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1044942872669356040) (lf 6107619411) (lf 6107619411)) (lf 15973728446)) (node (node (lf 7822230220957683957892) (lf 819740899189112860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503578646) (lf 963875880487796800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 8560199054298754662412) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 4228112407) (lf 810742498040643628) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 1117009263874359380) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778560549) (lf 6272631657866327261206) (lf 6778560549) (lf 6778560549)) (lf 3342687))) (node (node (node (lf 1597587) (lf 981883684142137396) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8043735278220454035508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439491) (lf 936836688792256520) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666396739890462770) (lf 909828291610361904) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 1035944471588290644) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 116553870311482) (lf 16040452263) (lf 16040452263)) (node (lf 186922681532436) (lf 5903624713299868942348) (lf 186922681532436) (lf 186922681532436)) (lf 3227913)) (node (node (lf 1319061) (lf 7822284264148849655836) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651826838) (lf 125351037075528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 828750302298767380) (lf 53332690034767) (lf 53332690034767)) (lf 3506485)) (node (node (lf 53330676293661) (lf 1026915279751938092) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570617411) (lf 1035953265735155812) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 8191210135125922136086) (lf 131407277777095) (lf 131407277777095)) (lf 3391859))) (node (node (node (lf 13221666949) (lf 116557561364538) (lf 13221666949) (lf 13221666949)) (node (lf 127555698294948) (lf 9150593965840568942644) (lf 127555698294948) (lf 127555698294948)) (node (lf 6376005711) (lf 936839987327189000) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 909835988728627270) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 1812127763) (lf 1812127763)) (node (lf 1581233) (lf 1035947767908483130) (lf 1581233) (lf 1581233)) (node (lf 12618104419007622332438) (lf 6272568601973985820684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178773)) (node (node (lf 981870491076804746) (lf 981870486714155036) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576050203) (lf 1026937269984591948) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 7674638249566820237332) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 15100813457) (lf 981879283881033772) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 666609712007053320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 891813891624452122) (lf 1908841) (lf 1908841)) (lf 100064618266635))) (node (node (node (lf 352267) (lf 116553870278663) (lf 352267) (lf 352267)) (node (lf 3020251173) (lf 954863182198439990) (lf 3020251173) (lf 3020251173)) (node (lf 14966972615) (lf 104465953177608) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 8560226106682844512324) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 774704902915325980) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 954868679756578880) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 7674584201973245181964) (lf 16711950551) (lf 16711950551)) (lf 3391773)) (node (node (lf 103914654638221) (lf 8486484144393913319452) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356211759) (lf 136347495776332) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709890896033) (lf 8560226080294565445652) (lf 123709890896033) (lf 123709890896033)) (lf 3342673)) (node (node (lf 12013854883) (lf 8486322028001467220020) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 882786895388639240) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181459531) (lf 1044936279357980704) (lf 7181459531) (lf 7181459531)) (lf 981870490002604060)))) (node (node (node (node (lf 1106053) (lf 1026915282369413164) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1008905279020531764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 101165404733448) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927441) (lf 8191237165519779430438) (lf 16040927441) (lf 16040927441))) (node (node (lf 647215) (lf 126450682920971) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1026920777712959542) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 999907975236206600) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 10256777044238822162438) (lf 9150404801462079504412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 981890278997311552) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 828744804740546580) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195179)) (node (node (lf 10805829783) (lf 819749697295401004) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 8412724221582542372950) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099005867797004484) (lf 8191093041535610290198) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3514795))) (node (node (node (lf 872488965) (lf 1116991672695062580) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 9150539922645040398388) (lf 12416589991) (lf 12416589991)) (node (lf 981897982089117834) (lf 765702099425329160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 8191237171017337569328) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1008923973335646294) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 167129056133164) (lf 126450682921018) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295802005) (lf 6493920523659648335884) (lf 14295802005) (lf 14295802005)) (lf 3178765)) (node (node (lf 1269787) (lf 8486367050803601473564) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1008922871206674504) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 7674566191972782178324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035)) (node (node (lf 1297089473536073758) (lf 981879282807177260) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 14161584323) (lf 134700240912392) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 7674737329858134196246) (lf 131407143526599) (lf 131407143526599)) (lf 3252619))) (node (node (node (lf 188423) (lf 105562176553024) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 1035926877456089140) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 792726996127137800) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 1071965575314260038) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 1035953267681312868) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 123152416636986) (lf 3691421747) (lf 3691421747)) (node (lf 16577716439) (lf 6272586616372495335436) (lf 16577716439) (lf 16577716439)) (lf 3293461)) (node (node (lf 18143888236557) (lf 85769021128732) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 1026938369496236108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 7305766418486741418004) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 1335331) (lf 1026915280154820652) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 738667307118723080) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738633) (lf 7231862355198526914592) (lf 66527500738633) (lf 66527500738633)) (lf 117656804573195))) (node (node (node (lf 1400971) (lf 119855827861576) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1035927976699068470) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 122058139484168) (lf 53331750412365) (lf 53331750412365)) (node (lf 25233924200) (lf 8560289158177139441734) (lf 25233924200) (lf 25233924200))) (node (node (lf 10537312403) (lf 810733698726395932) (lf 10537312403) (lf 10537312403)) (node (lf 169328347742228) (lf 1026926274868248640) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843413) (lf 7231916387398939181068) (lf 1843413) (lf 1843413)) (lf 3178785)) (node (node (lf 8117414157133615939732) (lf 8486511165991677591580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575607) (lf 8265123246295321624660) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 7305604289999667413014) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 1351717) (lf 98961147248692) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1044916484389896200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 8560172043696106668064) (lf 876645) (lf 876645)) (lf 85771235967004))))) (node (node (node (node (node (lf 155653) (lf 94567060275244) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 1035926877187293236) (lf 11611185315) (lf 11611185315)) (node (lf 127008023109831) (lf 747680004065902600) (lf 127008023109831) (lf 127008023109831)) (node (lf 630829) (lf 7231889378995314442276) (lf 630829) (lf 630829))) (node (node (lf 9887797112474035109892) (lf 126452897726536) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 792728653582860428) (lf 9150539923744552026166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256791076936) (lf 909831583300042760) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16376365244)) (node (node (lf 12147990677) (lf 8043591149838238384156) (lf 12147990677) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (lf 3326241)) (node (node (lf 2214846491) (lf 9150611967044938924060) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 8486511196778003169364) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363)) (lf 3359067))) (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 954862082686812212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532530700077023300) (lf 747685501624123400) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973810352) (lf 891813892698193962) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433745) (lf 136348770959436) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 981890277923356730) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1071967769371164680) (lf 14698569923) (lf 14698569923)) (lf 3326211)) (node (node (lf 14429905047) (lf 981870486714007580) (lf 14429905047) (lf 14429905047)) (node (lf 105015642742935) (lf 8486529200181396406336) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 6272586620770541846548) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 14966579355) (lf 94565114003500) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 8486511200076538052698) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 7305703369191469744150) (lf 61029942616135) (lf 61029942616135)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 100064887128118) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 8412697181293080428596) (lf 15637880997) (lf 15637880997)) (node (lf 5167996941) (lf 1044925280483049480) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 1044939579503476798) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1117010363385823243) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 1035944469373550650) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470487) (lf 7453151215494289850380) (lf 52232641470487) (lf 52232641470487)) (lf 3326221)) (node (node (lf 87421711769747) (lf 1008892084880998428) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 1117012562409111624) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195679) (lf 7305658332095684329492) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)) (node (node (lf 123708011454623) (lf 1116987273641558060) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1103489670777962516) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 6272613645666841002010) (lf 135805189808295) (lf 135805189808295)) (lf 3473785))) (node (node (node (lf 1630343) (lf 954868679756480523) (lf 1630343) (lf 1630343)) (node (lf 94569476931722) (lf 1008906378532044854) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 101166881308680) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 1044957171689521246) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 126450951569419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 126450951569466) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 7674539165976971395084) (lf 118211661586583) (lf 118211661586583)) (lf 3293463)) (node (node (lf 1279038238836817932) (lf 8486457122796149047324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 1035951066443415628) (lf 12685058205) (lf 12685058205)) (node (lf 193520556703776) (lf 8560172037099036901396) (lf 193520556703776) (lf 193520556703776)) (lf 3490121)) (node (node (lf 3422871587) (lf 7084369478396991160372) (lf 3422871587) (lf 3422871587)) (node (lf 125357547602052) (lf 675621309442588680) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016103) (lf 7305658338692754096160) (lf 16712016103) (lf 16712016103)) (lf 85770967138332)))) (node (node (node (node (lf 155659) (lf 954857688062918700) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 7822284277342989189172) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575865442438) (lf 891795194289242120) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1648378493627121710) (lf 7674728330355460833316) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 6346382602072256233604) (lf 136348502523976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150548930943806783542) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 909834881834975240) (lf 1728595) (lf 1728595)) (lf 16510730462)) (node (node (lf 14295670933) (lf 810733701947621404) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 9150539929242110165056) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 8560172032700990390284) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309861)) (node (node (lf 2080595991) (lf 8264952087519248678956) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1026937270387376212) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806309) (lf 7674566193072293806102) (lf 6778806309) (lf 6778806309)) (lf 3211615))) (node (node (node (lf 1335435) (lf 98965106819124) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 1035926877187440692) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 882793492458504200) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 8560226092389193351210) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1008922871206674443) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 116553870278714) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647124) (lf 1071984262045827080) (lf 186922681647124) (lf 186922681647124)) (lf 3383707)) (node (node (lf 1319063) (lf 85769020981276) (lf 1319063) (lf 1319063)) (node (lf 7010591510958326464662) (lf 116553870311496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 7453178241490100633620) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3375413)) (node (node (lf 1318945) (lf 8486367059599694495788) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1035947768177016922) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 936849887629803542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 5100748807) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342116) (lf 8412724202890844700724) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695823) (lf 882796790993436680) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 999906881764573252) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1035947770391609434) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 1026938369496236090) (lf 12953460909) (lf 12953460909)) (node (lf 65427317907479) (lf 8781316788803793485836) (lf 65427317907479) (lf 65427317907479)) (lf 3260687)) (node (node (lf 711654513434574986) (lf 1116978477548503068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581241) (lf 126450951569480) (lf 1581241) (lf 1581241)) (node (lf 14967070935) (lf 828759098391920660) (lf 14967070935) (lf 14967070935)) (lf 3440961)) (node (node (lf 123705863938193) (lf 8043744281021662281772) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734143692867) (lf 1103503965637296166) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 7453205266386399789082) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847))) (node (node (node (lf 145140366778374) (lf 1116998269764829248) (lf 145140366778374) (lf 145140366778374)) (node (lf 26941055131661) (lf 954863182198407222) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 909823886718533640) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 136348502524010) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388643) (lf 1008911876090298432) (lf 12282388643) (lf 12282388643)) (node (lf 15101255893) (lf 7305631306099873546252) (lf 15101255893) (lf 15101255893)) (lf 3277083)) (node (node (lf 121506840682651) (lf 8412679153700431380508) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356244535) (lf 1117018059967332428) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 8560181044298291658772) (lf 123710025113761) (lf 123710025113761)) (lf 3359055)) (node (node (lf 12013838499) (lf 8043600170231632674868) (lf 12013838499) (lf 12013838499)) (node (lf 43435608825923) (lf 792714901499052040) (lf 43435608825923) (lf 43435608825923)) (node (lf 16712016101) (lf 882806692772347936) (lf 16712016101) (lf 16712016101)) (lf 954848888546885639)))) (node (node (node (node (lf 548883) (lf 1026915279751708679) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 9150449850652492824628) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1071939182068416520) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958095) (lf 891813892429758502) (lf 1958095) (lf 1958095))) (node (node (lf 253963) (lf 117653516156939) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 1008906379203444790) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 1071964470836232200) (lf 5839151171) (lf 5839151171)) (lf 3162371)) (node (node (lf 47832447049751) (lf 7822239228152575868956) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 8265123235300205346880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 8191291194421656813580) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 6375596055) (lf 9150395803058917769260) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 8412697199984778100822) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 6493992586751244533782) (lf 128108474425541) (lf 128108474425541)) (lf 3408225))) (node (node (node (lf 1597603) (lf 1026919680415924276) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 8265096207105371308084) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 999887084514967560) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1044936280431722544) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 116557561544788) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 117653516156986) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 6051198665889813790732) (lf 14295916741) (lf 14295916741)) (lf 3260681)) (node (node (lf 1515669) (lf 8043645193033766928412) (lf 1515669) (lf 1515669)) (node (lf 9076653868811560468630) (lf 7114162248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034719) (lf 7231844334202947633172) (lf 53332690034719) (lf 53332690034719)) (lf 3522869)) (node (node (lf 1297071879269629980) (lf 94565114118188) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 6644359235) (lf 1117018059967381604) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777063) (lf 7305793441184017317910) (lf 131407277777063) (lf 131407277777063)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 125353654517818) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8486529193584326639668) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 999890383049900040) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 936857586492899398) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 1117012562409111610) (lf 1450129) (lf 1450129)) (node (lf 14967038163) (lf 6493929530858903093260) (lf 14967038163) (lf 14967038163)) (lf 3195157)) (node (node (lf 981871590588432522) (lf 1008892084881031196) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629418) (lf 116555346772044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038159) (lf 891813891221798932) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 15101075617) (lf 8412724198492798189612) (lf 15101075617) (lf 15101075617)) (node (lf 55530505183301) (lf 675616911396012040) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 909828290133966874) (lf 66527500755045) (lf 66527500755045)) (lf 9060286475))) (node (node (node (lf 614411) (lf 116557292929096) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 963870381587398710) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 107764488110088) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 8560289157077627813956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182981046450943836164) (lf 8412490002516081475612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856932) (lf 963875879145537600) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843415) (lf 7231871351402665394188) (lf 1843415) (lf 1843415)) (lf 3440925)) (node (node (lf 103914386137229) (lf 981870487788011548) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211743) (lf 8043744303011894837332) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101206689) (lf 8781587009179482718228) (lf 15101206689) (lf 15101206689)) (lf 3375445)) (node (node (lf 15235080355) (lf 819754095341912116) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 891794094777597960) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459499) (lf 7305793446681575456800) (lf 7181459499) (lf 7181459499)) (lf 1008892087498440732)))) (node (node (node (node (lf 1138821) (lf 1035922481624170540) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 1026919677798449204) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874309) (lf 882790193923571720) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927409) (lf 7674737338654227218470) (lf 16040927409) (lf 16040927409))) (node (node (lf 9961593105864873558022) (lf 7114162183) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 4228243495) (lf 1035927976967716918) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1044943972181000200) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 864776894657544220) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 9150566950839874437184) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 7231799298206673846292) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244331)) (node (node (lf 12819112095) (lf 94563100737580) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 1008923971389489238) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 7305658333195195957270) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 100064618414134) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 8043744285419708792884) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921925) (lf 792723697592205320) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 8560172052492199690288) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1026938369496236039) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430828) (lf 7114162234) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330671253) (lf 828743704692031500) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 50031738724379) (lf 864776897476165660) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515703) (lf 1026937269984591944) (lf 1515703) (lf 1515703)) (node (lf 12913153249393488019486) (lf 7305649324896429572116) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391803)) (node (node (lf 10805829789) (lf 1008900880974053420) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 16443179016) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 8191246163922941165590) (lf 131407143526567) (lf 131407143526567)) (lf 3375481))) (node (node (node (lf 319495) (lf 105558217064459) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 9150620987438333214772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 101166478606344) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 936859785516154954) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1117015860944044090) (lf 3959857203) (lf 3959857203)) (node (lf 14967038103) (lf 828747003226963980) (lf 14967038103) (lf 14967038103)) (lf 3162391)) (node (node (lf 15944730714125) (lf 1116978477548535836) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 117654858416204) (lf 12953559221) (lf 12953559221)) (node (lf 53332689952801) (lf 7674701299961603538964) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 765688905285599240) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621353597059760200) (lf 7305649331493499338784) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 123154362793995))) (node (node (node (lf 1663115) (lf 119856096297032) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 100062672289846) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 127555697704968) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712016057) (lf 8560226109981379395658) (lf 16712016057) (lf 16712016057))) (node (node (lf 12147925139) (lf 7084360458003596869660) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 1035933474257207360) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040021) (lf 7674638245168773726220) (lf 2040021) (lf 2040021)) (lf 3211553)) (node (node (lf 8117414157133615939724) (lf 1008892085552283676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575599) (lf 8486484175180238897236) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 7674539171474529533974) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 29140078338083) (lf 954862082686664756) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 1071938082556772360) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 876621) (lf 7674737335355692335136) (lf 876621) (lf 876621)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 286725) (lf 94567328710700) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 98963160514612) (lf 15369281699) (lf 15369281699)) (node (lf 963883583311200390) (lf 792716001010696200) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 7674638258362913259556) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 126453166161992) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 846773498580123788) (lf 8043744286519220420662) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206735) (lf 936853181466918920) (lf 15101206735) (lf 15101206735)) (lf 16577847487)) (node (node (lf 14295474325) (lf 8264952078723155656732) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424645268) (lf 8412670166292385923136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275530) (lf 1044936278015803404) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178789)) (node (node (lf 2214846487) (lf 1116978477548781596) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1008922871877861460) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069)) (lf 3391835))) (node (node (node (lf 1335431) (lf 98965375107124) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 963869282075770932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532526851584983048) (lf 792721498568917000) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 130857454665904) (lf 909828291207708714) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1695889) (lf 981901276328181844) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1008911876090232890) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 999913472794427400) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 118209782145171) (lf 1008892084880883740) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 1026926275271098432) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 828747003763834900) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 12819095703) (lf 864785691555921964) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 9150593986731289870426) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 7674638250666331865110) (lf 61029942616103) (lf 61029942616103)) (lf 3244399))) (node (node (node (lf 2483200005) (lf 105562176487482) (lf 2483200005) (lf 2483200005)) (node (lf 15637881009) (lf 8486484157588052852788) (lf 15637881009) (lf 15637881009)) (node (lf 5436448837) (lf 792724797103849480) (lf 5436448837) (lf 5436448837)) (node (lf 1728691) (lf 891820490707484740) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1117010364661170262) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 116555346772026) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 7674512144379207122956) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 120407194837147) (lf 1026906483658915868) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515701) (lf 123152416637000) (lf 1515701) (lf 1515701)) (node (lf 15101321431) (lf 7674593213570546450452) (lf 15101321431) (lf 15101321431)) (lf 3350935)) (node (node (lf 12953329821) (lf 8412670155297269645356) (lf 12953329821) (lf 12953329821)) (node (lf 15235375299) (lf 1103490770289606676) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 828750302701420570) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553))) (node (node (node (lf 145136138895364) (lf 954868683447631936) (lf 145136138895364) (lf 145136138895364)) (node (lf 95668988559498) (lf 1026920777309962294) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 855780690384781320) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 8560172060188781084734) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 126453166194790) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 136347495776314) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 6272613637970259607564) (lf 135804653068487) (lf 135804653068487)) (lf 3326231)) (node (node (lf 1279039888305586188) (lf 954848890023739420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 123152416637004) (lf 12684992669) (lf 12684992669)) (node (lf 15101321437) (lf 7453376399873705295892) (lf 15101321437) (lf 15101321437)) (lf 3195211)) (node (node (lf 6644097059) (lf 819754093060210740) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 693635708220506120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908967) (lf 7674593220167616217120) (lf 1908967) (lf 1908967)) (lf 85771235573788)))) (node (node (node (node (lf 286731) (lf 963864887317676076) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 8043645206227906461748) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 936831191234035720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1648378493358686254) (lf 8560226089090658467876) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 702640716170477700) (lf 136348770959432) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 8265123229802647207990) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 936856480001851400) (lf 5839167571) (lf 5839167571)) (lf 16510730430)) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 8043744292016778559552) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350171) (lf 8781532961585907662860) (lf 122610379350171) (lf 122610379350171)) (lf 3162407)) (node (node (lf 4228112411) (lf 8412526040109193527340) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 9150611997831264501844) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047258149) (lf 8191075027137100775446) (lf 7047258149) (lf 7047258149)) (lf 3277151))) (node (node (node (lf 1597579) (lf 98965375254580) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 98963160662068) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 891800691847462920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 882806693846089776) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1026937272333533268) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 123151745351738) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 5534689831825006821388) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761)) (node (node (lf 1515671) (lf 864776895194464284) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925142) (lf 117653516157000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 7674539170375017906196) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 53328528793629) (lf 864785693569187884) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 1117012562409242714) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 1044936278686892054) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 9060319290) (lf 13221601413) (lf 13221601413)) (node (lf 127555698213028) (lf 8486511179185817124916) (lf 127555698213028) (lf 127555698213028)) (node (lf 5436465227) (lf 891803990382395400) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 1044942878038360132) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 119856096428122) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 117654858416186) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 5903633720499123699724) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 954848888547278876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 136347495776328) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 7231916391796985692180) (lf 122610245099679) (lf 122610245099679)) (lf 3506497)) (node (node (lf 123708011454621) (lf 8412679162496524402732) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530236715075) (lf 134703463465030) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266164902) (lf 7674566195271317061658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479))) (node (node (node (lf 106507) (lf 9060319304) (lf 106507) (lf 106507)) (node (lf 3288703019) (lf 100062672257078) (lf 3288703019) (lf 3288703019)) (node (lf 14966972619) (lf 936845484885409800) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 8191246189211708604484) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 136348770959466) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1026926274868215872) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 7453205258689818394636) (lf 16711868629) (lf 16711868629)) (lf 3293467)) (node (node (lf 103914386186389) (lf 9150548916650155622428) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244527) (lf 126450951569484) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305041) (lf 8781541973183208931348) (lf 15101305041) (lf 15101305041)) (lf 3178833)) (node (node (lf 15235063971) (lf 8264961099116549947444) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 101165002031112) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040041) (lf 891813892027105312) (lf 2040041) (lf 2040041)) (lf 954848888546885643)))) (node (node (node (node (lf 548899) (lf 1026915282100977708) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 98961147363380) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 720660604922314760) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958063) (lf 936849888703545382) (lf 1958063) (lf 1958063))) (node (node (lf 385055) (lf 119856096297036) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 909835981346619400) (lf 6107586627) (lf 6107586627)) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 8264961085922410414108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 8412697187890150195264) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867210) (lf 8560226075896518934540) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326247)) (node (node (lf 6375858207) (lf 819749695282135084) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 8486484176279750525014) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 7305649325995941199894) (lf 125909316706469) (lf 125909316706469)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 98965107064884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8412670159695316156468) (lf 12416508069) (lf 12416508069)) (node (lf 113263322349706) (lf 1044923081459761160) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 7305793455477668479024) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 981902375571374166) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 123151745384506) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 1515681) (lf 8265006121918684200988) (lf 1515681) (lf 1515681)) (node (lf 12416639157) (lf 136347495530568) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001999) (lf 7305631310497920057364) (lf 53332690001999) (lf 53332690001999)) (lf 3359031)) (node (node (lf 1297089471455674396) (lf 954857684640301100) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 13356277955) (lf 1117019159479009382) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7674728322658879438870) (lf 135805324288167) (lf 135805324288167)) (lf 3506547))) (node (node (node (lf 1105927) (lf 136348502523962) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 1026919678201331764) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1044926379994693640) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 999907981276201030) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 123154362876000) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 1026943867054456890) (lf 12953460881) (lf 12953460881)) (node (lf 14430134471) (lf 7231799293808627335180) (lf 14430134471) (lf 14430134471)) (lf 3227925)) (node (node (lf 1286173) (lf 1026906483658948636) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 1117009263874179148) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038111) (lf 936849887495585812) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 123708011454609) (lf 1008900881645305900) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 693631310173929480) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 936849887898239002) (lf 57731273498697) (lf 57731273498697)) (lf 9060319243))) (node (node (node (lf 1155211) (lf 116553870278667) (lf 1155211) (lf 1155211)) (node (lf 3288703013) (lf 981884780365316150) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 108863999754248) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 8781650085962545086532) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182981059645553156114) (lf 774704904928591900) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 169328347856916) (lf 981890277923455040) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040023) (lf 7674593209172499939340) (lf 2040023) (lf 2040023)) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 9150566931048665137180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732417495893667069982) (lf 963886875604074580) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013431976714698912) (lf 8560289130689348747284) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391829)) (node (node (lf 12013887651) (lf 864790088797077556) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 936830091722391560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 7674728328156437577760) (lf 7181262891) (lf 7181262891)) (lf 1026906483658555399)))) (node (node (node (node (lf 1204357) (lf 94567060553772) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 1035926877187407924) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 891797393312530440) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040730801) (lf 8191246172719034187814) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187979) (lf 7114162187) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 9150620988537844842550) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1071965570347876360) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 84023517546408279781031942) (lf 85766739279900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 8412724209487914467392) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 7305586274501646270484) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 14966595743) (lf 1008900880973905964) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 1026938369899003990) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099004218327990436) (lf 7674593214670058078230) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 1008906381149601846) (lf 2483101701) (lf 2483101701)) (node (lf 15637880999) (lf 963869283418030132) (lf 15637880999) (lf 15637880999)) (node (lf 5436448843) (lf 855774093314916360) (lf 5436448843) (lf 5436448843)) (node (lf 2023635) (lf 8560226095687728234544) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1026938369496236043) (lf 11879456909) (lf 11879456909)) (node (lf 167130062790702) (lf 136347495530554) (lf 167130062790702) (lf 167130062790702)) (node (lf 9003002017000365523092) (lf 7010429357724455305228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301)) (node (node (lf 85231410240267290920763402) (lf 9150449837458353291292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 1035944469373550664) (lf 16711622839) (lf 16711622839)) (node (lf 12913148743045081579550) (lf 7674584206371291693076) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 123705863954589) (lf 1026915279751970860) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 134703328296968) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 8560181045397803286550) (lf 127008828350631) (lf 127008828350631)) (lf 3408249))) (node (node (node (lf 581639) (lf 105562445021248) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1116991671688314932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 882798990016725000) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1044946176573243466) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 125353654567012) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 1035953265466703930) (lf 3557187619) (lf 3557187619)) (node (lf 16577650887) (lf 7231817308207136849932) (lf 16577650887) (lf 16577650887)) (lf 3211543)) (node (node (lf 18143888187405) (lf 8043735265026314502172) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 1008926169741606988) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 7305793440084505690132) (lf 193520556818512) (lf 193520556818512)) (lf 3342663)) (node (node (lf 2885984291) (lf 1035922479409578028) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 101164465094664) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 7674584212968361459744) (lf 15638257893) (lf 15638257893)) (lf 126452897726475))) (node (node (node (lf 1155085) (lf 123154362794056) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8043735279319965663286) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 130854232637448) (lf 53331750395977) (lf 53331750395977)) (lf 1121531563521933496)) (node (node (lf 14295408787) (lf 810733699665920028) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 105560230428736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2040033) (lf 882806691430170636) (lf 2040033) (lf 2040033)) (lf 3244321)) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 981901274113589332) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 6051252714582900473878) (lf 15504023779) (lf 15504023779)) (lf 3359063)) (node (node (lf 55528894341157) (lf 981883680853540916) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 693636807732150280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876589) (lf 8191246169420499304480) (lf 876589) (lf 876589)) (lf 810742499986800684))))) (node (node (node (node (node (lf 548869) (lf 94567060308012) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1116991671687921716) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 101165136265224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648378493627318318) (lf 891813892295540772) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95118293082253) (lf 9060565064) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 8412679167994082541622) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 1044939574134423560) (lf 15101206673) (lf 15101206673)) (lf 16577716415)) (node (node (lf 12147925125) (lf 8412526031313100505116) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 8486457142587358347328) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 7674701295563557027852) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195173)) (node (node (lf 4228128799) (lf 7084360466799689891884) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139264581) (lf 7231844335302459260950) (lf 57731139264581) (lf 57731139264581)) (lf 3440987))) (node (node (node (lf 1597575) (lf 864790093561856052) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1008905279020564532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 101165807435784) (lf 58829979623499) (lf 58829979623499)) (node (lf 15973613744) (lf 1044936280029069354) (lf 15973613744) (lf 15973613744))) (node (node (lf 1302667) (lf 1008922871206674439) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 1116998268757737530) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1044949469739221000) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 1026906483658801180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 1035933474525855808) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 7231817312605183361044) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 14966579351) (lf 7822284272944942678060) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 1026940568922259546) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 882806692101259286) (lf 57731273252903) (lf 57731273252903)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 105562444922938) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 981883681927544884) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 101166210138120) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 909834889216999492) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 936845490254913676) (lf 1026940571136852058) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11879686289) (lf 1117009263874179130) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907527) (lf 8191020978444014092300) (lf 65427317907527) (lf 65427317907527)) (lf 3211535)) (node (node (lf 120407060603027) (lf 1035913683047874588) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 125351439925320) (lf 16711622837) (lf 16711622837)) (node (lf 15101321423) (lf 8781397857995132813332) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 15100813469) (lf 954857686116761644) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1103489670912180246) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7231844337501482516506) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321))) (node (node (node (lf 1188989884648439812) (lf 1008911878707740736) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 882802288551657480) (lf 14966989007) (lf 14966989007)) (node (lf 2023639) (lf 8560226103384309628990) (lf 2023639) (lf 2023639))) (node (node (lf 29139004465171) (lf 1117019160485757030) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 105558217130048) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 828750301761896460) (lf 122609976533143) (lf 122609976533143)) (lf 3162395)) (node (node (lf 88521223397517) (lf 9150539909450900865052) (lf 88521223397517) (lf 88521223397517)) (node (lf 864795044384964764) (lf 1035953265466703948) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321425) (lf 7674737328758622568468) (lf 15101321425) (lf 15101321425)) (lf 3244363)) (node (node (lf 11208532131) (lf 819754093328646196) (lf 11208532131) (lf 11208532131)) (node (lf 125358554259588) (lf 720657306387382280) (lf 125358554259588) (lf 125358554259588)) (node (lf 16712016101) (lf 7305703374689027883040) (lf 16712016101) (lf 16712016101)) (lf 85770967253020)))) (node (node (node (node (lf 548875) (lf 981879286095626284) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 8412580087702768582708) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 999881586956746760) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958119) (lf 7674638259462424887334) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 116557292929100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 8486484158687564480566) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 999906875724562440) (lf 6107603027) (lf 6107603027)) (lf 16510599358)) (node (node (lf 117110136283269) (lf 819740897981153308) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 8412679173491640680512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733373595) (lf 8191246158425383026700) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 6375596059) (lf 8486313016404165951532) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 9150621005030519259220) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 8560009908611962896406) (lf 57731139018789) (lf 57731139018789)) (lf 3318163))) (node (node (node (lf 1335443) (lf 981883683873701940) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1116991671688069172) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 909815090625380360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 891813893100847152) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1026937272601968724) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 136347495497786) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 5682263784414951669772) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529)) (node (node (lf 12416458901) (lf 864776895462899740) (lf 12416458901) (lf 12416458901)) (node (lf 9076626847213796245654) (lf 119852807848008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 6272613642368306118676) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 53330676293663) (lf 94563100852268) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 1026943867457142880) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 7305766419586253045782) (lf 128108608643239) (lf 128108608643239)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 5100748811) (lf 11074183301) (lf 11074183301)) (node (lf 127555698294950) (lf 1008905279691817012) (lf 127555698294950) (lf 127555698294950)) (node (lf 5436465223) (lf 909818389160312840) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 1071964475802632260) (lf 2007221) (lf 2007221))) (node (node (lf 3422724115) (lf 1117012563684425818) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 1026940568519524410) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672326) (lf 6051207673089068548108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223)) (node (node (lf 981871590655615114) (lf 963856087936237596) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2039993) (lf 1008922871206674508) (lf 2039993) (lf 2039993)) (node (lf 14967070927) (lf 7305703368091958116372) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 12953329809) (lf 8486484153190006341676) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021443) (lf 134704134553680) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 828759098794573850) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707))) (node (node (node (lf 221195) (lf 9328754760) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1116992771199664182) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1044931877552914440) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 8560181070686570725444) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122309) (lf 7084324429206577840156) (lf 46732801122309) (lf 46732801122309)) (node (lf 819754100241744018) (lf 105560230395968) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761493) (lf 7674566187574735667212) (lf 1761493) (lf 1761493)) (lf 3375389)) (node (node (lf 103914386186381) (lf 8265123215508996046876) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244511) (lf 1117019159478976588) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304993) (lf 8191291198819703324692) (lf 15101304993) (lf 15101304993)) (lf 3244369)) (node (node (lf 11476983971) (lf 8412535051706494795828) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 855765297221763080) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960491) (lf 936849888300892192) (lf 7449960491) (lf 7449960491)) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 981883680853655604) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 747682203089190920) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 7674728331454972461094) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 125353386082380) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8486529194683838267446) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 936857579513495560) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 10256777031044682629126) (lf 8486322014807327686684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 8486484164185122619456) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 8781587004781436207116) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162411)) (node (node (lf 10805829787) (lf 8486322023603420708908) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 9150566962934502342742) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 7674584207470803320854) (lf 128108474179749) (lf 128108474179749)) (lf 3490145))) (node (node (node (lf 1089541) (lf 98965375500340) (lf 1089541) (lf 1089541)) (node (lf 15637733541) (lf 954862084163272756) (lf 15637733541) (lf 15637733541)) (node (lf 119860392116362) (lf 1071944679626637320) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007251) (lf 7674728336952530599984) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 981902375839809622) (lf 1695919) (lf 1695919)) (node (lf 1369129474381430828) (lf 125351037075514) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832804037) (lf 6272559594774731063308) (lf 14832804037) (lf 14832804037)) (lf 3326217)) (node (node (lf 101165808402580) (lf 8412580074508629049372) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526455) (lf 981901273039798344) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 7453205263087864905748) (lf 52232909938767) (lf 52232909938767)) (lf 3522871)) (node (node (lf 10625756967207516225564) (lf 963864884029259820) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13624713411) (lf 134700106678280) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7453376400973216923670) (lf 128108608413863) (lf 128108608413863)) (lf 3539315))) (node (node (node (lf 73735) (lf 136348770959418) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 9150611980239078457396) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1071947978161569800) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 1044943977549987910) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1117015861950873696) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1035951066443415610) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 7674521151578461880332) (lf 14967038151) (lf 14967038151)) (lf 3277077)) (node (node (lf 18143888236565) (lf 1035913683047907356) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 1008923970718318668) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8265145767599913156766) (lf 1044936278552674324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975)) (node (node (lf 8265006124671624773776) (lf 8486529189186280128556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 720652908340805640) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 1044936278955327514) (lf 66527500755017) (lf 66527500755017)) (lf 116557292929035))) (node (node (node (lf 1269899) (lf 117656804573256) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1026920777310109750) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 114361557975048) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 8560226107782356140102) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182981059645083369476) (lf 6715425576528734748700) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 1008911876090331200) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950549) (lf 7305676342096147333132) (lf 16711950549) (lf 16711950549)) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 8412724189696705167388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691372703) (lf 9150548947436481200212) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 828747003898052630) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 15235113123) (lf 98960878813236) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 999880487445102600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 8191237162221244547104) (lf 61030076604459) (lf 61030076604459)) (lf 1026906486276390940)))) (node (node (node (node (lf 1335429) (lf 94567328989228) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 98963160629300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 1044919782924828680) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638077617) (lf 8560226090190170095654) (lf 15638077617) (lf 15638077617))) (node (node (lf 1187975) (lf 9329000524) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1116992771199942710) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 936859778536783880) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 12282159251) (lf 85767007715356) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 1008911876761583680) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 7674521155976508391444) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 10671579287) (lf 1026915279751823404) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 9150621006130030886998) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099005867796758692) (lf 8191102048734865047574) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 1035927978913873974) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 9150548929844295155764) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 882795691481792520) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 891817192172601406) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1035945571099918422) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1008922871206674490) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 85767007830044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1117009263874179144) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 828753600833699860) (lf 123710025195727) (lf 123710025195727)) (lf 3506491)) (node (node (lf 12953329823) (lf 1035922479140929580) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 134703462531080) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 8560226081394077073430) (lf 135805726941351) (lf 135805726941351)) (lf 3424633))) (node (node (node (lf 1237127) (lf 954868679756480519) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 100060658876470) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 891806189405683720) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 999913478834339920) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 1117018060974129252) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 125351439925306) (lf 3959873587) (lf 3959873587)) (node (lf 14430036119) (lf 7305604284502109274124) (lf 14430036119) (lf 14430036119)) (lf 3227927)) (node (node (lf 1279039888305635348) (lf 8265096193911231774748) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559197) (lf 119853881704524) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818464) (lf 7674728321559367811092) (lf 193520556818464) (lf 193520556818464)) (lf 3424585)) (node (node (lf 6644080675) (lf 1116987273641803820) (lf 6644080675) (lf 6644080675)) (node (lf 125358554259650) (lf 891789696731021320) (lf 125358554259650) (lf 125358554259650)) (node (lf 136904835916005) (lf 828753601639006240) (lf 136904835916005) (lf 136904835916005)) (lf 774704907143184412))) (node (node (node (lf 42334217805837) (lf 125353386082376) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 8265096208204882935862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252525640) (lf 882809985133166600) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 2007229)) (node (node (lf 117108525670547) (lf 810733699934355484) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 1116998268757835840) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983060) (lf 891813890684928012) (lf 136354475983060) (lf 136354475983060)) (lf 3277089)) (node (node (lf 8117414157133615890572) (lf 8486529180390187106332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 9150566961834990714964) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 6125039690877872898070) (lf 15369789635) (lf 15369789635)) (lf 3408215)) (node (node (lf 10773348923200854310916) (lf 1008905279020417076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 720658405899026440) (lf 127007486173379) (lf 127007486173379)) (node (lf 827469) (lf 8560181050895361425440) (lf 827469) (lf 827469)) (lf 94567060160556))))))
set_option maxRecDepth 524288 in
private def p24807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97a047c075011d166e325859a8603193c18043038c9e0c0a746c0611d2110d603d8434886f01ec21b423180c208c2132c07904c9098603c82608cfb01e4749440780c6101a093c05f024d023603a808c811701d4045409180ea02422cfc64b0b3d1676325859c897b193425e42ff8c9e0bfa182c64f06090bf632782fc8c93192433e4e8380ee3a320a6c0770299052e03b814a82a301dc0a8440980c61022205c0630815101603184049a6f0ef475146b180c23a0a032cf5d00c905de35887b90e460af20bac1770d0205d2676cced02b2055c6614ced99da056c69b4ef385220e1c15d440d80c610323b4c7450ed11b9e3e486e68e273bcc113469f802e1a7c3894fa5819604527d1c11f01c53e861348f208443016c11046cb88ce189a04dc6cb01353e7e062846501713e760628f9b88ce02e27ccc6a101091b5e3d386d69f2f01c479b4f9586163c4a3b6c7530d591b1604d876d0d893e4e16080b89f23000c7c7c05700c93e361d78f6e9e233c4404d4ef1852a3bc27c5c0c51f111d563aa87658f961d927c4c079054202e2034c05701361b143e486ad00d200147b44f73859a02e278bc0571ee51d5e04d8f17022d1b2604d86c50d921f243dc86ad0eae3dce7b983f4887301ec21c4f8780c20a8c05c4f83831a01bc7c14f8586163bfa7c1c0d11f030c2c79b4f7f8b521b3201cc03901091b3604d86cd1efb1e3c3d4860c9ef711547954f77889a015c1d78f769ef3015c7bbc41707ed3dd622d85a71e553dce00380668d9f1b3c04d4f7180ae045a7b7c5f7085d3a6e2ad8e9a9e57106402b8f2a9edb1b1404d4f6b84ce0ae27b4cef304411ec63e687b10c613d9602b8f649e173ce4391406b9e1601aa7b3c05700d53d9601e80649ec70a3c77f4f6180ae3c327a2c0571e893c761c382bc8907156c2414eff80ae3c743c78713043e00440028efe9e3b015c35a86e31e393c4678882248e871e9c3a14f5f8dbe1ba238ec78f0e393c1603c8f0484c707a4131475d8e8a1d72350c6a101351b1e363809a9d37026c2418e9b0d893d4e03c8f5284ef3d541c7426380f209dc1314f5d9e7606ca12dc35104b53d6e248852f0a0d3d66038825a8e771f3439d4f5780ae06140d981150dbe1bf2361c7710e8a1b0a360c71d0f1e1b027aac7bf0e953d4e0f782a904c91a7e3c7869e9ddb026c77680668d4f1a9c3bc4f519d62157a3c2c7cd0f091ce636f871a8d571aac39c47bf8f821efa7a7c6cd01351dd63e687749e9b0b6c17a4f4b855a188a7a4ced705e53d1e16d82f29e8b107c01f80689e871ccc3a887c71d153d0616883a09e7f1ccc3a887c70ced1b4e36987cb0d5d3cf61aa87390f9e1eec33a4f3588d202e2781c2db1e691c6612e809b1e061c6238bc7c90e2d1c3e3dc870e9e771bf479cc7b90d613cbe02d8f2e9e6f016404d8f1702393cd61798ec106a93cce3e787388d371c3c34d87a50c111c8676b86748d771c8435d4f318e321c8639082b89e5f00ec0324ed99db219d2792c7cb0d753c563e587189e233c54387470d839a0ea235cc05b1e491a8636287c90d711a5638687130d2a1a84356875b1e213cb6364809a9e57026c36286c90d2a1a6c35687571e233c440344f298f721d5a793c72705713c960f082209e470ebc26483fc9e43026c36286951e3f1c7c15c4f1d80ca000c08a47218f961c8278dc07b08c602e278ccf1701353c4e789809a8dbf1ee436f4f178dbe3c563dc86c89e271b2c75281148e4f1a843934f11800e0fda36dc7c90db53c3e02c803d1e1b0194785c09b1ddb3bb435646eb8f4e1baa77dcefb0e193c260c581149e0f1f243864f0583d209923a9c7c90ea53c0e3e586c69e031be40da414f80ee053a370c6e10f4e1c4277fc11500ca3bf636d8efb8f921ab277cc7cb0da53bde16883a89deb1a843894ef38e26026c35086cc82a701dc0a94ef183c2087a0a9c0d902a53bbe15b809b0e3e3bb63e486c49dd701dc0a947378c1e1a32354c6a90e6d3b0676087389dd307c40f986469dcf12ac772c7790cee1a9e35387c49dc70b443144ee182460cba76fc6530bae19ca76ec13b02bd3b6e3bc82db0d4e1cc417a4ebb9d761ce276cc2f51daf1ef4396c7cd0e593b563de86768d4b1efc352874b07111db634a876d08fd3b4e24684aa9da319641f984ce9d9f039417a4ecd8c9217b433e4ecb8c5e0bd2764c1eb00693b1e0d8855e9d8b157c3cb86a70e9a0e2a3a3c48f0a0d1aae355874707151cd63e787349d8706c41c54ec18f9e1caa75fc2d905e91ece3d986308eef1f043bb4c5b98e2316c1a88c189d7b1dcc3c1c7cf0f053aee3e787ba8efb1f3c3be472f8f821cba161c2d5058602e275cc35f0d05097e155825e9d6f0aa41304eb58ce63ace2ae8eb18f7e1f043ca45998c961662757c48d09513ab600e803107c13aae03d846b077a10e2754c2b90e1a1f2438f4ea78eb23a963d386e083db02ac058803483d707ac0f686469d47018c23584049d4311d405c4e9f833a155a74ec09f015a075a74dc7c90ed915c62b886829d33193c107859e886701ec1db84329d2f119474ac063076a101a219c46308653a4e0f7825e9d2317047414e8f8caa19da746c0e102993a2e32b86769d13126c24e80349d0f19dc31682f29d0b0b7c1b583529d0707bc15482309d0314bc24885049cff11f473ec3f30845) (q (ReplayFast.packedGroup 6 0x3b4a852c4ab21470bd4399877aa13b01d403c8284a137126428d4dc386c2426a691c35d2139336603a807900ee33646e1815d1a453a0e22a8e82a14317f43fc509d80ea01e484e509f919a203e2fe880e91cb127c2a5851c903723942fe881aa13b0b14142509b84120a1a84cc657062219dc35487c699c705740ab8ce2a0970d7482550978cce1a3a84acefd0229424e026808e83eb07d40fb8646a12301c41468f4e8eab40fc1b2808c885f11541d783fd0eaa10ba847c05b03b61a4a846c459075e16a41fe508b81a21d5a844c07308ae1e62843c29b032a3cb2842c1a10295420e0609081833602e283fc0c120fb067405c507b88e6102a83ccded1c5e38fc0cd82a507360e0a743cd050082355a44bc38b0e921d2c39687bf1d0d21b683c886d07aa225a83cc3d707a221fa83bc43f087632fa83ac1cb1d1541ce3b683f4a0e311cc34540bb818602ec6624d47889e105c3b683fa8b730a3c1498d468783135c1e0868b0b72101a7acc5f71e391b0613580810d823d62837c5c1046141b61528382a0d717dc305506980f20aac05c417d8a4605f2833c0df0a963baa832c0cb01a232ba831c6970d5d41863a4838aa0bf00ec7c7475780b21d5a82ec0530069416e14681dd04d2097282cc45d0b460fda35dc6bb0109415e0cf80d9024d415626b847108150f9e23583e69a43348426b8d1c9e33061478c811aa0a706841558382a0a315743c987950eea1efc25884ab082218ac339504f817a023a826c72f0e95412e16283a8a093082417e50478a4a1a0a822c49f0a2d410e069814aa0830f1c25443e7877a101a1efc3df00420f9a81fc0bf011d40f602683b707c140ee321859ca0731dd42545037893212f281ac215060540ce1a18304a063048c817c66f09d10ee6320859b0b32014c1dc83e0a05b0b94180502b86b60bfa814c73d0e5e3d32813c66f02460cb2812c7930f2a1dd43df84ab0c5619da811d01f05e940862c0857f0069407e3168676a03b18f428a501b8c961a0a7b9c2bf1ee5406632a8674a02f185430980b9037a40562438574a027185405c50118caa403e33b81cb9eaa0e2a0dec1cb037a02e2806c0ed02c5238e1b4838a9133238c2fd8898a0170b2c1d2500985b60d621d0c2c50741401e037806d200b06c40b050038e7a1efc33b500188ce121c05c4fff891e142a7fec05b0eb63ca477a8ffb9e5a00341104ff980e611643cc4ff7876a10127fac04d01193a0e1d784191fd91446238819709c23a0c28881cb0aad3e6e0ce80c31f353fce0ae80809fe3149c0bf4fef807e104c7f6c3f70edb1db40334feb8a3e053400e808c9fd3067c06c814a9d0714447414fe78b4618227f2c0df02953f8e1c3818700c93f860c8830b02293f7e2cb83e29fbb052c0a780e10a293c9e79386e282e305c43414fdb8a521a0a7ecc6690d150efe1e083bf0c8d3f5e77d82209fab0c2c0658ea30dc204527e9cf6307c13f4623284069f9f151c7e6c6130d153f2e24785049f93076c7b28efb043d3f1e31d86489f8b0b9417e4fc380be069405c439d873a1a0a7e0c6670a8a1a3a7dfc39707053c0636d8f008d371a6c35c4fbd86ca0a1a7ddc2a503523e72750c1a91d413c460ee825d1e2207fa7dcc3ad07e90c9e19383210c8d3a861598ea09f6f11c4273840a8dab1b5435e4f3b9e7606d27dac47108093ece23284049f6311942444faf89ae10127d6c4c902393eae0aa81109ebf045c7af813e9f1b3e341c1469d8dae1a727d4c3b508193e9e133808e9f4b0c1c1c14f9f9e72019a7ccc6a30e553e36159868a9f07199c3454f7b88e602e27bcc2b307053dd62cb83e48f031e043b54f718db63a4a7b7c38507053db679c8f8e9ed33bf47c74f6387760ee43234f5d84ce022a798cf8f1dfa3a4a791c6670a8a1a2a78ec28d04d20774798825c9e231c2438d4f0f81861222198c4df08090cae195863f06613c260368f989de3016c7b447cf80b63c423e6c0731ef51f2e1478f748d2b017434a47c9830a3c3a12dc07104b5120e22884828f830a4478e47b980e63dba3dbc0731f191ed614d8f828f67115c79147af830a3e923d6c0631f3d1eae0c28f708f5306147b147a7889e3de201cc06d0071019e02b8066827b01bc09e421f80b6087a042c06d01090976038825c827f01bc09f414180de05021fcc05d07f10fde02e83f6810301b404043f580ba0fd21fec05d07f90fee02e83fa8447016c111422780b6089a112c05b0449047602c811c822f016408b411980b2046208dc0590235045602c8114885b01cc216408380da020a217c073085d1e8e3e087b28ebf1f043af46f18f9a1bc234cc7b90d311e7e3dc879e8e131ee438446d58f721b523ccc7c91ed91a4e3e486928ea31f243d1474f8ea21d3a399c7510e651bde3a886f68f2f1e643cb47898f321e223c0c7990f011de63cc87788ec71e643b146f58f321bd23cec7ad0f391d863d687608d471f3c35144618f9e11823a2c7450f551e463a287908ee31d143b8478f8f1e1ea23d0c78f0f411c2e3c7870a8f1b1e9c3c646ff8f4e1bfa34bc7cb0d2d1c1e3e587068c631edc318476b8f6a18c2351c7af0c6111863b58460802f1a8c00b469d8d3a005a34cc699002d1a5e34b80168d271a4c00b406580ae019275bc2ab04c93a8e02d8ef09d27034402c8f089d2301e475b425f80f2) (ReplayFast.packedGroup 6 0x129c02a88a111221f5433c86550f7a1eec396877d099e124c3f4815506ca0d8c0798807109a20ac3688f4703f61a4a3f4c0ad013e018c0118019011a1fa4422c14b107320e46e4815b19d520e60ae815719bd209e0138019104317a41f1481d8db6045218ac4bf0c1610740b8847b00c6017c0138019026613bc18a83e510390c5618a84bf083a018c02f881da1fe36cc09a803b019620746f94315897e1084031805f062a36f46b581350076032c40e8dfe862b12fc031806100be04d418a8d9b1bc6350c01d80cb103b3da43d54315826a165c2c9864b0b0a018c02f8023004a20746908d891b76365401d84d909a6076c7b286470d5e1ad4383872704020bc44108daf062a0bba410c06300be1f041228da2903b192c2c284bf00c620744108267104e018c35686af0db61c1c08b80030022032c0ff8d3a9043018c41086ad104f3d9482f8d3a9043018c02a80250db6045c08d800b01960c2c3cc8d59052a097c6a4481d826a02b4031818b030a37246fe84d909a6419c32347ff8bba19ac876476586160a6c78c460b88fa05c40318c990ffe0184626805f181611ec05880ad00aa009c099813517e630b40658185104212fc2ab8501103a3c4c36386cf06120c2c3b2874519021a2464e860b0c1a15ec3c08493085a10d464a481d80c2018c40e8c4c9043018c02f8c0b030a032c0308c4d0eae207614e829b193a1a2464047ff80c601cc0378c95183a144c13847fd83b63e7a0b8c417082a11ec23e847721de01840b88ca918f6441c62a87fd097e1ffc31082710d12307c3da8c868fff105420b813317f2441c65487ff026a44123ffc1850a02032c7af8117183e1b7428987650ffe32823fec41500c2105c62a910708ee13fc099813517f244140658185073e1ff464386890c411ff602a830b05363c4c63183f30fb90e7e33290f482e3103c20b847b08fa43bc05880ad004605c46398c8f073e20742ab84bf0ffa017c604806118960154037818b0f6a31fc3448c93053a3dfa40ec4990a4204cc25e439f881e017c20b8c0909fe04d409984bf185643fc0c280cb022e1b743b2839f0a023d7c60d851319161ffe1d7842c873f017c604818500c2312c0568023073e1ff67758c1a873f01bc3da908b18fe0a743448c9284eb062c8454271815a008c775426d82de052a0b8c027003205c42f483e482e312dc0b884170c9a174423e90ef015e0094341839f06ca098412282430bd209b43fe827504e231623fec8150bf22072350c821107207f446f426d987600941b280af04c230e413687bd0cf22154410825511d509b60128365015e098461c83630e5a09b43fe8f470ffd0e7e2e884b9096e0e7c32686830fd202b404f81d7097243bc0118019182a0d840a58827011a1a82413cbe7036221ac4138845216e19e260ac0ad013e008c00c808b02962f5a1cfc64d0d0602b404f802300320e7c1ae835f0116052c3f48bd78d422f9c5e8815917c91a863508bd702b63052350c15d02ae2f520b8c40f082e193423d847d015a027c030805f00aa008c00c8c47180e31cc25c84b717da1f540b8861b0d060d741af808b02962f7460c804102b6020c0c586a082e311f402f8c0717da032c32684a7026e3a740aa817117ba010436ac0830daa03ca631c75709de1f6230dc29d051e31f430d8c62a21b39e463a510b80c631d420a8c7aa213018c5fc841517e53fb600a80051fd9441e031805f18221054605510580c630d420a8c2ca2070d3c87e510190e603b43f350ff80c643fc20b841d1ab943fe0318bf3081e2fc273cc417083a3912654c063195239e42108c98a1fb197c3244ca9882e105465450fb9eca1ab410e87989fdf0eb47f746e1844e1b8408e50f98e5a0bd287bceeb02e943d603180610c1e1732369c0f30da63e3a879c5230d0543c6030805f05ca0cba877c34f1d9943b6031806121d715f42e547818cb21e0476850e980c2017c1bc832a9e2f1acc3ac84171e2d439e77e811aa1cb0a3c7fe4f9f851e3bc234ac69504411dbe0ed871d853a088238dcf9f0edd1bb60f684068dd711cc20346c181820e6c2b481d68d7f19a4346425b8d321c6c12e413d86a209ac12d813d00060044360425b8dda1bac38e86bf04b6001404046c1851a1b02871c3c50c8d3aae2898eaa89c703742718126a1c3064408e4f5f831603440ab8f5ea1bf072c33c50dd82da410a86dc36502f63fc40698eea8b0f1cac39986a30f8e161c33950d98c1e435e332868aa1ab194c33950d3892e19bc32350d1824619bc86550a58c5618b485250cf8a4e15d2866c66906f21a3a865c49f0a2a0f9c27450c9833641a272cc2e902020c0a727ce4f18fa104c72c50c780ea01e410a8286a18b08241824fd79fae019a861ce271a0a09ac71950c18bfa208a85fd0bf10451cde3328736a17f17f44764ecd8cbe3b3285ec07b00ee148c28c50bb8cbe42e61a58ecca16b074c1d4476b8ed61de425450aba16a34c630190aa9a4b34c469281591975339628f8ce4a16f1ef43968f4ca16b42c440450b39e7e0bd2858c5fb103d42be1068282a15b0d7c03a807721593d0e7a182f49a5f1ef43968f4699cb01ec03b85410a31336603c8cd919ca05640ad8d2e99cb336403a8079196e055c67250ad8a4e07340bd50ab8bfa227a854c48f0955426e03d80770a42426a853c7310ef2))) (q (ReplayFast.packedGroup 6 0x1bfc10081b505e23eaa5fbce791c912fbe79f8f4c9787018c0998def082e37b2475cdf3082e37d2473c1331ca91ffe27c87fe9153091471c47ff876604cc72543b3804e00641f041fb82ce43bc46b81fb0766234c1f985d70ca622e433987bd0eea22a420984ef0ffd22a60b383b311a643bc46b85d7061a22a40998c7a91530c34099816721de235c1d988d30bae194c33987bd0eea07ec1868061188e16a463e861918ee103c63984b90fff12c445443b3861a059c0fd85e50ffe43bc1d9813311ab31ec2088c728767235c09984b918f60ecc27f47ffa1de018c01380190bca04cc42a84b909fe1ffc1f2489180c601842e6860f0b9d07ee186889103f523462f488d083f7018c0998c751cf207ea408c365102122fe186806318290ece2eb83b291230c3444884b9004e00641f28063026631d421085e91cad2246186813303f520863de872d1d7d0c36031802700320c345f988911ace43fc21088211ad522c60318bf3084235ac41390fe9123018c1868d690ace1fa2389c7550d05164e2eb839f11a50c36058809f061a105c20c85931ae235d42dcc5670911164e18684170b261fa46b784171aaa2f0c12288eb1aa1164e18684131122105c0b3806100be009c00c85930ace347c6a28d5f0ad2159469c818509f21b041f28d3d0d06161401e81db1eca1abc35987070dfe08040ff81b503720bc41338155070a0d9a2c9cd61098b009c00c84ad89f20f82186d0ef095a01845f4816709e6235c1868bf90b4e0ece2ec88d30ffe2342186c16717ee12b427988d70fb612fc0308be900be2f8c5f680550ba20ecc5fa844f026a2f9c0c28765061a2fbc3448bfa876712fc2dc84c4876307940f186a2861b16a414e8f2d1e520ff400983b307623cdc1868309099b19cc35187ba895b2fb425684c5826a2f9a256c06117d22fdc02f8be300c6009c00c87130ace13f427c8bf521fe442420a840f07ca164c2628bfb0b5212b433285ce898b017c2b38bf521fe13e4884802700320f942078415089e13f45f184c507e6178425644c580c22fa402f8be300aa1f643b2868917dd12b647388b1117e131426684ad0d4e19ca389c05f17c606140308be917ee2edc0b380b1015a018c02a90ef0fb622e42ab88d709fe0fcc26284cd07e2126429088d3097a19943f48bf52212105433987bd0b9a191c2e782d70d121ec45f781e505360c2c38945cd8b2623442fc88d482cf02c404f85590072059c2e6848917e916e602f8be3030a01845f4806317e6015430f861917d62fec2dc845d0b52307c1fe800f00261d5a60fc7591e523a94796800b022d17362ac816700c6173460ac13318e92f3e2088c8c91bf32ac2088c9291b3090c62045cda1de00e40b38061026631dc62388d918f618642e68c7c91b3059c01c8061188e43bc01380190822169c63984b909fe0f943ff88e720a222c2450c57d0b3521ae2eb85d911b117362d485e50b991d8e3b187c4905704cc63b442385363e120b3c4230266059a2e6c86b11cd108e01c80b1013e108c2e68419091235c23afc72d05f1173601c80b1013e018c2448d668b93173431d85c88847059c01c90ef114220ac2e8886b0bd2237c2ae87950ebe1644211482b80c620aa450c16700721fa44508bc3848634f2450c8a11ade23ae0308d45051e076c02f8d1f026a34e40c28f651f0a1ab46ad8f070d1208842d48d72914309146a84891804e0064326864b07ca2f0a426ccb1030a32b20b3c0390162027c0b384891aa9059e0988167109921ae7598678909b43bc27f84b91099215642a841f0826395a42ace4508323932426c06300721fa426cce5309a7104c72441678072018402f80270046006401284bf09de07ec20984190fd22f3c72f8e151b5637bc7248e6109b2134c0c283e50d8216142c98e0902ce191a3f4c0b10dab027c24446c1804e00647ba460ba1ca10b600783fc862b05cc04541fb8162027c03184891ca504fe05690dc807343bc031806100be009c0118019004a05c409f8bcd18ea384c6d48e55084239e472b80391aa612e427f813107ca12fc26c84d31bda16142c98597030a191c7038167807a3d940ed86ad0d5e1b6c383811b04020c1c17882ee807304fc031817118ea395402f8da900c2384c23e90ef015a039401d80cb03f61ab435786b50db63c9477c87271fc238fc01c8cff062a04dc360816702aa3744079818b094e045c25f84fe862b018c0308e13013e0064717828f1f4e0ae201cc06318ea00ec0568025010600e40aa815d04ce37b412f86c11c4609ac71741fb80c6417c63a413f82e211ec23e80b1015a018c02f860b062a04cc09f8d1d1b7600ec2ab81fb0a02004c0668d790a2610b46db413f862a11f40b8860b026604d4210847b016202b403186d51ad235ac69a85570a021fa409f80130006034469485131aca10b621687679eda1d9a09fc0631a6a04fc7b2882b848634ea09fc501030a01840318d4300aa1ab436d86e71fc204fc6ac8d290d12144c6b68d65053a3fe23f4c0ad00c6008c0aa86d7198205640a58d288daf027c00c808c8dab0c54877847d02e2182c27f84a7026a027c03180190076032c0fd8dfd0daa343c36b815501191b5e03080631c3a00ec07986d70d663cba36ac15d0da907ee305803b062a43bc23e817109fe193409a8421016202b42ab85210d06) (q (ReplayFast.packedGroup 6 0x9c42a08488884b02c404f842509111b5e01d8f6c899743bc27f4425876204bc01d84cb0849164e2b6868289973db437e44258ab204bc0568063004606d40aa884502aa1b5a1d8c063025e31d41d88135185a132c2ac806300be302c0c280cb022e1b7c37e8bbf015a027c0da842502aa05740ab8bdf183a3fac34144cb80c6017c605812f18ea0ec409a8c2d030a032c08b86df0dfa1fa464b855b036a05540ae84cb17bd156e2ad80388997018c02f8c0b030a032c08b86e30e4e132c2c98c5e8997018c02f8c0b030a032c08b86df0dfa018462680ad004601c414a875708f6132c0da4593813e0064045826700c2018c626827918d20a3c15c44d98082056c07944c3815a008c0b4814a8903009c00c852507c10ec61d8848109f2130a212c06300be302c0c280cb00c2313405780ad00aa13640da86fd0dbe1ebc7f0830708491366056806300460554265c157111d130e031802700320f84644830d0bd221b2240c3b10ab2018c02f8c0b177e04bc0588027003215cc61681850ada13e41f0871319122f7c023815d036a1bec21a8f25192a110404143b18162027c24483b0884b32041c88382879b186434543b180c631d41a78063192e04bc63a805f181604d461684d90ab6114426184cb0196018462688d7084a0f1c023841b061a19cc3dd83b10fb6015446883d3079a12043b8801689b3018c25f812f01ca02c40568c9921de00e42ab84ff11ae12642908655097a0f1c212c4250ba2164a212c6730ec6109209fc5a7051e3ff41fe800f002a3e7a097c0b1025e027c24484d9027e018c4058c7518e6103c63b480b827e136440a460b80c630ac618840f18590c36031830d1912325c20d8c9a861b1b54648840f194d05ce2078c5082cf319c2078c6c825f136409f806302ce05cc1868c2d025e2fca186c30d17e204bc6154315848a3092186c30d0ae604cc5f3430d881e202c0978c3082e7059c26c813f00c631d46398c27081e15cc63b41678c16136409f816700c606241868bbb17da31d4639845b11aa103c1d68c770ada2edc5e28bdd0d060c540b9836118812f1602a806d0c361b3a5dbc06318ea017c60384c908b61d741fe85a90c3231f2186c4d900c60c340998bf2861b04fc26c830d0ada2056099880a901b017c604840f18191b5620a8bce861b04fc26c86d502ce182c1868682901743fc5fa46d582662eda186c05f0daa0c340998be28dab1044405430d861a090c36a430d899214b40d586810aea116c0c4809f00321b543aa830c8dab04cc5fc430d861a09140998bea861b0a3c18686d5101704cc5f846d5815a008c36a836506c231040a58bd117ca01b484546d5901a2fdc275859d10160f5440a460b89b20184623813317d11366031806109b2182c70981331a85182e305803f083e13640b380ad00c6307c36a85590ada15cc62c8189178a354c5e68683182a31041b090dd062a209c6e8815919fd3106011801909f204425e2c063178a310260ac155104d2f162b680af015a018c02f8133178a347460a868318c62f141ce83911a9e21546ac4c63848a353c3d48f85060e0e0c6ac4c5980c634d40998dec988304cc6b546d581621b5460fc60b083a13640318e530266359a42ac30b0f51209e79d8f8e8fb31ab47c7408584e60212305c063027e136472281331ab9136620b841302ce116c09f806300c20154413819309921f6426c88551c22186430f8e4f1c5a16a430588e68fb3059c09f8413082e10644138061026635046b18c1f09e609143ec8d4c9873091471b4c1f8fd2357a413c05f1b4e04cc68d413f8162027c0138019027e0f8425c88271872105c20c8c1f1ae130e6013801907c212e4058809f22122fd460fc4f9091122c602f818903262ffa09fc0630dca04fc4588d66982b01840318d43051e09146a7413f826604fa5fdc2551d091a9e353867897ef018c02f86410c7613a2372c4c50fd104fe0138019027e0f82100c77b0e660be209fc13f02ce018c030805f09722fb46a98d191a7e10646ab861f09de1f646a5413f80c604fc25c8bed1aa6105c6aa413f82ce018402f80550402116c09f8d5518ee36ac70a84190326132473086c1026238246f7803d1f1e1ab43a986db02361eac005801321f60ff209fc16704022f6420b8bed0262309c2ad805f180e13240c9845b03f61a0c09f8c1901a2045c37287910a7508060b380631aa6394c0988ded0ab6018c63a82011bd92f660138019096e0f825e1c6450c7e13a23ecc45b00aa064c26487d911cf0a3c3cc87570d5a3e4245fc1e11de122b614a86b8911f052c60e482b84e63c82389c09f00321c4a18ac09f00320c523ffc70f04410c36057802504ce09841868bd904d22f6a186c26b04e630e20fdc0270032193432583e482cf07ec18681670ffe159c0998c788fff0c340fd81670ffe20ac09984f9081e0ecc639482b861a059c415486d90da223c1e988ac8fff22fc0b3c1fb061a059c209841d078e018c3ff856711cd1ffe031813309b1059e0fd830d02ce018c030805f00aa009c00c87ff0ace15a42b28bc3026613e45fb83e50c961a0c09f82011ca636ac6ea8e15083201bc0688e610d82382401e81db1eca1ab436d869307da1eaa100c02700320f942c2806300c2017c0118417084236a472b8e13030a1b04703803d03b63d9435786b30e0e) (ReplayFast.packedGroup 6 0x342c1228cf889030f947b483ed876222a473943e583f612021d9c08b019e104c097803b019601843f4856709f20ecc7b483b11796120470c43b38ace15640c2812f0196033c03083b319e638640ae8f01076109e626580f28117033c097803b01ee04d404583e507da09e47c78417082601842e78e1684f3104c20b803b00aa13642e682791f1e30e42e7c03b01961abc77c86d684f3106420b84130076032c73882791c19173602a84d9082e1064121823f1c7913660c280cb1e5e0a3c3568f390db63c1c3d583f307e23fea1f6c417083213641f682431a290fb601d83ec89b3106420b803b0196018402a85cd09b2387c0b88e0c8b9b105c0308cf519e23d9435686db1e0e0ec43d58fe11a260fcc683876f0d12345a26cc67b0076032c0ae8f8f0d5a1abc36d8ef90f5603cc25f84cb894e13fa1f6cf8f02ba132a0b8c06d02e10f962098417083200ec065806300c201544758de51c020f94677806d048637740b8c1db02e23d941f6906287cb0f941218ddc87cb01846f2803b04f3076c26c417183b601b47b286ad0db63c1c847811707de0254110408b89f215642098417083204d40b883e501160914738408b882e106404f80610032091470f8e010b9a05540ae8d15207a022c11f8e7b04f2383403984550e2638aa2e6c1850076209a1f2c03b013e018401380191bd238f471b8e0f030a0f9436085851c0a3d940ed88270d5e05540ae870719f63d740ff41718696106420b803b026a032c0308f8f0d5a1b6c0b88e1f1c023f843d48e67060e10920b8c4f9026a090c01d8f8f0d5a3c1c36d80cb00c20ecc20b84131c2e37d4705828f0f56076c1f9822081ef173407b812f00be301c06586b918ee033c2278171032613248858061188e186c3ab45cd8da61b7477c80f7019e1ae463b840f18e604bc02f8c07019601b400086d717b905c630f80f7019e1ae463b840f18e6442c0308c4700c6017c63c856902e2173441e832b0d121a1c63e832f0b52190c2e788d28b9b31e402f8c0700c2311c031830b0b9a31c2369c61f01ee033c35c8c77081e31cc885812f00be301c0658061188e018c7f08c71076231e42b481710b9b1a243438c7d0b52234c2e685ce890302c404f801909121d54240868289b3027c013801907c6023c36b858504ce1b6438581fe81ef04bc01d8f8f019e106420b80b1013e03dc73088150c3d03de35780f70d7204bc067841700be36ac0658ef9007602b4013802300320f8436b84a71a0603cc26c81550296375235cc8450c3f04bc07283c980be04da1d8c19304f7132408b40f7819e104c0308e11082e392435a87270d5a3c1c0578063004a186430f8e4f1c5a16a414982b90d72099c1308e20819f02c404f80630762033c1e480f71cf209ea07bc3b100c60f2406780b1013e03dc72b842104f7205472940f7825e0ec401d87d9079204bc02f80631b52032c06788451ca603dc2b48e55032611443e8836903561b6c08a830720f2018c0308e1300aa009415a828f04f503de1d883c900c604bc067805f1b52211472980cb00c2384c02a802501ee39540c984510fa21b4c717828f1e5e1ab413dc79900e201b47118cff048e09ec12f46d387920ec4097805f00c636a4065803b019e211472980f71caa064c22887d1015a027c1cd81d702aa219c08b84bf111e129c369488f804e00641f285eb09fd219e1d883c900c604bc01d805f1b52032c36e8ea51df21acc0798f65094e1b0470347d180be018c6d480611c2601541958e3f05360c2c3e88f1281ef0f2403180cf00be36a44228e530ba20184709852d21de00e446b80f710ce0da4185832b1079219e0318e2f035638fc1cd8867071a3d5433c40f7876204bc02f8063079236a401d80cf108a394c296803921de235c06580611c2606ac15a828f1e5e1ab435786b5048e1b6c77c872703f21b047f084a701ee225c15e48458162027c40ac57309111b5e04f8027003202341f08155102902061398080879304d4067427184e2107420f8e7684e339ac2108e6e819f0ec40978063019e37b41388de707921d8c13f86d700c62f24058809f084237ec2c984888ec7027c00c808e8daf09146ff43c980c6017c6c480cb00c2378c01d8055004e0064675806d0ec61b5c35e8083047e376c7b281db0d5e1a5c77c83c901e637cc25383e08ec7018c0aa87631071202e0c884228ec7008c056814a84e304bc03180cf1bda0ec4056802304e20554422812f0762033c0318ded04e205540308de31e5e1ad4393828f013e00647b5808a84e3018c02f8d89019601846f18f2f0d5a1abc77c803b01e6129c1d98df3083e0f441e58dff0486376c3ea908e819f04bc1d8803b00c6018402f82710ec6202c04a8185030e36a46cd8db9083a10842ad8f2f1b6636f435686af0cf63c1c77c83b3094e03cc00880cf043e426427c88d690170ec4097803b00c6018402f888f1ca6386c6dc80cb10163cba447c3b1025e00ec2ad8826902b129c079455b8ab2156a405c8270d5a1abc2ac86db1df21eac07984bf094e0d3c27f44cb830a032c01d86ad0d5e1acc36d8ef90dfe1eac07981b5097e129c2ac84ca8ec7008c0aa80ad025e052c0aa8063013e006404688388e270a543e446fb8ab61fca212c0af015a0e0a136c0ad004609b2138c0b1013e018c02f8425030a060c0c48d791b76)))) (q (q (ReplayFast.packedGroup 6 0x87a09fc4990a2d04be1da8fb281ef16c437540cf83de3a42058c18b1e023a4a045cfd9070502061a4864880db079c11840558b521c7200bc05f002e03dc067805500da020409a8bfe8103017c058809f082e122409a8d8a80db015400b80f7019e04bc0408419082e00ec02f80b1013e018401380190912022c6ce8dbf07c616142cb82451b2e36940ed8f650d5e3c94383806d03fe3e9c66b4081802e017c5dc808100aa033c3f4808b17b21a0a040c0f700aa04d402f8017019e04bc058809f01022ffc09f8489181904fe00b805f01ee04bc883855b048630041228c05027e2f4c136876317fa0d940ab87f2827f156c097815d04e6204437d4081826a017c01d841708321fa46df82431b2e362c7b286ad0d5e3c940b38f0700be01846ce81db051e08841f7806d19ae09b46bd806f019a423a036c15d0101015600b80f7019e04bc10d813f082601542c9805f03f62f1a02ac4190ace15cc05780ad00c2017c02a809502e6061c0c48dc11b62367c1218391070601b46cc4173812a017c05780ad00c235fc6c78d8d048606546be8d8507220e0c036c3071f91015620c84130076159c2b9805f00c201540b98d871afe363c6c683e5048a116c6668d8100da0a3c7864173882605cc04f805f00321d542628cd482e700ec2ac815d104d04fe10d805f002e2ee42c9817305762f4c02f80170436033c07b85730ace303c458845b17fe1564097804102ba09e4608801700be018460180cf0b4e116c09f8c0103b61ff47788c05053a1874609413f802e017c0308c03019e169c22d80f700aa08fc602813f051e3e7c26384c101361f3c17081e50c621bfc35481b7070e0c4213cc05f00c2300c02a8245180a0a3c3638f250102090c600421b802e033c262808a82e31af438481fe82cf09146d2408b80be203420984171b69011e24784a88073123c81c4017819e04bc07b808b008e059c0b88415089e04d403080171846313c62a855b00e600e41228c448073018409a8c23030a032c0118039022e1d5c36f82910dfa31240da815502ae421460b403980c204d461184c918a600e4148829318921a2462b4039830a032c030805507da3c4c0dc8307070a0e1c2128c48802f011c0138019095a033c09780f70116011c0b38171082a113c09a80cb00aa00e425f84ef09ea005c0c2855b022e1f6c46b86df0eca1d5c37e828f03721a9433c4017889e032c02a8c2f220a01cc1d786c1048a3084612804503b60a3c00b87570eba064c0c8908d186630a43448c368073033c09780f70116011c0b38171089e04d4065821b185e441403982790072064c2648757051e0c5213cc04701ee04d4045812f019e059c0b8910511720fcc46986651121086e09780cf01ee022c023816702e2009c00c855b11720fcc46983e30bba0e7a0b8c1350196018402a8027003205c403680410dca327c6288c3108aa0ebc0c2815d07c2129c27c84fb01e609e436886db0d26086c3d741718dca04d46188be102e231b45ec8135186206140308c5103f602bc05680250d060e7413f833b04c20e0c6308fd5190905c60c28c9f08aa01cc0308c510196015414784d907da3c4c25f84c9060e0c2c6528c8502e215640dc8385084905c65ec81fb016202b42ab90ef09fe12cc28d826d0d05011e02381678162009c21a4047819e022c0b3830d02e203dc09a812f0196018402a83b3090211541d78047189630ac6338c7f051e06147ca40478196018402a8047082216e46118c3518523f8436e869703b6090c61045b98822011c065806100aa16e46328c4518de3f8436e869703b6090c61d45b9830a104402380cb0162027c03080550b7231241c3829107da06e42ac84888b7306140658055051e3cb478986990616076c6438243187912060308055185e313c6458c6b19060614208828f06163284789845d0c32328a1d9c0f709020eca26cc1850ead12061c8833b08490ece04581670162027c244856d09f21a0c325886d17790c3615d80b1013e12243ea84f90b261f5c1e88bbc857701bc0368071015e02b4011802502e62f545ed826106ca052a0b9c09f00321d520b3c0cf011605c40b380f7026a182c09782bb02e60a3c0578025061a01c41328c60861b323402383ad030a05cc18680cb00aa0ecc34b81db11b10ece36e83b30d8d0aee067808b02e605c40b3828f01ee04d43058185025e032c011840f0ab60aec1c2838718fe12040da815502ae421460d42bb851e061402a802503721bf438083ed0dbe1c9c0388fe10576317463f826704bd12060c280cb00aa1bf41f686df00e201bc3d78c5d18360fc6183905284f3032c3ab8799097e1b4413c43ed8dfa1be436f879907670fc408b4171811603dc067812f02e20914186417380c205cc6254171848a187446f806100c617241a780cb00c20154164823f068a167c0b88c551922310c2d483ad008e076c3ee869f0edd05c6208886b0d4230fa045c0f7026a033c097841301160ecc0b8806107ca378406580b1013e3cbc35686db076216e46fb41718766022c067841301ee04d403081710dca37820b8c08b0dca0ecc0678419082604bc01d80f7026a032c02a8df919d205c41218dd88767022c0678419082604bc07b80b1013e01541d984d9091200ec0658027003215642b384f909020f840c280cb07da1b7c37e81b502ba) (q (ReplayFast.packedGroup 6 0x203441d4c7f8b02081c2cd4c7d9ea631f42e341f783ee099263ec61104c931e60cd8174979316045e442bf850e0a2415f826498eb26b44d2c5fb134931c6134838889370f6c24d84bc98df180c2fe8aba98db180c2fe8afc876f01ec1db4c45828e3112635c0530b3131a60d08eea876f0edc01a4bc9803e00cc5e44c678196045a632c4c904e9318e7e886eb0c49318629184a5028e30dc623cc1f0a3530de2918c470a2e10d40a381ec972f30dc5cb8b7e98bf051428b4c578c52315c3114c5d81ba191a62ac415084231d2174c2e705d200d2175c2eb18a9316624f8c4698af11a42444c5585da00d2629c4670911239e02d88e698a311f42b141bb9cb20c0c1738034828705140dd817881f3050c07c81bb02e9313e33784a105da191a626c5270d05312e0818304989340c427f430d80ba0c3206ac0d501ae191a623c5230a29164e16d82d914c506f60de80b9010e164a622c4a50a2d310e04382849883128c21a4c3f876a102261ec3411ded0f5e1eb83d5166930ee2a386909873149c80b868a986f123c2488b768b0f195c2c34c3586963bda60dc66f183530ce2fe8b249863276c2fe8bb2985f183c86c86231f7618825f9c60113bf17e44ef458785b21a8c3b585870f760bcc2c786728f1b195c5f9453981361e3429c4c2d80c63dea615c34721f930a6297855e8f6f12343db4c25877e1032611c2bb0aae1a42610c3c70b3d307e2368434983b0f447574c1b86763b8260bc50717a714b434749d18cae27425e5c52d21b127562fe899493a33b9402349c79d6619da4dac9b50c0617ec4e349b596a617f44da49b997a62f2a01cc03913a217ec2fe89b8937726ec4ea4c158bd208442cf4c13974a123c5c34c118f72005c2fe8802981f15fc46a4c0d820a12f2605c0a50aad0a86150826097b30edc21a4b7197b22dc25afc66d045a15f42f085c693a327443018b5e980f122c3178c06937717f42fd89ba9813172c2e384730809301e76784bc980b194c32b8a9a98070f142cc47e98fd20be2600ca990bfe29ea4eacb650c0627525ffc60113592ff623e855c8df706c437d4bf98b0208142cd47138afa1c4a53bc5fb14ed2e5e2468b9697ef2e9c2ff8b5e97eb0f542544bf385b21ec476a4bf18992331a5f6d0a309612fae1f985d717d5296e2e88a5a97d719dc3e1879d0b552f962fc8be497d30b6432d86a294b70b4c3144a5794ae175452d49c5938a2fa43008b8a97d317f44e2c9c50bf2271a5f3c5e90c51264e52e85fd132507f60fe880d901a3a2a5f2c5fd135123ce2fc85fd11e526364c689919322180452a4be385a63e4a5f0c6630bda0cf619e8648931b17e42fe898c97bf197c3454bdd8bf623c25edc2d905e50f0e1e190e297b317ec2fe89c297ab17a43104bd38bfa17ec4c449d9856a270623b8628937b26f44ec86010bfe27024ecc9d90c062da25e7c60312b12f3631e851696e3277c3018b70937b17ec2fc85fd13792f2e4c8860314592f261f0859c978f012c0464bc58bda18a246fc2d911bd2efe2fd8af0977b17ec2fc8b5097770ad41404bb981da1d56852875490430b244104bb7963a2ebc2ff8b64963b17ec2fc8b6093e7221c4c0489191222c924a2c5fb0bf22daa47fc5fb0bf22be2475c5fb11fd1c2607690a50e11237e0fc82f291a7234c21a48d9886a235e1e283b711ab17a42cc46c18afa1b02469c46308de189a468c463086922e6334868e916328a42fd8a5491533b2c25748978bfe2d4a448c5ff15f9223e1648628911717fc5b848878bfe2562436c3d71d5d21ae413886794aa21662ff8a2c908b0ef42358434907b17e42fd8954904f17ec2fc8a28904308341404815891e12345c94811891e1332406c2d91e911ff633386468fe70d2c12446d386ba1b4a384c7090ced1fa676b86788fbb157c75886728fb706c43ebc36b20e91f5600b888a8fa3005c42c47b9802e221a3dbd0390e9109de13b86768f670b2414447af891e0b6c266c57b0ca613323b7c3c5076e16623b2c68f0cd227ca0fbc1f703d2166a3b1c2d91f323afa3afc157071503660cf80d902991d5633b85978f7a1cb43ba85968e3b3d2433c47138bc21662100c20109551c2e2f5869e8d2b0b1434a47098ebe1ef2383c4a1024a40ba380d04d071d1bee1c78f550ce91b1e24686c68dcb17e458e46d98c661a0a35cc48d0d711b5e77284b08dab40247608f468da70b1414446c781da1ae2360c5e10b351af63bc87c51dbd1ae632a8ee68d5f208474546a9832e02e2352c2cb0c4d1a8600b88288d3f08342cf4697841a166a34ac20d051118c607686308cf7005c3f34631840212c230fc01710e5186e0d8815e8c1717e458445cf8bd2166a2e6c19703ad16e62f4859e8b2f3b2c25545938a4e436a09ec29102790f0626e83c08ab7014c7ef44d180b6421a263c45d1fcd079632a81e4836f11dc0db408580860212262c4190da9130632690d2895b0a94841404180823fca240c4590f71109622a87b6882301743d943ef856241ba1f6c0bf0ea90f961b090c68767180c858439d8b5209b21c8c06f00e240221a4c47109ae3fda18ac1cd219d0c461bc86be861b1b24000800f20e50aee333868c84ff1914197427984d23bca136cfed0d29086e2a5904483f7013c08841e5891a13420dbc41704e105ce50d8b3b01da25120b3c1db0536) (ReplayFast.packedGroup 6 0x29c67683b2814f029c0be87df0fc201dc00d80290222148c03a817b06ca0eca3f8c34f110a22042eb88da8fc3006c01480a70fbe0444072834f10621f840fc82f90e621de43f887f90e26232c2eb887a8ff3006c01582191b6a36da3f8c8a501ca0f1c25847e1803600a405387df022236e484f47dfa1361f820bec131014f1f7c3f887f90766029c04e8d2303ae0d940be47f980f601dc2e8851f0a3215ac44783b282fb01d403b817c8fe30d3c2e887f1118e233443d85d7119615f434b880e8fe30d3c2ec887a8fc322542fd88cc8fbf1f7c466807500ee05d46dd87f08fbf01d403b81750ff21f7c3f08dbb106d1f7e03a807702ea22bc85087df11670b2447048afa136336467088af0bea22ca457cbb9069d1fe603a807702ea1fe46708cd9115e17d441b48af9b7636f484d834f177222ba6dec34f0bb222226ddccd90bea3382695ce8b1d763a12676c07500f2370a416c8310fc220b441b842719c301ec03a807719da34ac6e5815d19c11fe63fb85f90ff134ae03d807500ee33b46954db980ea01e47de4db5803600ac6da4db786ca42721d9cd310766201a442c34f0bb2174c4424db5859208626d9c3490e2536c6055802d0c1e3c8c2024dab914617ec47648518c7e190c2e242718ba21064138434fa1560b241a74839907221421a7cdab069d36be12588a1046136ae2e8910311da4304470c07500f242ba2c7ccb30b1e32fa1a7c34f11da17e4470451d893e1472177c03300620bba6d4c2091895369e1b08209050136962a58f829b47348c8554d9f83a613fa179c5131d3d078e0ed81e305e5088e0ed82228e43195c3908bda96732ce40768942986b074c61a4d9d8aa63f326cdc6150c4536662fd898497770dac742838904a62eea6cbc0870511365632683651fb5363e26b8d3699ab0d741bc83a0994b183c2ee8cd50c41198e23a8ca4867b198c19e45558cce155434742dd85ba0bd26bfcd7f1ec936361bb83790d7e0e9c0e78caa9a2719346894d8b8caa14bc75a4d298a3e149c0a64cdb8d020a120b8cd2902e2336a06bc0d301ae145a25ec5290979362619a8fc49a53057466d439d88ba0e72674c2ad04c9339e232840a99bb33740ad815719d1337666e815d1b8d21466738cc0904b2144076882499cf34d40ac8d2899b7339c0ab8cda82e3056c6e24085808609cc0b880849b0f00f403347258dfe1c92068c0d1022d36161af817a9b0307d41304d7f9e160ada6bec46317b135ee16f83549af300cc01882ef1ec535d62be85df0b3535ce23583bd081935c67fe83f71adf003c00a8ef08c1317f4304431380b2016c1894d6d86ba0b141404d6b86ba0d2c7a04d698a3e150428b430582160c124e1c1c506be30d2403c34f100e270a6b3c44d08fd0d3e1a785d121f90d1e1a3820f1f8e166a404c6430b35201e4038d6687770d141dd48078ba2201c40488429acf359c4df45cb8b0610042e54d678bae26ba1ddc20f17f23a642cd83010776014407d80349acb1e4c1c78d6393b2158a1bbc1bf06ee0e9a6b0c2d10bd2188a6afc35d2015357602983b69ab7152c62c4d59851e09b26aac1970295354e02b8eec9aa316dc74a4729857211fc3b887289a9f01e415480b89a9b11541d783f4872b0e543414d4b83263eb269dcd3b0e9104fe290813e9a932f4c2af4d4586be19347ed4d43a14e3d326a0c36917a534fe7a88e8e9a7b19545f74d3b8e763472690c0ed1d7d347e2918eb89a3b0b6c1aa44cf891a133a68dc4131ce1346616282469a2f199c031805f1a2b127c68a487d802e21f268ac54b09d10cbe030805f0c8618ec19746a385b61a8a689c5210d05343e16f836b061d342e16586229a0f02341444cff855a33ee0fa82648d2b0d7434a4c4b86c6312a61ec35b187931162918c4499f3016c87d4cf580b23c4a633c18518cd33c620e803f00cd33ae38886b31f1e001411040139e2e105c75287ab0026000c839427580de09d2380c7011e99328628f8ca099bf0d848244cd783f2094c1414a9f8c3a1a420e0c4fd03822a7a66ad0d90c1e1cdc2ee8fbb0c45210e6178736838307042b384f909e62a045368a8910861ef43ba8c05983a29ea534c0ed1e9914961b08682838307045348f23151214942ba854109f213f45488a81153e29b42488655180a3b52292ca691e462a2428f8a91092214945408a6d180a1ef427e856510862a7a666c05107c129a653484fd153d29a65348fc1151213e45408a6d091a30143de860f1dbe2a6a602c77509520f4453d4bc58a9215d2534c1c10d1215d42928a6d09fa13cc5408a7b153e2a241e88eaf0ef21f14421cedf21b22a6a420c0c31e6907062b481c10356210c420868b0d1e3f3486c82b306d2066c25681cb017229a40618c05178a2a7a602cc05201d072e0ea8ca28383072c32f8a9f03a629a432881ab04ee0ad40e086910ad6189a0e0c843108207040e88caa8397197c54f81d314d2199454d81ab06d2072c76f8a6c9957184c8094ca98c2a1a42652c2a720fd328e1be837b017132862a08574993f01dc03d851a86670cb411a8332993b18f431f80e2993315fc1ed8598992b167c2cd857f07c1324e1ee8c14991f05d482b813698eb31b463a4c8d865608cc2cd8c8b8c8618ec196424d826a0932643c5bf0c8d32161af81cd1fe100e63de80391369320e33685ca9903))) (q (ReplayFast.packedGroup 6 0xf41838f8f0d5a1b6c70b8cbb063632b47988e149c2f06940d08e119c2232b2709c1a9033a384a466c45d08be116466088cd198d37f626483fa85330a646fe4e15995e065c709ce0f196137f65e88cbd053e383c6588197033a32bc663845f1bf937ce7058cb88b1f225466442998352331c22f81a1195e01bc0c080b517a2163c14982991be538467498cae9aff2f4465e83870522131c6598d7f04ce09a433e8cb69c1f2f4465e8e0b19721f0439184c71e7238367b28cb29c1708e465d4dfd80de06046fe8f608b1f31947058cc0853302d405080b3015a2f4414c829f052632dc65e8cb903de43240d281a1035232c46568caf20ca331c1198cb3007a3e3c79886ad0d6a0c1c36d87a104621eac1d885a1097e33047fb8cbf0b1e107c2ed4e0b80de09d47b084bf007e38267fb8cbe9c0f015c14e85a51c0b3bc43ecc799000a1f62303c063014e02e483482af054a32dc65a860719712fc614e844b0c1913860f78cb703ce32cc01580251c0a17042708bf11981381625f80331c0a37746604e0588e610320f8c29919960a3465c84e103e137fe20c80990516018405383af1bfe1684358823100da32dc0178cb3051a00f465c80670d5a1d4c1fa84bf1c0232b426481f11d42331a700c1a5024d37fe7418dfd807a37626fdc291053e32e466580c508d23e1a6fbc115030a04d46584df5867632ea6f9ccc91bdf08ec65c4de99972379e1228cba8dc3107c198c407076a32fa113cccb08a6168414580b7097e0cc465680590322004465a82a9196e3df484840118322016418586e11e5a3cdc3878011044d1b86005800d0dc110061578ccf19690cc620083309bcb01c40f08f9e9a8f135c6634187830a061c40dccad064632f2270cbd10b8233042d98cc9007a106403386ad0d6a13843938cb90b7f0a3419644e1818a3314270844f08a633042e08cca89c3030465880c5198a028401e85a100e22f042708cc11a8e12fc40d8297053232f466585bb0b7e30946568ddd8992361e3448cc698bb15640dc4c258646049c06d8c5c9037015c3e48799195a060c0c38caf197a0c8c82b44e1818232c40628cc5014a00f402b80710b8216dc6658cc9053210843e4879900ce32b40c48ddd0b4207e435686b51e0e1e841928cb50b6e332421085db1fee163a192c1dd052a08820f9cefb00cd07c65e8803d018232c40628cc5014606146f28cb503e2113422784e1198633041188d73060e12fc8738f8e83e32f440628cc5018232c46f28cb5030a00f403880a501462f040f98cc103e208c41838f8f0f921ab414b86db197a046c18f8325097e30920f9c0c119622f440c2807100ae03146628417002613246c38cc70d5a3ce43cc8dc90532378c65e41f197a2031466280c11962379465a81f103e600cc0528bc110361032270cbc1089a113c2288cc31982331c2708d729bcb01c40c282950f92108c2288453197a331c6f1c6891995378614682691ede35fa6d3c4bf0992369a6dbc189196236dc5e84ddd89ce331a6edc4511d35376665d82351965375600882209ba3105c2b38cc49b9705540a54dc980e20a5c7964dc7812e113c226845108a633046618cc7199601ec6b9866311b632e26e1c28f052a32e47c58cb69b833d8c82e4dbf80c22f047b28f8f196600dc0f3803f006a3d8c65f4dbd99760c6c6564dbb864632d26dbcd93007a019c356875308fe332c23a846f198e330c6a684c91b6b04ac6564db381762f446c98d869b6300f47414da7824e32b25f8cea117e1364e20b8bd09acf0ab4237843500660992196c26905710486090832c9a4b0c6465d4ced9a6e330245fc071117d338665b8cd9a0a632ba669c2250f9e3c1c00087d8999f2f44648c29d082e0e7262fcd7d197d2f5630c8cc88c0f169445687150e8a181c2fb88451985181e2d2828f0c0d277e147805b1de23c840ec81e104ce097c65b49db877a10d2470ccc50b420a3c46e80a7056a01a4227845308a233046658cc700c6236c65880c71d4232f442a8cad09ce34da46ec001001a3f5a46dc5a100c617042d88cb519920a3c05386111f3633145e88421118e23366c78cc2918f01cc2268068915f1ab47b347a583021a2465e818d032232bc656851302a51e7e4478cac8c130a4c45782b90b46113c3cf87a50c111e7e14988af0572168c20a879f0c02176a457c5a30526113c38f87510c1911fe65c8293082e0e7465a847f098f08d465d447f997222bc66484170526113c659803d00ce1ab435b87510ee2131c2fd847e915f0a4c20b839d196a225611e8cba911f04b465d48898b520eb422e83fc910b40a468e488186ca097a43dc365010e05fa365c0b919561b2c7e6485385a60942419c2c91b4d05c60b88d249037137426a864689c313842728ee8903301b4128426f903209bc1348cd29033333c1358d92901f2c2c49e80ed142520164ef89da8fe3148c62f471b8e361fc23fcc45f0f311fc621d8d66850f36d414346c38d8611fa3f0c29920d51f7e20b840f19211816302847717a90d3e0d88edc82fb15f430786651b621712053c0a711660d3c2e8817d0bae206c1d9c57d0c1e43643328db30b8905f640285fd1111029e1a780a70bb217e444440a7814e01d403c83b3106605f4164909d05060d940fc87f710a604ec78183690e6e1fc21d9cced02fb20642fe88dc814f) (q (ReplayFast.packedGroup 6 0x331c66282b110823e7411880b904f62f4208ec139111e045c13a8895023909d613a888f195a062c03781171982016406e85b319920ca435687990b8b116c6c3458f9bfa361a13ac2750b1d0af64478cad00de062c06480dd19e909d609c81171982223c01180290026174408e82b104ea112c22780b9198a02ec0628cb11afe32e213ac5a1111e32b40c5806f022e330406e8f2b17a1047664e88510b8a19040714117911e32b402c8117178209d408e8cb5057a32bc0c580dd00de170466585a10d990af606f80e10b7904764478cad006204740c98cc708e23eba08ec88f195a04741858cbd01ba09d42d08117108a0c1c0098cbb057a3efc65c42bd81ba045c13a85a1117e32dc4478cad023a0c2c65e830713be0af4037838519b10af64ef82bd001a1ffc3914845855622fc65b411797a2025c22582750b42223c65680dd019200c420284bf022e3a946758cb50b82233466547f986161f063448cbc84eb00c413a8406894300fc38d8eab1985117e06e86b1196e01c46a94275911e32b406e80c9089611c42358cc71986064c0398757006212fc204411d823a11c4663888f195a112c0c980c901ba11ac661807319e904765e88031080a128425f8407111e32b406484d7198e064c08e8ea50b42223c65680dd178233ac65a85bd0b82037c6658caf08be09d23dacd5119911c7e0338005043d1ba67058cb48c2f1ba438781e10b870c2c10f4183995e060c0958cb08b7b16f42e1864689c708dc659432997a210647b3423b998208c411985a1047632cc5e88db11991037627180dd19960a4c6f9426984d2047206ec4e305160324017871f08d211cc23a846f198a33046638cc30c2e08c41838d9301ba32b42648d4b04d33a9c6a640dd805e138c145861704622f0406e8329064632f467f82688c2f185c38fc28b004600a401780130172099465b828d05a632e22ddc5bb190d19f625f8ff71981138e65a8295196e0a2c017826489c30a74665801308d2370a192c5a5053a088438a874517e107a62d0802f00262f040f48cad024e138c33581f503d63ba465b8cb3196a2f4438f832483d316840f48229196907a627081d9053a19f40388cb703d232cc5e882210e3f3c1c3568f648cfb0a7422981d91de113860158025032606140c88cc7196232f423884ac8763016402d8dbb19590a7e229845d08b233146608cc300f61eb213dccb1030a0c1c04e8cb90026031c65d8319197a37ec1c383750e823ce411a8e0c80cb0614064800320ca372c0324269852e32da120c19100b21ab4005879905360a446f98cb4834f16842e087a71981069601e819d846632ca0ccc453053e3cb20cbc483198d03de1538f3480d301c47d0401397a201a41208cc5002633041348cb5016a10742108cbf19923a547fb83490b4216c425f84df198e332c65680f7053a004413a8cbd034232ba034c241198a01a42288cc709c22f42034cbd100d232c41208cc509c2331c7b386b70ee2120a034c19904d232d40c0819703362f446578cbd00de0a6c034419997a216840098cc1030202d40ce840707ce0ed46618cbf00e606620cec269196a0a6c10e8cbd108a385a0ccc03f1aa5004e1208cc5002632b40cc8cb1033e32bc037818104d232d402d81a5197a0a6c0d38cc717a2105c6ed4013848233142278269196a060400984c9198e06a40d18cbd195e419414d830b00de33d2009c241198a0674658844f00262f420cec241198a113c1348cb5032e06740cd8caf198e32f426487b4848309045e840f788b603dc660424184d232d402d818104f6332433e8cbd033606940d081a9196232b46579065198e01bc1208cc101ee0ec475287ab197612fc122812f197232fc1478537807e3c321d8c27b199219f465e81a9198e06841208cc101ee32bc0378269196a016c0c086b31eca32cc1d8809a81ef117c22b8ccb01ee330a1d8c269196a0a3c29b42418cfa32f40d08caf00de06a466381a5195a419413d8cc904d232d40c0845b09920ec44738ea519721acc7b282408cfb09ec664867d1bd103de1de80f68cfb19f465681991962067c657806f034e331c13d8cc904d232d414d805b030218643e08ccb0ff21c7a120c241196519f61348cb50302108a29bc241197109ee29b8269196a060433e8cc10b4e10646b8829b197a09ec422cefd1ecd19f64228cc300e609a465a84e1198e14dc0c08e07199619f47a28f651f1e32fc65980051d2e16847788f9f052a32e4373c263196d19f61348cb500b606043569089051e187465c4537816a1384663845b08ae33044ed8cc289c309a465a8181034e06a465683ef884632f214cc3e7198509a66f980b3197608d45e88cb31c361ad439383ef197a09a46568199196209e47798cb704ce19f2134ccbb07de32f41488bd11c361ad43938e13198e3ce402b8e15046a32cc70f86e70db60a647078ccb1962065c29b9065056e0ec41348cc11d1a32da1f7ce1f0db638540c081a5034209ec656906519820a6408b8ccb09c20fba29bc1810332065c0cd8e11195a32bc8328cbd06e20dac08b806f028214dc796427b830206940d081a9195a419413d8cc69c3f1ab45e88e1b9c36332470ec2371c19386e70a80b501663d147b38f65197e10646598cc100da17047fb8ccb09be0a646564e15898e38546594e118332065c7084e1597a2) (ReplayFast.packedGroup 6 0x416c27140e1802601846a78cb70d5a1d4405380b90562332c22c87e081bb031407b402b97a200ac3e0809700c203262118cb4805700ac00980c9054e3e72015c0290056006c016807b014e330c6648455198216c437640c999622f4465c80dd196a1a245e880c91afd037642a87c081930ac41598cb510aa32f2014c031022e330408e8caf0052112c22d845504ea331a014c88f195a037406480230052004c13d8cc70226051c0708ccb0a0611d405c823b01761364658423b822e33046c98bd104760bce3ae86b71ecd08ee08b8cc11b260384665827b198e2f444478cad01ba016408981470a061b246a687a51985038608b8cc101c232d42d4827b198e051c089888f195a03740118029028206146588f9b17a2324466241478226038465a81171982223c65680dd028e08ec66585a9002232f41558cb7080222b466287150eba42344448cc3086632fa11dc11301c232d44478cad01ba032415982ad197a32dc0c8830b1f2d051e08980e1196a09ec663811d195e223c65680dd0192144c6618073028e332c1598cbd03223e020a3c11d195e09ec66385131986140408980e1196a045c660888f195a03742d48011085e32f42fb82ab196d044e08b8cc1111e32b425f80e1196a09ec663811d195e03240118029047606140c88113196232f42b4868917a20bcc6658cc30b520ebc0a38f9b198a1e9c3ac8ea51bee32ea0a3c569014602dc74f837b028e173211dc439111e32b411d8307061a32f408b8cc100b203747968f39084a038465a811d195e223c656805901ba00bc45f8ef1196e076c12f90531966098c13383851dde32e2212c3f31ece2f4211dc88f195a0374064823b0a0633d2186c1171982223c65680e1196a016406e830b0476140c7968f390e1e0c341f983298e3e2f42186c0dd01c21f3c65a423b84f6331c08e8caf006202dc11d807304eb10b4661423b81c232d44478cad00b20374796870f0476332c1568ea3196d08ee08b8cc101ba16a411240e184f6331c07082a9196e0ac4665807101ba0a8c65c888f195a01641578cbd03221b3c3b482750f321be405b80c9002608ec65883870eae064425f8c5d0aad09d608e8caf022e33042808513084a330a11dc0e1055232dc03880dd111e32b402c82af197a064436787690562332c05b827b198e04746578117198208ec25f856905e63a7c6618501084908ee070888f195a0abc65e8191055232dc038827481c309ec663811d195e038406f888f195a0374064802f178208ec1868ccb0b76140c11883071e6e06443e0430d861a2f4408b8cc11c1611fa11dcbd1022e33044478cad097e0c3413d8cc7023a32bc06e80c9005e10e41948185032232c465e856905e6330c344827b198e047465780e101be00bc5e086870c8e08ec6fa82308477332c08b8cc1061a00bc2d78cc91a4a182411d8cb885e711b4179443984f6331c08e8caf006201cc661846d085b144c21c432980b233d43678f61060e1d7400382310b421e9a186c27b198e047465781171982223c656805901ba00c40118029002633147cd8467196206145e8830d097e159c2ab8513198601cc3cc8f610d5a00fc01e8329197e32cc2ad8cc8861b09ec663811d195e045c660888f195a03740648757061a01cc2098cc3197e144c219427b823a32bc296842d08be0c1c017827b196a0abc1188bc101c2037c2dd90d688bf09ec65a888f195a064c08b8cc1099203740648f3700e23d4c65b442d997a045c66080c9111e32b42168d4b0dbe09ec65a81930992016406e8f371b9232dc1548502885b09ec65a888f195a064c08b8cc1099203741838cbb046a14f45e88cb3007a019c35b845f1aa61d742d0842c8a7b08f4664841917a1140e017807104ca32da13ac0dd04e90af62d4814084f7223c6568193022e330426480dd005e05042d48ccb04f601c46748cb684f7223c65680dd0326045c66084c904eb03243ab41419ffa35bc1fe411d828209d4665811d196a223c656818b00de045c66080dd0192008c0148013054e09ec05c80c5198a113c6328cf50ff2331a13dc2751996223c656818b00de045c660805901ba112c237847508d21b3c6618cc7198a1d7413d414184ea332c4478cad031601bc08b8cc100b2037415e86cf0eba0504237847508d2330c6638cc504f70ebc2648d9307e905064478cad031603740378059057a1b3c3c8811d196a05041858cbd04ea332c3448cc7022e33044478cad0992062c018853d0a02140c13d42bd911e32b408e8cb502820c2c65e82751996045c2e28cc0828332e40a0811d196a045c660888f195a008c0148013057a112c22780b901762f443d48cb0857b32e415e8cbd04ea332c4478cad031601bc08b8cc101ba03246ee8f36857b050408e8cb5057a045c660888f195a008c01480130896113c05c80bb17a22154658414184ea332c08e8cb5111e32b40c58117198203740648031016e0acc1568cbd196e0c2c1a88617057a050422a850104f710e46614275822e330422e811d196a223c656818b00de016406e8f4f1dea01543ec8bd0823b047413a888f195a062c03781171982037413d8ccb197608f46648bd10b463caa13dc06f111e32b40c580dd00b2047413a809b1d4a032401782b104620c1c08a4275822e33044478cad004600a401780130896117422d844f1996))))) (q (q (q (ReplayFast.packedGroup 6 0x330400a834909ae32fc02e8cc50056236c83d405d97a200fc04b8007198200540348cb5089a10740338cc30d5a08ec6b94007800e025c447806a800f00a4009800700ba0c1c0708cad024e136c095831b198d03860038185022d01760348cb500ba33140708bd1002a0a3c11287150e8a09b45ea860d1995001e0348cb500ba33140708015051e2f44014801300d6001c25f8127060e334a070c5a901c1001e035805f01ee115422d8cc3000e331a07bc05d198a00540348cb5051e050415e80e18b4e2f54665400780ba33142338bd100263c6c0038dd10911001e02e8cc5002a01a465a828f17a20e746658bd5055a169c65b88ad0e2a3c1c3ae86ad07f2001c033406b80ba331400a8069196a0a3c5e88cad197601ac2d080e119962f54136845b198e04d401540e180d616845e8801500d232d4656805d198a0a3c009839d08ba0af400b88bf099232dc663846720d21cda035c01500d232d41478bd100ae01ac66585a908ba2264702406b995a0174662801500d232d45e88bd508d2169c20c88991ab21f2c663802b0ad6122202ec3e9002a01a465a828f17a2004c648805d082e113c66580e1196e01e415680b900be32b407b87d300d503de0c8811d197903860348cb517a200546488ccb07d201740708cbd056603dc08e8cad1f8601dc0c1411d856600a40098bc10316064c0c28caf198e32c403b80b909861a0c0b5850d029903de0348cb500e2113c5e88417002a0a3c035c05700d503860348cb500e2113c5e88417002a0a3c02b806b015306443cf4069802a0ad45e880690562332c0708cc5015211fc66040a9912a01a400a80e1198a0aa465b8bd11992108407b822b19660f9c05440f7807a019c35a87270b7d038603482a9196e0ac4665801517a2225466484c719663c742df85f70e46330c79c8d7d1e8a32fa054c1e717a201a41548cb70562332c05b80a900c200a466185f701c23d1465f8053006a0ed466084190b4608ac5a5406980c2004c0348cc51e36330c08e80f7198104760348cc500c2004c23280b9005a029c66485b71fa103de0348cc500c2005400980f7198e119c6a780b9196e029c5ea8ccb0bee029c6648cb71e3a138a07bc069198a00545e880f7083233245ea8ccb07620a4c5e880571ff21ab470e40f788aa01cc0348cc500c200545e8811d19922f54665829301ee354c01e84e281ef2f440ca8cbd01ee22ba08ec01517a2004c05380b908d2332c2d1829307621f32034c061002a0ad45e88013112a33240538421017207a41868cc10c12332c034847508de08c46638cc3060e09ec6de84c904d23534001875d0d6e04720f4cbd119920054014801303da33042e0847108d6100c6658cc7198608b4114812703d209d20f6c5a117a2108400a8609199611bc66182f31eed07a60c98cac802b005465c411d882e019a00ac0150239066620e871a81bb018c05c802d080d00563748015014e004c2d285a7199633041538c2c802b2f4406e805f00c2018c6568cb5198210640cc81e9107e0c2c65e8cbb047e32cc0ed803d00ce1ab43a98f07002a088466580990b1d07a606e8bd100c6330420c8061196a0c1c0f48cb3047e32ea0f4c223007a07ca0ccc0dd0332018c03085d10b921a2486c419997a2018465a805f195a202c65e40dd81ba332c05385d117a2004c1948199196a17241928f89017232dc1528071115a32f43878f070d5a3d9c5e8841f197e0d2446684d1198d066619480dd1996029c0098f870332330411983311965066615180a70052004c3d6847108d60ffc6628cc71986066401b81ed045e07a20ccc07317a20a8c05380130f5a331421080571782019c38d86b50d6e3ce465f87a10ee2176c241858519620f7c25985bd025632b40c98199197a0e6c18f838286530ca4374433197a2106401e844b0052004c741806719861ab42368753198e0fec6fe8dbd1b4d0ca606e8ccb17a2004c14e83251f1232dc4568f070d5a0ca4660845d04d90ca65e886e117a2019c01f8330864b0c940f08cb704c6076c659426d883209b206ec0a717a2004c06e82a7198a02e4239846f1982330c7bb875b1dea3a0c01e8cb3046632d445686e680bb330465a828f00ba112c0148013199e332c23784751986331c03983af1b260ec47a787991e5a3bd43568f2907ea369c1838328876306240c98db519610c6e0c48cb080d30ad46658475198e017422581e703de32cc65b828d1b6e01a2186ccb908e611ac6658cc3061a079c0f78cb31eb232da186c46b198611c46638473199600a4118827b17a209d6210827484f7064c0ca881a84eb015c039829308961b146a99077006e0ed40f641878692061c26b8cbf1ae600fc38d8cc2830f108466485b720a901960c381ab060e32e401480131a4a32f41c3827519760c6c18e8317195a36fc032909484eb32f465b8077195e0d44423805586760e9a00acf070ea6015400a9058847711dc14780570b42231c46e8cc30f3223842298cc90b62332a0a3d085195d04766f38cc8822f32c4089c135197503de38b811301ee32da089c4591bde07bc03c807300520ad408982370d620c8c1d88cad0f32062c657908504be22041444113855e01843a9807300262f042d085b70b5e16d4660805d075e0ff43cc83f7097e30946568411030a331c6588d931f36331207bc5f71bde) (q (ReplayFast.packedGroup 6 0x2f442288453198e332c2e081868017223c6568007089e117422d8cc501760016665802b198d00064478cad00160474005888f195a064c663800d000a32d40008011002a0c7c01b8cc1000e02ec5e8847f1bc500de00380bb111e32b40c98cc7031632bc5e88bc1030e14442de4015800e002c4478cad031632bc0068005196a00040088cb901462f440148013002a32dc6f08dd8802b42140e49052801700340028cb50002223c6568bd100ae3c3401b8003007e00f467a8cbf19660c1c02e4001911e32b400380a317a200a40098bc100e201cc03780930002002c65b8cc3195e3e3c0f790850d5a097c77586db0a1e045443d83951f490016006888f195a2f44014806b1966001435986ff197600541c28399196206140d987c902aa01bc0a3401597a2004c0358cb303b6001c051800d000a1ab4783821f060e005465c8de1196e08844478cad00ce414c67c818b195d01ae00a8cb901520e140bb800597a23e3c0358001000902a6006888f195a001c5e88067000a064c0c28cc7196202ec03586ad1e0e02a46608c911bc502a6003888f195a061465880bb0326331c0c58caf014a027c04e8bd100522f0428880a90182128465f40c180a60ed401a81d903d6088427285a11f5102a6003888f195a061465880bb0326331c5e8841d069232fa035c007111e32b40c28cb10176064c6638bd119e23d9c65f8d9306923302002c0151972223c6568007014a2f4402b87991e5a3c3447386ad0e1e001425f8f6704420fcc2d0840b1981019e4478cad17a201c40378093196e32bc1f88efe802b00344478cad000e2f440608cb1030a3bfc65d8307072e0044038806f19c100464478cad000e03046588185018a33140528bd100ae1e6478686ad000600fc7b38757197e105c33e400d911e32b45e88cbd032203246f98bd1111e32b465e8191019200444478cad197a06445e88057001a1e64356800f197e005401b803d196601760f380070146027c04e8bd1005208c42d08035076e0ed4661823719821f346644015911e32b465e819117a2015c0068f0c801f2f4401f8014801b32f44478cad000200340078cb3002a1ab478385c3098e32d200acf8f17a1003e0398cc30016223c6568cbd000e0054658800f196a0c2c0b387111e0e3a9435690e11b6612fc676400f800e32f40088015196202ec0618bd100e232dc0078001056a1ac465d823d1992108403386ad0ea6069c312401597a201bc65780010052004c6e58fe28023223c6568cbd0322001c04f8bd100520c1c0088cb5002a01c4039800b196e330c0f7805d197e357465981151dfa3d9202ec01500160004183888f195a06440038bd100ba32e40628cc5083a4254033405d802a01bc6578071196e002c183888f195a001c5e880290026017405d8cb1070e372c7ab405d80ba1ad439380698572099c067405d99e22f4200ac307111e32b40c88bd100ae1e6479686ad0df21b7c02e801519e232fa02ec88f195a064400380290026331405d80c5196232e47498387195e372c0d94015911e32b40c88bd100ae001c3cc86ad014a027c04e8029178211dc70580c719760c5c18e8015196600f46d98d53198210843da401583ce3702008c88f195a32f40c8842317a1001e0038cc100ba004423883b1198d00460038cc1002a01a465a805d002232b40c88cbd0026062c657807700c6064c6638ea11996181c6649069196e0a3c05486b50e4e0cb465d8243196500460358011198a001c660801500d232d41478bd10052004c093830701521ab4783821f044a00142d08d731f52330c0cc8cbe815301ac0088cc5000e33045e88cf11c1101ae02e8007198201ac65681931a8d01ae00384df198101760088cc500ba001c660801500d232d41478bd100d632fc01f841d1aa6237403985a1053101ae0038cc1076a01ac65b8079002233140038cc100c6005400980a9080e41a405c8405197a0ab411340a9800e33042358cc300e602a420485a101c102a600a8069196a0a3c5e8805700ba001c660846b198601cc7908267016e01ac65b8bc109aa13746c0406b8022331402e8007198200540348cb5051e2f4402b8071117e424479685a10f1e3ce46788cbf076a0f9c3758cc320d6332a008c05d000e3304031801500d232d41478bd100ae004c232801117aa029c05c82ad196e01c40358f2d117e3ce42d08f451d2e32fa035c011000e3304031846500262f5405380b9056602a465e4011800e33045e881170b423a5c65f803f0ece001c6608465022e168420383ab19ce00446618ccb0026018c07b806b20d232dc0148bc1090214047d8812b198e06240c78cb1195e15c40b4814c8257139c2b5884c823b061465841178022330c665800719821194009806301ee01ac8348cb70bee01a465a805d002a0a3c34d40f78022330c03980e1002a01a465a828f0022330c0398bd100ae01740038cc10b423a5c29b8cbe81c3017400a8069196a0a3c5e880571c0901ae65e8191032a32b466387371f6d00460038cc107ce16840348007198200540358cbd00ba32d41478d37097e004426f8cac80d7001c66083bd08ca0174031801500d232d40099069196e3ecc1f385a11bca137c6c78cad0326331a02ec0071982018c00988cd19960174663845108ae33146618f1b0c220f9a02ec8cd1996223c6568097000e) (ReplayFast.packedGroup 6 0x37c0a840fd81fa042401a41838186060a0f6c5dd076505f62ee817c83d310543ef4197805e065a0c5c18b0e6d04f60c6813c815318d4054400b86c2002a0f3c3451b51076e19b8cd483b319ac2e541bf86720dda0cfc6671b39054e0cf8152837717ac1a341b3817e3fd20d2c65517d5065e00e8c6083170e7c61741438a46050a070c819049d013e0278ec881a3062c068405b80b6065c070821d1e19065e3ae86b71f1d06560df83a6831f18f413f40c7a21a394a054c63b0c86031a014c18f0ba200a48778a5d0152293c0d28a11032a28f432a8e8f0f8a1e5c6b18276832b43bc52e80a9149e063c2e88029106a20dc0cb852d0abe1e543df86770ca606520cbc0a9149e199c0d28a1121de29740c785d1005243643478a5906d2194c33b87c50f8e1e5c3a7856313b20e320c7d0ef14ba063c51e86550152293c01481a514221f742968a0521be0694508836906d61d920c7d0ef14ba065c1b48029034a063a0cbc667005243bc52e80a9149e1cdc3478a590a5a194c3ee402990ce02a452781a5142206ec51b81b11216041450f8029147a43bc52e8835106e329452c81b30f861eec3b0877d032e076425e83c71cfe28b20ecc0a9149e122c24c8ed10a5e291a0ddc029015243bc265402983761dd40d28a110152293c0d8890b09de28dc0ec8a1f0052291c02383d11459076641a8837194906ee41a88370f7a06cc6528a58836743bc52e86530ced06a608f8136834f1ef439d8d7a834b216452a8d61106e20d442c8a55194a29640d28a3d143e41ec1f990bb14ba175c2f4834b1cad06963098837106a045c42c8a5505aa2f9c05f8695137106762a78fcc83331984450823521d5065e41a88370ba2175c0cac84314b106460e390ce831f437c508418786d222e20c2c36b1af6055c83a418388d20012054c0a921b229645168a1f09fa13cc27c8a5d147a28dc35e8c1c8153159c05486210c4e17a41648990815302a452e852d106a20dc2a085450a92183c6558a47147a29642488a5b03061eec3be8ed1143d02a62788835106e02a451e84f7146e123450f852d14b23b443bf8775183a28b20c1c545203228f20bdc35d074105de076815e82d717e45ff41679fba14620a6c54d0fe1051e6748282828317a434b413580e21c62089c11304de3342097c2db05ed04ae2fc89b2823b073c08e412785be1ec208ec2cf0751045e6518555195504560a5815103461452089c07d04de36441398da081ef09cc1358e0281c3116c26483fc819f3e34347404982f601240bc40c9a04208542ce40c7877e1022009c2150d02004c060d03b060502ee2a187f08153178c4214099868a312a04bc1a90e6d02561e284368127082c3d940738582366a037c2cb0c5101a61ad903280af01a43298ba300ae195c5468b5f174201a42ff8b5c80d3195402b8f2300d228ec32b8a850ca62e5402e8b5f172618044e5406980ae3c8c32a8657150a19443468653172a2d7c5c9868b0a9222dc45a854706fe02e40e8833b00d2039409b81530aca13e45b980ed0c0225a44e5806b86ca05e2034c6570caa015c7918a85067619443468379161a194c5ca822d06d218b417a872d0e920e2415a85e5049d019e7218e2706a2375a032c361206901761b082091b11015e30780570ca62e8c3298657151e19545ca8545219a2c5c5688fc107020da42758b7b1192232c31686510c5630e44b886790f7a1f1c39d87750e9e0d543af84aa80af195432986570ba2029c30786150c262a3c5d188c9172a2eac7e083810172121c2fe89cf059a18a201ec07b08da41f201bc681074500ae2f483ba8053148c333821b0a963694347814521a23de200ac0ed1db612c2009c3db07ba12ec0dd40118c9e1492007c5f915b100362948c0c8017084c0878302800f0834360400585664202001c1a118f100060008005196a000c65e82911be5000e0028cb51c16002c1838005196a2f4408980010132001c65c80c705260a340018ccb196e33045ea86b11bfe16846618fef18bd002e0028cb5111e32b45e881130002001c0148013001a32e40638293051a0a440018ccb196e32f46608bd503de10647b3800b0d5a3dc4657400d800a32d4000888f195a001c0068cb703e20672006c00d197a001465a888f195a2f4408980070052004c0f7800b195e0694798400d800a32d44478cad17a2000404c8095034a3e3c35682411039002e842825f1dd6148c43d40059976000414d8cbd053a332c003809f09c233141478cb917a2044c658800519663d9435b8771048a33242108689032d0016000828f047e32e2001c001052232f41468cb70526332c1478cb51a4a3a32000c007013e00040058cc1000602ec6e384511a8d000e000800d000e031c0028cc31962002c660888f195a2f440088cb500061ab436d8f071a6e0f9c25f85a11baa1eaa002c88f195a116422b8004800732c40088cb5111e32b45e8800d000e031c000800b19823e3c0078003197e3a5c09785a1097e33ac75287aa802337645e8800d1972004400380a300263d9435a8727002a32dc13c8de11979005635a8727001a01a465c400d8002025c4478cad000e028c5e88013018a0a7c6628ccb08a200346638cb50d120fba008c001012e223c6568bd1060e004477f8cb48023001c5e8800d198a02ec0628cb11ea60192006c00b1982))) (q (ReplayFast.packedGroup 6 0x99c32987b10aee077c2ce87f50d26058638281fe82830d944ab40f386ca0d840b9859d129215f42668946819b0d9433d84ef00e20d842e880a700fa062c4a386530ba619dc0b987bd028215dc3d8407d8bb2175c05385d106ca062c48b897f0246050419d820d0592322c4298623070232aa020c4ef06ca187c03e87ef128201042ec85d712c232944b14041808219e43e3874f0f8a1e5c3de873b01ea0b6c38e80450f76086c1b284ef00e201f4489866f0fda25043f5895d04ce06240d7816106d234741a98389019a077414680f30da21c5c3498799047610a4298847b07d611820b0c66f06ca1a3c2968bfd129901f6020821b09de01c40d8807d14fa2cdc3378161031319e486f87c506d21e5c6a44161914a17442eb818b16f501f607a80410362039c07584ef00e2099c09d829b06d20db41b7807d02c229ac43a88710cde1a3c296826d05460e3c14e900482c317440d8813b05360db42ec81611e8e1cc439686f50f2e1d248028c510d760e3a0b0c1b102760a6c1b682db02c219dc31581890e9235920c4c73b0f0a0d6414f850a82c306c416d87bd0f8a1f1c378873b0f2e1d3c802835918a20e3c0ee808480fb06c416d86790e3a1ef43e381f90de21cec3a7900506b20e3c03e8242808313bc07a84f304360d94020816116f204ec4af416189e613bc1b28b39043603d416d80ed12de123c0b086790f7a1dd4023871d078e07e42c889770b3a25ec2be84cd12f105862ec85d712ee001c4bc404189e613bc1b28b39043603d403884bf00820da40b080ed122a25bc337848f0d1e14b428387870e5e1efc7a386791dbe07e42e882130525058607a84bf043613cc07284ef06ca2ce4020836d06d201c44af8a7f01d6039c33786bf02c206ac091833b026d01061338f031a3a0a6c39e873f0f7e1bd43c486790cee3b7c2c6862b00ae141c285818908ae14ec3c587911e4a1c0c02081b5201a2e0c0038b8082c3099c10d84f306ca2de445388ab12be04ec347852d05460b6c0b0807d04a60e3c3a4872d0e761e1412d4253856a1a3c296836509e6257c10d8b79027619fc12990090daa1cfc0fc87890506141c156848b19f5094e15a8253050607e47a3872b0f0614242fa8b8485470b6c37986ef0e5e1e0c799825b9e8e141c2848359092a17d40ee825a853f17d4788429d856a14b41b2894104362cdc09d82db00fa0a742b087930e5a1cec7a38cd706b10a762248b2a84db06c43a4874d0de21e143cb90050a1209b42b0429b9a760e2a149c2930bb21cdc4a342938e6e25fa137cd4121bd08a6337868e842722844bc40f589de0d741b0836501ea086c279807104de19bc10989ff11f227f44fd81b1091e08a41e384a90ef61dd43a787931d8e14b412fc8e30d1d08a61b083650ce2097c1b08365042627ec10d89fd091e23e427989ff06ba03d44fb8bf50ef21dd43e287931dbe3b1c5e58a02842708a410d836501da248c24787e50fc60d84338891d05261de43e286791dbe17644948ca504250a4e1b2836109522fd41e3825f8446084a114c36512420d741b080f509e62afc0d8807104de048c3388aab0452175c2ec8ac3000e084a114c365067619c41b090df06d208a464585f90282084a038c29306ba0d841b2807101ea13cc14d80ed04be27fa14dc4a704360d943388361124623e44e8848f101a0f1c2c8878d03f2084c14cc5770b390a4e1b28071052613bc490429386ba0d841b2807101ea13cc2778abf04bf06c41838e8b20ea1f141b487970aaa199c763852d019d03d648d89f501da13bc550407184360d741b280710cae0d8407a825f126623ec247880d0f1a19dc0fc858b0aee1ef449b87752082167212fc0ed141a04ec24782df0cae19dc3de873b024e0d642f9802881eb13cc10d835d06ca01c407a84ef161103d632b86770f8a1e5c3de873b0bf624bc07a825f02762bd212fcd7b06d213bc581825f0abd03d632b85fb125e19dc3de87850e760b7c07a815706d20d642fa84ef1602199c0d3c68f0a5a142207ac65701ea19dc0ab81a681eb13bc498407185be195c25f826706d60a4c745907521321ef43dd87c70196319c39d87850e6a1d3c36e86e31d0a35ec18783891e2a3be4393807102ae3d7c14a81e109b209742158505091e0cb440680f4852712fc1b582df1d1641d484c87bd0f8e06240658c670e761d3c36f8e851af60e2437e8071051a055c7af84d90a6206d2147cf2701a109fe10682c90b3e188c0a3cc7f17ce06cc0a3424384a6090a13dc0310042044213cc1f9114109d67b9862884e717e4014426f93c2243c0768a6083730adc39281b884db11242268f0884d70e2c3a4874b0e5a1efc8114269a15204ec3b987791e661f1480f835484bf14b484b42458eaa2a82121c2b5050509061b58d7a847b2bdc1e88aea847717bc12e423787aa0052113c5f91575087e52589070362283a10dc22706ca127c340867f0a96369410d821f0a2a11bc7f483c1205d089e1ae86810a96089c10d42338dca2c7a117c3c7044508ae0148229925603b456242278cce1a3c0d080ce844b0a3478842238bd21a7a110c3c70029087e24f854b0436199c34787fd03423f9210ec93701da2c12109ca011582249c5dc8ae0841718fc31c864519f507ce2a9907081b7036c70041f18c8618fc32281f518f907be08a851a8213) (q (ReplayFast.packedGroup 6 0xd941ae80f5154a2c4c49a8b2109da2c0c53480ed091e1cc43bc823d095d03d610d835d06ca03a400480f5163624cc55184ed1602046458a823715d1046607a821b06ba0d940048b1b09da2c04551893301d208843854109859217a4084862281eb13d4004835d01ea13bc58540f581d200241b2836106ba099c07a84f5154e04ec49e40f589ea123c2538aa710d2203c07a90a91a3a40243b9877b052e1e0c39985071ffe04bc29885330bea077409a40e989ea086c1b08365001224345248a07027603a408c87850e8e13bc51c411980120d841ae836509e603a4509890d14a21e4c76340e986c20d74279852d0012086c5248a510cce1a3c1b48365121a284c0d880e920c104261b2820d0bd2051c11140e986c2281c1b2890d02761cec3c2835506ae18bc074850a81eb1cf43bb90a881e73afc76082408197347430d8369174a304c60b409b89de2e1a042c36b0d56090202bc9830bf22612004c0090109010e05385d1031500ee33383b503e6101a004c21b0076032c004804301363d343958f330f060b6c5f7862b0ca2015c09d81af06a9026e7a687330f8e1cc43cb81b10cf21c042b185d113b1010e065803b00123d3439987c70e563ccc3c1804305b6086c1b284ef0eaa2fbc33c8edf12ba18ac2ec8963000e06d2021c4ef019600ec00480851e9a1cc437a804304361d5404d834f166d026e01d80cb06ca1d544a0408584360d741b280cb001200ec27787551e9a1cac799878305b62c044988085027619bc04d40859e9a1cc43bc82db21523d0c53340438196002416d803b0436010c079813b010903ce27983651285010e02180cb0076002416d821b010b015c8594043819600ec0048f4d0e563ccc16d835506d240243c184f30cce1a3c29685090bea2d12004c4ef09e600ec06580090eaa2afa004c0cb007613bc02183650eaa0024490404389de032c01d835d048900260d88009071e09dc3a4862d21f100260d882b50086174400482f90e621e5c4e08562801306c413582910b1a03cc33b862d05ea1cc437a879702be05948038ec70ac6063422884491056002404240f38f7a1f14378872d0f2e059416e856308920212021c1b104d60a4413386790fd21ef43e286f10f2e057c0b28ec70ac6063402184510892212c78440cb807613cc10d836106ba032c07989ff13ea27f407a84ef13f503d60d890a9204a3b1c3bd852d0e9e199c12f40f389e6086c1b0803b01e629042778a3301ea1dcc85440f586c2086c279803b019603cc2778a411466123c09d87831ffe141c29680f50f7a1bc40b18443144d03d650c8edf21b22932079c4ef0196086c1b0835d01e628340d88831105e00ec51890250ac6157c333818908ee14b42e8868f06d2067c13a9075070227aa079c0cb06c20d7401d813b01e606c407a84ef141642a475e874681eb06c429686670d1e0da413480f481e73b7437986ef0dee1bd43df87770f061e6c3a690a901e603d62778a0a81e704ec1c5838f06d20dac07a852d01e503d6277822913d103ce15a85070ac218ac23b86750ba218a2074c5f50051032e1b2836111f20d7447d84bf04ce032c47b836b05be3a2c84c87bd0f8e1cec3a78e851af60e24146828e81970d941b084f3120a0d7447d866f019623f40c4836506c217642eb8907000e2422065c36106ca23f41b28361019613bc48040cb86ca0d84279835d0436240c01d90a90ef21f1476f8909000e09cc10f407d8bca062a038c19b0aa901060d88188807703a409184f306c20104337821b06ca03d403884bf06ba0cec07580f3035601f40658109027600ea084ca170bb2175c52180071489032e01d813b141a0624520403b9aee3064065811900763da203ec04106c21a8427980e90cde0d94038835d11f623f4482807d031103ce074833b0246039409b40eb8212053c0d0902681d30104038836113ca01c41b08041043627ac1ae84f306ca23dc4f189ed036213bc4f4866701d227bc0c485d7000e27c2074c48f01d103362fd8a28808313bc020409b9a3a0d641b481ff034d01061ae8041019a2c2407a804109e6086c1ae8365019a2c0c5808931013603cc24a862b00e2299c33790030276039c075885f10c60b6c68e835906d20a5c12c8bd30d3214243a087850f26157c0d6837481e718ac1ae8365126204ec16d8b09200617d41ac409b86ba01041b280cd00e2299c33780f504362c04498813b09e62c0c07982db03be1e4c04d873d0e7e1e242858b0910ca21842f887a3194a05020ffc5f51611026e09d885f10c60b6c68e835906d20a5c5e9855d0abe06b41ba8743013611e457841df8e761e1468e81af9a82141a0a0c653160d03361ae821b06ca01040768933091e03cc07a82db019a07e40a085d10cf21ef43ba8047078e16742be893b099a24e20a0c59f1142166c1e389390aee194c3b540cd86ba086c1b2804101da24cc24780f505b63d1c39987c7019a19e2079c04104360d941ae80f3094e03b410e8933091e03a449640f389de0d7402080ef8c162c12074c5d90d4e2fd2020c04101da03a410d836512e6086c1b285fb12a103a602080ed01de03a427780f505b6123c06686790e3a1ef40fc873b0eea1e141c88047078e164407983cb07a206bc0a081b50afa16720dac36513021cdc86c83690a5a0d4c2fa8504835f19e40fc87bd06ca) (ReplayFast.packedGroup 6 0x2ec2154c9d70bfa2ec2153c5d9007d0a962ff85f916d90a8e7638d411d850a7e4cf85fd15bd023e00e808e826304c461e429d892e13a214dc13f08da0a5a024c049011e36120a6c49f02990a5e24c852103df07bc069851a852b31647f4851c821f193424c86468203043c0804275817234a480a40f381e609d2149c4870c510a3e029824a81e708b42e88c1b0c1e03ca146c5f912c909d6116866d0ba2183c86c85c70b92160c7da426985b607e47a4416b82d609a2136d0cd08ea0c42002c1d100090406080803484d714fc28a831508622342134cc33135109965c48a53177225fa12fc34b2169097675f80288033074c00c40d18e72034212dc4770d490966333854b0d1d06b608581ac84a7094c12c843f087633f212cce47088e3402129cd031cb611047244247a15607fa122cc691dd6090e2a4868e847b31a42aa8eea84773bac6c24003819e000c347409185aa024208bc19f022d02460da81e9187501860308a1a809f02f40484017802e013a0bfc01702fd046e00b811a81fb005c07e4183802e060a11bc01717c5004e00b80128193005c064402b802e00aa01ec0170079045e00b81168453005c6e04005802e0012110c0170d95087600b90208437005c6c64213802e32920ffc0171945072e00b81ca83fb005c1dd41e9802e32aa0f0c0171871077e00b82e883bb005c17541bd802e06f20ebc0170959071600b8f728377005c80041b7802e3e6a0dac017058502e600b80b8806b005c01a41af802e3a220d3c5411ad2310428c412b86be148c0958682831f40740114173802e19a43478381187104ae00b8ce50a8218dc31980bb187104460e98ca0815f07e436940ad8bda30aa034c26519d20aac3464063834e1804095406182e61d5201fc03f166217e4599405f9e0a0a1201fc5ff0bf62d1a013c0170cd21afc7dd868a804b2cfc1eb8b4880471504345401986960e9a00bc02700320d34013801900be13d4011801709f61a8430f88771092350c0729101038a04da011c03f0376006601382d1004e0d2c3ea80250032009c0308017048e018c0fc802280c7009c034820f035d00963ea8019004e018400b824703f2042c011c82921d2320200cc02500c60064013813106b60ea200cc025004e008c00c811106be07141d440638faa009c030805f015a21f409b84ff0356071400b88730fce093c2e880af1076195c33987dd0f7a14b439680632056348441440afa1d2009a056c7d5004e0184056801710e61f9c12380af03f21c2441440af804e0d6c85a40ad86be1c32031c06300be2f0a04fc521206d016e1b58c711d09009e0138025867602bc012803f0bd2304410682c91b5d00fe00b887f0bf21ee2013cecd0fa2009c04f83c9031e042c1e480e50faa005c3e9806300c2017c30f81b510fa4094081867b03623b1c6c18ded1bbe309c056845b03260eb401f805b107506d630f87d50792039400b84f30d7221da0c7c09f0792039476687d50d42063c3aa861e831f1f44350809f1d9a1f540c7887d0792005c031805f020a13bc33d8877036234fc6c184c91bd9063e1e480e5002e13ac43b8d3d1091027e76687d50fa206ac00b809f015b018402f832b065e0da400b806300c20e2c86f874b0ba21efc64186770ca6220a04fc1b51075009e3e88ecd004e027c02f806106560da40c780ad0c3e06ac3e88017036e3a74279838b0f6e21da0dbc1ab00c6071c43e8c490a5a3b12056c7d11d9a009c04f81ab00be018419583690faa005c277901110ed027e3ea83c9013e187c27c84b9020a21f46f581b10cf5027e072809f0eaa1a8204fc66921e1009e00b8ecd0faa20ec32b80ad013e009c00c80250cee1f143cb81b70356077427c84ef10fa075c43b8c2910f2126469f852d186d077676687d5002e20ec32b86770f7a1dd430f804710f2345c7578876836f3b343ea80171076195c33b87bd0e5a0f240728ebf0d4206dc085861e836f0f240728ecd0faa005c41d86570dad06d600b87d7109106be0d6834b00c213ec87480170d421f5441d887f101a07f40fc8d19100506b61a58141137904761a5811c831b06346538d1b1ced069e5a385fd136106360db81e91935035655a86031339013e32680d5096a013a0c4c3810aa9045e08b8ca30575056e0c4815b02b234e20c4c00102ae33ba0bfc0770d5105de0ac813c82bb34140ae8df082cb01c4144406b838e149c03541638bd60cf20afc4870c4d051e0f0829504b905061b090c4826b11bc21a412f9a5e19ca08dc68d0cc61a3a08cc17502fe148c63440f588263ee401f876c81e718fc32185c681d72fcc618405786ca015a074c6690a821a3a065c4910a5e1e0204dc2ed1f4502166cc895a80e313d41b2800900e2015e084805680e313cc004821b09ea03d4074807115b6026c5d2813b094e03b453480f30e561cc454a87831e661bd433780ca80e301c400484f504362eb42fc8109175101c604280f50362002427a813b00e21dd43c98aaf18a22af2038c07101d203b4854408581d201c407680f50362002410d84f502ee1bcc3978777215229a4569407181ea06c4004821b09ea13bc5bf8ac702760d9410d800909ea0d7407a8ac7010a0cec0758123060e03a427984bf04ce0a6c6e28d7706de0db403881d702360b1c36d8f1f1b9d02160428a8281eb03a400484f30436)))) (q (q (ReplayFast.packedGroup 6 0x83c01585b9003600b41f040e781920adc32b80430cea1ef439681b3001a17f44c388ef1a42269a046c361028208241648cdf020e0a24051808c819317e4587800d160a010c32b86730f7a1dd476980e5019205840b540c9801a0adc02186570cea1ef439685f9141e24dc6908b04801b13e4006402b8056083c32185ce801b039c006823280cb03ec25883c70191004e32180648017004c1f282150016019424d83dd03bd08ce16082eb0086195c33987bb0efa1f0c3ce87bd0eea17e41198aed160a3abc0f28b231796133c20789c685d7039c0b581e3821605861a2814081cf0adc47f80e70bf62822073c5850086195c33987c30f3a1ef439687bb17b607e43608ebf008a17f42fd8ae710b62bcc57d892f0af60fcc5f480e70b5a124c84781e302c10ade47f80430cae0bac33987bb0efa1f0c3ce8bbf0bf60adc579885d03ca084c57d42eb85da0baa162c3c705890bb614082dc827f1264623813e85d736545f242e98bf229da16bc2d905ad0b9644b8b8a821b043407f821c85030d94105c5292035028e05182cd04160a020c1c1c50501004633380110d1e152c295400d801a060c16ec5fd13490b5e16f89f4859f17ec55b429b85362622165cbbb1599060e2f4818283cb123432b81e4858f083c2dc41e58af613341f985ad06120792162c3f31cfa18142d542c3939a2fec56542c18bf22c3a15ec7bd0e5a1eec6038be8857717ec4ea42b98c06266215bc5fb15cd0ad61f98e28856308742e742ab98de268a005c3611cb203242ce864300150aa61f98e5684370ce410d41f383e60f02084c51f021100ee01d8c3e835b0d6c0d641f38cce07ca0bec17d0425065e018819681b70c8406d42a78bd236ba0ccc5df0331004e1f2801281930f94064429b97f627e213cc5e104f2203212bc367203506b61a082570359003615383610bca003214bc297086a02d4821829a854f17940c5d0ab0315034e0e68527190a034c6c2427d84fa413a14ec03108690a4e2468586851f2a7c1d2427f86ba0b1412f427788ce11a434542658caa195c543424b8cae194c54b409384961ac4140408986ca02240494251963a2eba101c01f0406341a124c5990c8213a20a6c14d0a96033a111cb8b177226020fec34b00db0b44128824f00da0ac4311400f801e2b52084c1c3057101863ba8eaf1369010e0308043014e1744107859b0c8607f2021c03f0086018408480090ba2060e419820905921ac41a2824880c3088c03082770a5209941b2818284ef1744132827f044600fa132c2710447175c2ec80610086088c294810906ca406c5d885d70bb214a41b2901b054d009e14e82b70bf626fc57d80271571088e2e8810904fe0aa2084c0430bae0ad2030c22304ee018408483650a4e060e80d803e82130d942e882ab007d018613b8223008617440308b3d0ba609fc59d406184ee088c02180090ba2060c2e982c900c20424147422384ee010c149826506ca149c80d82a8836704241648223041a2f9c0d98288852709dc14983650ba20aa4155c2c9041a365c62b42a98bae176402182aa852709dc021826580121744132810905920a3e10688210d62092a13bc2710bae010c14982770ba22fe4004804300e608c42eb829d101a07e414786570cee1f1c3a787bd0e760aa415d89dd0452268215dc5fd00b62b8a154cb270bfa26aa147c59f05a20a3c64a429d953617f44cb42938bae17641544277805217f44c742658bae1764132427184e226bc2fd89b284e317f43018b328133083c04c4257841e0c12122ce8b0f8e1d3c3e287970cae3b0c0d8837106e609dc2b1847b1e4108a674587c70e9e1eec39a865706d634ac687838904ae3aa445641f184e21314644841b192d076662a8c770832394a0d7c0bf178d05ee12281450a82033a079c5fd0051009e12a8d2a801b193c1048345106607c417e400981e60024334864b014e1744649802719322fe40ee817b035e03f408f86470666038c2ca8381013e00340a741b786ca406a090c1b7074d04060848820801300241218669014e17441168fcf052602e2004c0090ce213fa013c0270c2608b419d8669014e17442cd88530c8602e41c08120804f029c2e88621004e188a004c0f30012029c2e88189033e08b405c810103b208344dc41d98676214a091c2510632092a004c123092e03cc15d83dd014e0f6c0ee84c1043a04940ec84b901c604e425b8669045217442758189033e406c01d8237001218a414e84770a5a26ec2ae89c70f2618ac32987850a0e2eac2fe89ce8453152c29090ca824713cc0cf8189014e08b405c80f30ba20ee433881d9057600ec62482370c461a243148f0f078e0cec091813710a6409c07281f9041a0b5c17b87310ef208a215dc0f303b219a405385d10312067c2cf8599182a08dc321857f043a188c63181250e0e1a24199422d86fe185435f41d981e6192c2be8c4f0ba208b40ec82ba8423149c75c42058422081401a42bb814e17443608bf9042200d215cc5430ae90ad615a82b796da180c4ee42b58bf617f44034229896226d2080c5d117f2029c19a82e5041e3a642cd83010afe04046664183928e2cf45dc8a1c82f7192c05385d1043a08a42cc406f9a1601bc0c1817a848719a41c08242852708dc14942ad891a1a8a153c5fb16cd03ce153803f01e6175c155cb670bf6) (q (ReplayFast.packedGroup 6 0x2c0148657008619d43de872d012601ac2ff84ef019101ae005806100d6010c01486570cea1eec39a82d906261ef4378826712b22d940b08b3281270184005802900d6099c04980c0819326046908b8a8183195c02186750f761cd416c83130f8e1d3c3e287970f7a1bc44ac8b6516b606c476186fb0abe158c1b881610a6a1ca2049c00b00c201ac32b80430cea1f143cb85ff13022ebc0d88c51007d01ae03081b30199018600580610126032c32b80430cea1ef439680cf00d61cec09c8241157501860658657008619d43de873b0126002c39680cf00d604e4120836500c217fc56f40938182002c021836503ce00a439081f90d82024a060c0c1097e002c0658657008619d43de87bb0e6a1cec13380d101922aea068c0c1097e195c06580430cea1eec39a87bd0e76099c00585ff15be032616f836b04823a14687909901a2051a060c0c901ce032c0058657008619d43de87c70e9e1dd439d836501e200a439081f917762b3424680c11d5d03c632b80430cea1f1c3a787bd0eea1cec10a80130595033e072810304b903260738657008619d43de877502aa002c067889d16d22d6c44d848d1d5e0f641e78589052603c406487b0819f195c02186750f7a1dd4073800b024e17fc5ce8ed301ca3abc3e2879706ca11146c5855d17ee14b429181430d0618cc0674127973621b45d740e78cae010c33a87bd0f0a002c0738281170a2d4c5ba83650086406c2918b7d1d0210f46c540e78016365417240cd80162242065c00b15fa195c0058043019613bc58486730f7a1dd41b285ff164a2bbc80d83d10a46011c58c40cb80162c440058afd0cae002c02186730f7a1dd46ca8b090bfe3abc1178b2481831e341e3829880cb03940838064813342a402380e5078e0302006c6670299002e00584f30019004603c8075002101863258c4c80230a1c142400b801a010c0308e8b0f8a1e5c00580110bf617f44dd812711e100460058011013226f2008c00d09de002c0308e8b0f7a1cec39684bf0bf60a6c16c8ebf1d161ef439d85fd136a266c1b582410fae032c84c848f1ebd002e0308e8b0f8e1d3c3de873b001a010c03880e7019a050410a800b177617ec48f8ab50362437c1b480108283039c00680611d161f143cb8043163a20f4093c1b11d8e437c2968126819b039c0d980cc824f0da484b40e783ce003406684ef01cd024e10682c90bd2024a066c00d00e2018474587c70e9e1ef439d80430bf617e4514872103f22eec066406185ba01840d988fe80c3003403888ff0cae010c2778061042a040c18186430ce616743de83c700c61dd42fd8af1008e2bd2031c0710a46406a030c00d09de01c447f804305ae2efc2fd901b0a4607b457a881115f5009e6dc81c51b2e02e2005c10b0015003600680630282009a006c12700c2018c32b800d008619d43de87750e7617e42fe89c511e627344cf81851da5049e0138061011b0d140464061804e0d8c03081c70206149c0bc9057068a04da066c5f9059d004e10a80128197195c065406180c6009c006806106c20332030c063004e003403080cd0cae010c33a87c70e9e1eec3be87c30f3a1ef439d8215177617ec5598ab10d822aa40f28ab88027004c75740cd8cae010c33a87bd0bfa17ec4da89b713361234065cd2b0be6049a030c9bd001a01842fc82cf163a1f6c41e40c985c60b8434e406389f2003401380630192042c00585fd0bf626ec47887db1335032629483632035018e013800d0192078c031406183ce009e06580cd00860694021872103f2009c06580cd0cae19d403087bc81e31dd432b848d1da61ec417180f080c317f42fd85b903660f1c03089b6804f032c0668043004e06960f685fb0cae19d43dd877d0f861e745118a25142a079451540e7841a0222013c0cd0196010c39081f90d82009c044c5e901123252013c657008619d43dd877d0f861e742fe85fb136a26bc01381e5136d032e27c80cb001a039c47585fb144e06c43eb89f881cf032c6ca89b8819713e4006804301ce195c33a87bb0e6a0b6418985fd0bf6032c4a78b571126091459640cb8cae00342fd80430e4207e406686c101ce19d416c87bb034a032c0ef8b6316ba15ec2488be883bf17ec2fe86570cea1eec39a82d906261f143cb87bd0de23b1c803852f048a2cba065c93f12a6255c4a8857b0195069632b800d0086033407386750f7a1cb475f80e50a42126c09f81390cae19d43de873b04821eec39a82d90bf617f4189891f1552213c1228ab481cf03342948d9500861c840fc86c10cae19d43e1879d0ec2009c2fe85fb04e215ec4db82c50579033607380cd104e05ae5de8bb9107903362fc80cd0bf2039c32b800d008619d43e3874f0f7a1cec16c872103f217f40b589c5139a12344cf84cd045105ae2fd836517762ada073c4f90192003407380638bf217f44798063102e274c409824481cf099c064800d0bf2039c4b58b99117622f41228b4081cf17e4021803f01ce087c3eb8a0081cf195c33a87bb0e6a1ef439d872d0de20b6475f83130bf2039c4bb818515a9039e2fc826702c21fdc03e80e682c3401c12240e78bf225fc493857b034a17bc69540c9801a010c32b8d950cea1ef439d803f0bf217f4161899f1a5608a42f785f30349003600680c90282039a009ced3078e0394009859c8283) (ReplayFast.packedGroup 6 0x13f40e381b30319073e0f480391b55063601c8b7082ef390c6eb8df11c4e38cc0bb8d048197063413040498d16012431e80ca838b25b41f9894a806700cc010821883832e142fd8b4e8377150401182b30d1d06e60f5859a8363179c87e40838d86020a0d7c48f01da1d8a0a6c661029901ae2be85df0cc201aa0d6c20d0071069e4688d7d1805069646b8435183e11bc348418d85423d2a0b5c6eb1fa218820a1c14318a5056e5eb815b082e20e2055c33702d5028e055802d081a029c03c88e9118a223415a80a311d905362ef864880c3259c0608061029a33da0c3cb3f0002259a0adc15b1b9a056c6718d2c80ab0c9c02a416b8bd2048611682d106f24334090862882af02a461f85988207123432c876a811f055c7ad403d807a040a024c049011e3baa0acc5851379049e4e1811d8056010c13985ff011207e42fc872114f50226015811d0072049c0b58af912aa06345b081b102b200240448b591a7e437c2968186831b00ac01c812702d628a40ac816b0072049c004895509f205e45a8416b805600e408e812702d60564004818d0bf62c944c08b9d04a219a40d8826f1a7d063601c81270bf605ac4588b9d13021b1c27c8b8a82d700ac044c4ef024e00e404488b0824f06340b5864d0bfe056408e80390bf226f444f8669034a2d6c24b80710312067c09341a5834a3a3a0c6c4f902d700ac2ff816b04e617e45dc8b5282d717e44ac416981da0be42c888a882b30474005407f80fe109c688407d9a4601f208ec03905a226f46b6835d1ad604740ac415f805609ca0acc2031d6d04fe0af8627090a091a08fc521027d043603b827481ff073c1d3401380262342069cbcd0d15032e856852704d6032a044c16b044501ee17783c280b7016c03d404787b60f7484d81dd032e08740874039821a00e46ca80888073043401c80470b3a42ac0694047807204342e786430c820f740ac820b21560ac407f833b023e3e8c0b48136807316e40238043078e00e433c404782b219a4023810d0ce2067446c8d5b09fd011e0868159045a149c0db82430cd242ac7e781e10376011a0b0c6550ca62302086c10d02b2010c33c87c70e9e1f143cb8669031a069c0d285fd02c1069e0ac810d008619e43e3874f0f8a1e5c334818d0c0605860d98c75034e0582086c10d031a00ac3258183208d069e15189ba834b1f1c3a787c50f2e2d9457e82a312b1060e0d98366824f049c0c1410d836604320d1c01b046d04360158043136a26e40bc81610bfa2f3a069c641021a12f2047c08f01a501260e6852706be01220c6c2d102b2068c0c690cd06f20e9c2b58be683470cdc0ac418d8bd2214c62b41858a964332069c1cd0a4e034c11d405583a601520bcc0ed214a165c339416197ba23d2048c091178a152454f4159801617a436082d100e62fe411887f2829f0a441c381b8829b2d5403f89c8828f2af42138ad282870284605410788d2119c34840fb81f6041c01a4141835e0232098caff1652109c58d404b809609f2093c1f500d1045e08b8a8b0cb22a7208bc65b0cba2e7a062c0c5091103ae1be814a815b013415f402b815a00aa028c49f0ff900ae1a2802b19be20cc31f82e700d100ae02880eb00a242fc01540c196ee2e3c1f98b3e804b0304012410b976a17ec5b7410388de1a2a078c8090605039e14e8d5481330f342ba405d829e06840d1868e80a3014402e809880a326f416389bd041e026419a902d0216014406440d188de059a067c0cf128a222a067c945176503365a68b35084e2d0a065c0bb017103262f48c94818f002c5b840619722018456340c181822e341e883d516d503061e983d516a9028e411825510ad0266040800a80f701ec03a825310dd0206168835b06820ea40e780811b46045a000c83917ae104c66e80010132056469340999a66104c69a409383fe0a3a040c1ad010101be037904a81030264098834306b60bfc31f80811b3e0d0c1ad8093074501be691806e81330d6c61a85ed09fd024e17f80db026d02360f8818c80d708d4604406583b2019202dc0c700b6134c63b406598f6398420b8e5680c7147c0d3406184aa272202dce79081e31ca023c23717cd011612186690a3e1504011816708de10d40d380138062052a006c6690045002e009800b14f60ae400681b300890036005801303820032022c01300163002006c00b002629ec0058013008a13bc54085ff153229b41e881ed15363b7c3de8775008e003454840458026002c5448655008619cc3de877514da01146028a80808b004c0058a8914da2a4c0828a7b0caa010c33987c50f2e1f0c3b0847d17fa362c2968a91013e43641e38e7f1535004e021800b008a016c03086790bf60aec3de8a7106c208543ba806506062f2404c80130c86028c15f8a7514e616740318ff480c317ec15d8a7113ce2ee44888365203607b42918a5f14f21ebc53a405b80160aec0058045036617f42fd828113290116174800b80d601140058d310055002e035800b00c2011440f802a808b002c0308029008601ac2c2808d0556195c33a87bd0e5a2f6c3e3874f0e76016c022408d98da26b2035c0611379011632b86750f8e1d3c3de873b0e420b6476c804506d63a14112838880c30184046800b00c201ac0d98657008619d43de872d005227cc69082e480d713e403081b300c2))) (q (ReplayFast.packedGroup 6 0x2b5c2eb802b13fe194c33987bd0eea005438e862f001e12a2009c4070076303a007c02303822ab41e88ab4801b003c2f3800d00262b5a006c01500562f844ff8a6317b61cac5f08a63005627fc01184f50019005600a81f901aa003c011836500722f2456d85e70b3e02b464a4015802a008c0e0892501da07e40128adb003a174401181c1001e167c1e38bed067a164a00ec1f9124a009456d800f1aea008c0e0892501da07e40128adb001e17ac0078c210046070400e8bed067e164a012c023038200ac021817913fd008e27d8adb001e2ab401589ff0046298c32b802515ae175c33987bd0e5a237c01c4025805609e44ff40238046001e007800701a9008e27d8adb0012003c5568ad70bd213bc564815707e60cec72b402182f2070200ecad7155a13d47268ac9187e0aa200ac02b13fd004e33086490e2606641da84f5029a01ac450400d959207042468be90af62b62002c54121b2147c00684f900560014650804900c605140a480530c660082006c00d000a328467281d8801b00042a086910062008c31e8d6903420114002801301160abc145800d20da311427c90531e46415c28f85151ae62f7c0158ca10ab2140402a811906ca002c0858d7d11a200940198015100a044c00e805901ee00f471a4055804618f46b4851f02de1b62009c0050a821a44011863d1ad2068428f851500263282024c5410a3e118c234818e808b011428f854101ae00146508049004611a40298062809332842a0851f0c7a1454015804911a1014e00285410d1e06ec0d0810c809313e413d40458a3e011431e8d6902da1b62022c0051942147c2a080d70376008c23480451ad202ec08640458c6e01140b690f2808b0014650802308d2018a002c04501d200342a0824319ca147c0e380d100090116022805300920112029c19b0062150428f80230c7a14546b48383016e071c0734049833600c47bc40458a821a3c348863d0c2618546b481d102fd00f60c9845b0992230c29c403199ca150401e80310386072c0ea8ca9017100c601e80310a8232840228691090e091a022c045090e3282022c045007a00c41238018808b1874650403d8062150428f80b7014a02d401e8ca108c611a40248166807b02d405280b70a82147c0e6816708de00f43488633072900c62a0851f008a04ac02985150062118c08840318256339428f8541008a014c28a835d086a00c40a58d550142024c08440538c7a1294075868e808b150428f8d69007f146406984a3026900862a0848500c601540d086910d061a3c31e851511a200841f690d91ace187430c8181008a339400083df007e15642b984fd00a6002c085802506ce099c02b828303f2018452b85d50c622e32030ce651c76053c6fc405580263f72029c487090a0b440ff8018800317a4000401d9a1234342d48cf2802b386473a85a91cd90006000851f003a005428a853f0a86327c11b856717cd00563b78014803f167c2cc857f0409007624c83b8802b000428f818d183e23442ba40018bd20002001c98512ea109c4ad4001800218ec001834b0039000e000866909e613e41dc80010c76166c2cc8ead0006002c27e820d16e1000e0c6864b010208440fd801e800313e41dc84f3031a192c000859b0b32032475683e1002a020400181fb0696007e09b82d1003201547004015802a000400ec59b09fa007a00ac64b014613cc27c83b9000206342cc8ead0056166c06483e1000607ec09b868f01b6191a001c02d0146192c0b98d788003028c0c6864b0ab215f400a800102aa149c0c881b7042240fc345868f0c2a187400180e1049e0c1c0b9832300ee029c6f88dd7016236b2001c1330676000a000c4f9002a325427e818d003a000406c8137009b0d2c00fc20d0676031a00ec1330252192c32184f9002a3f4c2be84f301520254051801d008631ec72e8e631cae39346d68457099203d200ec13301ca13e464a81f909e613f45cb801d04022dfc5c88b550182109c728401d89f213f40858c9500a613e427984fd0c9602342b6868305f600a45248a2f147228fc21383d107e639a2000c4f9002a32540fc864b0c863f4c2be84f3015202542c0857f0aee0ee427e818d003a007c01a809b0016042c08b804d00a605040008187130a25d44ad81c5084e0f44734405380562882026c04d167e2d0c4a581af14dd01360a08001030e256c48c896d07a20b64081401f8afa02a4053801f02c219e43de872d005620b405382f1025e0be441287e4803f01d444680010ff50076321857d0b0215fc1dc801d1b4600d200ec0e3013604b40364015982a007400d857f09f2028c0c6864b199a013400a821102ea05cc0bd4015803600541a5857d024201b200ac053007201342bf84f9199a0f1c00e857d09e602a42c084fd0146063407885750d02007c04281b30196264c0308151002a056c55740f18c9615b4341802b03050326635859a803f008400d801f042e03ec07840a38192151405140c98bd2159c31084750c5213dc0d8823f019215240d140a38bd2159c31482c905a6188423a8ee30aca00ac0c6864b02fa15243418689039e08dc11f804b00ee028c1b3800b02ea04a464641d9890e07a20c6c5e90ade15cc314818d2036098c08082d100560d9c2b98569032101fe05388230ff623b4451807f119d051e0a38ae4831b) (q (ReplayFast.packedGroup 6 0x427c80070112083400580230f7a000c334872d03f200247a3800c800f001c00980011b2a26f2007c02b000607e414f8f47131900361678ade800717fc113815f0006047404482690045000e0ac8d95000300ac00580230f7a1cb43ba800d0002000c00781690051003e2fc800c8007000c00685f9110d00060068003051a001c00080170382010c0078040801b010c001802b000a00444b0800d14690046002802b0006004441e8001000600140078bb9001100461118028801b001c000800f00422ee402080168013001c0158043001a241c0208a0e8007002c00481ad00050026001836500461f143cb87bd0f0a00040158011003200541c08057117214b42a88bb70aba006c458801d156e0b6c004401d887a17ec5c58fcb174d00260048b5116ce2da440a84cc8037008c3dd85ff0bf20a945a9802916b62aec2bc8034802b000c0158365002208b4007801b002a029416482208037000c0158365002208b40078f0505920d946218220803308b41b280188007000c4de4019804a067c0c482cd010e017c00a4005800e004a000c0190016006c1168243001e3f3c000800500560d9400881bc803700044de401980160004015886b011207e401187bd0e5a0024019400f801e19a4005865f0079002e003800a801f197c33384fe800f001c0d68007000617a401740079386001c00c800f03f90066003801e801f001c03e818a800f17942e8800f05a20d2c00c8063000e09b41bc8311037e086c00e8619003600b406e83e300b5001e015800f05a20d2c093824b1b4600dc1b480390076001c5678a65124e2b7486a86af02f21ef43e28ac10f0a1e5c01884ef159500ee015800f05a20d2c093824b1b4600dc1b48039025e07e4044403993de290c4838a0105be04ec79e401985a2097c13f81d300321a0409f868500a500761a58044801f270c01c854b0a5a0074002802b0112010c0fc803b03b6049c132800f0fba19cc0d587c51abe1e5c344825b0ab900e68668127003a00fc023813900720122023c03f003a43340938043009618cc68f8046809700fc01d8043219a049c00e868f0d16012430990bd0a460da4093801d03fe0724043887b01ca2214532865705b219d43de872d015e0bda024c043008f02240fc872105d22a6201fd0cd024e007401588b0807700744de40398a4600fc28b401d803a001433884ff0c9606146d2825906fa00e43338d5b11ca01547f281f300a100e6333864b005601ec09a401d835a007201ac659055900ce7a382f9045617ec03040278bd2012200bc0ef002643bc5854013835a002c001c1630002004c27f84ef0006013400e80010056192c2f48c9918ae027401984991a26005c04f83dd004e08740dc80348067000c2f486290002188c30a804d02861a3c019859b0b02048c15340338002000c2f4862918ae0274026806b1e1e326427d801d040a005c063833b0351000e2f4804d0066000c01c909b002d00e601980030002013403580c519321014023843509f609c400b807f00b200e200bcc9901fa16042cc80170b3500ce0828033008e00ec0ba4047809602f4849859e807701340358c99086a00cc0338003041600ec0a98136807714a424c851b013e05bc0238c8e800700ac00e803b009a01ac27d8c99080a00cc0338c99009a01ac21a8001018a013c032805d0005019602180651cae39846ab8d051d0e3974227815d087e020a019c04d00d642ac019406780ce08fc11c824c80cf32640f6816b0002013403580c500ce0234138406789f6013403583dd096e406c11f859b00720b4c8498bd900d2426c033406b8c2601b2034c21d003a00ac11b80f906cd019e03b817500fd013632f801d0cd2031a00ec5e9003a19a433281fc803b17a4000801d002600be855821303f9007600e85e900d635141ed8da300d21484689811f033a019c08a8149036a013401786230b2a185405582a680d301a41bc8da3042617a40fe406d84ee1882035c3db0c8212742cd8da30409019e4698393034901361ed811f0a42043c0ce80df17b2045200ecd45003a148424c809f03de235c14b401d89de3584033871300d60de400e86190b3e42e4026806c80d7019c034c0010d1e050c00e40678c762352031c0b3016e0dec30a8c2280c32ac40bc891e80b317a4314823f00c9015e04b90d880a71a2404c4049820201cc0fb401f866e007a007c00f001900de01b8045032a07a461181070c4d00de0e983a7006e0242022c2d501fd00f600080ce80770d9c689401f80de0b441bc803d0241000e0b880031296256c4be847d1cb5004e334819f031200ec10985e9046e004c3118629009223542dc801f0c8604940228332809313bc334819f0076084c00985e9031208dc31481a700aa2fe401280bf00a6032c06186230156058c1dc8ead1892012411e868902aa43dc09981770012015c0a380cd0262316c20c8e2f1c7e0e1c6f640579c4a39047188d01027a374a02ac54b052a3452029c66900e2059480d820700d2336a024c02b0a56095a022c6190d12092201ec0a700ea01e403b80672186200201dc8b3215500ce0eb811a8063023c6144027832e0d9a012c19f031208b405c4023801219e200ec5e91dc500561b28026801f04bc003400da1de00345288a270bfe06b4525400d81e6262a003c00d00462b6c0e08aad000e) (ReplayFast.packedGroup 1 0x10ef0006009c00080ce80072dc4000c0070112002c002800100461ef4396800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24807 : (runProg 6 (evenMask 217) (s24807,get4 s24807 0) p24807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h102 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24807 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4200 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u20 20),(R Z5334 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1805,(R Z6750 u68 68),Z1805,Z1805⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7481,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4492 u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1124 u118 118),(R Z5469 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6849 u68 68),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R u126 Z3209 126)⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨Z1338,Z5609,Z1338,Z1338⟩,⟨Z2295,(R Z6995 u28 28),Z2295,Z2295⟩,Z3473⟩,⟨⟨Z705,(R Z5043 u117 117),Z705,Z705⟩,⟨(R u127 Z1598 127),Z5768,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2542 121),Z7191,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5361 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R Z6779 u68 68),Z1837,Z1837⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),(R Z7644 u28 28),(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4546 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5511 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z6872 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R u76 Z525 76),(R Z4969 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z7050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨(R u71 Z745 71),(R Z5230 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),Z5817,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z7227,Z2613,Z2613⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4354 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1009 84),Z5390,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1931,(R Z6801 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7735 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4604,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5545 u93 93),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2200,Z6894,Z2200,Z2200⟩,Z3378⟩,⟨⟨Z625,(R Z4992 u100 100),Z625,Z625⟩,⟨(R u84 Z1431 84),(R Z5674 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2430 127),Z7099,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3609⟩,⟨⟨(R u76 Z791 76),(R (R Z5264 u102 102) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z6030,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7290,Z2658,Z2658⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4430,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5421 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1998,(R Z6824 u68 68),Z1998,Z1998⟩,⟨(R u121 Z3046 121),(R Z7761 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4688,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R Z5575 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,Z6926,Z2226,Z2226⟩,Z3427⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5015,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5732 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7149,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R u1 Z823 1),(R Z5313 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6726 u68 68),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u84 Z2696 84),Z7415,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4212 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z901 84),(R Z5341 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1815 u100 100),(R Z6756 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2848 u56 56),(R Z7526 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z290,(R (R Z4500 u100 100) u117 117),Z290,Z290⟩,⟨(R Z1128 u118 118),(R Z5477 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6856 u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z481 76),Z4947,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1355,(R Z5613 u117 117),Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),Z7009,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u7 Z714 7),(R Z5197 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2566 54),Z7195,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4266 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z947 84),(R Z5367 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1882,(R Z6784 u68 68),Z1882,Z1882⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7671,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6881 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3339⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4974 u93 93),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1387,(R Z5648 u117 117),Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z7061,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3551⟩,⟨⟨(R u71 Z751 71),Z5241,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),Z5826,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2632,(R Z7250 u28 28),Z2632,Z2632⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4374 u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z5395,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u54 Z1940 54),(R Z6809 u68 68),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4630,Z387,Z387⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5552 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2207,Z6899,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z638,(R (R Z4998 u100 100) u117 117),Z638,Z638⟩,⟨(R u76 Z1436 76),(R Z5696 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u127 Z2437 127),Z7111,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3615⟩,⟨⟨Z798,Z5275,Z798,Z798⟩,⟨Z1713,Z6322,Z1713,Z1713⟩,⟨Z2662,Z7300,Z2662,Z2662⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4461,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1077,(R Z5439 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z6832 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7797,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z450,Z4704,Z450,Z450⟩,⟨(R u121 Z1271 121),(R Z5590 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6938,Z2241,Z2241⟩,Z3445⟩,⟨⟨Z681,Z5021,Z681,Z681⟩,⟨Z1553,(R (R Z5739 u102 102) u117 117),Z1553,Z1553⟩,⟨(R u108 Z2487 108),Z7155,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3670⟩,⟨⟨(R u65 Z843 65),Z5317,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z6735 u68 68),Z1765,Z1765⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7439,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,(R Z4078 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4226,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5348 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1821,(R Z6762 u68 68),Z1821,Z1821⟩,⟨(R u120 Z2858 120),(R Z7589 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4518 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5484 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6861 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z491,(R Z4955 u102 102),Z491,Z491⟩,⟨(R Z1364 u28 28),(R Z5621 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z7025,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R Z5204 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,(R Z5784 u117 117),Z1633,Z1633⟩,⟨(R u54 Z2579 54),Z7203,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5374,Z969,Z969⟩,⟨Z1908,(R Z6788 u68 68),Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7691 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4570,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5532 u93 93) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6886,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4981,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1392,(R (R Z5657 u100 100) u102 102),Z1392,Z1392⟩,⟨Z2403,(R Z7072 u28 28),Z2403,Z2403⟩,Z3569⟩,⟨⟨Z774,(R Z5252 u100 100),Z774,Z774⟩,⟨(R u1 Z1674 1),(R Z5853 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,Z7262,Z2645,Z2645⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4384 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z5401,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u7 Z1986 7),(R Z6813 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7748 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4650,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5561 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2213 u44 44),Z6905,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3412⟩,⟨⟨(R Z650 u93 93),(R Z5004 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1461,(R Z5711 u102 102),Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z7123,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3620⟩,⟨⟨(R u76 Z802 76),(R Z5288 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1723,(R Z6713 u68 68),Z1723,Z1723⟩,⟨Z2666,(R Z7355 u28 28),Z2666,Z2666⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4473 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1083 54),(R Z5454 u102 102),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2021 71),(R (R Z6839 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7810,Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),(R Z4926 u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,(R Z5598 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2274 108),Z6954,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3452⟩,⟨⟨Z692,Z5031,Z692,Z692⟩,⟨Z1558,(R (R Z5748 u102 102) u117 117),Z1558,Z1558⟩,⟨Z2495,Z7165,Z2495,Z2495⟩,Z3696⟩,⟨⟨(R u65 Z851 65),Z5322,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z6740 u68 68),Z1770,Z1770⟩,⟨(R u54 Z2725 54),(R Z7451 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z5356 u100 100),Z915,Z915⟩,⟨Z1828,(R (R Z6769 u28 28) u68 68),Z1828,Z1828⟩,⟨(R u120 Z2910 120),Z7609,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4535 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5495 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z6866 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R Z517 u12 12),Z4964,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1372,(R Z5628 u117 117),Z1372,Z1372⟩,⟨(R Z2345 u125 125),(R Z7043 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3519⟩,⟨⟨(R u71 Z736 71),(R Z5218 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5796,Z1638,Z1638⟩,⟨(R Z2607 u118 118),Z7212,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5380,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1923 u117 117),(R Z6794 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),Z7709,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4594,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R Z5537 u93 93) u102 102),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u108 Z2177 108),Z6890,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3372⟩,⟨⟨Z599,Z4986,Z599,Z599⟩,⟨(R u76 Z1426 76),(R Z5665 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2423,Z7077,Z2423,Z2423⟩,Z3589⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5260 u102 102),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u65 Z1694 65),(R Z5962 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z7273,Z2651,Z2651⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4422 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z5408 u117 117),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z6818 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z7753 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4674,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5568 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2221 108),Z6920,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3418⟩,⟨⟨Z654,(R (R Z5008 u102 102) u117 117),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5719 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z7138,Z2454,Z2454⟩,Z3647⟩,⟨⟨Z811,(R Z5299 u117 117),Z811,Z811⟩,⟨Z1732,(R Z6717 u68 68),Z1732,Z1732⟩,⟨Z2680,Z7403,Z2680,Z2680⟩,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4482 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5459 u102 102),Z1105,Z1105⟩,⟨Z2032,(R (R Z6845 u28 28) u68 68),Z2032,Z2032⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7830,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4938 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5602 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6984,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3469⟩,⟨⟨Z701,Z5037,Z701,Z701⟩,⟨(R u127 Z1586 127),Z5761,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2509 57),Z7181,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨Z864,(R (R Z5329 u93 93) u102 102),Z864,Z864⟩,⟨Z1789,(R Z6746 u68 68),Z1789,Z1789⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7466,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4206 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z5335 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1808,(R Z6751 u68 68),Z1808,Z1808⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7504,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4494 u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1125 u118 118),Z5471,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6850 u68 68),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z478 76),Z4944,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1339,Z5610,Z1339,Z1339⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,Z3475⟩,⟨⟨(R u7 Z707 7),Z5045,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u93 93),Z5769,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z5363 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1839 u44 44),(R Z6780 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7645 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4548 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5513 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6873 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3327⟩,⟨⟨(R u76 Z529 76),(R Z4971 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1384,Z5638,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z7056,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R (R Z5231 u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),Z5818,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z7241,Z2619,Z2619⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),Z5391,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u54 Z1934 54),(R Z6804 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2962 121),(R Z7739 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4615,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),(R Z5546 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2202,Z6895,Z2202,Z2202⟩,Z3380⟩,⟨⟨Z626,(R Z4995 u100 100),Z626,Z626⟩,⟨(R u76 Z1432 76),(R Z5685 u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2431,Z7100,Z2431,Z2431⟩,Z3610⟩,⟨⟨Z794,(R Z5266 u102 102),Z794,Z794⟩,⟨(R u65 Z1703 65),Z6138,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z7295,Z2659,Z2659⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4431,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5424 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z6829 u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),(R Z7766 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4695 u117 117),Z436,Z436⟩,⟨(R u57 Z1251 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z6927,Z2230,Z2230⟩,Z3428⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5016,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5733 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7150,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3658⟩,⟨⟨(R u1 Z825 1),Z5314,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6731 u68 68),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2697 120),Z7416,(R u120 Z2697 120),(R u120 Z2697 120)⟩,(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4214,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z902 84),Z5342,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1816 u100 100),(R Z6757 u68 68),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7541,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z294,(R Z4506 u100 100),Z294,Z294⟩,⟨Z1129,Z5479,Z1129,Z1129⟩,⟨Z2083,(R Z6857 u68 68),Z2083,Z2083⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z482 76),(R Z4948 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z7014,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u7 Z716 7),Z5201,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5775 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),Z7197,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4270 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R Z5368 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,(R Z6785 u68 68),Z1885,Z1885⟩,⟨(R u57 Z2940 57),Z7680,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4563,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5522 u93 93) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6883 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3341⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4975 u93 93) u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1388,(R (R Z5653 u100 100) u102 102),Z1388,Z1388⟩,⟨(R Z2396 u102 102),Z7062,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3563⟩,⟨⟨Z758,Z5242,Z758,Z758⟩,⟨Z1659,(R Z5828 u117 117),Z1659,Z1659⟩,⟨Z2634,(R Z7252 u28 28),Z2634,Z2634⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4377 u93 93) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5397,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1977,(R Z6810 u68 68),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7745 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),(R Z5553 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2208,Z6900,Z2208,Z2208⟩,Z3386⟩,⟨⟨(R Z646 u93 93),(R Z5000 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5698 u100 100) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u127 Z2439 127),(R Z7118 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3616⟩,⟨⟨Z799,Z5277,Z799,Z799⟩,⟨Z1714,Z6438,Z1714,Z1714⟩,⟨Z2663,Z7301,Z2663,Z2663⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4462,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1079,(R Z5444 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z6833 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z7798,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z457,(R Z4714 u117 117),Z457,Z457⟩,⟨(R u121 Z1276 121),(R Z5591 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2269 108),Z6939,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3446⟩,⟨⟨Z682,Z5023,Z682,Z682⟩,⟨Z1554,(R Z5741 u102 102),Z1554,Z1554⟩,⟨Z2489,Z7156,Z2489,Z2489⟩,Z3680⟩,⟨⟨(R u65 Z845 65),Z5319,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1766,(R Z6737 u68 68),Z1766,Z1766⟩,⟨(R u84 Z2707 84),(R Z7445 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4229,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z5350,Z907,Z907⟩,⟨Z1822,(R Z6763 u68 68),Z1822,Z1822⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7590 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4519 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5490 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z6862 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩,⟨⟨Z512,Z4956,Z512,Z512⟩,⟨(R Z1365 u28 28),Z5625,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z7028,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u7 Z723 7),Z5206,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,Z5790,Z1634,Z1634⟩,⟨Z2589,Z7204,Z2589,Z2589⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5375,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1919 u102 102),(R Z6790 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2949 121),(R Z7695 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4576 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5533 u93 93) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2164 108),Z6887,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3355⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4983,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1393,(R (R (R Z5659 u100 100) u102 102) u117 117),Z1393,Z1393⟩,⟨Z2405,Z7074,Z2405,Z2405⟩,Z3570⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5254 u100 100) u117 117),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u1 Z1675 1),(R Z5858 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2646,Z7265,Z2646,Z2646⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4400 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5403,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z6815 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7749 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4654,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5564 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2216 108),Z6906,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3413⟩,⟨⟨(R Z651 u93 93),(R Z5005 u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5713 u102 102) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2444 127),(R Z7130 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3642⟩,⟨⟨(R u76 Z803 76),Z5292,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1724,(R Z6714 u68 68),Z1724,Z1724⟩,⟨Z2668,(R Z7356 u28 28),Z2668,Z2668⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5455 u102 102),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R (R Z6840 u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7815,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4931,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5599 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6963,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3454⟩,⟨⟨Z695,(R Z5032 u117 117),Z695,Z695⟩,⟨Z1559,Z5753,Z1559,Z1559⟩,⟨(R u108 Z2498 108),Z7166,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3707⟩,⟨⟨(R u65 Z853 65),(R Z5323 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R Z6741 u68 68),Z1773,Z1773⟩,⟨(R u54 Z2726 54),Z7461,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R Z5357 u100 100),Z928,Z928⟩,⟨Z1830,(R Z6771 u68 68),Z1830,Z1830⟩,⟨(R u120 Z2911 120),Z7613,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4537 u102 102) u117 117),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1146 7),(R Z5499 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6867 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R Z518 u12 12),(R Z4966 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,Z5630,Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z7045,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3521⟩,⟨⟨(R u71 Z739 71),(R (R Z5224 u93 93) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R Z5798 u117 117),Z1640,Z1640⟩,⟨(R Z2608 u118 118),Z7220,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4322 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1003 84),Z5382,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1925,(R Z6795 u68 68),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z7710,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4597,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2180,(R Z6891 u28 28),Z2180,Z2180⟩,Z3373⟩,⟨⟨Z609,(R Z4987 u117 117),Z609,Z609⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5666 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2426 u63 63),Z7088,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3591⟩,⟨⟨(R u76 Z785 76),(R Z5261 u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),(R (R Z5990 u28 28) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z7275,Z2652,Z2652⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4427 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5410,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R (R Z6819 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5570 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2222 108),(R Z6922 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3422⟩,⟨⟨Z657,(R Z5010 u102 102),Z657,Z657⟩,⟨(R u126 Z1539 126),(R (R Z5721 u102 102) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2463,Z7140,Z2463,Z2463⟩,Z3649⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z6719 u68 68),Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u56 56),Z7404,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4484 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5460 u102 102) u117 117),Z1108,Z1108⟩,⟨Z2035,(R (R Z6846 u28 28) u68 68),Z2035,Z2035⟩,⟨(R u108 Z3117 108),Z7835,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z469 76),Z4939,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1331,(R Z5603 u102 102),Z1331,Z1331⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6987,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3470⟩,⟨⟨Z702,(R Z5038 u117 117),Z702,Z702⟩,⟨(R u127 Z1588 127),Z5763,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2518 57),Z7183,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨Z869,(R Z5330 u93 93),Z869,Z869⟩,⟨Z1790,(R Z6747 u68 68),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7469,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4208 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R (R Z5336 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1813 u100 100),(R Z6753 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2825,Z7517,Z2825,Z2825⟩⟩,⟨⟨(R Z270 u8 8),(R Z4496 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1126 u118 118),Z5473,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2064 120),(R Z6851 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z479 76),Z4945,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1340,Z5611,Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6999 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3488⟩,⟨⟨(R u7 Z710 7),(R Z5052 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5770 u117 117),Z1606,Z1606⟩,⟨Z2560,Z7193,Z2560,Z2560⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4260 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z5364 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1842 u44 44),(R Z6782 u68 68),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7646 u28 28),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4560,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5514 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6875 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩,⟨⟨Z535,(R Z4972 u93 93),Z535,Z535⟩,⟨Z1385,(R Z5639 u117 117),Z1385,Z1385⟩,⟨(R u126 Z2386 126),(R Z7058 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨(R u71 Z748 71),(R Z5236 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),Z5821,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,Z7243,Z2620,Z2620⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4370 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1014 84),Z5392,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u54 Z1936 54),(R Z6807 u68 68),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2963 121),(R Z7741 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4616,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),(R (R Z5547 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,Z3382⟩,⟨⟨Z629,(R Z4996 u100 100),Z629,Z629⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5689 u100 100) u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u127 Z2433 127),Z7102,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3613⟩,⟨⟨(R u76 Z796 76),Z5271,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1704 65),Z6142,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R Z7297 u28 28),Z2660,Z2660⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4432,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5425 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z6830 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7774,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z440,(R Z4696 u117 117),Z440,Z440⟩,⟨(R u121 Z1265 121),(R (R Z5582 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,Z6934,Z2232,Z2232⟩,Z3430⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5017 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R (R Z5734 u102 102) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2481 108),Z7152,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3663⟩,⟨⟨(R u1 Z827 1),(R Z5315 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),(R Z6732 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7418,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4218,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),Z5344,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1817,(R Z6759 u68 68),Z1817,Z1817⟩,⟨(R (R Z2850 u56 56) u63 63),Z7559,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4508 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),Z5481,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z6858 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z484,Z4950,Z484,Z484⟩,⟨Z1361,Z5617,Z1361,Z1361⟩,⟨Z2325,Z7015,Z2325,Z2325⟩,Z3498⟩,⟨⟨(R u7 Z719 7),Z5202,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5777,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u54 Z2573 54),Z7199,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4272 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z5369 u102 102) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R Z6786 u68 68),Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R Z7689 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4566,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R Z5525 u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6884,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4979 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1390,(R (R Z5654 u100 100) u102 102),Z1390,Z1390⟩,⟨Z2401,Z7063,Z2401,Z2401⟩,Z3564⟩,⟨⟨Z762,(R Z5243 u117 117),Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z5833 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,(R Z7255 u28 28),Z2637,Z2637⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4378 u93 93) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5398,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u7 Z1981 7),(R Z6811 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7746 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4636 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),(R (R Z5555 u93 93) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2209,Z6902,Z2209,Z2209⟩,Z3388⟩,⟨⟨Z647,(R Z5002 u102 102),Z647,Z647⟩,⟨(R u84 Z1438 84),(R (R Z5703 u100 100) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2440,Z7120,Z2440,Z2440⟩,Z3618⟩,⟨⟨Z800,Z5279,Z800,Z800⟩,⟨Z1715,(R Z6542 u28 28),Z1715,Z1715⟩,⟨Z2664,Z7302,Z2664,Z2664⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4470 u100 100) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1080 54),(R (R Z5450 u100 100) u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2018 71),(R Z6834 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z7800,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R Z4716 u117 117),Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5592 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2271 108),Z6940,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3447⟩,⟨⟨Z684,Z5027,Z684,Z684⟩,⟨Z1555,(R (R Z5743 u102 102) u117 117),Z1555,Z1555⟩,⟨(R u108 Z2491 108),Z7157,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3689⟩,⟨⟨(R u65 Z847 65),Z5320,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R (R Z6738 u28 28) u68 68),Z1767,Z1767⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7446 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4230,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R (R Z5352 u100 100) u102 102),Z908,Z908⟩,⟨Z1824,(R Z6764 u68 68),Z1824,Z1824⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7592 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4524 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z6863 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3318⟩,⟨⟨(R Z514 u12 12),Z4959,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1368,Z5626,Z1368,Z1368⟩,⟨(R Z2342 u125 125),Z7029,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R Z5211 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,Z5791,Z1635,Z1635⟩,⟨Z2596,Z7208,Z2596,Z2596⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4298 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5376,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6791 u68 68),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2951 121),Z7705,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4590,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5535 u93 93) u102 102),Z1182,Z1182⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4984,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 Z1422 84),(R (R Z5661 u100 100) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2406,Z7075,Z2406,Z2406⟩,Z3572⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5258 u102 102),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u65 Z1689 65),(R Z5864 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z7267,Z2648,Z2648⟩,Z3840⟩⟩,⟨⟨⟨Z88,(R Z4414 u93 93),Z88,Z88⟩,⟨Z1032,(R Z5404 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z6816 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7751 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4658 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1228 120),(R Z5566 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2217 108),Z6909,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3415⟩,⟨⟨Z652,(R Z5006 u102 102),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5715 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2446 127),(R Z7132 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3644⟩,⟨⟨Z804,(R Z5294 u117 117),Z804,Z804⟩,⟨Z1726,(R Z6715 u68 68),Z1726,Z1726⟩,⟨Z2669,(R Z7357 u28 28),Z2669,Z2669⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4475 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5456 u102 102),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2023 71),(R (R Z6841 u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7816,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4933 u117 117),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5600 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6966,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3456⟩,⟨⟨Z699,Z5034,Z699,Z699⟩,⟨(R Z1578 u63 63),(R Z5757 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2504 u128 128),Z7170,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3708⟩,⟨⟨(R u65 Z854 65),(R Z5327 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z6743 u68 68),Z1787,Z1787⟩,⟨(R u54 Z2729 54),Z7463,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4238 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z5358 u100 100),Z935,Z935⟩,⟨Z1831,(R Z6772 u68 68),Z1831,Z1831⟩,⟨(R u120 Z2914 120),Z7615,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4539 u102 102) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5501,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6868 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨Z519,(R (R Z4967 u93 93) u100 100),Z519,Z519⟩,⟨Z1376,Z5632,Z1376,Z1376⟩,⟨(R Z2347 u125 125),Z7046,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨(R u71 Z740 71),(R Z5228 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z5803 u117 117),Z1643,Z1643⟩,⟨(R Z2611 u118 118),Z7222,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1005 84),(R Z5386 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u54 Z1927 54),(R Z6797 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2956 121),Z7725,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4599,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R Z5540 u93 93) u102 102),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2187,Z6892,Z2187,Z2187⟩,Z3375⟩,⟨⟨Z620,Z4989,Z620,Z620⟩,⟨(R u84 Z1429 84),(R Z5667 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2427 u63 63),Z7090,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3593⟩,⟨⟨Z788,(R Z5262 u102 102),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5998 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7276,Z2655,Z2655⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4428 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5413 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z6821 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z7757 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4680 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R Z5572 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2223 108),Z6924,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3424⟩,⟨⟨Z663,Z5013,Z663,Z663⟩,⟨(R u126 Z1541 126),(R Z5725 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7145,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R Z5303 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z6721 u28 28) u68 68),Z1758,Z1758⟩,⟨(R u120 Z2693 120),Z7406,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3955⟩⟩,⟨⟨⟨Z247,(R Z4486 u100 100),Z247,Z247⟩,⟨Z1114,Z5465,Z1114,Z1114⟩,⟨Z2041,(R (R Z6847 u28 28) u68 68),Z2041,Z2041⟩,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z470 76),(R Z4940 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1336,(R (R Z5604 u102 102) u117 117),Z1336,Z1336⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6993 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3471⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨(R u127 Z1589 127),(R Z5764 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2535 121),Z7188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩,⟨⟨Z882,(R Z5332 u93 93),Z882,Z882⟩,⟨Z1791,(R Z6748 u68 68),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7471,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4210 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5338 u93 93),Z897,Z897⟩,⟨(R Z1814 u100 100),(R (R Z6754 u28 28) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7524 u28 28),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z287,(R (R Z4498 u100 100) u117 117),Z287,Z287⟩,⟨(R Z1127 u118 118),Z5475,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2076 120),(R Z6854 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z480 76),Z4946,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z7004,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u7 Z713 7),Z5195,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,⟨Z2563,Z7194,Z2563,Z2563⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5366 u102 102),Z943,Z943⟩,⟨Z1879,(R (R Z6783 u28 28) u68 68),Z1879,Z1879⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7650 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4561,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5519 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z6876 u68 68),Z2136,Z2136⟩,Z3337⟩,⟨⟨Z545,(R Z4973 u93 93),Z545,Z545⟩,⟨Z1386,(R Z5643 u117 117),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z7060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨(R u71 Z749 71),Z5237,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),(R Z5824 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,(R Z7249 u28 28),Z2623,Z2623⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4372 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5393 u117 117),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1937,(R (R Z6808 u28 28) u68 68),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7742 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z386 u68 68),Z4628,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u84 Z1220 84),(R Z5549 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2206,Z6898,Z2206,Z2206⟩,Z3384⟩,⟨⟨Z632,(R Z4997 u100 100),Z632,Z632⟩,⟨(R u84 Z1435 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2435 127),Z7106,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3614⟩,⟨⟨(R u76 Z797 76),(R Z5273 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,Z6202,Z1712,Z1712⟩,⟨Z2661,Z7299,Z2661,Z2661⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4442,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1076,Z5433,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z6831 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7789,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z446,Z4702,Z446,Z446⟩,⟨(R u121 Z1270 121),(R (R Z5587 u100 100) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R Z6936 u28 28),Z2233,Z2233⟩,Z3441⟩,⟨⟨Z680,Z5019,Z680,Z680⟩,⟨(R Z1547 u93 93),(R Z5738 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2485 108),Z7153,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3665⟩,⟨⟨(R u65 Z840 65),(R Z5316 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6733 u68 68),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 Z2703 120),Z7437,(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4224,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z5346,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1819,(R Z6761 u68 68),Z1819,Z1819⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7583,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4514 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),Z5483,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z6860 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z486,(R Z4952 u93 93),Z486,Z486⟩,⟨(R Z1363 u28 28),Z5619,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2330,Z7019,Z2330,Z2330⟩,Z3501⟩,⟨⟨(R u7 Z720 7),Z5203,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5781,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z7200,Z2576,Z2576⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4282,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5371 u102 102),Z958,Z958⟩,⟨Z1897,(R Z6787 u68 68),Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z7690 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4568,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5530 u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6885,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u76 Z584 76),(R Z4980 u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1391,(R (R Z5655 u100 100) u102 102),Z1391,Z1391⟩,⟨Z2402,Z7070,Z2402,Z2402⟩,Z3566⟩,⟨⟨Z768,(R (R Z5247 u100 100) u102 102),Z768,Z768⟩,⟨(R u1 Z1672 1),(R Z5839 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z7258,Z2643,Z2643⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4379 u93 93) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5399 u117 117),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u7 Z1984 7),(R Z6812 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7747 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4644,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1225 84),(R Z5560 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2210 u44 44),Z6903,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390⟩,⟨⟨(R Z649 u93 93),(R Z5003 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5710 u102 102),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u127 Z2441 127),Z7121,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3619⟩,⟨⟨(R u76 Z801 76),Z5287,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1720,(R Z6550 u28 28),Z1720,Z1720⟩,⟨Z2665,(R Z7343 u28 28),Z2665,Z2665⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4472 u100 100) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5452 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z6837 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),Z7801,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z460,Z4924,Z460,Z460⟩,⟨(R Z1282 u93 93),(R (R Z5594 u100 100) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6941,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3451⟩,⟨⟨Z686,Z5029,Z686,Z686⟩,⟨Z1556,(R Z5745 u102 102),Z1556,Z1556⟩,⟨(R u108 Z2493 108),Z7164,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),Z5321,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z6739 u68 68),Z1768,Z1768⟩,⟨(R u54 Z2723 54),(R Z7448 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5355 u100 100),Z910,Z910⟩,⟨Z1825,(R Z6766 u68 68),Z1825,Z1825⟩,⟨(R u127 Z2868 127),Z7607,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4530 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5494,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z6864 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨(R Z515 u12 12),Z4961,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,Z5627,Z1369,Z1369⟩,⟨(R Z2344 u125 125),Z7030,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3517⟩,⟨⟨(R u71 Z733 71),Z5217,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5794,Z1637,Z1637⟩,⟨Z2602,Z7210,Z2602,Z2602⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R Z4300 u117 117),Z35,Z35⟩,⟨(R u84 Z1000 84),(R Z5378 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6792 u68 68),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2952 121),Z7707,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4592,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1203 u8 8) u20 20),(R (R Z5536 u93 93) u102 102),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u108 Z2173 108),Z6889,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3359⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4985,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z1425 84),(R Z5664 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2412,Z7076,Z2412,Z2412⟩,Z3579⟩,⟨⟨(R Z782 u8 8),(R Z5259 u102 102),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1692 65),(R Z5958 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7272,Z2649,Z2649⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z5406,Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z6817 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z7752 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4666,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5567 u93 93),Z1235,Z1235⟩,⟨(R u108 Z2220 108),Z6912,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3417⟩,⟨⟨Z653,(R Z5007 u102 102),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5718 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2449,(R Z7135 u28 28),Z2449,Z2449⟩,Z3645⟩,⟨⟨Z808,Z5298,Z808,Z808⟩,⟨Z1729,(R Z6716 u68 68),Z1729,Z1729⟩,⟨Z2674,(R Z7360 u28 28),Z2674,Z2674⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5458 u102 102),Z1103,Z1103⟩,⟨Z2030,(R (R Z6843 u28 28) u68 68),Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7825,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4937,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5601 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2280 108),Z6975,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3458⟩,⟨⟨Z700,Z5036,Z700,Z700⟩,⟨Z1585,Z5759,Z1585,Z1585⟩,⟨Z2507,(R Z7178 u28 28),Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R (R Z5328 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z6745 u68 68),Z1788,Z1788⟩,⟨Z2735,Z7465,Z2735,Z2735⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4240 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5359 u100 100) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,(R Z6777 u68 68),Z1834,Z1834⟩,⟨(R u120 Z2923 120),Z7625,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4540 u102 102) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5504 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R Z6869 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨(R u76 Z522 76),(R (R Z4968 u93 93) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R Z5634 u117 117),Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z7048,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5229 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z5809,Z1644,Z1644⟩,⟨(R Z2612 u118 118),Z7224,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5388,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,(R Z6798 u68 68),Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z7734 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4602,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1212 120),(R Z5544 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,Z6893,Z2189,Z2189⟩,Z3376⟩,⟨⟨Z621,(R (R Z4991 u100 100) u102 102),Z621,Z621⟩,⟨(R u76 Z1430 76),(R Z5670 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2429,(R Z7097 u28 28),Z2429,Z2429⟩,Z3595⟩,⟨⟨(R u76 Z790 76),(R Z5263 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R Z6002 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z7285,Z2657,Z2657⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4429,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5420 u93 93) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),(R Z6822 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7760 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4686,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5573 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2224 108),Z6925,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3425⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5014,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R (R Z5728 u102 102) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7147,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3654⟩,⟨⟨(R u1 Z821 1),(R Z5308 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6724 u68 68),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2694,(R Z7413 u28 28),Z2694,Z2694⟩,Z4056⟩⟩,⟨⟨⟨Z267,(R Z4490 u100 100),Z267,Z267⟩,⟨Z1116,Z5466,Z1116,Z1116⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6848 u68 68),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u126 Z3206 126)⟩,⟨⟨Z473,(R Z4941 u102 102),Z473,Z473⟩,⟨Z1337,(R Z5606 u102 102),Z1337,Z1337⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6994 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3472⟩,⟨⟨Z704,Z5042,Z704,Z704⟩,⟨(R u127 Z1597 127),Z5766,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2541 121),Z7189,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3718⟩,⟨⟨(R Z887 u20 20),(R Z5333 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,(R Z6749 u68 68),Z1803,Z1803⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7472,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4198 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24807 ok24807)
