import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32229 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227927) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1035945568885194763) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 9150620987438333214772) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 8781695088973470040072) (lf 15101304989) (lf 15101304989))) (node (node (lf 1400971) (lf 3195211) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 864776897073512476) (lf 3288670217) (lf 3288670217)) (node (lf 7047012421) (lf 8634085138372831739968) (lf 7047012421) (lf 7047012421)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 7822338313941447966760) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150639026026098540640) (lf 5302214727) (lf 5302214727)) (node (lf 129207851638955) (lf 7969903251635556663322) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 837756402579759242) (lf 864790093830291508) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094074917) (lf 1008900881242652716) (lf 4094074917) (lf 4094074917)) (node (lf 121510330671253) (lf 7674521149379438624776) (lf 121510330671253) (lf 121510330671253)) (node (lf 958547) (lf 8781541985277836836906) (lf 958547) (lf 958547)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 126450683117579) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779502624) (lf 8633995063081749282874) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025162911) (lf 8781316788803793485836) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7526974222789667537028) (lf 3408215) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044931881915957412) (lf 1116978477548650524) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047094281) (lf 9150539935839179931724) (lf 7047094281) (lf 7047094281)) (node (lf 131407143297191) (lf 7674728321559367811092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3557007381) (lf 3383707) (lf 3557007381) (lf 3557007381)) (node (lf 12819226791) (lf 1008898682219397160) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1044912087619141644) (lf 1712209) (lf 1712209)) (node (lf 61030076833871) (lf 7674755349754201849888) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 720662262378037388) (lf 1080962875676033076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752044182) (lf 7822284277342989189172) (lf 12752044182) (lf 12752044182)) (node (lf 122610110881943) (lf 7453223270889304653832) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 8560262124484747264048) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074084997) (lf 3522861) (lf 11074084997) (lf 11074084997)) (node (lf 810740302977712260) (lf 8855193845887406506012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161600707) (lf 9150639005135377612858) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 7305631306099873546252) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 8264916056523206393896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 9150548947436481200212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642341) (lf 7453232285785140805654) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954862087519248516) (lf 810740295393411083) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030849709) (lf 810742496966901804) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 891820486613844036) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994831) (lf 8560081973902582349860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805829787) (lf 954868683179196480) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 7896161325630509187124) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 7305703361494888349704) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712106216) (lf 8560226106682844512324) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 8486313007608072929308) (lf 1384489) (lf 1384489)) (node (lf 112163408068740) (lf 9150539929242110165056) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181475939) (lf 7674755338759085572108) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731785) (lf 3539307) (lf 2214731785) (lf 2214731785)) (node (lf 11068316686594672459788) (lf 7084387486198430908456) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323589) (lf 8486511197877514797142) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621465768) (lf 6272613645666841002010) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 172041) (lf 810742500255236140) (lf 172041) (lf 172041)) (node (lf 8855301943827497320592) (lf 7822284272944942678060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 963886882651390098) (lf 7305541231908302716936) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507192107217) (lf 7674755353052736733222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 53330676293661) (lf 1116998270033264704) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094124077) (lf 98962758123572) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043093) (lf 7453376393276635529224) (lf 136903762043093) (lf 136903762043093)) (lf 3227907)))) (node (node (node (node (lf 548875) (lf 3244315) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 126450683035659) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 7527136375461634375738) (lf 12819325087) (lf 12819325087)) (node (lf 1008927826794610844) (lf 6051198665889813790732) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347790445215167578120) (lf 9150449837458353291292) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5436399625) (lf 1053947873035321408) (lf 5436399625) (lf 5436399625)) (node (lf 108203214782563847118798918) (lf 7969714097152671875092) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 7896161319033439420456) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1080992560946430052) (lf 7449731143) (lf 7449731143)) (node (lf 1062978719843958954) (lf 7305649331493499338784) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 18143888236557) (lf 963869285364187188) (lf 18143888236557) (lf 18143888236557)) (node (lf 99517816152213) (lf 9150666019036560490540) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 6272586614173472079880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974931) (lf 8560199070791429079082) (lf 974931) (lf 974931)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1053968763756265483) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953567392) (lf 8855392020763685584954) (lf 12953567392) (lf 12953567392)) (node (lf 14967038111) (lf 7231799293808627335180) (lf 14967038111) (lf 14967038111))) (node (node (lf 253969) (lf 3359067) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1080949679992897564) (lf 1400875) (lf 1400875)) (node (lf 12101532535098593296392) (lf 1117004865827717196) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1071984270166769830) (lf 7969903248337021779988) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 83418980840616371454885892) (lf 810733704162213916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 1035920280117870632) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 936830094608564244) (lf 6510223437) (lf 6510223437)) (node (lf 13503521126143398363182) (lf 8560262115688654241824) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 990879889489035404) (lf 1116991671687872523) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120705077) (lf 864790091213045812) (lf 8120705077) (lf 8120705077)) (node (lf 118211661586583) (lf 7305658325498614562824) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 7453376422963449479230) (lf 958565) (lf 958565)))) (node (node (node (lf 13221601413) (lf 3260721) (lf 13221601413) (lf 13221601413)) (node (lf 10846892702916925472774) (lf 7084324429206577840156) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8338874188302428700867) (lf 8265060184905422045248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 7969732107153134878732) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695883) (lf 3506533) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 6862999535715749363752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 8486511196778003169364) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500738601) (lf 7453340372176197894166) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429642899) (lf 864783496760524840) (lf 14429642899) (lf 14429642899)) (node (lf 97318390276241) (lf 8633886968994110799916) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609906966672) (lf 1044942873944719428) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 8781559996377811468324) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579287) (lf 1008911878707740736) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124557991190806554) (lf 8486457135990288580660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901719) (lf 8560081958509419560968) (lf 8120901719) (lf 8120901719)) (node (lf 1007707) (lf 7969930297422576746566) (lf 1007707) (lf 1007707)))) (node (node (node (lf 79174032212100) (lf 3473729) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241189) (lf 7084387479601361141788) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 8486466149786613104704) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 7231799298206673846292) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 130303739125925) (lf 8855274917277769089064) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1117010363385938006) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355549880488) (lf 8781370839695903424538) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 729121) (lf 918828891312324652) (lf 729121) (lf 729121)) (node (lf 3959857203) (lf 8633941012189639344172) (lf 3959857203) (lf 3959857203)) (node (lf 102762974708232082422267924) (lf 5682263782215928414216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 8560262118987189125158) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 106113677910173) (lf 1035940071326973963) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575901) (lf 1116991671688183860) (lf 4362575901) (lf 4362575901)) (node (lf 123159866687700) (lf 8560181037701221892104) (lf 123159866687700) (lf 123159866687700)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 136348770959450) (lf 11476983971) (lf 11476983971)) (node (lf 1564831) (lf 864793389747929146) (lf 1564831) (lf 1564831)) (node (lf 53332690034719) (lf 7010429357724455305228) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 9150503880653881835548) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973352517) (lf 8855473088855513284672) (lf 5973352517) (lf 5973352517)) (node (lf 128108608643271) (lf 7010501419716539875348) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 8486457129393218813992) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 9150666050922397696102) (lf 14966989007) (lf 14966989007)) (node (lf 15906726061) (lf 7453277327278972731424) (lf 15906726061) (lf 15906726061))) (node (node (lf 10478020867438799962132) (lf 98965107015732) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 134152566636692) (lf 837768492777685044) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106488855) (lf 7453205256490795139080) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 7453367408067613327408) (lf 811091) (lf 811091)))) (node (node (node (lf 872488965) (lf 3162411) (lf 872488965) (lf 872488965)) (node (lf 99517145063587) (lf 1117021359777448042) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 1053944574500356154) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385031) (lf 3539291) (lf 385031) (lf 385031)) (node (lf 90068884532267570048622602) (lf 9150666010240467468316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 1117004865827799116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 7231844335302459260950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626117) (lf 954848892238331932) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446957) (lf 9150620980841263448104) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 891800695404544032) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 7969759141945038684196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4228128799) (lf 954865384912748602) (lf 4228128799) (lf 4228128799)) (node (lf 532521) (lf 9150449850652492824628) (lf 532521) (lf 532521)) (node (lf 972895731106496662) (lf 8560036922513145774088) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007253) (lf 8191264200311683235902) (lf 2007253) (lf 2007253)))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 6862999529118679597084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6778626117) (lf 9150503900445091135552) (lf 6778626117) (lf 6778626117)) (node (lf 123709622460577) (lf 7969759128750899150860) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 7896017203845363302440) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1117009263874310228) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161833) (lf 7674737329858134196246) (lf 7584161833) (lf 7584161833))) (node (node (lf 188437) (lf 92368305602600) (lf 188437) (lf 188437)) (node (lf 132503030833297) (lf 7822257251347178405932) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 1044953869060997208) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 7969786164642314584102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14966579351) (lf 1035933476740448320) (lf 14966579351) (lf 14966579351)) (node (lf 102816351084699) (lf 963869282344288308) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 7674701293364533772296) (lf 8120901717) (lf 8120901717)) (node (lf 1941725) (lf 8560262142076933308496) (lf 1941725) (lf 1941725)))) (node (node (node (lf 92368641532036) (lf 3227975) (lf 92368641532036) (lf 92368641532036)) (node (lf 2751782921) (lf 8633913981795782049820) (lf 2751782921) (lf 2751782921)) (node (lf 127008023109831) (lf 1008911876090445888) (lf 127008023109831) (lf 127008023109831)) (node (lf 55531981545509) (lf 7969669061156398088212) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879456909) (lf 3408241) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 7896071247040891846696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 126450683117658) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355992209000575549482) (lf 7453232287984164061210) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 50031738724379) (lf 94567328940076) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 918828888023990316) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 7453151213295266594824) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 7453340383171314171946) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123705863938193) (lf 963886877818667092) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564735) (lf 8855446060660679245876) (lf 1564735) (lf 1564735)) (node (lf 136354476007636) (lf 8191264170624869285896) (lf 136354476007636) (lf 136354476007636)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1053965467436007520) (lf 15235113123) (lf 15235113123)) (node (lf 35738356162593) (lf 9150449853951027707962) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 7674512144379207122956) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104984289445) (lf 9150539909450900865052) (lf 128104984289445) (lf 128104984289445)) (node (lf 5973254153) (lf 8265096220299510841420) (lf 5973254153) (lf 5973254153)) (node (lf 128108608413863) (lf 7453277320681902964756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 963862685274521640) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1103463281961631756) (lf 16040714443) (lf 16040714443)) (node (lf 1080994218401956012) (lf 7969876233336327274528) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88521223348365) (lf 1035926879670681652) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819161239) (lf 8633913994989921583156) (lf 12819161239) (lf 12819161239)) (node (lf 103367511405016791359471638) (lf 6125057697579801018376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 7674755358550294872112) (lf 2007267) (lf 2007267)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 6862945485923151052828) (lf 99517145063557) (lf 99517145063557)) (node (lf 13624713411) (lf 1116994970223149114) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 7453178237092054122508) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81605370723245044590002182) (lf 3408225) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 7527046293573482151976) (lf 102815948431523) (lf 102815948431523)) (node (lf 113813212455107) (lf 8265105231896812109908) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584161895) (lf 8560009908611962896406) (lf 7584161895) (lf 7584161895))) (node (node (lf 810733704834072708) (lf 1053928084040663068) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494582086001678942224) (lf 7084360466799689891884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353743) (lf 909820591069544490) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 7453277329477995986980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375596059) (lf 1053944576715079738) (lf 6375596059) (lf 6375596059)) (node (lf 1405189058732654632) (lf 918833286741590068) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 5973401685) (lf 7453250292487068925960) (lf 5973401685) (lf 5973401685)) (node (lf 7986798679) (lf 8560181070686570725444) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1122439) (lf 3506491) (lf 1122439) (lf 1122439)) (node (lf 15503532199) (lf 7896017197248293535772) (lf 15503532199) (lf 15503532199)) (node (lf 117111747289283) (lf 954868680830386240) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 8560081960708442816524) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1140957193) (lf 3391851) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 8486313014205142695976) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 9150666041026793046100) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506789404841) (lf 8560226081394077073430) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 188425) (lf 1080956277062172679) (lf 188425) (lf 188425)) (node (lf 132504104607889) (lf 8633913990591875072044) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 6051162634893771505672) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662138960) (lf 7453367402570055188518) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214830097) (lf 1080969473014235200) (lf 2214830097) (lf 2214830097)) (node (lf 102816283967642) (lf 8634040095779488186420) (lf 102816283967642) (lf 102816283967642)) (node (lf 794713) (lf 7969876220142187741192) (lf 794713) (lf 794713)) (lf 1949886))) (node (node (node (lf 352267) (lf 3408201) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575865442438) (lf 1080969471202115648) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 107598678058756990325784612) (lf 7305604288900155785236) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14026940553) (lf 3506545) (lf 14026940553) (lf 14026940553)) (node (lf 1062944631225090188) (lf 8486367057400671240232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1117021358502264922) (lf 5436465227) (lf 5436465227)) (node (lf 131407546245291) (lf 7453367395972985421850) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 85232590957989897410068490) (lf 1116987274916986924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824099) (lf 9150539918246993887276) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 5903633718300100444168) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367650955440) (lf 7969876238833885413418) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1008894837821505680) (lf 1053958870366240852) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1432179320012783646) (lf 1080962874132430900) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12765696389844702937114) (lf 8191291192222633558024) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260687))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1080981567642140758) (lf 2617548835) (lf 2617548835)) (node (lf 1581247) (lf 8855491096656953032756) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045))) (node (node (lf 1663115) (lf 3244363) (lf 1663115) (lf 1663115)) (node (lf 7046832169) (lf 8486367050803601473564) (lf 7046832169) (lf 7046832169)) (node (lf 4765294601) (lf 8855446067257749012544) (lf 4765294601) (lf 4765294601)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 918826689671823400) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690250) (lf 8191264180520473935898) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 837756402512576650) (lf 918833289358835764) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074901) (lf 9150593961442522431532) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834406084) (lf 7969669054559328321544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958515) (lf 7674755355251759988778) (lf 958515) (lf 958515)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 128652189450340) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 9150503897146556252218) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 6051207673089068548108) (lf 15101321423) (lf 15101321423))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044928033423917192) (lf 1008892085149630492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047159817) (lf 8265105227498765598796) (lf 7047159817) (lf 7047159817)) (node (lf 1071984270166999238) (lf 8191237155624174780436) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5704491029) (lf 126452897726475) (lf 5704491029) (lf 5704491029)) (node (lf 16040452263) (lf 8486511172588747358248) (lf 16040452263) (lf 16040452263)) (node (lf 5436465229) (lf 720657312494387220) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666995246) (lf 7969903254934091546656) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 990879889489084564) (lf 1080962875944468532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104465551376534) (lf 7896071253637961613364) (lf 104465551376534) (lf 104465551376534)) (node (lf 119311441649815) (lf 6272640657369000624136) (lf 119311441649815) (lf 119311441649815)) (node (lf 134155586912434) (lf 7305793463174249873470) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 9150341751067296202780) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 9150666026733141884986) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 7453205258689818394636) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 8486276985408123666472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 1080980466318393428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161893) (lf 6494019608349008805910) (lf 7584161893) (lf 7584161893))) (node (node (lf 1237015) (lf 810740301231980584) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 8264952087519248678956) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898670284) (lf 936856482887630916) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131407411994799) (lf 7453340379872779288612) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805829783) (lf 954868683447631936) (lf 10805829783) (lf 10805829783)) (node (lf 32439015923739) (lf 954862083089530932) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288983) (lf 7453277314084833198088) (lf 6510288983) (lf 6510288983)) (node (lf 16712106200) (lf 8560262135479863541828) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 139273) (lf 3309887) (lf 139273) (lf 139273)) (node (lf 26940786663461) (lf 8633886960198017777692) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561454579844) (lf 963875879414054976) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181492323) (lf 7969903243938975268876) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473609) (lf 3162479) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 7822257249148155150376) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 8634085150467459645526) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957033582760) (lf 7231844337501482516506) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 729109) (lf 837764098019508268) (lf 729109) (lf 729109)) (node (lf 8855301943827497287824) (lf 8265006130714777223212) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 46734814781461) (lf 7453115184498247565320) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107185) (lf 7969903258232626429990) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6509830161) (lf 954875280517398604) (lf 6509830161) (lf 6509830161)) (node (lf 4094124061) (lf 1035926877187555380) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930391) (lf 7674737322161552801800) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 126453166162010) (lf 11476967587) (lf 11476967587)) (node (lf 1564859) (lf 7822284280641524072506) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 7822338307344378200092) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047159879) (lf 1080969471202197568) (lf 7047159879) (lf 7047159879)) (node (lf 108203214782563847118798886) (lf 8191075026037589147668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 954855486019764264) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1117021358502264932) (lf 7449862223) (lf 7449862223)) (node (lf 1071985919098699946) (lf 7453223284083444187168) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 15944730714125) (lf 963869285632622644) (lf 15944730714125) (lf 15944730714125)) (node (lf 134152566751396) (lf 7084387492795500675124) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003002018649834291348) (lf 7453178234893030866952) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974899) (lf 8781559999676346351658) (lf 974899) (lf 974899)))) (node (node (node (lf 1597603) (lf 3326247) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1080990361923141643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624206496) (lf 9150539925943575281722) (lf 106115624206496) (lf 106115624206496)) (node (lf 1008928926440472734) (lf 7453160222693544607756) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385041) (lf 3391835) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 1116978477548732444) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101532535098593280008) (lf 1008918473428697164) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1071983720075411622) (lf 8191264177221939052564) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516339626131) (lf 837755301926486044) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 1080956277062664232) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965261) (lf 1103492969447112726) (lf 7583965261) (lf 7583965261)) (node (lf 13503516619794991923246) (lf 6494001601647080685604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302559) (lf 1116991672963498036) (lf 1302559) (lf 1302559)) (node (lf 434217) (lf 8486367063997741006900) (lf 434217) (lf 434217)) (node (lf 122609976533143) (lf 7453232278088559411208) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 7674737351848366751806) (lf 958549) (lf 958549)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7527046286976412385308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 918839883811356736) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 8560027917512914272268) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1302663) (lf 3539301) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 7047258153) (lf 7305793441184017317910) (lf 7047258153) (lf 7047258153))) (node (node (lf 14429708439) (lf 918826692289069096) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 9150395803058917769260) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898670224) (lf 936857582399258694) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 8560262117887677497380) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819095707) (lf 105562176782400) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 8634031088580233429044) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 7231979435594699227144) (lf 6510288981) (lf 6510288981)) (node (lf 1007675) (lf 8560226107782356140102) (lf 1007675) (lf 1007675)))) (node (node (node (lf 756683911430455428) (lf 3506497) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670247) (lf 7527109337371195686940) (lf 3288670247) (lf 3288670247)) (node (lf 6912925767) (lf 8634040102376557953088) (lf 6912925767) (lf 6912925767)) (node (lf 15772442819) (lf 7305586274501646270484) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436219409) (lf 3309935) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 9150422822457658785832) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 8634112172065223917654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 6272631660065350516762) (lf 1925227) (lf 1925227))) (node (node (lf 729097) (lf 954857688331354156) (lf 729097) (lf 729097)) (node (lf 1482931) (lf 8855301941074556616748) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 5903624711100845686792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856721) (lf 7453277332776530870314) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 123705863954589) (lf 1053954472319729740) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094074925) (lf 1008905279289163828) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570708) (lf 8781541966586139164680) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178765)))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 123154631262304) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 8486367067296275890234) (lf 1581121) (lf 1581121)) (node (lf 52232909938767) (lf 7231790286609372577804) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112710479126669) (lf 3375445) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289447) (lf 954848889621086236) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047094341) (lf 9150620994035402981440) (lf 7047094341) (lf 7047094341)) (node (lf 128108608643239) (lf 7453223277486374420500) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8634031081983163662376) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 9150666053121420951658) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 7453340377673756033056) (lf 16175177933) (lf 16175177933))) (node (node (lf 10478020867438799962124) (lf 98965375451188) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819259559) (lf 8264979113515059462196) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 7674566185375712411656) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 7674728336952530599984) (lf 811059) (lf 811059)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 1117024658312331376) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033730115) (lf 1116994970223067194) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 6272586616372495335436) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 6641602578033813061672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274597) (lf 7453205264187376533526) (lf 7047274597) (lf 7047274597))) (node (node (lf 117108525670533) (lf 85771235835932) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446953) (lf 9150638995239772962856) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901350691461298487312) (lf 972865488294707232) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 8560054952304818077732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6375612447) (lf 102263910252602) (lf 6375612447) (lf 6375612447)) (node (lf 8120705065) (lf 7822338320538517733428) (lf 8120705065) (lf 8120705065)) (node (lf 999917328870719638) (lf 8781397851398063046664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007221) (lf 8560199081786545356862) (lf 2007221) (lf 2007221)))) (node (node (node (lf 188423) (lf 3178809) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 7084360458003596869660) (lf 11342766243) (lf 11342766243)) (node (lf 6778691653) (lf 7896161332227578953792) (lf 6778691653) (lf 6778691653)) (node (lf 1013431976714764496) (lf 8560054939110678544396) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 33538124898341) (lf 810740297943646248) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 8634112170965712289876) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032745) (lf 7674755344256643710998) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214780937) (lf 1008898684836642856) (lf 2214780937) (lf 2214780937)) (node (lf 106114751733905) (lf 8264979109117012951084) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 8560081975002093977638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14966841503) (lf 1053947875249963072) (lf 14966841503) (lf 14966841503)) (node (lf 104466155454634) (lf 8265105214304626065460) (lf 104466155454634) (lf 104466155454634)) (node (lf 729173) (lf 7305793433487435923464) (lf 729173) (lf 729173)) (lf 16376496348))) (node (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 7046766631) (lf 8855274910680699322396) (lf 7046766631) (lf 7046766631)) (node (lf 963883583311200390) (lf 105559827890240) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139018789) (lf 5903651739295679725588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 3441009) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 864783493472190504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 131948912345178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355992209000575352874) (lf 7453250302382673575962) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 50031738740763) (lf 1035922479140667403) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 8265060173910305767468) (lf 1532083) (lf 1532083)) (node (lf 119311307530389) (lf 7674512142180183867400) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587536) (lf 7305793452179133595690) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 123708011454621) (lf 1008922874092453972) (lf 123708011454621) (lf 123708011454621)) (node (lf 11732417495893935505438) (lf 9150593965840568942644) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 8560199052099731406856) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 1080987065200279648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362575921) (lf 918836584605384762) (lf 4362575921) (lf 4362575921)) (node (lf 12913148743045081579550) (lf 7969660049559096819724) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447385737) (lf 8855401011470265925660) (lf 128104447385737) (lf 128104447385737)) (node (lf 7046995977) (lf 954875277900152908) (lf 7046995977) (lf 7046995977)) (node (lf 131407143526599) (lf 7453340371076686266388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8265105207707556298792) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 666609718919331852) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7453376406470775062560) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682645) (lf 1053941275965161479) (lf 121506840682645) (lf 121506840682645)) (node (lf 12752142502) (lf 8855274923874838855732) (lf 12752142502) (lf 12752142502)) (node (lf 119311441748167) (lf 6272631650169745866760) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 7969903263730184568880) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 7084306414808068325404) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 8634112156672061128762) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 6051252709085342334988) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187979) (lf 3440993) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 7822194198753371848744) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509478091) (lf 963886875201421396) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032807) (lf 6272631657866327261206) (lf 8121032807) (lf 8121032807))) (node (node (lf 954848892909928580) (lf 1116978478823964700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 91882494649641645491159056) (lf 7527082324569524437036) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353741) (lf 1103492970789290026) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 7674638258362913259556) (lf 16175194319) (lf 16175194319))) (node (node (lf 4228112407) (lf 1080966174479351866) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 8633995059783214399540) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 7674611221371986198536) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7969903274725300846660) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 810733700873879580) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289221) (lf 8486457142587358347328) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013430876934635680) (lf 7453340366678639755276) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2214731789) (lf 3441003) (lf 2214731789) (lf 2214731789)) (node (lf 11068316686594672508964) (lf 8633886966795087544360) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1495239061920055308) (lf 1008923970718351446) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136904835915945) (lf 8560262110191096102934) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5972877321) (lf 1080956277062172683) (lf 5972877321) (lf 5972877321)) (node (lf 7084346957107568115856) (lf 8855274919476792344620) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916691) (lf 6272523563778688778248) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 7674728331454972461094) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 4362346525) (lf 1116998268757737479) (lf 4362346525) (lf 4362346525)) (node (lf 855786745484361882) (lf 8855401024664405458996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 8191237149027105013768) (lf 8120967257) (lf 8120967257)) (lf 1818814))) (node (node (node (lf 614411) (lf 3424585) (lf 614411) (lf 614411)) (node (lf 57727649128485) (lf 7896071240443822080028) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466157489704943750) (lf 1116998268757950528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604253569890156580) (lf 7453178241490100633620) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 8633941009990616088616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1117024657037197402) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962059) (lf 7453376403172240179226) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 102815008792731) (lf 837768495797583924) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 8265105209906579554348) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237829) (lf 7231799291609604079624) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085497268139327664) (lf 8560172049193664806954) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1008911880453079196) (lf 1080980468130512980) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575611) (lf 1116991671688265780) (lf 12953575611) (lf 12953575611)) (node (lf 12765696388194831515674) (lf 8560226073697495678984) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455))))) (node (node (node (node (node (lf 155659) (lf 3293463) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1117010364661170262) (lf 2885984291) (lf 2885984291)) (node (lf 12953575599) (lf 9150639001836842729524) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3260747) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 8633941003393546321948) (lf 57727649128457) (lf 57727649128457)) (node (lf 5973352519) (lf 9150593972437638709312) (lf 5973352519) (lf 5973352519)) (node (lf 57731273252903) (lf 7453205263087864905748) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 8633995053186144632872) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1080990361923141732) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690218) (lf 8560199061995336056858) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1286173) (lf 954862086109429812) (lf 1286173) (lf 1286173)) (node (lf 3557072917) (lf 1116987273641754668) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 8559964864919107715080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007735) (lf 7969903260431649685546) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 131950724382820) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624206496) (lf 954865381624414266) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321375) (lf 6272568601973985820684) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980976582794) (lf 3473751) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881915957384) (lf 8486511165991677591580) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12101532535098593296452) (lf 112156897656908) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1071984270166999206) (lf 7674737328758622568468) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5704687637) (lf 756690508633669660) (lf 5704687637) (lf 5704687637)) (node (lf 16040583343) (lf 8855446054063609479208) (lf 16040583343) (lf 16040583343)) (node (lf 7583965263) (lf 891794098334777364) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 8191264183819008819232) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 990879889489084556) (lf 1116991671687872519) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362510377) (lf 864790090541957172) (lf 4362510377) (lf 4362510377)) (node (lf 122609976631495) (lf 6494001586253917896712) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 7453367415764194721854) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 810742502202318980) (lf 6641602571436743295004) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161633475) (lf 7822338327135587500096) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 7969714092754625363980) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302667) (lf 3424613) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 8855211866882985787432) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053955576194228362) (lf 1117009263874228308) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129454227497) (lf 7453250300183650320406) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5838725143) (lf 837761898996252712) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607919) (lf 810742497637990444) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008921229322190992) (lf 1103500669115629636) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040943823) (lf 7674755351953225105444) (lf 16040943823) (lf 16040943823))) (node (node (lf 12819112095) (lf 105562445135936) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550600218) (lf 8265096207105371308084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 7674638242969750470664) (lf 8120901719) (lf 8120901719)) (node (lf 136905574121688) (lf 8781623064364780814404) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 335881) (lf 3350935) (lf 335881) (lf 335881)) (node (lf 2751782949) (lf 8855247889082935050268) (lf 2751782949) (lf 2751782949)) (node (lf 954875284410613892) (lf 8265105220901695832128) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772475619) (lf 8191264172823892541452) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957257) (lf 3244399) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577771) (lf 8264979106917989695528) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 9150593984532266614870) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093864) (lf 7305631313796454940698) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 270345) (lf 864785690750451719) (lf 270345) (lf 270345)) (node (lf 8855301943827363070096) (lf 864785693166534700) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544308436063486623812) (lf 7674476113383164837896) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507192074449) (lf 8191264187117543702566) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6510092321) (lf 112159514902604) (lf 6510092321) (lf 6510092321)) (node (lf 4362575925) (lf 1053941275965472820) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930389) (lf 7969885227341442498568) (lf 136904298930389) (lf 136904298930389)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 3293467) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 128652189450330) (lf 12013838499) (lf 12013838499)) (node (lf 12819325087) (lf 864793389076840506) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034775) (lf 6272559594774731063308) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 918820092602056732) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973270537) (lf 1116998268758032448) (lf 5973270537) (lf 5973270537)) (node (lf 108203214755541699262988326) (lf 6272631656766815633428) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 8265096200508301541416) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1117024657037197412) (lf 14027448523) (lf 14027448523)) (node (lf 16175177963) (lf 7453232291282698944544) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143888187405) (lf 98965375369268) (lf 18143888187405) (lf 18143888187405)) (node (lf 134152566751380) (lf 7527109350565335220276) (lf 134152566751380) (lf 134152566751380)) (node (lf 1761367) (lf 7231844327605877866504) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 7453340386469849055280) (lf 1007715) (lf 1007715)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1080990363735162982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953452704) (lf 8265105217603160948794) (lf 12953452704) (lf 12953452704)) (node (lf 1843297) (lf 7674521151578461880332) (lf 1843297) (lf 1843297))) (node (node (lf 647185) (lf 3473755) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 9150620974244193681436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 864776899690758172) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 1116985074618499112) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1103492969715548186) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090855) (lf 7453232293481722200100) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214846491) (lf 864793392365174842) (lf 2214846491) (lf 2214846491)) (node (lf 8120606761) (lf 8633941016587685855284) (lf 8120606761) (lf 8120606761)) (node (lf 999917878962176198) (lf 7674593206973476683784) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 958517) (lf 7674755366246876266558) (lf 958517) (lf 958517)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 774704904525938716) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042021443) (lf 8486421113790339317824) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 7453232280287582666764) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1695879) (lf 3359079) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 7527082322370501181480) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1035944469373681748) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098345) (lf 7453367393773962166294) (lf 8121098345) (lf 8121098345))) (node (node (lf 963857191810515078) (lf 954855489308098600) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751766673) (lf 7084387488397454164012) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898653840) (lf 972891876976427088) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8855513644349823500462) (lf 7453250308979743342630) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14966579355) (lf 105562445217856) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276699) (lf 8855392017465150701620) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 7305766411889671651336) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915397509180) (lf 8560262136579375169606) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 92368171745412) (lf 3522881) (lf 92368171745412) (lf 92368171745412)) (node (lf 26940786663433) (lf 7822257242551085383708) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768159698950) (lf 8855401031261475225664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 7453160227091591118868) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940489) (lf 3342703) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577765) (lf 7527136365566029725736) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 9150621006130030886998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 6493992588950267789338) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269787) (lf 963864887586111532) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 9150449846254446313516) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 7231790284410349322248) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507057856689) (lf 7969786166841337839658) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123708011454623) (lf 1080976070084001868) (lf 123708011454623) (lf 123708011454623)) (node (lf 4094074909) (lf 8486511179185817124916) (lf 4094074909) (lf 4094074909)) (node (lf 136354006221012) (lf 7674755336560062316552) (lf 136354006221012) (lf 136354006221012)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1035951066443415563) (lf 15235080355) (lf 15235080355)) (node (lf 4362592305) (lf 8633941019886220738618) (lf 4362592305) (lf 4362592305)) (node (lf 105784551419033653416149022) (lf 7305577262904345001996) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 8486457122796149047324) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436383241) (lf 9150639008433912496192) (lf 5436383241) (lf 5436383241)) (node (lf 131407277777095) (lf 7453232284685629177876) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8855392010868080934952) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 7305793446681575456800) (lf 16175177901) (lf 16175177901))) (node (node (lf 10478020867438799912972) (lf 1035926879402246196) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819259543) (lf 837768493448773684) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151174) (lf 7969714090555602108424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 7453376415266868084784) (lf 679987) (lf 679987)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 6346436651858344083484) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033746499) (lf 1053944574500438074) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 7231817308207136849932) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 6862963506918730334248) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 9150639015030982262860) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273498665) (lf 7674566193072293806102) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 85771235917852) (lf 117110136348821) (lf 117110136348821)) (node (lf 91880723694654925561987088) (lf 9150666016837537234984) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 1044923082332766240) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 7231916400593078714404) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080595991) (lf 102263910334522) (lf 2080595991) (lf 2080595991)) (node (lf 991297) (lf 7896125296833490157620) (lf 991297) (lf 991297)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 319495) (lf 3211577) (lf 319495) (lf 319495)) (node (lf 11745435815) (lf 7527082315773431414812) (lf 11745435815) (lf 11745435815)) (node (lf 55531042086981) (lf 954868680159297600) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 7453277316283856453644) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7600842271574581133446) (lf 3342697) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 8264952085320225423400) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 9150621005030519259220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 108807751488355205487820840) (lf 7969903249436533407766) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 270359) (lf 92368305684520) (lf 270359) (lf 270359)) (node (lf 132504104607913) (lf 837764095402262572) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 7453340380972290916390) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1318945) (lf 1080969471201902599) (lf 1318945) (lf 1318945)) (node (lf 104466155454618) (lf 963869283015376948) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901717) (lf 7453367386077380771848) (lf 8120901717) (lf 8120901717)) (lf 16040845503))) (node (node (node (lf 106507) (lf 3293511) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 9150422815860589019164) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177349128326) (lf 1035933474257322048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134604255219359170628) (lf 6051225691885624573972) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 10805715081) (lf 3457393) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 8265006128515753967656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 136347495727194) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355992207350703931434) (lf 7453277323980437848090) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 85231410240267290920763402) (lf 1035922481624170540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 918828888695078956) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 7969660047360073564168) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085498367919587504) (lf 7453367404769078444074) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123708011454609) (lf 116557561495636) (lf 123708011454609) (lf 123708011454609)) (node (lf 11732417495893935505438) (lf 1035926877187637300) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765696389844703002698) (lf 8781559980984648679432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 4362575905) (lf 918836585276473402) (lf 4362575905) (lf 4362575905)) (node (lf 123710025162959) (lf 8191020978444014092300) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289417) (lf 9150548916650155622428) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047159889) (lf 8634031101774372962380) (lf 7047159889) (lf 7047159889)) (node (lf 131407143526567) (lf 7305793440084505690132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150548923247225389096) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 720652914045222924) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 7674737335355692335136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 121506840682637) (lf 1053941277911760948) (lf 121506840682637) (lf 121506840682637)) (node (lf 12752142486) (lf 9150422829054728552500) (lf 12752142486) (lf 12752142486)) (node (lf 119311441748119) (lf 6493992579054663139336) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 8191264192615101841456) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202319010) (lf 8264898035527627112476) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15235326147) (lf 9150620990736868098106) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 6272613637970259607564) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 7895981175048344272936) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 8486466160781729382484) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500754985) (lf 6493992586751244533782) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954862087519248530) (lf 774711504212951080) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318524526761) (lf 7822230229749414133804) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556881) (lf 909820591472197674) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194287) (lf 7969786163542802956324) (lf 16175194287) (lf 16175194287))) (node (node (lf 6375596055) (lf 1116994971498381370) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399019) (lf 8855355988668131672116) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973401685) (lf 8560054936911655288840) (lf 5973401685) (lf 5973401685)) (node (lf 13872496543863466164312) (lf 8560199085085080240196) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1368199) (lf 3211583) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 8264952078723155656732) (lf 15503581351) (lf 15503581351)) (node (lf 116561924366530) (lf 8634031095177303195712) (lf 116561924366530) (lf 116561924366530)) (node (lf 1859683) (lf 7969876222341210996748) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 11068316686594672508940) (lf 8855247895680004816936) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912724082885) (lf 1117010363385856086) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 6051252716781923729434) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 729111) (lf 1080956278874701864) (lf 729111) (lf 729111)) (node (lf 8855301943827497320616) (lf 9150422824656682041388) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134467) (lf 6493884492663606050824) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792259289136) (lf 7453376409769309945894) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6509830173) (lf 1116998269764829248) (lf 6509830173) (lf 6509830173)) (node (lf 4362575931) (lf 9150548929844295155764) (lf 4362575931) (lf 4362575931)) (node (lf 991321) (lf 8560172030501967134728) (lf 991321) (lf 991321)) (lf 15973728446))) (node (node (node (lf 1155211) (lf 3457353) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 864776896402423836) (lf 2751766537) (lf 2751766537)) (node (lf 5436399685) (lf 1008911876358930496) (lf 5436399685) (lf 5436399685)) (node (lf 13134604255219358924836) (lf 7674539170375017906196) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 14027071633) (lf 3473779) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 8855301938875533361192) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1117015860944076896) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962027) (lf 8560181047596826542106) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 102814874558611) (lf 837768496066019380) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 7305586267904576503816) (lf 121510599237781) (lf 121510599237781)) (node (lf 974965) (lf 7453376411968333201450) (lf 974965) (lf 974965))) (node (node (lf 1008911880453079184) (lf 1117009265149542484) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575611) (lf 8634112153373526245428) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 8781587002582412951560) (lf 15101305045) (lf 15101305045)) (lf 3326223))))) (node (node (node (node (node (lf 286731) (lf 3195163) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 9328951386) (lf 2886000675) (lf 2886000675)) (node (lf 12953575583) (lf 9150666023434607001652) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 5903624713299868942348) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217707533) (lf 3342667) (lf 42334217707533) (lf 42334217707533)) (node (lf 7046766601) (lf 8855301932278463594524) (lf 7046766601) (lf 7046766601)) (node (lf 7047094343) (lf 1035933474257403968) (lf 7047094343) (lf 7047094343)) (node (lf 61029808136231) (lf 7674566191972782178324) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9150503887250951602216) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1117019159478976612) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458493610) (lf 8781559990880253329434) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143888236565) (lf 954862086377865268) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025196665124454420) (lf 9150620983040286703660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 5903651732698609958920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974947) (lf 8191264189316566958122) (lf 974947) (lf 974947)))) (node (node (node (lf 1335443) (lf 3260711) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 136348770959460) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953567408) (lf 8634031091878768312378) (lf 12953567408) (lf 12953567408)) (node (lf 14967038159) (lf 6493929530858903093260) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044931881915941000) (lf 9150593952646429409308) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12101532535097922191368) (lf 1035940071327088716) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1044962122311188646) (lf 7674755343157132083220) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 46732801187861) (lf 774704907143184412) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 9150593959243499175976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 1103492969312894996) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666798638) (lf 7969930276531855818784) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 990878240020267148) (lf 1116991672695062580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532533) (lf 8265006135112823734324) (lf 532533) (lf 532533)) (node (lf 122609976631447) (lf 7231871349203642138632) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 7674728344649111994430) (lf 991349) (lf 991349)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 6862963500321660567580) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 7896125303430559924288) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 7453223273088327909388) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433739) (lf 3457381) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 9150359772062875484200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053954476615417994) (lf 1008922871475208276) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121032805) (lf 7453277321781414592534) (lf 8121032805) (lf 8121032805))) (node (node (lf 10256777031044682629126) (lf 864783496492089384) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751766697) (lf 8486313016404165951532) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080978823360118928) (lf 1103509465208782916) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16040943791) (lf 8560199067492894195748) (lf 16040943791) (lf 16040943791))) (node (node (lf 14966595743) (lf 1008911876090232839) (lf 14966595743) (lf 14966595743)) (node (lf 94905178115550791936065562) (lf 954862083760619572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 729175) (lf 7969786148149640167432) (lf 729175) (lf 729175)) (node (lf 1007723) (lf 8781695121958818873412) (lf 1007723) (lf 1007723)))) (node (node (node (lf 756683911430455428) (lf 3408193) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 22542605918217) (lf 9150395794262824747036) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924366468) (lf 963875880085143616) (lf 116561924366468) (lf 116561924366468)) (node (lf 15504007363) (lf 5903633724897170210836) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 3260783) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8633913988392851816488) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1035945568885309526) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465768) (lf 7453205266386399789082) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5972959241) (lf 864785695783780396) (lf 5972959241) (lf 5972959241)) (node (lf 1466419) (lf 8486367059599694495788) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 5534689829625983565832) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192074417) (lf 8560199068592405823526) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87046201075363972919820304) (lf 112159514984524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362575917) (lf 1080962874132348980) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570708) (lf 8191246156226359771144) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 131950724382810) (lf 15235063971) (lf 15235063971)) (node (lf 1564847) (lf 8265006138411358617658) (lf 1564847) (lf 1564847)) (node (lf 53332690034767) (lf 6493920523659648335884) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402149) (lf 8486421093999130017820) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047012361) (lf 8634112159970596012096) (lf 7047012361) (lf 7047012361)) (node (lf 131407277777123) (lf 6493992585651732906004) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 954855486690852904) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 9150639029324633423974) (lf 14027448519) (lf 14027448519)) (node (lf 15906726093) (lf 7453250305681208459296) (lf 15906726093) (lf 15906726093))) (node (node (lf 33537319477269) (lf 1008905281637974068) (lf 33537319477269) (lf 33537319477269)) (node (lf 1098977826827436180) (lf 7822257255745224917044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007699) (lf 7305793455477668479024) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 1117019160754192486) (lf 95119098552483) (lf 95119098552483)) (node (lf 1597507) (lf 102261293006906) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 5903651734897633214476) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385035) (lf 3490139) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 9150638988642703196188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243941) (lf 7453178242589612261398) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283283) (lf 918820095219302428) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 8855473075661373751336) (lf 62125695672361) (lf 62125695672361)) (node (lf 7584096337) (lf 891800695001890848) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 7453250307880231714852) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214846487) (lf 918836587893719098) (lf 2214846487) (lf 2214846487)) (node (lf 991285) (lf 8855301945472603127860) (lf 991285) (lf 991285)) (node (lf 999917878962176150) (lf 7969741112153366380552) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2040053) (lf 7969903271426765963326) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794660253702) (lf 8633850931400998748188) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5704884293) (lf 8855355995265201438784) (lf 5704884293) (lf 5704884293)) (node (lf 123709890896033) (lf 7453250294686092181516) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (node (lf 33538393350187) (lf 7822230227550390878248) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921869) (lf 1080980466318475348) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 7674728322658879438870) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1543675913) (lf 963862688562855976) (lf 1543675913) (lf 1543675913)) (node (lf 132504104607917) (lf 7527109346167288709164) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1103509466550960216) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7453277330577507614758) (lf 1974385) (lf 1974385))) (node (node (lf 12819095703) (lf 1035933474257109003) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 9150539922645040398388) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 7453340364479616499720) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 7969930299621600002122) (lf 2007277) (lf 2007277)))) (node (node (node (lf 92368641532038) (lf 3547567) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727649128487) (lf 837755299309240348) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023044291) (lf 9150548936441364922432) (lf 127008023044291) (lf 127008023044291)) (node (lf 1053968771877191842) (lf 7674521155976508391444) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 10805715085) (lf 3375473) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 7822284270745919422504) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 9150666042126304673878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355992209000575549514) (lf 7453223280784909303834) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 32437673631771) (lf 94567328858156) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170915) (lf 7822338316140471222316) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237843) (lf 7305577260705321746440) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507057660081) (lf 8560081977201117233194) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 106113677893777) (lf 1117004867103031372) (lf 106113677893777) (lf 106113677893777)) (node (lf 4094009373) (lf 8634085131775761973300) (lf 4094009373) (lf 4094009373)) (node (lf 136354476007638) (lf 7969903241739952013320) (lf 136354476007638) (lf 136354476007638)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1035951068926492768) (lf 12013887651) (lf 12013887651)) (node (lf 4362592289) (lf 8855301948771138011194) (lf 4362592289) (lf 4362592289)) (node (lf 12913153249393756454942) (lf 7453151215494289850380) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121808009) (lf 8855392004271011168284) (lf 97318121808009) (lf 97318121808009)) (node (lf 7047159877) (lf 9150666030031676768320) (lf 7047159877) (lf 7047159877)) (node (lf 131407277777063) (lf 7453250299084138692628) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 9150539916047970631720) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 666609718516678668) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 7674728328156437577760) (lf 15906480301) (lf 15906480301))) (node (node (lf 121506840682651) (lf 1035926877187244043) (lf 121506840682651) (lf 121506840682651)) (node (lf 12013854871) (lf 8486340042399976734772) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 8560009900915381501960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 7674737344151785357360) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 6641584557038233780252) (lf 95119098552453) (lf 95119098552453)) (node (lf 13356277955) (lf 1080966172667314234) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 7305604284502109274124) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647215) (lf 3342687) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 7084324435803647606824) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 7969714098252183502870) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283269) (lf 1035913683047514123) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494649641645491191848) (lf 6862999537914772619308) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132505178595533) (lf 1103492970520854566) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 7305703376888051138596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4228112411) (lf 1035930175722176523) (lf 4228112411) (lf 4228112411)) (node (lf 991273) (lf 8265060178308352278580) (lf 991273) (lf 991273)) (node (lf 53332287348821) (lf 7231889363602151653384) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 7822230220953321111580) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042021381) (lf 8265096213702441074752) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714698912) (lf 7969786150348663422988) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187857) (lf 3359083) (lf 1187857) (lf 1187857)) (node (lf 33538393350181) (lf 810740298614734888) (lf 33538393350181) (lf 33538393350181)) (node (lf 1495239061920104460) (lf 9150639019429028773972) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803303) (lf 8191264178321450680342) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5972959255) (lf 1053934681110429736) (lf 5972959255) (lf 5972959255)) (node (lf 132503030800529) (lf 8486340038001930223660) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 5903588682303826657288) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 7305793449980110340134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6509830175) (lf 1080969472745799744) (lf 6509830175) (lf 6509830175)) (node (lf 104466155389082) (lf 8486466143189543338036) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967257) (lf 7674728314962298044424) (lf 8120967257) (lf 8120967257)) (lf 1949918))) (node (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 7527136358968959959068) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 1053947873035239488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134604255219359170596) (lf 7231817312605183361044) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 864783494143279144) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1117019159478976602) (lf 1695823) (lf 1695823)) (node (lf 131407546245347) (lf 7453340374375221149722) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 85232590831888008332066826) (lf 1053936880133685292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 9150503889449974857772) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 5682272789415183171592) (lf 121510330785941) (lf 121510330785941)) (node (lf 1085498367919390896) (lf 7674728333653995716650) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 864779649745649808) (lf 1035944469373550603) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1432179870104141854) (lf 1053941275965554740) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 12765696389844703002650) (lf 7969930263337716285448) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 1117015862219309152) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362477601) (lf 8486421110491804434490) (lf 4362477601) (lf 4362477601)) (node (lf 15101321431) (lf 8559955859918876213260) (lf 15101321431) (lf 15101321431))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792726454291169416) (lf 1035913683048022044) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5973352457) (lf 8855392030659290234956) (lf 5973352457) (lf 5973352457)) (node (lf 127008828350631) (lf 7453367392674450538516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5704425491) (lf 3539325) (lf 5704425491) (lf 5704425491)) (node (lf 16040452267) (lf 1116985074618417192) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 720652914447876108) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897071) (lf 7969885240535582031904) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 121506572181645) (lf 1053941278180196404) (lf 121506572181645) (lf 121506572181645)) (node (lf 11946737814) (lf 7527136372163099492404) (lf 11946737814) (lf 11946737814)) (node (lf 122610110881991) (lf 7231862342004387381256) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 8560199074089963962416) (lf 1859763) (lf 1859763)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 774711505958748292) (lf 756690506016423964) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 8855491099955487916090) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 7231844329804901122060) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 774711500924616744) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 8634040113371674230868) (lf 129206509461699) (lf 129206509461699)) (node (lf 7047274537) (lf 7453223278585886048278) (lf 7047274537) (lf 7047274537))) (node (node (lf 954862087049461892) (lf 810740300963545128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751783085) (lf 7896017206044386557996) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579089) (lf 1103492971191943216) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040943847) (lf 8191147092427720228900) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375858207) (lf 918839886428602432) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399003) (lf 9150503893848021368884) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288983) (lf 7231916385199915925512) (lf 6510288983) (lf 6510288983)) (node (lf 136905574121688) (lf 7969930296323065118788) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1630343) (lf 3244351) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 810733701544968220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 8855392024062220468288) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 11068316684945203691532) (lf 9150395800859894513704) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 1008923970986836054) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355549880550) (lf 6125039693076896153626) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 270357) (lf 1116985075893731368) (lf 270357) (lf 270357)) (node (lf 8855234388183685070992) (lf 7527136367765052981292) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 7231754255613330292744) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 7674737338654227218470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53328528777233) (lf 1116998268757737483) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094124085) (lf 1008905279020679220) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509781) (lf 8781532959386884407304) (lf 123709622509781) (lf 123709622509781)) (lf 3195139))) (node (node (node (lf 1269899) (lf 3490121) (lf 1269899) (lf 1269899)) (node (lf 7046766629) (lf 8265006121918684200988) (lf 7046766629) (lf 7046766629)) (node (lf 5973270597) (lf 8486511185782886891584) (lf 5973270597) (lf 5973270597)) (node (lf 1892455) (lf 6051252713483388846100) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 9150449844055423057960) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 9150621011627589025888) (lf 7449747535) (lf 7449747535)) (node (lf 131407411765419) (lf 7674755346455666966554) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 711654513434574986) (lf 864790093561856052) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3557187621) (lf 1116987273641672748) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 7453160220494521352200) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 7674737340853250474026) (lf 958563) (lf 958563))) (node (node (lf 1008911880453062800) (lf 1008923973604081750) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953575599) (lf 8855473082258443518004) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 8560262102494514708488) (lf 15101305037) (lf 15101305037)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p32229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e440588e9106e0ac40a9814f05963c3485a8e94a28b19442a55143838e191c0fc447b80be11ea89dc17921f30acc87c880a90c722d4431510b861a01540db910b2276427a89cc26b227145060ac8ec8a27f10547b5513d861a06dc1e0909f07f244ee412890110bd44e61388dc2910f2194443500d8082403289bc1c301a944d6104823ea1c7438c1594fef81023fba899c0431ff5094602a8250a26300f481847f980823fea05cc7f9017144be07f850f01a944b607f912b8a220352864d0c9011d01ae14e806aa2531dc43715127807a4072038c043053a01c2034c0d5002601a2892c18503ed43ce02e90f2a24710d4887484b909602e2890c307213d447e07f911c91032444440511d81020c4c06a44c58106131288dc35101a944662d0839e8993020c264511780ba0c5406a51158062023a889c62d0c31444607982fa8ffb1ff405c510f8dda12da3f9c7f301714286850824aa20f441c05c510d8ee20d8a885c3c107e5442620c833a9097212c12751078ff221864748860a20b0bac854c77106bd1f7e00780b921521f7a881c8b51071440602d81d10b42053287fc1b700ee43fa43bc86510ed43fe1f9817510c622d440650c9a19202e23fac7f5017143f62aa860d0bed0ab603c82aca1f70f7c1f28c14a1f323a441b50f7907222d43f850f581e20bac1ad50f38d3211e2878c07d01e20bac8684067817e032c033504b8e361aaa3f4c7e9113522ae48b88aa920f242448347fb8ff602e244ac917112920c6418904b066943be12a839aa1db07cc21550eb807a03b480d50b581de42d2874c04100d9439e28980d4a1cb00fc03650c781da431a84cc0bf018a4262871c0b9215220ca870c90f1061415e0209056a1bf074c06a50dd840e1a1c12850db9202209285bc053017242dc0a348579242215a86cc0fd0ca207f286bc833217a0ce23f6c9110fd9435684d83389fe31e5c3e68ff111f5429e3cb90a71181434e81b8676923324643e650d1808e027a862c07900aa081c86282af1046433e48888329097212c41250cd83e610b2865c055218943263f9890f0fd5431e03e803d013d1fde3fb80b890e324044384829905222d443a50c5840e092a852c0592149430e21a859308d9430601f901ca017010480550bf81160cd43f690bd92222112033c03f00cd42ee01f80f500e142e6041850d01a920064808800a16f2004425c9010fed1f8e3f1884aa16b01f40cc9098a16723a440550b1883e0cd2410c90f104142be02c8066900f244440350ad81de10b2855c0b9100e42a648887f4830301fc0c04803900623a441350a7924223ea122c0810489429601e8068a067020c81950a38fc620a246cc91711b1428641480b90fc61fea122c31d058908f611e80170489060e03f8182a13f081c12441838222060a84ec335213702e4421890f0fe54266022809e80db0164036509780ba0c84104825e91eb1d6c3f3c7e711e93ffe0218ffea12b09ac345509380fe060a848c7350fb11f0e3d885e10f85423e10982150f45418e30390628fd31fa4486508d8f621f4a845c1dd0c6d422604984f4a10f024c303844b09e942163da86bb0f7906460b88190a1071ef43d387e5120941f63d9907c9227244c3e65081922a18d283fc7b908d6165283ec36b071941ee31b891591721f963f289150f991efe3d787bea0f308340165077808e08fa83ac635112a245c45c48139026225e4848896a0e71ebc36b87c0a0e3224c454c92111511efe36b87bea0df03ec1ad506d83e6196a835c5951126227e490889e909b2424426434586b20d1406a5069804e00a433750678c0e024c0f881a4a0cb086418f82c2a0c707bc04981a4a0c30c74160505f86360b0a45dc7bd0c6a153648389091175150e2a180c30a9941763d585b90aa2159282dc0150052117a82cc3d507b20204105831d0585046e2d585a50235415e02c829b00d941562ff81fb03f2071421350538712043409c5009887e4022828c0830a2a10fc264438b8f660e2a827d04f1bee121c6f2504fa08a37ec2458de2a09b0ce4410904b921e210a824c51b03a216ac3155047818603440fc5045893a12146f4504391d2200a820c475207f1a443d1503d86da0e2a81dc0c9019a00b281cc7a90cfa40de3e688c512122462106c20d041e1e8a81ac05f0a2a11ca819c517099140c602c80fd00d140be07a81c303ed40b628f80d4a057043c2b050298bfe13c2813c79d0b5d40962889023838e18aa810c4f90a65407e07a81c303f1407607a901b80b201a280cc109027507fe2ff84f483f707fc05f81faa02f1c5c3e947c58f5e1f1280ac7af0f85404e32490118a22152a807c7c30dd1403602c80f7052e01aa805c059053601aa804c0830a2a1302803c64f0fa53fe604184391ff14016287900380be10dc23a50018a1e152a7ffc05901f201aa7fec0590a1e11d27fdc05901f201a27fcc4dd0a1a13027fbc50f08e53fd630387d29fe71f344548ff19242244a7f7c31f05893fb610882c09fd71f2425786f29fd32414461c91711853f9e3e6883f11ee246a7f2c7171fc717fc3e94fe18f9212bc2fd4fdf823205fa539cfdf07ba0fa45394fdf950e0f8c60b4fdd8ab2156c0164fdb86621d727ecc7c90c1a15542fa4fd38b7e14a47e94fd78b8a175c63247bd8f4e1ef27eac52b0a5e32ba7e9c46b0949) (ReplayFast.packedGroup 6 0xc04001800b21fe0efc0db8077049e212c411882710421fb4403881b108602340bb81e71236183c296816921013e2e33f81691f0a415c7c486830d0a3e2c7be851d2185149e13584190602015412488272146208480d881b0ff6210c07c81e70a4e246a292c30104c6037401b82d920a90ce60a7826b029e3d9477988251c9e0e8406e8f71036e01dc69c8d3d060201548878db9006244fc88a88232146208419c87ed0ff6210c79784f70676414c0b58525011a3e147c184cb218a448e07e8544a22b3dc47278db9227e00c406e8301049208041018f2f20a6415416581611d2e012c1cd83890485414e0c2818b20a63a5a19cc03101ba20844218823103a1fb4180820305b208ac114833511d20ce422883e50a56135444688fea21f03d487cd0f91e5e4426020901aa1f30374180803704060b64124882310421fb4421808b066a0614209902e9ecb053c1808825040e3d9471c90dd85a243741574f65840e0c047b290dd906a436c1358248a193436c8904f6585660abc1e082d11cb520960a790eb1eca3e344128ef49ecb43ac7b28db922aa0e840e18d3b217e455a862c6470ca23e1c27e8f82a187168c23c50bf808a45727b2c14f21d63d9485f8dcf02ca3c4a85fc207060242fc1368d911b1610641e0916710bb0acc867885ca17f081c18091211046209c867886105660f04773841903620fda829d05307353d9610383011eca373c13691211046433c15782cb216a42860b08e9a9ecb44e410383012242208c86782b3055e0f041658d8b216a058473d45278a4e3e0a406c105123d053e7788f551e9a3d3c1e08309029e393416882b1106e218420a9166829f3d547a68f4f21d636ac0a7817582ca3c320a7cef1029e3b040e181b7078220340ba81991d2905d677883c1036e053c76081c302ea2036077830903ee3d94209880b906e21841f941759de204140db8309078206140ba880b1019184e0df861290630bfc418505580ea42fa827c0752191411602a90a090970154425504180be4102490c03f2035247e18490f8923b015489e491b8606442248bc07b221d244603d9122921f142c30d490980ae4372480c503218523de356904e91db181c82a406b80be01aa475c05f225d23a603a911491c70c1c86248d1893e4112379c7c70de51bd63e386f48de31f1c37846ef8f8e1bba2fcc7c90bf117d63e485f48cf31ea433c467b8f5219ea0bac07702e9092602a8248811f01d404742af80f20aba0bbc07702ed05e603b8178811701d404544b380f612ca236c05708d9093602a824c84970154125424f80aa093a0a3c053028d12c603d84b0896b01ec25a408d80ea02321c3c7ad070d15a63d585688adb1eac2b6456b8f5615aa2b3c7ab0acd0ace03c82b2896f01ec25b45fb8f9217ea2fbc7c90bed0f263e583c8878f1f2c1e343c58f960f122b2c7ab0ac90ac603c82b08cfb1ea433e46758f5219d233bc7a90ced231648488d091472424451487b921221ea416c909105922fe48488c49113245c444400f9202003a40fc901103d1ffe48087fe8fe7243c3f9486f921e238a436c86f10d9216e437885a90a321bc428484190de2102417c86f105d205e4378816917b22fc45e48af917e22ba453c8bf114d226e45f889a911b22fc446487f917e21fa40ac8bf1029237647b88dc91a723dc469488b91ee222a43ec8f710f9231e47b88c68fc324843f048d79242235a466c9211199219643288ec91ab219446a48b790ca22da448c865112122d645a88ea916723a4459481b91d2206a40ec91110391f3648f87cc91ff24743e648fd92361f323cbc8ff0f2d23ee47e87968fc323ec3cb400f8fc2003a8b3c3c1036e0c241f95165863a1cbc1fe82c8a2430154890516381da00f485750f38a1e43ca87ec7c921f941960409064a0bf020482f506181024182829c04b20a53fde02f8ff6a00303e4800501381fa404a260c0830981029e03e80a6814701f4051438f8f660e3a261c0830985131e04184c684bf017412f42c981020b22160c08105810b0e04082c2858b02041624fed81023fb2163c081058d16163d8858488eb017c23a406f80b201ba050c07d0141029603e80a4829b016c0a6458b8f62162a2c3c7b10b0d160e3d885828b131ec42c4438d8f660e321c8c7b307211f063d787c09fbf01fc7ef417f80fe05fa23bc05f08ed11e602f847888e7017c239503d8f6640f281ac43f2069458607c900aa2bf010c80e515d8332027a8adc4e50fa5456619290e6906320c4157515782c23a5a412cf6b00ee0f041868207104945560b28f0ea2a719ac01651518e1e1f4a41fc8f7107d209615988351202209284fc1651dcd209641280552272427a8a7c1bf1e0616ac2d08efb091a3c0204fc0ef00fa028404f8fe503f1453601780411e5e098c16c90bea2971c5c17a5125a24a06240c38e16a24b390c0c58e8490730c0c0738419066920ce15788331072244445a88450fe20cd404584132249452616882cd1c8d43e603c81b7078243e40ba50bda17a20ca8a3c833122221741fc513b80824072812c6492049441e00e802908e9434603b913a9ecb01e403e82b30562081416590d11e59053e08381b701c601441e080790606053c0bc8175030a184c7b281531e1a03bc0ad91431ec5184e3098147100a202e43183f88c27184c88383f8829f)) (q (ReplayFast.packedGroup 6 0x3dc01d83390596431c69fc0a306c20674422c7130fa508a607b90a4829f081418481050076247c114833881b31c4417c4003829e000c7a78ef51ed634fc02a830700ee3e1c6e1913902ca05ac0ac81611e223e6c7638e99038a42fc0848e552202053406c91211f3a168c85181b9108a3e527c3cf4f22ae3d3c7c380d71f223c440af89211d313e4606b8f6b060e43ac7c84f879e9e3dac1038077060e43ac72a8f871e2206b40af816902aa062474c8f9b1d8e00dc0849101039e3ce40a68f9d20ae168c7cf8f950d0a141c8224f879e9e0c1c7c3901ca2bb2194415515b809e117a8acc1cf00b645628abc26104ca43a479c51498cfe11d27ccc14d005211ca7c8ce5501be3e648998f910072430480d8e9900823ce487cc2d506713e1e01f80411d323ce4045c18b006d000e0a7800300aa0c040458d3b1de601dc13590f91b72038c0b2816b02b205847878f851d8a3a5c0e28109072a053488085a31f0e3df40dc85070ff6428c124820309063cbc7ba804b0afe449e7b88462a1f309ac77980770602015487c8f0f01ce06b40af816902aa3a5c7c28ec50212073c0a691010b463e1c7be85070ff6212c851868504923e2410190571e5d43e68938e4f01ea09ac8a490f91d8945260a89147a1823a5a86ec43708e540b61ca87a29ccb0c0434187530e49397e192902c8563146c1584533889a08b204fc70d0e11022e0018301040e4374001814f013e38e41358533011605948758d8a8a6734b40e280ef217e39ec0b090a51b150ac62d58478813f01e4001830100aa053c04f80e7035a0ac4135816902aa057c7318e2b1c2e073c084814d2202168c73291210a66397a158c09f0006053c87581650561438628d8472856306b4073807906020154135816902aa057c6f78d7f1ae2073c084814d2202168c6f891210a66378201bc2d5006d00c601880d90561000e77880031e9941562d58472a0a7143c2a2504d8ed61f4a792c4371a73167c23948e980561182045c08b1dcd20ce106823e904b1ebc3e947f186021a0c3a9904d04950bc609582310059027e001826b0117000c17f814f05e2038c693809f05e2000c41980fd01c6081c17f808b22ae209416882af1f16440c3f8852b11d1209602a807902d605647318e2b021244048908e650fd7436c412408b840e0bfc79282d101164384157408b8fd6038c168803111d2022c7c5818b0a563a9a419c09f05e2000c0a79053038a038c103805505fe01e4419816b02b2398c7158109029a440489085a31cca428c69c8e5ea0a7000c10382f1029e0714419809f1e4920ce07182ff00f20b4401888329e4b058470b4f1b83fa41540fb409f85e2038c00182ff029e027c693c07902c23a1402a816b02b23c8c75981cf0212053488085a31e4a448478d8831837214ce8518844813f0bc40718003040e01e40a781c501de414c0b080ef038a349c0b585331d523a4c023809f033a20c40fe86511d4e1f4c7b284951d3d20c60e28d27008e027c0ce80ef01c6081c03c841310621f4c1658f6501463a7c27284951d4d0bc6001820705fe0bc48a391491c85451e10382ff228e45246b1514781ea44248a35157840e0bfc730914985a244f28a3c20705fe452489e42f185e243ac6c84533840e0bfc166913c8a4f432441a42f1829e0714077853301d6449c68a8ded217e35c42938da1008e027c0ce82f10fa544fe19287d68a6703bc0a781c500fa000c8938d15217e35c42938da1008e027c0ce913f0596028c0a88d7f22b6016c26581c500aa0bfc03c8ded224220ac85188211122210c8ab8df50eaa13fc19d91470a65455e19280d509ee147c3fd914d837237c28a3c62d082607f289fc20705fe44f61578835225f436c12451158e4e37d2178c2f1221f139405150ff81ae406a87bc86d0f99435e19290c58a3a0352861c1c5216b07f482ac601034d414e85a8199059620c420981f69f170bfc86b82ae9a7306e4422c5070ff5023e0138113071a090a001c003011e3e2a40dc8a70f2d023e14182771ece415c7964003811e3c3400181651b551fb621b84628007023c78680e721d639340c4841f05a20bfc03c9055000620c2291c71105ed00de01b82050563022c87b82ae84530b2c0c290c681bb01e416682051061023e17f814f1036393416880dd011e3e2c13080f521763a540c5803501161fac87082af040a3cb40b7c041215d023e72682291e5a023c74a913b1a71023e72690c11b5608a4796804b038a023c209816f01fa3d840ac8ec1021205340b584891ec6168c7ae416f83fa05ac0ac8f631d821944084814d1ec2168c2448f5c811f00c402880dd05a20bfc03c833520aa211442181850fda433c04782b102d605640b78f631d821fcc0849019029a148c2ef8f611f1b03f40fc422981ba0b4417f8079006e08141578831106a207c1d382289f170a046d54f71887a10ec3d14f65808e0bc427480a29a7b0bc43e94d3982c236aa412c1b909fa1fda40dd0eb1b56053c0e28d3702c242fc74a48078c3e1f5a293c2ff059a00ec19cc205070a0abc114881f1069053e0a783391f1a3bd47b58309078206dc1038525a28e0aca1dfc18b10190ce6412814f06723d947b88f0f07420efc0b28db8877f393c78784191de606242928f2f01ba06dc03b8d391a7a0c048a685271f16062420c826b01ba) (ReplayFast.packedGroup 6 0x7140fe86490fae1da43f5c36106c60b2c130913c8a4b000c0ba803703ce022c030852501f607f4328891f02d63eba045c307040e015403c842310ba09c40b581591f5e3b2408481c3029a44042d18fb1224220c47d44061800605d401b81e701f601843f58317084607140fb81fd0332066c0ac808b00b604240a683950c3e1f5c329859d0bbe368409f80170026006402580d522fe0be43a287490f9e373e33787a29b431ecc1c587d305da1d8c1b0408b84e205ac76a864701163b5c0dc912e906f1d8c3eb47eb81f620dc3f585258356070c29291408fd70c1c02a807903fa247c7d6827102d63ebc32387ea923f09c43094525860e081c1e08524906f0c1c103805500f221747d6827102d605647d78ec9021244043f5cfb10fd64482133c6032119079e07d81e7084607140fb81fd0c02069c41b831700fa3d1c27b862304ce06e40b08eaa84cf0c5c133912e906f05640b08e6c83cf0c1c8c990a081173b4c27e8ed6806f05d4183820700aa01e4001808b006e362c6c881ad101a079c07f880b02d2055418b8def1afe04240e79101029a37c42d18de10a0e1fd43fd90cf21460abc8908909059609846fa876906bd206630287d283cf06b4183820700aa01e46f688371b9e05a40aa8def1afe04240e79101029a37c42c684fd0c621fd43fd87f30172433c851881911660acc8908615076205c40f34837835a081c02a8f0d09fa13ec6f88de1106e35fc08481d10b56053241bc207060e0f04159883710c2041c48f81db22cd20366c8815f1ae100de00180f702ea248401b4613860e462201bc0371dce057c73d4037a01a03dc18390a5224a0efc01b8e9302be3c2a1dfce1702be390a045c175060e081c00180fb077e022c8608d8b1a2a3c1430981f703fa06140cc8d63200e00dc3b78da105da202c391c31706c1184e183820700aa01e40d581c50386071c6e78d7f1be20f04083861321a1022e07d82070116362c6b88723030a203421181c503fa194472dc1631bdd1c8e07d8f911015022e183900d011639ec7778723030a00dc8988e388e4705440b18eaf1e02194480f408ba01a03ec72d808b084607140fe864f214a069a045d13101150efe00180fb02ea0c1c10380551cbe43046c58d151bda0efc78281f7030a06640cd8d63006e368440583170fa60bb41ad836104c20a643a787631be637d427f912f0e464532405c307040e373c8c283c1036e0ec44054f058846373c42ec3c110ba3e6a730c61f0ca5397e00180fb02ea081c02a814f1cc2362c6b883bf02a2058c6bf8def00b63c140c2880d0846397c85a4f05877e03ec8a181f71be2108c0dc84fd1e1a373a730c00302ea03ec183900d1cc239ec77783850076099419c803522be0b2c71c8ef9007a458c863819d01460a741c88ec189d63b047824e61800640340ba80fb1cb6398404584232185398673080029e37000c8b1829d04c200f480680fb02ea0c1c1038527020a247c7a18fb3070a460c051915f09d63e94760c70f0ce62fda72dd00d01f639847c8808b860e462c8c38ec11cb6022c7a14ec1840e09948bb4e6181f6429269bc26122dd0efe0d581c5038e373c78d8df0829f03ec1838ded1dfe3a9c8068f450076099419c8035059639848af90c7007a053c0ce80a31f5a13ac18b84230e260d820bac3bf1b5634dc0ba4e95888611043d14d37800603ec1df8dab1a6e058474a816b02b23d8c7608109038605342d18f5d0912120c2478f611eb23d9c328877103f2150c0cd8f2d89c21f4a78dc4fd1e190efe00180f712420efa786c07906120f048714ef181ee2482726c5ff09d50efe74a83bf02be3c321dfc003201a3cb474a8ef1040a03dc1148e4d077e3d5421181c51e35464e13891889d373dc422f4527840e149c74d51918a1e11d28c7c13f0c0a069287fc03f21fd443e177910ea22b390c01a8f0a9e433c8406d80e91cc13c8672180df1e414416130826504e636848828df2906b02b405580d7106a239415782cb06c21d3c3b49114a2af188c89087d710461cec867915706c1463674280db1c2d462e8c48e9b1cb600d47a15189840e149a406cdcf101a35c28c3c2651d2542fe85f90c6a30b081c6e785278782149c1595183840e0b2c89e51818e761f5a8bfc109039e0c5c07d842306c20d6c0a681fd0546187c8bec7670fad45ee28e8474a2bb0dac1c5510d92423a5a87ac0ff22193d2628d847a9e8f016c0e780d484cf099c0788307040e01e402a826104ea43d41ad83631e8e0b2c3b88767055e3d148ae8f48a2f3187c3ed51779c8e0efc74951758e1e1c228b9c7450fad3c1e28584fd1e0e1da477f515da19e13fc3fa4723860e1f546fa86830e4645748654e5f8846345418b830700fa34fc06a8da109ee099489781b91be2397c28d8df51bc21a1c47190cb059620ac1b0886522e31d3c392516fa2ae0d6a8b6c70d22d71cbc38351698026406a897c307040e01e402a912f0fed455e16582aea2730984857513784c2448287cc05b226d42fe1a391629017202c1594f9f8ede1f4a7cec64903f93e6e20991669f2b180c3e94d3f88460c5c07890f1008e0bac69f4f91884607140fb4f878e2a0be27b5c31703a644b27a7c1d31cbd3c4609d8141021a0e2a77ac6650e113b1e07b901a806b00d487c4e998e62035272ac58d0299370e01e8423062e))) (q (q (ReplayFast.packedGroup 6 0x1e043e644d78a52135a3c1c783136e0ff43ed87d90c161cbc5158d27126e247c504807700f61f242fc88ad115e222c47f87ef0f5627a430189f69a4f01dc03d86050c0e27dc50489e906721fbc68ac88b1159247e1f783ed12e6265c15e836d07a51e0e3f9807700f601d43c183e107c625cc49b86050c0e27dc50489e9067222b444587ef09ae28ac290872f10b30d3c3bb47838f9601dc03d807910b20f141e383f10f061f6c489860b115217e4504485980ee01ec42c885b115e1f343c088fb8bf628223f9c07b00ea1fcc51586130e261c3438a88df11ae27a45108a29111a13643d487c708aa27dc489897307c20f9c1f783eb136e273c49b899706da0ff409a87d907a60e3c18f883784160b0a3f9c7f3106e1fbc4f4870f111f28a44068a208fdf01ec03a87ee906f20dc510485d936e0ff44e74837911e2104446807500f21ea44068a290e2225cc41a88ff05be1f2c10e8227136e40f44cb48358e2225cc1f083e707d626dc4e7899706da0ff43ec86f907a5203603d80790a651fce3a7807b00ea237c46e888d0fe61c5c3878973145228843e387a911fa0f841f383eb136e273c4cb836d07fa1f6c3ec83d3063e147c3a6480b826a0e423ffc347084d1fce4f487ef8a5a135a3f5c07700ea0fa40f081928ec7115451046f38a22150406a452780f601e438d872f0a4d184e03d80790e1a288451485338cc21bd2293c6f314510efe09a85848673154c2fd422980aa21d443890a30fee001c12541ff80f614143f941e780fa03bc06a41998c0e418c06a807d034905d646988fa829f0f041fc4129898a132421c81fe820b071c07e912a81b70c0c20c83f2811b199438140718c0206a201ec03d0141018e38b84f280770a64854403781ee01c201ac23d047e0dbc1c64031859a08147c54003800600c47a680351b72455401a8db902d605640b08f851d8a3a5c0e18109029a168c7be80fb1a76122424784831f063e247ba87710ca2150c0fc86071e5900d607b80351e1e057c8864035806e3e0c01a80df0452393a01bd0c101ee3a5c0b181511f0a3b1432882290386407c03781fd053a0d543e081a70a86180c2f84035a01a3cbc10180551de63e0c1329147201a3cbc03b810500760e148af8f750452393c0c584d3011a1fbc3ff881f001e14cc09440318062018c01880d7006a00dc6c58ee701b6429471c4037806a00c405680a901ae05d40018037029e06646c8880b01b6078c18b81551ac644146bf807d00b604240e78f6b029a37c42c69121104e06764598618833343fc018414f860e203480680d700de406c130803d231a0efc06d9114806f00d40188003006e3bc46c880e91bd900de79080d7214a203201ac035006e43046c54037806a00c406b8175040e000c0f38317084607140fb819b006e430468a88350fa6436c3b7913706c500de01880d7000605d401a81e7038a108c0fb81992182358c06f8dec806b00c406b8175060e000c01b8d8b1cf64034777803b070a09948af8339006a3be41658e39218e06748b1803d07220a748188ec1014500de01880d702ea000c0a78613006e070c293842303ee07f430081a70ec6396c6b846138ca2149c21181c503f9149e183880b201a40c401e806f04c2462a0a7c03101ae05d40018527029e070c06f8613062e108c0fb81fd0c021fac68a8d631a7e1f4c177835b06c21db415147eb8386035c21181f703fa18040d387638386108c0fe8317060e081c03e91631e8e09848ab46138062000c0ba814f01be0c1c405900d0c26391c132918a8c27000c0ba880b201a149c3098185033a0e4478d4613a17e40ba293c0310a4e03a40aa8ed28a4f00c406b85270c2624846c846138a4e20dc01880d702ea0c1c103800303ce0c5c21181c503ee07f40cd8647073e1f5c3cd87d30ec61faa293c8370a4e3acc0a88e848a4f00c406b8175060e000c0a780df0a4e0c5c211885d038a184a42ecd7f1cda34ac715900d22c63afc1308dc28c2707f4323839f0fae1e843cf837506ee05446b88e1700b2457c03e803d01aa00b428e84488a4f202c80685271d923afc13286128a4f149c0a88e168a4f0c1c8b1826102a2149a41bc03102ea000c01b88371d660574791483781ae079c21181c503ee066441b815d1f9e037c73148379da6037c71541e7a182202a01bc0371d52054476a403782c605747364031806e00c40f3909e9063163430c41e7806200dc0ba81e702ea00dc0188165123e3c4a292c66d22a5079e183827102ca349a045c029021a043c23d80618d361e8a018c03702ea000c07d806102c239ec0188eff0116079c0fe865102d63c020f3c0fb019e03440e281c3038e3bdc7578f0302b6079c7808f072289022e183805500f2108c77b827102d605647808eaf224204240e190a322020534781914f0b461fec2838efa8063058473d8d2d01f60c1c103808b0a4a3bdc18b81c503ee07f40c28199033638e40b580310fa63c041658647106e0d82292c08b01f60c1c02a80790a4a07f4138816b22423c0485186471e0613f40df87fa8a4b03ec06781c71e0613f40f381c31d5d079e183820700aa01e40dd87fb2146440c69b912081170c1c02a807908463bdc138816b02b23c0475791210212070c8519101029a3c0c8a784fd0ff5018600180fb006e05d4183820703ce01840458525062e) (ReplayFast.packedGroup 6 0x194c1ca85570f6216b42c180612009462e48f9156915b23744564a93a31604840928a92a317297c0918bc6a313016c0a6802101a9461e02e825f004603528c2c08907de44528c1c7350fad45fe3da87bca2ef155c3d1516f88a645ae3308674a2af180432b515588061f6a8a9c4510d8e19d28a7c1c51be145362e586c3228f114c45745638f22158c33d51418d66197c89ec67509aa2234464513791fa222c26d51318cc2230446b86eea25f05940b5863ca2371c5c04e82f6a22b0654409856a9deb020c0408ef4a21b1b8c3e05105917e23ca881c07d01020d1c87fc23505e5438e3e38f43137118e63058638a1a3191c3ed50c78cca1cfc38550c3844619f285fc52b0eb13fc632f87a91fe138b63af87d69c5342fc71684cd1c5142fe26784d11d9d42f62969080a16b17a480a50a992463e12852c5e5202942862f190149f4b17fc7d2509f8aae187c2d7501f810601f401280130e1e407a7a1c70d1e85423622a8674a0c71e5c818c89b0ac940be30384f09f4b1c4c7d2501f88c613ca427c8c7109d3ece03e8081069e3d627c8c07d00fe3e427d8c5fd0bbe20327d7c5050e5222d43fd4fad9cfe06247044fa99f52088411389549f53250c11189929f4b020c03e853b09e13e6e33086769f2318040f981a49f17198436286769f1312bc2fa4f858b9e3e0e2a98566926324c40918121130d24c6494812512613df62a885bd0acd3d9e33082ab095e1bd27b1c85111393bb603e8021002601fc8c781a09dd701f4040807f1c623bac1688eec9ec31a3c3d14f5d91fa1f9c3ac4f598e2a0bda47ac8f511f93d5647e88c70ce93d4e1118a209e9b23743784f4585563b827a1c083010245aa796c6771e431b24360895c9e3708d417c4f13a01a10b2787c54b09e11fa63f485668ec71d8c48c4f0b92461592783c72f0eed3c163d387bd120a3c0e46187e50f1a19da780c31b0422097a77fc28b22693bee18a82090516097a77ccb0f08a22c0210bc21704321e8a77bc8ab117218da779c07905fe1fea777c209051e097a76bc505086a1a1c2364ed5861a06fc3fb462f8c5e1862764c0fb1d8b071406a4ec181f6071c06a4ebf8a3a11e2759c31305c63abe10582c09b9300a46e18fdd027536c66d88dc904e23d4a755c0f502dd36c6141826b050236c21dfc6010bbe155c1df4ea98cc219ea74bc4cf099a384a749c89711b5056e70d815b1c053a16385870f098139b628e87d69cc703f40778e188d37167c22187d70d3611d272fc5f30961396e025813e9beb1bb43934df181020c7406a4defa0a24024387870489cb139449b4117822e424a6f0c04f0059370e33387a29b43025417b4d9185fe0cd485e82ac9b170bfc10282cd055d35fe06980c31ae3097c00b90ae9a7f1d5419d4d3b8b3e34de28d847893d314544f44d2d879e4182695c2ef06cb03c4051435d86ca03041ae4d278852066c3e94a6d87f60dcc1e94a2b885a3dac32d4a2994da0fa46054a218cbe19da50ac8cd118128262fe87d2828317f42c1413d8282005409e4a01821605fa4fbc70d0fa527a621f8474939f22fc46d4467843a0e2a22ec45d0032119a4b9c8fd0fce1d7249bc0f30145248e44d88fe91630db41ec48af912a230c33a87910ac9223e1b6838e90b70db41c648358aae161a408c8fd11ba1bd2406c5570b091fae3d987d28f9b0af41ec47a583e610a23c1c8b90c691d8e44b85668c830d542164527902e1f321e4c23522b90f160f2863c832704cc2c440758b9a159c2b2811d089606a427a81d50a4218f2039ca09102222b446e807500e6064c3c1888e832701cc40888ad11ba28844068835145101ce03a8811115a2374039888e80eb2044456888b0792285403d80750bfe17f44f489f70ec61362039c81100e628ac3e488af078a064c3888972878b1f4c3d288fe83272044458885b102e22b441f83c9142a01dc03a807905ba0ca419889cf078a10940ea81f3032624da039c52700e5184e1a0911a80e728043e48073102222b446e86130fd61f62039c3c9142a188c3128811115a2374309883f124601cc03a80790c02190449b877706520d144e783e90fb20c5c06a835105ba25ca500c7d70a4f204445688dd0a4d26de39e873b01aa247c2a08656932f1cf406a491f83e207ac06a48fb826a0e3a470c3250e9920464088a0891bf17243de481187922854408807700f60ce42fc85fb13ee182c2a785551402177c2d68653200a160a408c07700f617f4408485d869e10b2408ca09067227da3f9c34f0855135e15e870487931fcc03b807b09ae28a41e487d30f6227dc510880d11be22bc19c8a088793204403b807b00f223ec47088df10b622bc50485f90bf60ce4305879513ee1f6c30283f1126e0f241f4885c91f7135c447481189ae28a43e3807700f601e440888ff122622bc46b86f50f2223ea408c07700f601e43bf87810dea237c50488af0bf5135e26b8a088f0720443e987b30f06265a1e2c07700f20fc41e283fd136d135e3e484d70fe601dc03d891f067242344fb491f91521fac40889130f4a1f4a408c7d30f661e6c4cb83df07d626dc4b987ef857a0f4a3f5c8af0fa61ecc3d2899711fe1e0e1ef83e510b9135e03b807b00ea1e0c49b86050c0e27dc50489e9067222b444584d68f071e0c4e7807700f60fa43f58811102e22a450487c90bf6)) (q (ReplayFast.packedGroup 6 0x4ac6297863ca55f025427a52ad87be305a955c31305914aa60f9918ca54f22ac3c152a597260f745d3453391ba14ca951c16d03494a861a382faa53f0e9c64a529d8aba00b294dc029003204fa94cc40b0fb901d63038905121a225445e8074a52f0ed45d45295876a2eb292bc6130eed48f62908758a2af495c91e47818ad61dfe44d88c88deb455c3bf87810dea4a4e45685faa2af244c40888a922ad4a4635b917e8b5b1e742d6528f873a4a360e4811102fd4a2e07e854aa5130fb41f28a88a50f1b043ad528594ce0fa45d841958a4e0652941c65f0d5e3d52940c9230ad549fe2978914a4fb16d480a527b91e21d6293cc6631021497610e925ca4ef114c33e527581fe0d8a838d02b0f4523de2af87a291a323dc46843398aa60ce48388564a4e7157c0a485b2a4e3114c4578904a4df013c231526d83c241ea935c3a507522cca934c8bf22dd499e28c8776a1ef43dc210526588d61a22931c45320b9498623986aaa4bf070406a525d86520bea92dc3ed07ca29fa408c7c7102149660f08914a4af0f7c1f68a70a4ab273c33b5253875a2bea542c3ed07ca2a12928c9050f79493e91f8b8b07c6294a926c7a92489492e53183e9175949261a78426a48f084418d82c8a48b1f1c3308810a4870f7c1f683e514d149063e587c7173148fe1f483dd14a148f65cc83e314c54636300918c85e308e41784f0d836e3c32047c109011d466e181919aa28311448a04d3f81d634fa76ac0551da918be27e862ea163039c858414f8612053a045c51d01151fc613787f0924303e449051dd8a424772900c3e30321065e0e08196a3c31c449004e41891e39028efd1df23c105e60dc817895bf0ed456f523b8f6245da764c3171d9100ee07f803a9237039c48d49178a0a245a488c5011221243e0df890e92130c2c484490180ae2402258c4f9096148e60e6817e9aaf181c6ab501f8bfe407a91bc1c30299481e3578a20a21f03cc887406b81ee01aa871c1cd240d39c63498e70a0cb1f2c8714fdf839a3f7a7f6c6fd20c93dfe18d8fec9eef3dfc7bb84831b7548d636c8474a2af1e442fd4f258a363c9216fc22705bd3f9e0f9915685bb3f9c16e523386e60e6a918c1251ef948be3db87bca45b1b6c3e0522b8d5a1f02914c4510ce9489e20187d89ea71ad47a952258f3e1a9a742ce850e09488e3d0839ea4430db41ea4839859a20e290fc20304ca09228cac207232928a651483dd07c629e290ec4551d51486e2fe85849acf058c6b352198d861ae43668d06a3bb12248f548f79dca23da468cee51bf623446ff4ee5a3ba3b9290bc5ab073d485636886cd1659484e66a84551965484633e91050eb53266101830d049100f6076803c951732640ee8a8aa41f00fc80c504f841608fa06fc0df09fe413a906c669005912c621984cd0961482e34a917aa0bf084482f5209861a212a903c1192125481607a806ea4071c3c33584bd0e0528fe51f9203148a089452652038442088c52f4a3f946a28fc1138a36832f065c0bf435b81f607dc0fe835b06c6475630091d4a4030af417a4e718f321e74149908f062a097a116c203049208b440e88229aeb35d40ac8e70a3ff16f42e191fd8b92332a8fdc043203547e607b91b0a34b1a1c8d251f78c0e06a28fac6030b1137e623e8df8a3e7154c2b251f1917218f28ddc2032375245648a863ca3df192c3e951ed8ac21e8a435c8bd10d547ae8f5849509363f2a8f5cfb509423ee27c0c30f060e3e028f4c5f10bde479e30185570b11364e6c68d9308fa363a8f2c47d1b0139062438e40a3c7122c24b8dd2a3c347847db84a31f71478624c849b1f99477e241848f091a3f0a8eec48d0912123c7e851db840e4112865c307219547666f4847f1bb9475638a87d2a377098c8d64f179bda13446b24f159e2a122478b4ee59dca127c2508fcc9dcb3f242518fca9c8312046eb4e378f3a16c26b5c7b31fe92036301880c9ad3381c0d78e028f171e2c772818b1c811e2e0c681871c6d16563ca878b0b29355e38b809d09e935566aa8d6b1aa606246b44d559aaa355c0c58d869aab06340c38d54a373089c33e498fa37246d43e091bb0dba47544a383a7134214bc4c751d7870a19e28eac9c90a5e275a8e9c65f0ce947462a8907ea397017c8e591cf8912473624a8e9ca397017c02c8d6d9ade11f46b651c180b601648e04ecb89123b2a8e4c1250ad9471e2a88564a38b05746bc51c1900647040af91c382aa359a8e0c05b10060164733cd7902a235aa401c16502c20564733414784a2200c0a351bf80be017439a86a8a37b102c1b983a2927f46d449f51b9a37246ee8da893f128f017402d836b073d24fe8dd8947074e24fa8ddc3b1075625fa8dcc7c1019a032c05e86dd0a963ad48da81fc9d6b016c02c8eb51b0205546c94eb582ca056475a51b7a29a1e0a40dc7b9103641fa8dac05d00b646ce20183a0a3630a7403751af8dfe1c0435140db8362036a8d6c301208946ae164837307a946a62d1814ca34f080c8d2c30f0495468e021806ca34340ec23a519f8cca1c2a777c6991ddd467606880c303f9466e20a8283067505e62f98178a33306fc18883f8820f06d40838146a32f1574223c4470f4546561838250a32706ec0a34adf87620e9c56f518f8f66405a8c6c1a500e2042c849509f8c3e201c8bc85df213e) (q (ReplayFast.packedGroup 6 0x4fce22785cb1f7d4fc638887d2a053024417b44b989723182765c5d51d9532fe2e98cbe9983174c6604129825240a29d4ccd90b7a33ba25cc5bd18dd04a609484b920653b3e01093a89d9717146294cbf8b8e32fa660c5c7198135ee7678ecb1af54fbe3309152a7db0e9c64953538c021f4a94fd29f18094c5e98b9352a7d72b7c5d8524ba49630129f4c6530cb6188c48f53e7886e11da9f2c6610ddd4f8e3598d109633154458c53e1a7a20e2a9efc5530aa2318a9eec61f23054f6e38d8806a753004c09f9342a4cb1c74932521188a648429bbc61f25954be69bb891285c34ea41704fe188a61b0c97c417b881a05ec1ea473d8e7a1f624dbc601136e1f5a29ec6af0e3a0b3a29ac53d0a6a035266fc5c919bd22b64568fe0a0ef082c83b53d9876a25fa2fcc6ef115a17e2999c7c726654f5e3d1920d8cce48329ead30d00592fa60278461005608fa426c84d17d14f4e82f83a2a7a308c411c802ca79f1154966921ca79b15746e153cb874e2f3a7b5c73523061dd47b58772a57f189c3eb42cf8f520b3c3f28913257e23c446b875b059a4ec2167c2cf11e2230c46c8f9b05a64ec2959d2b327614f263de8fe91f354f1e3898ff49207227c4814d159a2a13529e2c4550aa240c490e44d98f8e13629e1cc83074e2fc29e0c6c308a6174c97c53bf874e2f1299cd3390fb54ef645f9206957f089455f53bb8d9601949c990c2a77321fc46453b78c0e4c527eccba907ce2d1226cc4af09b13bde2e18ef71fb14ed60259134a76714b448a5255874e2f1a8dbc3a717990b5e2e791b6859f19843ad82cf05ae49549d852b183ca22e495852118d8648429d5c7a927554ec633086f0a75f0e9c63953ad87ca0fac5b253ab8f8e40dc8b553a99082232a16ec3e706620b729d3c52f25bd46de29791b6a74b114c8a680650a5e4e5293dc52f0d86453493d53a38b4a1aaa7a6c8fd0cc23d329d0c7d9273f147c3ed539d8a32111c26450c580be43129cdc02b0ac14e663598a20a72f17843e2539590f212aa9c9c8c910fe12aa1e2c52907894e467b88460a71f172c97d538d9d2a11ea9c5c7a9257d4e263bf867ca70f115497c5385a70218d27ddc11d0b6a159a72ec44f1f7e3eec2678e5c90d31f9c434538381a215129c0c71b0c161f5a9bfd3750c694df62ae87a2a6f712b422584eaa6f30cc447a5363823a41f27f9cff326c54dde45485f6a0eb113c29485cb20ea47ca9bac8bd11f14dce9b08049034d4dc629492de91df2334477536f86620cbc57a44c38a2e130a9b6c44f20b94dae48588d30d154da63058634a6cf04947c253658aa612bc2e5844f0a52159426a888b11314d8e2a985f6a6c3068c0d380ef01454d7e2d387a2a6bb1e24785530fa61e2ec41f38b4aa6b7175c62b51ffa3fe2fcc2e58bcea3ff175c2e88bc49e1f01f404180bb01923c3a8fec37907a532e665c85cb0bb647fc6604cb9997217449ad4cb9a3fa32e29adc5b919c94a9e0a683a09f9f12bc7e750fda1fa1834953531b898a145c98d53598cc61c7437853578f921f1c5f2535586da04d41c6535396920f9c5d6535195960f9c559534f8bb617245e9534d81e20d7a9a5c6cd18050f5e1ea83d701020de29a4c5c316f94d1e03f808107ad4d1605d80c503fa3bb21bdc0c30c550de61bc837b00594d0e03f807d034d4d060fe81a4a67f0ff4214533d8a5e3f6a99dc1a3034e03bc0fe4c778f921f1c63b53398c56147c3ec533787a63fb43d1533587fa1f6a999c91311523f82998c40b07394cbe21c84c2a5bf176496f532d8d4e1a94995c51d08e54ca60b685faa64f05b4992c37308160f52991c37308160f4a990c22707d640e2977c7c925dd49161b9840b24894c7e1b99244a63b077483d531b8a321f5a684c6cd0d8e342298cc30521394c5e1f283eb16d14c563898824a62715542fa5311844e0894560484d874e31ea3c9c84d0f260e1a922d24507a54c3e1f283eb16d94c3633487a2a52f0ebc94b53058f3a4c12985c3d907aa0c7416153099fd21ef255fc227157d4c1e1b9923aa60b096c35553038f623e563898f948917127424b848b1f694c063d783730f45216638a8858a5ff0dcc1ed52fd86960bea97dc45325f345bc818d031119133762a9855119b94bde1138225156d4b4e9698a4507ce294a97ac3e507da0fac52450898c0e422219cc45506714bce2e584530ac94bc621c926ea5df154c78552ed88aa22ba975c3fb25d3096491952698f561f1c9348918a5cf164c70e52e5a376382a966d2cd1191331e2eb8cc6a5c70fec970c355084d4b7e0f289149e171eac78552318f5623fc44d9230a5bb0d543bb52db868a10b296cd07317f94b5e29d877286870d5c1a180d4a48b417c919488d808e029a26cc4550f5623fc48c9245111a22fc26c82d52439111e2228446a5ab1b743e052d387de0fa459c52d186e60fec1ea52cf823a4b323cac8c91196214444d83870f2a15aa079c0f301414b3644d856ca4a70ea492952678a1a499a8a0c52922814b2e20587daa5930e9c6254923924615b2963c5510ec54b1622a91c6a58710fc28a84c2a5830f4c0e5817ea57f1f1c33090d2a57b1b4c35d8b28a5771ddc1a586e4a573183483d52b783ba245295ac3a7191949ae0ee8a80a49749ac64a454d8a9a1ef2542ca852495064e301845b03254ace46d88bf22d5) (ReplayFast.packedGroup 6 0x4cdaa28d451267d540639f8704a9ff0d2417d54fd81220bea40cc7b110310e4e35583930f4553ee2cf9034a9f3111426454f78f620e6c1cf81cf282e48ec0a654f588061ffaa79c3fd084d53c620592e885b70f8416d54ef842e0b0a457c8af24a153b638d87588d471cfc35148e9802e23a2053c045014d5106a20802ca9d7100ca74d155244e10a4213944f8a3e513aa73c73f0fad539631487daa9c7147c28b808ca9c31cfc35252658d724992a6ec05129b9537e5a38b9705562ff2a6ec05300ae35f26bcc1b5035a35e2a6dc7d1034922ee3db860d117553663e882f6a9af3ec42fe85df29ab01342c1506ba38e15448354f898aaa3e22798c6651e61534e30285889c9b14ec72654d18e5a0232a67c081063e516a676cced0b7a3352a66c30d049d532e16583bb05815326830885b04854e7e9cf874ca98f0c7c1644ee38a1e11e237ac7c70de939e632980fd0ca938fe3d587e49c6b0ffc3ec4b2f965e062c0c38e3e965f38d40c68ee29653385474181891cf11adea6294c7165e2cac35b8b28965f1ac43608b2ea98f1af436486cf1a095316a628b2d0d862cd2a62c6d10d963432a61ca2712f2089c4d54d8382aa05940b48d82a9831ec450454bf804a1182a5ec217058152ee34b825ea973085c83054b78d261e8aa5ac0bf01a2151a997c50d265d39ae2448e6aa9670054a5951c382be075440191c2a137436c8d34d91860a426c69f4205840a0b346c840dd9c1e382406e8e0ca96700a423054b181ee10b2a57c07905fe0b3484e54ad81f201baa55c71127f52a9655281e5150552a699d81c3034550e60889438a94f03d40fe54a58a2a10fc23d54a3847a44d4a50c36b00960e32a4fc0ff052242ba004c009001a4112a4ec1e503ba29eaa4dc50b09fe18d2a4cc50b0e55525e38a82f496eb1ab45ba87c116ed5256333846f0d4d524e36094918f523c143c3878521a52dd63638b74a91f04d483e548d8a2e13026e1c7b31b85522e3878824a91314ac22891058eb2441433a548784b20e820bac1750d11499e33286a48e63499c3988702a90b1cc438250df8a7e437aa41c04f1ca13d363d48f4ca9031f2c0ee83e3122951fe040807d05e624f2801c699200544ae07c805903a644aaa3ec0810636035291cc2c5058208643814eb5822248e24ebc72f0ee926863978704931f0d2c12140cb912a21e205ec98f019a032c05e893f13ae46d40fe93d9134e4b5475a89a093af032c05e91b503fa263c06680bd075e0e9c4ee92d513ae3ad62a58eb4a8f7114c7504eb58a5e3ad29ecc3af27b146ce2418fc0943b108c1524127824e15b24e4c05d00b61e7c1cf498f931e287402e805b076a46cc4e447e98fd21ef2a3cc715069e1dd226bc71109ad4bd63509408a51341f41205285a5124a1269fc3051a7d053e0db814e9e631c347984063813a018a969d2f525a548fe1f2923ea8ef042491b509f8bfa427a6e4c02b1b913ebe3d4907a89df01ec7d744ed89de1f44276547586061fec3f1919a90531a1c76b8829049d51ce3d487e49e071ea47815471869a0cfc06a546f809a3a6a861c899118e430aa36c1230ec551ae026905b027551a60ed8812a8cf178c3e25465a6da22643f3922b0eb1237e3db88dea8c708d41c554618e961f62a2fcf6b2121117e026845ea8bb061c2668f26a8b703f487354598b8a420a203c1f5080d10861f383310841265e3e583e30fc91cee39d8996a8af08d481e513fa27e1f6a409c5530246159c4099200a8ab1adc8415453880e1f643ed842928a3109ca27c3191d81101e203840501a9513620287d9063243b2a25c1f5085551261d783b7159d511e3828f7f0d55395e03f807d1cad507e8ef8dd9283e37faa22d01b054d16be0a485b1284216baa21c149073d5106a0688f6a87f27841d389aaa65b0964996543d8f3e0e72038c1f300e1508e0e090929cb706a40d2810b1cb50f5e016817d07ad4fae03f9093019600b21a0c2f905f60d041644adfa7d62b7ca114f2f835206940958f2e9b870dac6e154358e6650f43bb42db85560b6a7b6c3dd166d3cf69a48b829e7301942534f318e5a1c123c1c7e50c161e0a797c07f0059391e7238f3905a23cba72bc0bb018a4d02728c083286939267248f6d1cae0b5479e4e499c920b3416c8e509c9339241688f30a87b0c4c18c8704a8770c4c1605383817e4e0aa1cc1c9029935d66ba816102a2360aa1bc1cb212550d621c802ca8670d3c17d5431863a0b22157c6ed055d50be22284c0a85b1624a15c7a1071950a61cf839b284f073c0a654258642097aa11c3af076e2b2aa10c51b08e93e5e1b5839a9f270dac3d14dc59b8a3e4c2418f96a83f12046f2541da32245ec3bc541b98e247cc62b5419a81a1e8a378c8d70de1505e1cf9415822a1e8aa09c12b005950461b78371005950361ba940ca81f16743d14903920641faa02c5dd280950361bb802ca81714442a254098646097aa03c5290c7950162e985d9199512e676584b8a807157c1bb87a2a7ff18147ee802d025a16128ffd1ff07524ffa817c09d205d50063d0839aa7ff4d6c63085cb19094d6e2e8935aa7d74fac56f83ab15fd4ff60a585b29b6336c4143828304e636929fdc60110490436086810f0f454fe61bb839a80c7181c03153f783fa0682786c2071e194fce29493f2a7eb247c06a80912319))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c00d8a0d1e62281c3588a0a803724ac7458465107e13c40098e8b00fa008c00d802512563cbc30082d3142e22c4832807f034204d408e87a70596237426c83e711fe226c7a18f8513f1136604089d11e62274a169c4f100263a2c03e8023003600944958f2f0c0e22c403f81a1026a047441f82d30d920b2c1f088dd076a27144df89c309b22732364ce8b1256119641f83b50d92249a169c013004a11948328083010226c44d989af136a17542a98455279e12bc7ba8f0b043a0b4c790896292573a2c77684f08d9f1b3c49648dd8026008c3208811847e4572367c9d3138a26fc71989ac89e33a2c2788e4f1e8622c440886c9124e1b3c499892b126a24bc49c82ab07c212bc92646c9907e3ecc78d89490d922732367c6cf1162419441f87a711fa237449389510c82274c4e289bf139a3d9c4d649519f0e254450389b51c66288a4a8c83f0d9225444ab8f671289249e41f897112ce1b24320893c90233a2c2788e4f1e8622c441f87a7010601fc7738f1b1022249c5ba897712de3a244b14927924e020403f89e5135e38e40b881db1dc1249e03e807f0112357449389b903b605c47174d5d80fa02046ae81db1c79249e044808300fa12bc0ed8e42902324cc4958935125e24e449383dd0cc212bc15588109e3701f404087151e353b9e41f8f871dce24d436489249dcf3a2c41f808300fe3b9c364895112ae3a244a24ee7810601fc50389b514463a260b881db095e3b9a719c2ab1c65274641f89cd0d622742727c4f125ea3a2c41f80210026020409c899314321ac479889989c7326bc15589ea9c67020c03e808100fe02247278e33095e05c44dc4a19931a24a44c1899f095e38e2278d2f509e23a244c944f18e26020c03e8a1909e213b4301951c8d9f22c41f483ef07c626b43678962943320fc7d28a190bba148445887a70d8e24d4a4089b4943320fc3638a12942f20fc0408a191e62284c3588a169c73020c03e807f224a440c773818d1c71440e041807d00fe449473d4ee987d6249a745cee91d1620fc88192f5875e20fa881c9a30d82264a87bc7c90f9626ca854c3df07d6258a7c3c83f13ce1b244a54ee99d1620fc77489809e4301f40408f86931f004c011898f04813ba6774801300463a2c7d98243107e1ab479086d30d8e2552790c0bb00265112774ce8b107e0d5477486c9075e264a774c3af128526061da83af13013a2e745883f1dd21b1c4e64ee9876a20fa76fc3dd21ed3a2e1b586cf22ba2ca400984231dfe0e6a744c6c7107d149e29392008d9f20fc7d991031d1225543678a249d133c8441fd22b107e28426dac403073936ce4588db31379366e3059154907f48ac6cd893b1b6a287ca9089bd107e36cc744897907c241f408e813513fa1eac7c2889b0f9223fa744d22b22063ecca8f4db3943e1f2406280bb00fa01fc4f081fd1cae0f740d08605023a27f43d590a8907f48ac6cd893b1dda48ac6da9521137a26ac1ef87ad0f92031405d81fd1b663a241948e8b12f223f441f94c305b53a2e91583470756257a744c0c5017636d459481fc9b6748ac6d94e7380fa02042914d9ba456366c6d9d4671461366e9158db5143e077406280bb030a07e4a8d8d9b00fa0204011807f095e27bc6d98ee10dda3ba473988b1137a0aac4bc871705ee0be480682351b0e257c97a82751dbd39ce0c28021002601fc4d58139024239ca6d9ca1f03ba031405d818503f2546c0648021002617cc0b889bd116226ac09c81211d1618ac2cf880d1b663a22a8dc185010601f4010801300fe3b9c0b89125137a22c409c5467a4563d0c5138a330d5e28bc39f883ca3d70b541688e8e9b6b366c06480250d5a36d4a3384729b6b36d4a8d8d9b0192009439a880708e5467e3888ef4a1a30aac93c483d810602048cf46f185b60aac378883c854b09641524f5980fa02047ac4fad8d5a123c8f54edda1a21f1273fcfad1ce938ee71d8edd031639fa2f0c0c9018a17942f0862aa2d301f40098081004609041794d5d93660aac5064b298806109a3c5c78b1651356e03e80811ab3356c8b48d59059a35728b4c2d105aa36726cdcd9b017645a2339ce090ce6384a6d9c5cf13f9366e6cd951a9b47368c3768db2aa3f289c4af86c514655476012801308c5366e6cd90910d5a1f046dad51d144d366e35687c11b3626ac35687c1144e100c6da87350d520964365895e9b6b0dac06380bb0d5a28cc362895f04b2518c1b082a49b371ab43e08a272a3e1aa4913825913c20e944af48b1810201fc4584d5b9ab6366c16c8db48d471994351552180fe02041b983d8aa3f1cd4a8ec6c31465546ea8d922b0d66289aa8dd22b145d546612c834b0db20a82a8bc7151049545636387b7261245aaa89c7171fe9478615e91e12a230be407880a0a9131b0ca44550f8d5640d438151f1a29a47c27f4cfe90cf15436464889b23e62e92988c2590dbd2e0635586e496432b545f58223168508869888b8104422c82a85d163201a0bdaa84c1f30ca9429e8538674aa0f197c7aa55058c4e4602a81ccd10b9633f2663c5d1198d33262ed8cc895332a640928a66a89f513c3b952938e72516a7f5c7390ee936460758d908bf317e42578feb0f224a4a2fcc4af0bf10f1e1b482ab078d514637486a4a7430af415f823e9fbf0ff49d087db28a21f621e8c3d11fbe) (ReplayFast.packedGroup 6 0x362c3758def1c9e3882258c4b11c160a5434c8d7e89631454287851b09ee016407a81c51bde388425885911c1d12c618780f52016382410180551c2e01ec70e8e1904d603ac3aa915f1c263a5c12488231056436c44088910fee12c430890209bdf0c94905851d004a0352406c01b0d0a1a0c70a90d71c41051e710875509fe03ac33f82fd01a616344068e0300a606ec0038e0b06361a7c7068ef3116a1c943768def1c2d001e0dd8053000e1fdc85b90db00160942003c005000e051a406c46f101946b603c8207237646b4704826104da05bc6a95267a036354a91ac15b1aa5484e0d781b123f7380c1cc8e10a3b7054c70151c5822650528e1c3991c79466e0838e02a24b1bac164511f8d3235fc23a511380b203dc06a5103873242a60aa8e02a13712242468e190c8a386a828c07906121fda822c6eb01b9408e18083071c1e447c7064e23887e3fda6f0c281050e383c7388e1e84233dc46f0403780ae13e403d80e908fa12140ce8e131c36387401b8e0f04223fec3fb90db1c453fee0d581af035a380c70285a1022205327c3c3991c153b860e8814c9c4713e403d90571c123b847118e149dc334ec33f869925c9388e82b8e091c46468c7704e2384c20a547118e0b1c4232643ea8e1084230bf417f8301060a38347058e2104220a54a5d419d9e36381c31881b300f611f470984871c3e00dc707804301d213ec02b806d20ae098414a8e091c16080c18091ad017211ac0ce46338186169623e91fb1c2509ee68c8017005608541098f870422087406180f501f203dc70782f3042238341668e1b1c32381c319802b1a3211cc23a85a50d32196470f827b15813e1e5068473018642ba6b8c209051a097a43ac4311c4203d41918697052a35c2218c5910862383a2c8c29d240910c607a84311ff642bc7118e18886303d48fd8e130b22010470482631c160a54037426384c610c434388752146469a797d1f91c1d16462c685911f0e380a2c8c5930b2238748fc85111c1e3cbc70c4f8781ea070c0a680151ff642bc70c8e23053a383a2c8c58d0b22164c70d8e1d0c8e408a7c2c0f500b243e406a8e03038e4b9a7bac3031c213d2e8af8ee89e5f121c70f8e2324093c6e244847d1aa6457c7094e239c4626c62448d5290771bb46c5883b10ca26c2774c4811c253b9e28b94f89dc311f47094ebd886626e47094eb780f2476a75ac26f04c609b470f8e091aa63ac48b08e189d63121c70f848920ae354a753c4dd265d3a2e07381b305893a2626e8e129ccf3a2470690cb1056219473387249d13146c0e980591be20f3c07a8e07035e060c7014e678dd6393e3768e43a0a2385a162c7530d0609bc1808d2d00f201dc0038e0d1c0a1fc412583cf063a0b2c41582c510ca1bac3924d2d8602015482287fb21aa080410388b5059638343928d2d20c21bac1e5930a9c73145402f87530d0609bc1808df11c1a081c86587f110560b344328e090e4a1bac96184dd1c26126c8848d52820b071c28d805f0d2a387c00d8e39020a035470c80f50942354a71ec1591c0538e634a8e1f0d42382c137867f064a0c7c39c8e111c1a432c86d8847202638643ab919a9c5f07540d781ad1c0638148fb8eb49c4f34643e94e23860a1d5413080eb052a0a6c7058e090d0e469c23e90db1c26211c8af8df58676107c7034d95a01a099470448e5a01638241319120901b0c4427f847308ea16342d585a30cfe387470d81bf0e5218bc45988e68c33388407c8ff70a1e3ff42c685ab0b4619fc70e8e1b0a1623947088311037e1ca447388b30c3218b42a585450f7e2034a0248e59c42073c07c850f00b637c4706830b1fee16ac70e850b1ffa19fc4728e1f0036035419083171c161a9470782070cca09bc264824b1c2e20ac37688651cc9239671081cf01f2143c02d8df11c1a0c2c7fb85ab1c3a142c7fe867f0d3245843488e0b1c1237bc70b86ed0e4a099484d88e49abb006c3a887531c32383c18b88ea88631a1c218850908d932962c685ab246a38742a5850b037e444a64dc40b0fb21cbc98f4c31986237642448fbe986311f42418df693f31f1c4fc4c1d871641f45bac04b02752a365468ca51936312ca348c1c952b0f941ef8c0a947b321c1d38bf49447288c1d783a718a1288e5cf83b5177d285e4ff83e107ce2e2a13cc28504f23d2a506c59b0f4516962d2908e9417282c6ca81591d6d282e0b591c4940f281c16a82cd1c4d281e71182d11d7927fe1f283eb07be2d324fcc7c90f9630c24f9c60709d527c60b281591d61279674b8ea093a7274c75384d11c31274e26984cd1c2d27463d98209048127169098d069387006423a49bf8c4646024dcc043215d26d67808efb05f126ce1a5834f0f5e1ecc56f49b1861637d24d7c3e924b126b6396926687a70f640e583d2931f2a540928a6092fb25f40f281dd147525f657a81db1479258656592f715ed200e40191c31ccd254607b91fa9273122423e8ddc9267124c7e441e183c24802496c135125124ae854897d07c22582367c6cf12cd24a63029342924f3c844c78f5891bb23741f68ee891bb24a41f78960907f1e9c83d409f8106020404f46c98f961f1c4dc44f189e216ec2e689fe89e327c42e089f289b314b431e44658aa216ec2b3401b907e1b1c41f801b0d9a2892169c5530246159a00dc83f0102)) (q (ReplayFast.packedGroup 6 0x11d4061849f1aa60a548574431805611da029c05300aa3e1c701430b8942387a157d117053b03ec1de403b862600ea035c51d005e0c648898013003601ac70f4273890a3852134c0ff236108ae18c90e683a300040e1c16b1aa506ae18582ae82af00bc17e83052226383a074c26904de38248068e0e805f00bc70e81d11c0622446a980011c0e08ac70a80d1017e055c80d8e1b003234e2017c8911aa600bc70c80e5045638540e18e0b0356034405f84fd2212406c7048019008611d4709867f092603a48dd8ca481d300bc70c80e5045638540e18e0b01a201ec03b80af1c2e381421f81c90396380c70880070b1a11ca072c0e501d238e2126c0011c0d08ae0178e19136200bc70c80bf0b4900be0e18e0b053a387c139802f13aa383c14e8e1f1122354c0e18e0b017e4034704820304560932017c8911aa60004703802f215108ae2188c98805f070c70581cf1c220c340e48e051122354c4ea8e0f201a3824101882710c2208c40e829d1c3e000470381ab017e033c899901b082e442c3398017005e0fcc70694cb0455326633f86851ffa38524eac1c31122354c14e89d519320ca415049d5817e442214ec8911aa6000470381c31c16346414e8e0f0602039c4ea429d81a202fc067829d0ee20d7c2a58fe5296927564488d5322c238240008e070386382c0aa8e03039e07240e889d51c22381470e90db00ee3b544e3c507138e38524eac1c3243e382a4e3c50b0a06388470b843f241500ee171803a8c331da42a544b1842e0b220e1c4b11c0e00040e18d3e896332640d581d502ca354c14a829102aa387c7078e03083e039c0e781c903a238442128e051c3a01dc2588e1909fa18c43ab947513aa271c32b87d10ef512c664c81651aa6055470182911c1e0a5470f80bf2266406c00c84b11c421d4c77486191c2912c664c81651aa60a548998e1302d2386c0aa8e031d2e12c470a4e978d42168c7714e6581a202fc2a54e4f81ce038c71cce070002354a6c5ce13200a385264ccc991b1537be34c825e9b1722446a940059c0603ac0024d3f800a380a652cf2f1c3d326605f806e85070a0c70748d582d2381a448c1651c0e070c71e48758a12142c2828e151c3a53ec70b485fa1ba384a406c05f003603546f882fd06420c5c7068e0b1c1e081c406824b01c620ac43284a11cca38643768e391c2d207e8578d52900b147423d427f80360bf435688eb1c2a09fc3a8c48f1aa509fe13f80eb81d6380a13fc2911ffe387c1cb949f00823824339838f04fe2b5c3e083af16591b5613e8e088c6703ec87c4591891238521dec1651c0d0ab624a8e12849313e421984b282df0a54083c4871c3d03ae00081551c0d00068af8e13000218cc70a406982de3822000c0690002457c08380eb2409041e70f8e130a1e041a075c0eb038601a470f801b01ea016412a80d48003380c0009204838316447fe400181d60ef470882910002383a075c0691c3e03d4705920504c207041248e1b22be1b5470a82ad203a44247068019005e3824339820722f64cac33f85a32196380c411881d04560b340758e0e8dab457c709863380d212c62408e1e849301a470f915f092e384a0e0d15f00d2387c70981c1092e386a0e0ce210382384c0348e1f1c161a0c902826101ea44ec7048673234e1204249882b1c2a386446a850f0ca21b542a287bb23d1070670980691c3e1d3c3a88e19092e386c3289001096101a60e08e1500d2092470841c181ea07047058295223e164600c90ae838303d40e08e21241610c600c901a838348140e08e11053a383c21880011c0510c607a900b1c12481413081c11c22326486d8847053a383c20a8d3f1c32143c41388b303863e6480d80191949092643a8e0b04924812034c4311c420ef470580690a2618cc70c43bd81ea164485782951c3e0ef47a58e1490033c6c70c45918086200414a85911c3d200600b832104be200470f86990d2e38542188e209003010c2c8ce13077a12c62408e14877b016407a81c500360c8406a850f1c32457c116c4931c250706258806881d7457c8fc8e131c3e03ac70881c508464364083c4931c3103ae07b814307e201bc14883a08017126c23a84371c250006000800582b2354a000c1bb01ea457c884901b00de384c70480190002217c1de400184c2200486d8001193216347058ff7052a38642498e1e8003017c0dd8053020e464c702815502b2040c00280010016381c6a9915f038203d4884806f1c120984116885f10c6207c86d8c991c160a541488e1f1c1e19cc181822b059a3834a3e84f70a1e1fec0758e18845b05646a981551c0e03d40378261221238240e081bb077a383c148829d1c16387c1868673045a0e9c1f983bb21250ef61818336855b147407a80590102453c18f8e1101aa43e418681ab0382380c70282ad100a218c851921f1c1240347078337882a0fda156c1070b1a407400c932a849303d48058e0904c2326486d8847104e410c41190cf053a383c20a830d040610c471082491c1a020418f82ad01a207040e18f8523363812156c31f010203d402c94cf1c3218cc06a4249886203d48058e090d5a345c68d82cd055a0cdc19a83bd01d63d72034c0f500b207141248e150862388419280688493016407a914f1c1a402c7049205053a383c183820304c207141248823219e) (ReplayFast.packedGroup 6 0x382c02a80b921661ff444380af0186040c00a80271c2e053c16483bb02f2387428d85111c2a38640bbc48924cd053e70b8e2109ee01dc00780550ffa221c3fd88b50dd6036c2f98e1d0a36144470a8e190d0e10d4392852b0965036e27b8029002a12dc25a84330996118470940af89ee040c013851d0a3e146470a8e1d1c2e17cc0bc8435015d00360598e0b00aa044470280770226003c081802707e206dc00680ad02ee42cc0a784f70a3a147c28c87fd1c2a387470b88870be605e421a83c101b612da0a7c00d015a044470283f10166382c08a81130042009c68c814f0cfe01847b08e151c3e05bc17f8185836e003c014820707823adc86585011046385c86784c90dd60aca0b7c02f04de09d470791131aa5053e014800d015a044470280b31c16044c08a8021003a00bc06a818502ee21841f88027049a05bc0a78e0c849b015468c86eb0f461bf412642ff9c1a19cc0b7424d9e1a38320c2cd19049a061470e42518b4a1e8a126cd1903be385427d8e19049a140470b424d849a14fc39784c283bf16ac4024177801a02b40888e05036e02cc705805500ee0454089800f0052346405c81df1c3a05dc27d84f91c2a385c2d58061294905de0148113022a00340888e05036e01dc00780b31c16015405680b90042007401784f701aa077c70e8849104e0fc40138d191c32398c89680f91c0e383c6a9841904da0cec3a781771c2a140470b824d0cfe432c70686ff02dd09363a686fb0f4505de68c817683bf34640c2c5071c2a05de030917a815b0074010802f01ae039406a85131c3100360888e05036e0fc40598e0b0226003c081801d0042009c0178e21001a035c07280d51c32143c288850d1c2a387470b86870be602b447388852932244406dc6eb02de3832056c0e51c32144470e850d1c2e17cc05690b3116605dc30b81850c5a077c8238e06801b38840888e05036e02cc705805500ee003c12682ff0ff602e43fb90a3116621c406d858d06063854343846d001a0942181c58d022238140db80290b56168c70e8e1b0c5e464470c40db8222381403b800f036e02cc705805505fe1fec45a80290606387406d868708ee385206dc00f29321bac06d43038166382c02a81111c0a01dc00781b705fe1fec85180291e9238543439209243e3ad41388e091c1e40346a942ff8226044428585090a0a387470a8e170236529206dc1111c0a0fc40598e0b0226009c0b780db1c19093671081111c0a06dc1f880b31c16015408a8113001e00a40138d190f4619940b78e0d040e0f0412682b30dda385c81987dc84ff044c08880290a1613fc2848e1d1c32385408d8ff6849b01dc00790cf0fea14242828e431c2905be1ea82c881b746544138861029d02ce0888e0500ee0454089800f005e34641cc87a31c2206dc1268e1500ae036c12c80b10cca388405992470a1238341e0816f0ff6218c8b38413082a105c707835b1c0d05be9238e0d002a0074010802f01ae039406a90af1c3214346a98e171bc21bb457340db87320074010802f01b6035c07280d51c32144c28887dc81b7009c12f824d1c2a015c0888e05073238440db8113022a34643d18077001e036c710816f1c3213ec3fd886304fe105c78d8e0684ff06dc007802722ce0fcc70683bb0dfa531a0b7c1111c0a0e64708824d1c2a009c12f80db1c420074010802f28b6144c70380d501f205946a940db84c2015c0db8077001e00740108027005e14243fd80b910c61f8c85988b302de386413f80d51cc603fc7038e0f2162105c06d82cb22ce0eec1608e0c84ff386428481b7001e040c68b8d1b0a1a144470b8e1d0be605dc48783f70c2e163c4d7416f82de26c2126c3990226045468c87a3029200a434f880508f6146c3ee40b78d3e1e8a057c4b707764492019ce0702a6354a007c0af1c4200cc39f800f05fa009c12f824d1c1e0c0c05b424d805e0932057c3111c2202bc007424d85260a4470f8d5304fe06762508e188067003c0198e21062202de70880af8732380c88181591c7100ce05785130a3a147c28c8e191c2a387470b8489006502ce1bb811107320f52057c00f05fa0084013802f015e0b2470682ff0612383c70891132386354a057c02105fa007401780d5001e00a400a80271a320de405780b10e9a097c1ab840b1eea383a058c69d0f4502be17e80270232102c8d592fe801f0bf40148015003a0084013802f1c160c3c1868301060e38847088e0f1c1a207470c800f1d92444c7038d5301620de405982c30c261d340578d1900c21642059ce0b061a38441878e2101661f5470e40b39c160c1c706830f1c421bfc70b86eb061a384405883cf1c0a0eec1808e0f0042003c00e8ec91c0e207470c80b70166040c01486310be605e44078887116e12dc30a84350b1a4cac70a40b19c160c04707802f00420bf400791131aa60c34708801d1d92381c1838e0d061e38840138d1905920ddc33980af822a476a007c00f1c1500ce0ce8d52801f0c3c71085191c2e147470a84350a3e387400e881d1c320c1c70683011c1e0c3470880b7016602c405782fd0206009c3a282c305920b8c1dd83cf1c12381410185f302f22024407800f116e00cc30b8d530c62093240ec30f1c4200bc28990228ce71bf43d145a58a3210c637d84c8842710c468c8213042a283470d802b002e))) (q (q (ReplayFast.packedGroup 6 0x1d94289802f02ee386c0ec81d101aa020470681b91c161a5c0b741d180b2016c91a41b984d6386c3b281df0372107c0e88e0683bf432c33f816e837309ac1808e4f0371076672782fd064a0c7c1918e111c1a382c20a826b224206e686d8847066a0b347049161038505de3b285130a96151c7078e4f005e19143288e1d1c0e271c0d9841f03b2382c02a826b037219fc0ef8177064a0c7c7088e0d219241420bbc74d02ee03520efc05900b634fa0ecce0f1c9e00bc02e83230d2e461ca3e828f0e9a098482241b99c9e00bc8d681651c1a354c040831f00b203520dbce1f0eca144c07f82691aa606162a5816b1c3619441de41798a8e17fc2a54177a03e179436f416fa02a1b7a08dc77105260e6493a8e1108260fda08ac00d005e3952089cd5301ce354c7278e0f062a382c13a83191c421a0c1898e0d2196209c43083171c2238f4006802f029a16ac70e9199123a040e1dd80e081cf123c70a40e1a126381205cc14d1c0502ce07f822a815f1a1c75a80098452002423640ad8a22191431540778a1e3862006c0771aa60004703800d215101de0068e3c801f02dc23a400d801e040c0148d190222044c08a8e0500ee003405780ad1c420c64192831f0646383c7088e0d1c16393c1e08055016602e470a81df1c3a094470b81790a0642aa05cc00d015a388418c8e0f0646382c135831f1c1a448400680ad1c420c8c7058055022238141928e11063e38341e082070632383c72780af01a601dc00780291046436c86787f705661404375816e816700340568e210646382c18f8e0d0632383c72783251c22034c0888e05022a044c68c867f00c23d8470a8e1f04de0612056c00d015a383c18983151c1a382c0598823017219fc8ca40b98166208c00680ad1c1e0c5470583131c1a02e44848e1481730034069910681670444702800d015a383c18b8e11062638341e083151c16081c069800f0052433c15986eb0dda05ba056c00d01a6045408980291a3202b470580b31c2a02dc0a4847a81670444702800d015a382c1908e11063638341e080af1c9e01dc00780b31aa6014428480b910c210541fa40b38222381400680ad1c160c84708831b1c1a0f0408983db0182005489c8e110002381c20c8e4f06520814704828d084a2b82056c00d01820054056826104da207a056ce4f015e003406981111c0a01dc0078029015a387428580b31aa6038470a91491c9e3adc706831d24123842070ce4f0d0e46ec7048eb101b71fe470c40b3815e04447028077001e02cc70a8687109502ce00680d3022a044c014802f1a3241047cc8e1f0b46128c70d40ad805202b427f85091c3205dc70a40ad80aa393c057800d0222381403b81150226003c01487fb214602b470880af0222381403b800d01a600a482a8e150d0e4822056ce4f01a6030418e82c51c1a387c10388e5234a354c0568e14815f003406980c10222381408a811300520074010802f016a06e40d681b71c3a381c7088f4f00023b241908e211aa6383c705826d015a3854244848d1c32386c71a90d8815b00bc68c880d0b56387c81f847a801b04447028029015a039c70a800d0372415470e400d8042007401780ad01aa03847038e6301b638843198e0f0eaa13fc05780d7001a38440598e0b0222381403b811b1a59038606d8e2104fe03820bbc5ab1fed046e0738e15015a00a48a440e1822238140d680ad01ce385401491490166382c0078021003a00bc05680d501ae038470b80af022a044c0148d191d6e383426487010f45039e0708e1701b63884010801d005e02b406a80d70166382c02a81111c0a01dc00780290d0e14240738e07035a1fec45a84c90dd61caa070c0db1c4202bc010801d005e02b406a80d70166382c0888e05001e141408d8e150d0e039c70381ad01c1046e056802908e6036c71085050042007401780ad01aa035c0598e0b00aa044470280770226003c2c6811b1c3a06e42f980b91166186a0b7c4c91c2d053e70380e79e36398a070c0771095036e0578021003a00bc05680d501ae003470880b31c1601540888e0500ee0454089800f020600a40138d190faa1e8c70e81b90862385c28185f301721fec3fe90b31166428c44381790c360eec2c680db0592448470640db8dd6199425b8805086a3852057c021015a02cc7058115022600a468c816f1c3e02bc8208e14815f008401780ad0166382c75a8e0f22260382056c0b31c16036c05681771c2902b606d82610166382c05680af1c1a13dc06180550222381403b800f0a36145428e8e1d1c2e38840dc85f30ffa221c48b8ebd01c309c46a940db8166382c05680af1c1a13dc02a81111c0a01dc00780e11c2a146c28a851d1c3a385c71081b90be61bb43fe888701b503860708e19002a053a070c0ad015e383427b80c3001a38440598e0b0222381400780210a1e45642888e151c42387434381b91d6d02b60068e110166044401780e5015a38640738d5301c603847078e07084643640e88e1a81cf38140728e190a1a385c2888e1d0be6143c71080011c0e06840738e0f03b209a435441d98002381c70580e51c32143c70a868703b22a7a0bbceb51c1e09c46ca8d52815f044470280af037206b470e8e070a3614444008e14815f005405785150a1a385470c814f818605da057c1111c0a01dc00784f70166) (ReplayFast.packedGroup 6 0x428436f40698002354c33f84951c2610dc23b849f03be386a02cc0011aa6127c70d8e3d001a00bc8d44055806e3862021c67f0016387c149804322523862021c67f0016387c149802f062a461c02180539c2a00de00089b0801700046a9802f0036002c33f80371c1601740dc80431c2a1a0471080b30339010e18a80011aa6076403b40378016006c01786830d0a388470a83192189002e00580011aa6017c073400b8002354c14380431c42006c3568001005e002c01b8e0b0d52015488e80d51c1a044c18b80792196384486d80011aa6126c2518e131c363c9443a8ed51c3900de02980371c29014e0008d53062a006c017805280af423c12f400b8002354c02a80e70002002c6a94055803600046a9802f01a6123c70a805391d60672021c01b0002354c01780b30632386406a851d0b2100de3a8800184a2010c01b8e1f00a6388400080f91c32147402a8474808700dc70f80531c4201ac707800101f2386400d8059001a19fc3508e0b060209bc021884721b6092c10082031c1201040168055886e08b2021c0531c4201ac70780371c3e1a84705826f0602000407c8e190eae08aa000c0531c4201ac707851d008600dc70f801b0002381c02c802f01aa0bf4191831f064a382c7068e1104de081c02a867f0496436c423883900d101560008e0700a638841928e11063e38340358e0f006e387c1918e0b04de010c02a8e190eae246c864884680a7010c01b8e1f00a619fc34186811c1638540548e091ae2030402b40a9806e387c02986811c2a1a0c705867f008602a4060827b04bd02a601b8e1f0086014c33f86811c2a1a0c7058057a15e35fc4e1405581f20702029c0551c3200dc70f8053049a385202ac0531c2a00dc0834053808600dc70f80530186143c70c89b90459014e01b8e1f00a60a0c02980371c3e006c01780f7222e03a47054053806e387c00d802f00aa382c0298e0f01ee445a029c0551c16000470380571c3a014c70881b1083202ac70c84ff015102ae02194ac815300dc70f875306521c6c0218e190ef2256c4ac8d9080a700dc70f875306521c6c021801b0002381c190912b1c321de4909805309fe02a202bc0371c3e1d4c194801b02ae1c6c02180011c0e0164017850b0366015c708832101aa03e40298e190ef202a64ad841f1b21015e285891b0e5221bc4214055806e387c00d81570002381c02b8e1d036602a470880ab1c1e393c3a98055123502ae02b8e1d0002381c0d9850b006e387c00d815700b200bc07b911d1c1a432c75b88271056039445988651c321ca4a4c874f0dda152c70b862d1062388a054c50b006e387c00d80011c0e00bc7458e0f062e444a02bc0371c3e006c0ab80011c0e00bc02b80b5036206b47088e051aba399a02bc0371c3e006c0ab80571c1e393c3a9822b00ab015401b8e1f0036016400688471086436c0ff824b234e385c1008e09087e01040164057806e387c00d815700b200bc07b911d2226383418b8e112196209c430800d005e247408183f8808700dc70f801b0002381c02c802f04c2010c7078297052238247058057015602a40728e190166388434191a7104e218406d88eb062e384420b83f681b709840218e0f052e38241488e0b005e00dc70f801b00b2015c0728e190166388434191a7104e218405480ab01ee0004703800d01b644748898e0d062e384420b910b02060fca06dce1504c2010c70782971c120a44705802f006e387c00d805900ae039470c80b31c421a0c8d3882b10ee003428685111c2e387476b89010b1a02e202bc0431c1e0a4470580371c3e016402b881d061e3864710806b01d5015e01b8e1f003600bc0218e0f00b2015c71080b300d603ac70c4057806e387c00d802f0086383c02b911309ee0a447058055052e382413080011c0e1a0c8d390db01b61fdc0d98e1d0a223fec28d8e1904e6386a06dce1f1c161a0c38d807b00e6385c28a86a880af010c70782911c16098401b8e1f0002381c17e8319062e0c4c7108e111c1a1a0c0d88eb710ea015a021c2131c3203e488480371c3e036c7108753003601641098e1901f200bc128850f01aa0bf4727832904c200047038e0904c6382ca3e832104ae109470682f3083e010c03c82cd0062259486a872116cd098e01b8e1f0ea60bf472780011c0e1a0c101824b0fe2436c16688471c1a246c18e8e1081b700dc70f801b00b2084c70c80f9005e094428780d506520c8c150821301b509461098e191c2a00dc70f824da2663ba2109c0011c0e42a400080371c3e084c075422b9c9e00046fa40eb890e385201bc0eb0d5a08a42c680371c3245840b78e091c4208ac70d85a323f252b48998e151c1e0a5470982631c1508ae00088d48087000470381b31c3a3fec02b403784520004703800d005e346402181b3036206b470e8e111c0a16ac70a80371c2e145c71784c121260f348cb404380863cba114c00d005e0532021c00100863854109ce07001a00bc0a685a300af05a470d40438002381c01b8e17001a11f470980590086394427d805701ca00bc68c841f090a386c82b91a3029a3824130859d295e085c7064205837a06fc8fd41d983b20c2a0efc5a31c79076614982131bdd074624f8e1a837300bc15741b7891a12646c54177a00a384a0b7c1b71c3e14840b78e6301f20ef46a9416f9c1e)) (q (ReplayFast.packedGroup 6 0xdc70a805f001600bc01884751be203542398e11063e051a018c0371c2a145470b807b006211dc33f80688063163400580311c160c0472780011aa6014401980371c2a145470b807b0ffa219445b826d000e386428e8e210eaa4354165851b1c3a034c01d8e0d1a3218bc3938e1b0dd6166ca77403b800e386401980371c2a002c0188e0b060200046a9826d1c9e014475b8ef30cfe22d424a8e13086e27a48bd8e171c421bb43aa8726800f00cc01b8e1500be002c0188e0b060200046a9826d1c9e00bc287800702de006c06a831f1c1a00ec75b867f093605da01dc007006e385402f850f005e05bc00d80d5064a00ea003c0371c2a143c02f80011aa6002c0188e0b04da00bc021803b1be2383400390c91105001e01b8e150a1e01dc33f8475085e3b8c0038e171c4200bc02f8043007637c470686ed00b2387c0198d190966132c2a390530ed601e470e81b3200e381a03cc5ab0c9235a203bc0071c2e388401b8e150a1e00bc02f8043007637c470686ed0062382c103803300160c040008d5304da003486588231056433c440886505661c941dd874f0a8e132c25a817301c1010e0038e1700f601a400580311c160c0472780071c2e01ec0008d5300a200cc3fe88871c4207fc42180371c2a143c136802f0cfe11d477181b7085e386c2d18e0302a6010c70340698066002c0188e0b060200046a9826d1c9e212a02cc0071c2e388401b8e150a1e00cc00580311c160c040008d5304da393c028802f0ea61a0c40684ef007738440dd81bf0362380c70e8e07056242448094007806e38544f4867f0076384401b8e15206a00cc0058e4f0062382c180858d000e380c2d180559c3600040e1403b806e385421f850f0066017c0008d53001600c47058e4f005e37c47068ff713d219fc02a91ad1c26126470d85a329f6380c0de8e1c806700046a9803b02b600ec70184f7006e385402f80011aa600bc43a8e210066387427e85031c32385c85c89e902a61ce48a28e06806721d4710803b1c0600dc70a800b1c9e00042cf8033020a3afa01dc0371c2a00046a9800d005e05342d185ab1c36387427e850b1c323884251816e806f00340178037016a00ea01bc059006e38640008d53001600c4705830104da014c247816f1c42120c709824f1056219403488291c2e143475380770dd645c2034c00d005e16340a280b880b30034017803b800a395401d40538d0e014a01dc0590a02141c70b803b1c39016601b8e19001600c470583010002354c1368e4f001202bc029c68502de388201dc0371c3214440008d530906426c7448544806300046a980311c3216440188e190076034c0008d5300a6400c156405380623864000830b1aa500c601d831b1c1a0c8c710800b1c9e00046a980531c3e0a143a980591c1200c437586ed1c2e3a9c034405980a6016470f40698936384a02cc2090002354c01d80c700ba003424d8e13009e00b421b80e680a700046a98d1900a6385434c90f32322110c9be83971c79014e02c80531ff2385a029c03b0642384418d8e0d064638840058e4f06521bb40298261051e105406e405380760c6c70683231c421bb402c850906423844069800b1c9e0ca402980791c12037441d84190e9e01a203cc209009e4a2202cc00100f2354a02ac0771e623a9a029c0010502354a01dc05d001600046a9802f0076386485c8e1700aa3854140805280ab00ec70c805d005e143c06a80250036387c34c919080a700ec70c805d001600bc25680531c3a1444a3e80d51c1a006c0b78e210dda015428880011aa6426c2a54055803605bc70f8e0d1c9e1d3c3b580310e0e3824147895680a700ec70c800b0002354c247848d02de386c7108205060a10d4280807b1c9e00046a980510fee1fec438886300a624047018399066e3842029c3051c9e01ec0008d5300a21ff444381ff108600bc1de8043860a194486c841306761d3c38e8543099612ca01dc05900a5002e0058e191c1e016401d400b9c1e00ec0058e1f0002354c3b8850f030900ee0058e1f0002354c70a803b00861dc402a83bc8153151c0bc901680f3120c709407789ba151a034ce0700ab00046a9848d0a96194470d404380aa385201dce150086002c70f80011aa6034c034803b00ee43d40354077808600046a980771c160ef420980d3019a03240008d53005e108c7088271061a53344138861006e38648968e1d037e0fda03bc0790fa2002c0218069136a002c70f86971c42010c02a84f701a60334064802f225a143470e80771c2d01e6005804300d2034c70f80011aa60d7c3b8806a8077002c0218e1500d2034c70f80011aa600ec03c835f0eda1fac13e823d1c1101e60008d531c4e0bb436a403b9c2a00046a9806b0016010c03484f701a603340648e1f005e05bc3b8912d0a1a38841af8e1d1c2e0b2c3b880771c1601e4704803b1c1a1bb44714077886a00046a9807708da21cc4308e3d040a046c1cc83111c2101de2c9807680f30b2c8d382031046433c37481ab104a0b94706406981a603340648e1f0002354c017826105320a4c7048e0b00d238848d3882b10ee122470c912d0a1a387470b89011dae01de08a8e0280d3000403b8d528087002c0008d530086382c0348e150d0e388403bc16f00d7122470c40698016387c33f80691c321dc42878ee30a96) (q (ReplayFast.packedGroup 6 0x174c72e4309861a2f2c2f28308861b16d4043918317fa0bfc5dd844f05ca30142f18bd926da11ac44c887d25aa2b6c03286bf094d0c2e3d486b30cbe40dc91442ff85fe0c261728c0485ff17fc98a42fd9d4a47346b742e5a52a021c8aa42b383e64a520dac77f0ce9021e3128be506122f2c172853b1776113c18591f31126227c2a9899f0a72267404386130de6150415982ff0c16187c39d8bd90eea41fc5fe94610db2101416a4087933e0b944ce86f305fa14ec5dd83091796113c18586450a8214841598c050c161d3c4cd8b490c3e1cec5f28bd90aaa47cc3db8899112641ac44588a9113e11ac26d84d50bee165c04381b509de11747e242e585ca0c2e1598c050b8a0c3a172c2ff06161dcc35682b3180a0b9448288c3061a1b645fb8bfd0cbe19d4229830917950c3656d82b3076e3012185c31b061a16d41598c0505fe182c4ce899f0c3e189439a873b17ca2f645fe855506220c2a18dc2b3180a0bfc305899d133e17f430085ff0c7e190c5e58a6317762f942a9861f17b216ec31287350e762ff418882e5120a225445591c708ca4c4ca2e85f686231ab435e877b06ae2b6a187c61f17b10c364cf899d0cb6071c1598c050e7607d494a430b92060b92184c2ff29810ace850907317b20acc2f28bcb0aa216d43058bfd20fe228444a926317ed0c1e32f86b30d1104a604a812885672fdc3df8bfd17b20bfc4ce899f08d634dc1838bbb0bfe14ec32d82b30dba2b6c2e38065240a3792183c7bf17fa11ac359865f08a248a4464887f0f8a1b7456d85c71e710c0622a85510246461217fc61f0602409417f43018c4618944ce899f25b6187c5ec935717ee1c5498b8301180a1edc363945886031f44180865b0ed61f12180cbe50c3e2f642aa8bf70c1616d42f28bcb24c6224c44f907f25b10bfe30f8bd926ae2fdc38a82ff262e0c043af87350faa3b745fe8c0506071ac43da945886031c5417f8bad0c8e187c5ec93570c462d245fb899d133e1f6476487790602301436e87bf1a6e2b6c11e8bfd08d60cb41118f3686031ab438a93170f6e516217fc625133a267c0fa873b244d0b9630f922f17b102be0578fc885c32d241f0924517310b7e73c85470ca50b6633b884f050d0b56925925315b60ecc5d642d18a261862166c73f011a1c2c3888f7e858b199433482c88567513c3bd42b18c06160a116c57f04590abe3289122845708ac5038e24855b0ff414ec73f0fb10a5e026857f20b604fa143c36907be0e1a055c37307f602ac9684285a02a44043ed4283873a0e7c190805684ff17943e2427b895e22b43774275880603aa139c70f1fe909be38d87550c721f72136c5a1287109a62298451193d098e090812514f1095e2df860d2101094631187490fad093e1278a4907ba291a127c3e707c229a2126c7ab1245092e6eb84cf1ba9081e7148ecc8407080c1038b02845b013494d8462845702145038ebb05b23b0a114ce9508e5084e00b80270275081e2278ef8840b04c4095920c8407114c77c4201931e048c0908bc8814b03bc05241ff8e5e489a0efc50d098107662818e5e83a3069402281a28387012c02381a683830aac9ac41bf821e4a720dec711104906ee1b58dc327a906e61f18526836f011407941b19d2a11da0d6c6c708a2198489e41aba43206ac36386bb1a0906ae90c8d0d24324f8a0cec0530d8e4c220c5c02b05820b1c18f9202830b1b5ca2f417789c641320b9c027002a08fa0b7c2e10ced05ae38882bd05f1059e296875882bb180c98a415b8e263f8a074c13101d1055e38a823725f9054e39787d882230fec96881110739053e2ab85592659051e38694d11e6240248d741458e2a0d3c3bd411b8e663a6208ac45b23e9044ea50915c820f0dac1c5839d0476052401641058f121e143b141038f4e23d207bc71705f503ae1b5915d20fa109c1cd804b1dfd03a611d888e81cf100c8bc40e58c524ff2070c029003204e206ec123024a296a06dc5d51991035e3068ef68013002472c8e4b059a394a05cc0b91cde05846c040b982a205646b940b58f420e72059c0cf04bd02be61884951bc902ae3d787c1202a0e6c1ce84271ce2503ca1c40998526109a03dc66b26f901e668e8d1f032901de38a87170a8d01ae357865f220901a62578d151f11017e6c18a0a80b30da41f68227078e0aac16f818b070d015638e86b90eb1014e363867c80871c4415e8708807708ec09b838e806f1c3c38b924480671f243d58ff280631c5c817402f8f3e0e6a007c71d0cc61bc2006cd7502ba05ac6b3400b864a3b12004c0091ede0b547a0400985b20b44799400780fa02641eb40058e1e0232000c005000e00046a9829d0452002470a85a31c3600046a9849f1c3208a40048e150b46386c0008d53000e03f40b38e068013383c0058e0b045216340048e1d0b420152004c3010002354c13680070a0e00240d9814e8013001c06b80011aa60024029806a8017001c0008d53001638540b2814e80170e5c1148007018634642d48e95001d001e006802f006e385400580070a3638740de8e0300620532003c031000e386401b8e150002354c24a885e8063002c0038e19006e38540008d530062380c0de8e1d0b3e0742018c0071c3200dc70a80011aa6168c0e8400b800e38640008d53055a00dc70a84370076383404080071c32) (ReplayFast.packedGroup 6 0x133412443978f320e5a168c0ff05a111ee173907688db0b2c50b44658e26393222dc66529c1110e1a7949688831c344d0443f8e2a50ca21ac70d29a110ce2ab94d6830707240c14431804a372220cc7b528a910563d5906288270ddca0b43418e2a0d02167c7c7059d10163e3853c87f346fc7b5408f802a023a1fbc7b31f250fd6386943487e72604a1f43db8bba33021e6c37526190f2e36392bc878f10dc2208588877b012c83c43bb80b602041058109009600b418e9061039e20dc1e5807b02990abe157865123ea17a2057c0af18621234242847f1bad02be05783bb093212446f143bb9f6a127c6e940af815e3eda1cbc79f036104ce099812d24190de63e58ede867711542e688ae86671e9c48c9083117e1e1c8a9432b91861e9c8a9878d0fc90ace31a85f50a4212b44f9419786561c7c3ad4033806630141599294830b0ca4290875c80670acc5d6803317de1ebc0cb8a8507ba2e640c28bfd0666300c35c837906762f2c5dd8bf70f86197c2288bd924520e1e9dc8fd286f306145fe833318061ae41598bad032e0f745cc8a8524fa1ebc0198bef06762f945dd9075089e182c8f987d711321c6c19bc7e702cd0b863bf908c830b065c170899d133e0cdc601871503090cde19b8bcb0f862f645f280330f5e0acc0cb8a85175a0f745cc833b17762fbc296927d264e43f219bc03317de1ebc1598197150a2eb41ee8b9906762eec296927d066e113c5f2907523e6182c44c87d70fce53b219bc6c317ed065e9ab8337177600cc5f782b3175a065c9b8435b8e2a206219bc0330f5e0cdc19d924117ee1ea45f782b3175a0d6c9d38c0286b70cdc1ad8bcb0e2620621adcbf708a61ebc19b833b24821ea493e88fd1e16231c3c8922b0ce90ceea899244866f2fdc3d4833318060acc5d6803317de298c93e852f26ae4962199c2b3175a0ec43e086dd15b50c3e38d922685bb1f9429788b9270a3d72159c99d133e53aa0e8c529010d066639a9226832b1ed4358908282870d3c5944087a45211449c9408584b6086a019c30f15b60d6c1598c05006606543e090152142191c2f28143027a200c8fc842c8067021c601830f15b61b440198199175a0de45cc83dd17ca4d5c19b8601056630143d787d306662d240d281d1010a0b74272865a806706645d6837917320f740ca8be50c4a18041598c050c1605b487190930066042c19d8bca86f34914199c2b3180a1ebc30087d3061e2b6c0438c0303322eb419981950c3e2f645f28555066e182c38b8bf7177614ac228875d11e2222445584db0bee02149514199933a267c7ef81950c4a066430f8143061e0cdc849810b00e2458c401435b87622eb2187c195061e06543058087180616340a1935717ca15541ad8bfd0f721ae42358bf70f52197c2e3881b20fe0d9c45288d3073e091c346435b856648b46024337832a191c19b43578f561d8a16ec08718060acc60281950c1617942f18bcb05ba2f620ccc60103e607440d282b3180a1ebc0ca899d0c4a188c3e9944d033234ac201842a867717942c242dd8aaa1eac01985bd0fca1d8c16e88670782057c2104335836a498a0a1c143066a0cde159901518090cd630081950c8e09b488081090345050e53182b3180a06548528bcb066a2a145ec85510f56050c30581230b7a3df4449889f020a165a19ac2b3180a0cd48528bca866b2f642a88a630566301480a94390b6a4b44920915706190cb63008a2b0f490ace1599294856b4c941b9840b251d0ace159819517ca187c5ec855526ae1e9c305899d133e0ad453182d51fbe2e6216ac17125f10ad620187a4856706543118625010e26744cf832d05660ad499f842d173251c41f08b48856b1eec5d6931705aa0f745cc932308161f6415a92e9273d0cb64ce899f14c62a148ab83ef267e53cc5a4833f1d810c8638b881886371804836431188fa0c1a186c7ab28d90c26070846085cb1804a8441978f522fda0cac087180606540cb85fd0c0217fc325864d177614ac5318bcb027a048c74381db22aa2eb20cbc195010e300c4ce899f032e30142f287db227e1f5c2f18bcb0e362f6418482e528ca2eec208853485cb06540cb8c050bc62f643eb871b0bca2f2c1728657061206540cb8c050bc62f642f28bcb0aa21eac89f87db0b6a26744cf84072316298c542813d024634a43b14309832a065c60285e51796178c5ec87d70e361f6c1f8913f0f5e021c601899d133e1484295865717760754172840723162eb453181231efa22744368421202e2d22172c087180609445fe87b908d61ae45fb865f08a60c1c50a8674832f455494a41958fb6267c4ce81951cf2195432987d70017144c00541958bfa18045e593570f56065432c9015180a45545428087180614843eb871b26963d720cac5ff263617f4300813d14c62f2c09182e50c9e07542ff8bbb0f562f949ab8309010a028400a8197061a4cd45428194861b154c5318b9922ae05c488a8e7d099a39ea184c5fd0c0204f45318bcb0246193c0ea8be50aa617fc5dd87ab26ae274c2b5889d112e205c9008b9905fe4cd45d642ff87d22462172c64f0bfa2f2c5f285530bfe2eec3d593570c02298c06181f501de131409e8a850246274c9404087933a021c17f8bbb06120b9460291810fb644fc3eb87c50eca194c32c85fd038a2f2c22e931b03ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e008800a865b004419648ad802253a21a1c0110685041e0088106837f00440df48ab8022462a452c0112419228600893d6840b004410241bb802206ea08dc0110235001e0088006913b004485c421180220842448c0112905223e0089418911700449494889802247f2443c01128e12216008945a8e77004439d43d780220f5a441c0111ca121de00893fe90eb0044a084535802214d2439c011281921c600893f490df00449e8486d80224472218c0110861184e008861283cf00440f348678022247a178c01105e10d16008834481ab004406a402d802200b2432c0111fb9218e38a83f88b273a7475185931cd1218614c877690bf0db4998485788162146992884fa8720e7216fc8070c3e398428982de909700449f44849a06a1aaa423c0110fb610444db48438556493241cc6c108aa20e441b483b8f660dac114433b88aa0cec41cc7870f1240c433a4837a5da4942418c21d105704741c8412980223e9429d87130c4a184c3bb872f02521cea246d5131366016c88d820b091a1e6616494c7063a1f62246c0112a2626cc7ac911b0f321c4c3978153091a0adc3bb90df0fad20a604e8063034e12b4994415b8f66056a40bc665288d1bce3879500888311047cd4681a02a3eec83e42cf8e360b3a299c717013a0be2220c6811195105600889bf0de6495a1e1c31d247220a4a5c4393a2da205c22043518022460c84881d30e6a1c3433284351e620b34a719009105213046f886d90d56511c1c9801906a22744888877686731984257855308aa0ce4962841511320f0c29946a3802253aa192c0110fae09443ed871b064a48f48c5445b804e4e6a166c6a308b640241664829a85e145c8b94827833610b2203c01128a60d4c203482387ba1c0240fc3a7006514960088524903b00449f0481ba5da23c240bc66b2919203e38689d6901b18f49ba8fda9013508c0d4480588b20ac2400c20b29911ff6008813128251fee07d831306c51fe612d86a48fef2cb41d78ad68feb04240a647f1a38a0532125c24b1abd1fa62418f5a8fc7198c93247bf9b0a059475c479b9a5606a23bfc5d729251d8e1d780328eaf05640aa8d968eab1e143c787e88ea717fc3f546f188a61bc2066c0cd071d1d4609a88fb0f42534a3a7c13511f61e842c247338e4e08fa398c9f724891af638987ea8c13108c02f430d8aa60c322f1c4831e390d9e0cd885c866b114c32f8334802346d400842af8c121f4a07bc13529a503363d08588817b04d435e405d8f92246202dc09d01ed007e09a942b29a500464a38010803b1eac9634011803a00449ec89a680230e9c008401d8022251c02d805d24461f044e49301073e0d9c80a86ad017a42842f2893f0db600741d38994803b0e9c4c4899112f626142a887b90f52197c3e58453214d00464a3801127b22772008c9cb128e25fc066805d00b6007c00e80112446405405e85e30bca04fc4e08463024a47048e582af28f51cae1358d9c8e5305546c647278e2a1faa392c71d0eb11c86332873f0d551c7e32f86af0ce91c063d4928280b3230446588571082214402c46ff87fa4d1c7ef46bf8dfe1afc3658d068dff2cb43598b308dfb12cc6fd91b31f9500d602780348df71c0c384831f29791bc63e590388dab11440ce44b3a3ba12cc6f446d19e0248ca35ec6050b151ac606180a28d431044a72469d8052007483e82f122b908861108b20830f061c73f46859a12342c3618d12831b01fc92f41879c7606340c38e308d071ec465c8d4e81eb03d4216468190820b6a33fd4c50d8e48543698b2a890312044994673a01a3aac21646599f863f3423e8fd0851b0a3487445178a2e50ba2d8c5b11c6e1e843274339895e0ce232ac7a90f563342329cfdd0b11193e9be94408c970dac1ce46438aaa3152222c4451b85081e71482071c56134c769463f966a2b1c1988afe80cf0424033814c838f196c0e386528a331f6c32a800b0ca5135e021851909ad18e6529923f25a618d615e93228c6718cc1f283ed14ed18ce5cf83e914a918c61da83af175d18be64b83a7180d18b6677846b1a21186e5fc83a7191506be6bc8d87035e35da291c2bd0a45186611a83908c2f3dfc122839a8c2b01f4179896c8bef3f1c7bd86ed1f7917d61ef8a468b7f47ac00045bb81fe152a203c427080e10b22d5c455259a42322d2c79f0d4909ee2aa817104f5032e2dc905d019612922cbc6b30cbe48a22c8c40f28c1163e11486aa8b1b16fc2aa860d103515ae0ee85cf102514f62ec85d31789149e3e487cb17211476296875c8a2b1b641fc408d8e7e0232199c6c70665143600994be8a1714bc4d74509875e2e92283c07d05e513ee1da84fa8a0b1b1c57b4503845e08dc01645018aae050227fce7903ee195227eca99024604845e744fb874e2e7227cc3a717e513de71f88b90f56113c29485cb049a18f40c6913689bb137453383b514a513761d783a71511136e26e84da89df13bc57e83ab175d13be1d883a715b913961da8c8689c70a4c92382f2850f15b47b1828689bb0ec41d38ad689b72ea41d58af689ab4a5c26444cf875e2faa264cc8d074e2fea262c79b0f4212c2261c6271cd912de39f8e84896b0f7c3f240698c1a14a403442cd8cca0b32005c0fd001504461bb81108967121c49c448f838e3e72246c70d0e610fe61fc90908493) (ReplayFast.packedGroup 6 0x27fc2368f6d16712b6e1c5838d15af05cc5ba484b86de212a55fc3ef07c62cda552c7cb0f8e30ea4c7cfb101c2263a54fc71704cd2a667d68e411ba6124c6f14a7990ea25ec1c64a6d94da0f741f38b5a94db2dac1f08c1694cf1f2c3e38c3e94c71e3c2b24a4787de0fa455b4a2b87de0fac5284a1787ba0f9c5aa4a0b86960bec39bd0eb054d11c639b84710d51281e104825e93d31f2c3e38b5893bb1edc3da8bd6926f24dca6d49b388164c8c78089b293af043409d49d587be2b82443c88728952746023804b03510c8e2c483230fb1272e3e587c718290c8e19183a293931e7c141473d881e1cf24e3c61f0cad26b61a390cc93430ebc56e49818182034c2a4495b875e0ed45d04939880226b20a2c1db1549002ea3c81450016492229fcefb084d14de29f853701a91896208862491170ebc5d5486d8b92175465d47f38baa172465e473987ba0f945ca46cd96ca0f8460846bb87ce0f741f28b5707922e5a352cb6707c2304a34ec36b183a086e8349402828f1aec363814704361392282c3a917ad1406309877a88570edc34e424f849e26841f183ef16990d66015831b803208fa10dc40304350b1e3e5893880af02d402b421b8d9a109c1aa81470795072691c8706828f1b34282801b0d5a272c163821b06e60fec9688a6d02160c6c29d85410a721fcc0a380eb074650e40e4949501aa21b439c90ed0a0204f218dca6d07f60dcc0a289c920be0e8c4e891010635086e3668505058e26044eb85410a721fcc4ea85410a721fcc00d835901aa0d1411e83ff043610aa1acd15d0226528c11f86a512b50b1e4c0888b0d9a0d6428285370e2614fc163840113ba271c1b5915d29460e6a4eec40124910d66366888b0e261ab428289cb130205143bd877306b21cdc163840113ba26b409e821322ba044c11f49dd8e261ab43b987370ef60d641638401028a006c30189dd09ea206484c49dd8f6201342bc845910e602c41cd488b91164e0c4ebc9810d9a141435681451116275620080eb138d26b60f4842891171b34282898113aa222c4eb86cd0a0a26044ea89ad1117006c3569479111621724eac6ad0d9a14144c0814513aa275e4e386a580361ab43d9836b22ba044c0b994a3114a0e7c35286a7133601824eac9810d9a14143568145135b271c1b5915d0b4b528c4d8432790ca1e8a163c01b0d5a0d147f580d4828f051c82f421b8a8214e43f986ad0ff2006c0f680d5068a222c1ff825d064e169410d82c68fe7006c35694790e72035420081ed0fe51fe6798872d135a51e47bf431b86361fe24e8cfe713a119a655f8ad2843719a410d49d186e60fec3fc49cb930241f44e349c98e1a1cb43b949c78d8e1fda3fcd2d114da4a349e9421b84b61fe47f7821a8fef1eec1db87f6938705c4999431d8f62219444742c5863a0b124e0c3dd171d26e620780d48683005c11d838f008a0d024dbc3e716a510c600c8430936b26cc20489b093670dac1d19439244126c61cf89a786d60534084838c86731edc19c497b826e25ea099c6050f3a04cc2c2485186e621424d0c3e9049d140621985df0a02267c230450593020ed4282499f8e264b5a4cec7fd20f9263e219899c8da753542c245058da614124c0c6cd0d5a09644c0835505420a9489d842c93031b344c7898104b21ab41b587352306485c354499d88c214024cdc79d0b521a9a4c7c98f0d9926562ea85c91781264689d8640931f096435687352306262635286a90cce43824c2c3e924d92606363929692b7009c1ba839b12b60e7a4bfd13508251b3636386cc8a3f455428f9226922f1f2c48b4933983a084c0a485b08a33187c28c46cd80361a8c366893292f704bc016496d86a6109234ec3b515ed0bc61b5801b0d5a41f434e915d04b20bc41cd839f292a509a4b2c74b0e9203524adc40102992566096801092a3087402d49478b521e8a49fc3e907da2ea249cc7c7186924ce1da8c8a8827104ca1449238a76016c01892f11aad15762ae88a0923f07d448ec3530859246e1b6838b0472416442d810b0275245e1f09472865b1c4c6b542e583e63e4419682e49053181c41447438bfe463a3a0c7410e860352488c217058d217e965840b202a217c1369220921f1ea47aa44158ae640521e1c72f0e1a0f0c0a941298e5e054c3eb81d302521c543978f4302a60e4c18e841487a30ff48aa922707a229b2398c35b0e61242602788648e631ec430287308253188c09440d7895e035a1e1c3c30725240e80a91550bc21a8a2c4d39f0fb115c646088d72761146628c87d68ab71fc41d040cd8b1203342ad8559047608cc0164349867a0d2406a44eb8c061ec43d1939d0ae213aa313c6970d1e53da068c0c301a207da269c62701a908ae6ac815904551336292870a840f081c0ac824b84963c5c26684d31ac52406a1b90930c4b18943ed48099012069a47acdff02b23b6a475d43729ca424a203c251080d239e1b9840b02f64ce2472c36305e5194e29a8652830b06146ab48e3878e489246ac2a31d8e0a8245bc2a312a20a8245ad4392951053e3ce814e8b1f1e743d0858e91674c44153484b84260e3a088d2d122aa0444312817e8ca7180442540118022194a0c6c011031916c600885b0915f0044a2946ff80221bfa28cc0110a31193e008864e877b00441de45038022140a099c0110265)) (q (ReplayFast.packedGroup 6 0x11f46d44039a9ba357c0d786ed1ac634e4125847d00723e0406f8dea89cf11748c784e729b135965f286e29ac309c43f4c7e9092a12247ab47e98fd23d7a6afcd5f1aca11f46b04d679b7e11f46e04d639b4636aa6aec29b15330e4401f8f108dfb2a6437e46ed9b6e377c3768dd497cb41f4916811317c9354e0ac8d4f1af51ca63948d7a9a9f12542418ed097cb1ecc09d8371021e2f9269fc16102b239aa69dc04d009e0e4269ccdfd1bda1bb46dd4d2d9be636f43768e0099a714bc6694d29a3be47622e3c5c716393486884901b026e0e4268fc57f0d7f116435f4ce58bb2171c6724d1da1ca43a41c845a5a2ba0dac20085a49a3745741188caa9a3310a43ed842701f6450a224c79f0891345e69b8ebf0fad345683e810d1545344658384af163d021e29580869a13048c682c453259a45ba676c529196d16ee2dd928b0859337e235817499a74dfc3ae4cc987160e3402590188fbf1a7c1cf431986321d32298c5310fbd3306229938924c532ee823928a99571f041b5811322ba03ac11f8401051e26c2652cd3b08911cde39b8390993f1eac47e88c708a619d43c88f0a993b14bca404c99a4f64e0416b4c8b8a5e4ada634c52b019530fe1478693284930ee3578c358cbe16aa065c44f08d6032a423c61f108d30c646188d922d64dec9f24c2180b614cc18984b0983b1ed43db8c68820b0414841498984b2460c39a86d9131117063db85c1210527564ea8aca982b01f405d80c716070d8c17b42f9810201f417c4a7d974a0fb453e45cd96a217344dbcb0307ba26da609d25b174d302e790861329fa0352602c3430eed0d8605d80c706c1190e9ef864298070f641e98a0096072c0c5b146bf8d7e0e322d9c3e907ca2972030c0610b651fee02d87fb0a652ff617c92ab05f52fe61ee83e71569220e6ab888300612fde1f682251475258697b896104462ce20c2c18500b52fbe09192cc97cb41a43d14bd999a6165c64e4bd7900e238428980d1138d2f2e5b08c5f18b6070460547258a5e1c925ddc3af16712e661ee83e7169d2d7e5af83e118112e5e9b28c72836f06dc3bb46298a5e32aa269c62909a52dd63d9935293f71c54a60431193f6076c9358c7c80ab1c7418880548d37130c34d46bf8f422dd219dc5cd06751856040861487970f2c35f48bb8b8222ea515c3e114551d3e302874e96b30dac6da448f81fa123a32ac7a70ca90b563e582d483731f2c0dc42578f92095a082c77d020906ee3d981ba95470dac60e4a718f8e3d32527c71123c117162e295148fe71fcc6764889a68e22223f1c7b90fc527ee54081e5154526d64fd850a811f023c1cf4737809a3c4230cc61907de0f84538461996b20f8c52744e38c3204dca2b834717322e5c27192470e6d142e2ee83c90a16051c4da924514ee523c5e549b5879226d42858bbb049d2f2e5a8915d043a1b347cd93c911921e2444d93630acd2d465a88b6107c2302a5a8c3e707ba2d425ddc8b116d321bc8ae49b58a160f244da824f06d6096483e839b073e04aca134a7794ee2da41f08c1494ef0f9c1ee8b58936b0db412c89b494d729ac60483e314ed29ae1f483dd14d5025638b809529fd2eb68f784f489c70d1c30c8235101604dc5cb84e3215a028204dc717046a1864a31836f17763c4404d82fb175a0be25ddc53300b62eb619e82c8973308d48a59247172f518c11a829f21d6406c87f80c109892d9e19e82a08a170f242854737846a1cdc87f48af8f6600ec9c846a98e9222ba285c50b06d6096436c873523061aa490b89888a17142c4fdc36b04b22766201839a8a170dac12c839b073e073c4d3850b13b217741b582590736102c53387b3279a051c3d3908311fe1e2444d8b6720fa2bfc08e856713f52d9e1b58259073e052460e49d986d609641cd839f039e142c4d3836b04b20e7ca7b866702922d9c1da89d8864f2294193486f86d609641cf87b302924f344374a13825e2072285c50b126b09641b5839b082226c2285c50b0bba427c3d9836b279a09641cf81490736102c0a387a71732420c48c8789112e24d2285c36b04b20e6c201840b172e09641b585dd0f664f341cf8149028e1e9c84189190f12225c2858935983a0dac83e8aff0716047410e8567292627d2285c25906d617743d993cd073e05241cd840f08061e9ca478b67002602ec1b0901b053e0874a498a13139a142c49a4b6790de2d9a5cec92d15fe116400f4b99828e1f2c3c287c7058e1ef49388c26972f0ed44e54b8f8a5e20325bac36f12f6045443a4b678aae1ecc91d930d071e199c4bd46438c86314a4f4c7cb0f8e27a46908a710112308255bd35107d60f9455b4b65868e0a9a5aac3e507be304a54dd24508d92a5e54b8f7d153529be9d68fd8949b293453783ef16a929361f083e314992d4e5a98a6f07d230425adcb5b255a2eba5adc3dd07ca2e6a39cc73918220f7c5d44b57a48a1b325a9c3dd07c62a0255fc5db19bd06360d3919d03190d964e882eb06c9294655f8a4507c229425a4c1dd0c7923868bc88e1100d2cae31487d682af025c0ab4ae7a486493a352c6a507ce0f745ab4a178f961f1c57346cd942e1b32206c40d29c9291e5238a3b07ce28d2590cb2107da0fac51a4b21946e0fbc5594b0387c2303a57fcaf7047208c44ff4af787160e44098887493ff21d43fe838c88db) (ReplayFast.packedGroup 6 0x116216800d0bfa50b4a3b804524460502022d4770dc636c413f83cb0ca22f9437e8ebf0089079e119834d069e1c5442e9249038a1d6c82381f903ce03f417b91650eed0d3601a823b0466003427186e3063e0cfc9f388d10a861c5c1a6433f8f8a0f2c19f434d8c0611647878a78867f077c5a7431f8f8217ba145c58108b23c3c4bd4035806a2ca2022cd2d0bee12540ac8ed8806b08ec119800d0f660bb419f834d006a28243e085ef0089077e2ee8ce4811750ac2c34045801a1ecc83e836b086204bc4bd903b018a46240fc805e806b00341a784e312061ba2006c7b3001a2dc4424800d81160034320828b02ee00d2006d15d011600d411c8231046a003422e846308721c3c90180290cd61c2418f85a4801b00d4045828b001a08e411a8397008a077c0574397a06a11dc75f839700521c2c09d8801084d077e2f6808b046a346a022c00d05163b8c2a3842d0ca201141ed86df283d01162a3828b085a194480a400d8516022c01a8665245a17b40068737207a0e44153829f1e221a6434b8019008a02bc3048f7f102e1c2c38781de8c131c4495045a5858204ec42d400d811608e491685ed006a199437687b313ae00322a3c28b197610b2145c28b22b9133614c87c08517022c14c828b0dda1f041d085ed0c110f662a38513113a0324266408b9a3a022a085cfd5196e33649f98d0281170f64045810b0f820f6c2f680350e6e40f41c88f110ff2507c00c847682172ca4339808b02160f6400580350e1a3acc3e08f310b4a17b475f876911a119ce04586728b4b1c143cf8ada811700d41ec85a5011605de38687b30d29022e2d2808b109600d41ec870d069e05dc81e901528761efa2d2c08b10960f6401a870d10ba10b41c5903d0ece50ec2d2408b8ede0f6401a870d0f66022c34ac427038a1a14783408b8116216c3b783d9006a1c347598177202a1efa045c76f07b200d438687b3009604ec01080290fd2109c0e286850eee022c08d81f50bd21a523f4c34f15ad1dbe1ec876f00691efe79886e48edf1c3442e842d0ece2b5c42d838d1d6616963cf870487b316948ae410b806a0db442d804b0276042c9d083d88eaf150c37e464d9bb637e46f345a58b4a1f041ed85ed0cfe24ba325c31f0581169637487b3201e1d5c3258427006a17a432681bd0b49192e37684230c951d5e37680351a2a1ecc11d86e30cca275c401468fa1820e4201ac03522b919ce3e085ed0ce512867e18fbf09423762339c6ed00bd03ce28d9180809b01342314035806a03cc4c890e881e700d4079840788064b82079c0f306d62b6a079c0f3080e002c01a44e783ea1cea079c673006a139c20387b30dda109c0e2868f01e61b6411c87570e26003422e813b005211dc0574757806a1bb496e8ebf001a04ec014869588c602ba079c67301e61bb456d838900191a3e3b5868481e719cc2738407006a1ecc11a823304761c5434a86e50fd61d5c42c868f13ae109c42d80f28eaf401c07e904711da151234ac67320291a168038f8c8ce7101c01a85e90c8e38b40bb44e7880e00d41aa834f0eda1bb40bb8ad7001905de2f685e90c9a2092079c7150f6650c427382f701e602bc34a885881e705dc0794407880e1bb44014407806a19041c4885d15b5002e7d9800a86371dbc8f7426b809620ca125c24b04d609c46e3424b9b5e0a047a84035806a092c65f840706361bb43e085ed0d0a2dbc54c44078496357418dc24b063619cc125c035049632fc20385ed1a31101e12587c0862b1d5c3df424b8496457201cc7e90071092e1258035046a0c5448d8d011a12405436f8a31080d34261258235046232ac2f64d01806a32fc2f490150caa344c5578d01193a3102125c035197e342412587c51a331a144974d15a0fa044c109823e9a1317b43e0824b84961b8a5f2c2071609092e125839496e30e2c1c8879f007e275a5b7c29b22763ca40aa8eda969f3f0c6ff941f092a3b8c7e84a4b8052006409d49b59e220e424d8c4951fee3f42497c6ed11e91d6e06080cf03f11d4e38e875a8d2347bc29a8718862b1eec36f89b50dd100d601a83150ea60e4478885ed07b61bb40098019009a00fc02f88f50d2219fc20381aa8ea71d4c424d13b1e251d4e01a86ed07b617b418a805f001a012c09d80210052118c47a867f0356101c2f686908ddb0dac6644315862a4572348d04719761a4218ac3150d530a3c1ca469188e602ba1cac36b073610041b589b086370e4401f90c1296242ba18ac0350dd10b8e74a903b045100d65f28d1d006a1f0207dcb4f16e2292c4098b6e81bf0a0413e82711e5500d601a915c8073037c6d640358d5a2f943d98d65202a16d42f48035085a109c0fa86510c9a1694119823b00721a3c4eb885b071a531c1ca87431a7a139c354931b040e278c4f38d09125d00e601a90150bd210b432387d6806b405468c8be51aca00d42d284230d1e08ec01c838905c500e63d989d7071900d687890150bd200e421480fb0ca219343f582ed06be2b6c38c83150f3e0e2401a884909d900e618b824b00720d7c56d80c30f3e0dbc18d92608073108c01c838d05c70e54401403985c608ec17682cb0496108c87887b3071204ec66480290216118c01c8691021900e680a85e90f6647bc3a984c70072358410189f084971ecc3498d14835f44c47cd40df9b4e))) (q (q (ReplayFast.packedGroup 6 0x10ee3d986e90dbe157457f443582c2129a1e3c52f0c750dbe374836e838b0714073800c84ff354c13f41c5801a1ecc0e287c30f82457483e811306d6084c4eb8cc9287a30fc1cf41b98f5206e20bcc02508c605e20e2c1c5001a41f40898275079210d47d9800b26060f1c3724435a2ba09d411981c50e2e0f24006836b022641f43d98435224e05e40df83c719920a0a0bcc07d02f23c3a1e3c461078d045e77a8116886b09d40e287b30c06405a0bcc083017603240bc84ec872f0dac32086d904b20fd21a6c0ef09d903d607a9082838b00343d9915d20fa044c1b581c50f861f044eb8cc9073e0a3c349834c838b00341b5811320fa45740e285430f6610d474a839708761194a1085f113ae33248134465801a07142a1915d20fa044c21a8397087611861b587b313ae33243ef443b86d61ecc74a8557025e08341de91a10a1a1ba405b839f0b46033221ac39720fa07142a186e9069d0fd650e839a872f0f2413a436589ee340a1a7c6fd06ca23420e2c00d038a0d541a7915d20fa0dac1cb8ada878f0dac3d985f112650e5e3d9855704d50716213842d038a07e405d86a287130e7c10485b1037e3bbc74a80b728390dbe07b85f101990d163008f9f068a3f9a07bc55701ed0d962bf946a868b188430e834486a7344459940cd819a0ba42518497093a375a19fd41f23be478c6944035867e00d424184951f550cfe7d38dcb09123e8a0c4c8070a26238208bc66505d500063c58d5509062cbc0008117031239da175c8f70aba00b20ded1cf1d42120c75241bb892a12247c741a39ada35ca0bbc9d313ca3a7a08bce8109063a0a066c2e9017b02f424c84911bf502f66ee849f1f8101c689d868e801b0034038884907210036038800d02624304872891d203501c600680bd00e2181c0dd85e903e61e94066885b071a045c0d140cd801a033405e817700e206ec2f48131037a1e948668317067e0bac07884cd06bd0cfe00680cd017a05dc03881bb0bd204c40de90cd0c0e522c3d2831707123e440f987b3034a072c29a87430cae1f0414c912704d63b9c27641bd8f4a433418b8f9103e6181ca458af7207a0e2c01594310f421e7c29993fb022e419c0d2835f221e13a426f922d194a195a0ddc92d1a3e007a038c00d037606f4866860103e60e441b28070837b0034098812b02ee02f40dd90cd0c023e4406687b3037a0e243e982ed0e3214943e090cd0bca0a6486686010fa61e8c17683590ac106f63d290cd03e640f41c593fb1a56536c08bc1cb022d06ee00680bd0bd2181409a801f10164d54a5987eb037607bc7b288088377181409a87eb003e34ec3cd842c82ef06f405ed015001a02f419f836f05ca077c1a9804f02ee03342318025005210ec83e81bb03560e566ff816511ea51dc794436f925a04d435f4353817a34ec006874f02ee0cfc231843711a213846b5433f817a0034079845d0a1a23a409a874f1212161218dcdff02ca3ca205ec00d05ca003405e83db02ee0ba4066800d017a0f6c0bb941f0a1e16ea174c4a105d2124c24a8dfe85d337dc24d8fd082ef0334174915c819b03340068177037a0c6c9db845c863703cc49687c11016347c36e951717d106f6006948f0bd905de066800d037a0c6c09a874f02ee161218dc0cd0d7a1172079c6050c0e1172066c00d037a03cc18d80cd20e6007c69b8ee31fce17a2066d035001a17b42f7892d026a1d441e381f308ca033403889d10d6211ca18dc0f30f6606f4006801f0bd2433418d87eb0eda1bf2079c0f3001645741a9836f067e0d541cb8ebf0ef10dbe287883a86a703cc00687c5003e0f6ca0f40f386a606f4393915d01e61b6427140f386b203cc2394353837a1ecc18fd04d015d06f600681bd0c82066c83e41bda0fa457400686050f6604ac098819b10ba0d6411f8561041905de2ac804f2606118207ac61927922932045cfc3283e26c46ff40359b9a11f46e8400d801a00d46908d1d06a603d201ac035011606f4320835502ed0c76a5a83d8837b022c0de8275046a2d920ded15d05d2457400681bd0069022e8ae8035001a1ecc18e870d13ee022c2ba85810af6216c1c6879f06e20dbc80a8891086a1bec0a0c6e50017002c42e408b863a003401a870d298205043e085ef063e022c3968f31026e51e48274141863a003401a870d29820fd42f7808b026e0504372904f1e6105063d993030e1a53040a0839487eb1ecc0068035063a4c0c38694c1028241cc1ca835908ee02bc38693030f6627dc2b7857d10b60e343cf83f50df652f4a4284c0872b1cbc42c431d806a003483e8113037a1ba418e833f001a15fc3d987110466282433f828b03be150c2308dff086e3b9218ec00d006a06f4374831d067f528c1ca431f8bde0cfa18ec36b022641f401a800d0f661c441198a09063e0cfc332919f08620c720ded07d0f6640542be8573041a06f4655453f8ebe2e02271c0f308f110e632386970fad079e6bd8d4f03cd0e5e12c8394869b425c29f42e98d521ba213fcd930e5205540f3d1e51af900d601a827482831dac3b893830d0a10b2022c0bb018e0d7a01ad15d001a079c4fd800d03ce17f401a84e30f661b8c13f83cb14121d0c69e82e905da109c2169097038a36c41a68045134e23d2022c42d001a19440a086e3008a40d437e434d8bba171a0a0c57f20f9) (ReplayFast.packedGroup 6 0x87431d814706d6073c00687b301ea086c339865b20fa0474a3780db16ea201c4238761004a02ec80d91a10df9036e4fc85e30b9a036a272c4e52105036e06d83f5198d13963c387b507de1392339c0f522ba087431d8147039e1eec006865b20fa047434294050ce51a165ba875f100d19ce4fc85e3890a178c841465b81ea19663d9863b0d39178e24d85a481eb457411c82310c760dac3dd87b30cb203d483e812b0c9651bc258828d0bda0cfa07ac65922ba087431d8147001a223412789e90bc6051c44689e9043a093c07a87870f6e1ed41f78ce68cb3457431d836b0f660a3c325d42920d2104a30ac66f20e10ce64fc8e490c2a25ac4b4897112ee258c19c896e8c83046c382463b839e1c343d98c9b0e7a1cbc7a181530822457421d8537078518860fb805e8c3b27e481b46199fb61d644bb871d12e917de147828d0629073e2ee81ce8bc7126c43645c7881e43ba2ddc5b5051a0a3c694456f919a244a0e7c36b001a073c2b782590a161994a7b456f839e0dac3d9856f1162216c2d88a128b6f05c477e44b78cee231c485857b0f790eee2bd908285a714943d194f704a621920e7c36b001a1ecc83e838b05a609641cf850b0736073c4d38665077621bc9e680c9096d0b4e1b582d3071608c43d9856f116226742d8d245264a102c03d884e8adf0dac1c5821d028e00342b786cd0636420c2d2c7b509c915be2b787870f0a1ed435283ee8adf1ef47828905118615ba2c3c7b30a1e12422bdc3b5183915d60a38575120a45fc3de84e50d4a2a943c383ee8aeb230c2ae856f94da1b3490386a48ac733241cf42d386d600343d982d304b20e7c285873f0736073c33286ab128e1fc2169c2b5001a093c0a387a709d224148bf87bd0f0a246444b83b505a513a646188950fca1e343e5831b0cee20c4274455d828e1e9c46187e50f1a1f2c3e382c70cee309c10e882b0ea9151e5e58c5c892300343038e570921119e3d987d10df619743cf846707dd15163e487cb076a303229fd4b90fb10016387873f000a40d440b44e98f921e3c2b38c2487871cbc1e187d685a731d462d82d31505120627489b70d9a2d4419d84808a1f1c3c7f142678e1e099a24ac1e503b62a9a10ccc0304320b0e98582c3140110b62168a8887a7364c78a84950bc50b0e06782c307a5101664a840516d913de0c2844b0e3d07ce22a8781211907160f981c5170d13c61f393788803100453944e994da1b0436644e189c21c62271c0cd0dfa28342f644df99a233d461c8aab28d23232200ca2908022d4a024c31f00922022251c60322a1042e08584831f7d0f861f084a2838f071c0fb865a899b30e41558b8489633a5481d938c8147028c40443718ca224da18fc37110120c7c9b080a3814610f605f909287c30f841f38c18803b10f466c801d19dd128e5ae83dd16d912869389084893f197c3448a150ced11263d084488913424c9a0443d992e0f74621424d91fa093478588c70ac50b460158029087a122411a888305a2016a248caff091719ac0c58270890f36cc508448596ae2d4453b93cf09032e645af447f8902122c23f8fc1090a3ee2240c65909023efc2438fb688ff124423f8fca893b332c66c852d19410bd6a8882f4890711942418cd089371ea448c938b207222fc2298bd88933197c62d449788ca124e9cc8ea91a1d122638791750c961c0a241c44f08a632c2232c45108a6328221dc8610ee510b60ee81db1909100641c8a6a87eb197c1f7431f86da21d40c5831e87df1ea486943979f36481c687438999ba0d5a1b7c719055d0b961728b8886cf1d1495f43458f921f2c619431f8f3e09c443a431b8f921f2c617430d89e227f450f85b714090c0666c8ab119f6204c62142e5996e33645588d0d060233ba089c7f3022509c625e917483e733542e78cfe838b2ab466a8cf707de0c32089ccf71f06335207fcab119b233ec621856b1a0503ae2a89386815317242ed8ca280e30bcc17d871109610036054800d201a01c421640a9801a0e44860842d001a3bc41c8400d801a071405487a507fe100486682e51f220dac8ae87b326a60d1417680ff15fe247c9be80d50cd618743488fe68153071483e80a903e604ac8ae948f06d6044c3d9912701d6008c01280bb019208fc96a8641072e17c40cd91a10d7a080e2a280ae83e70d9c39340eb815241f4006836b022645743d980eb202a4b5489a826b0b3a0e7a075c00d015203ac089836b038a523c3d9912720fa4574a0285f103e60c7c89a826b073e266c1e5831b1ed237fc7e1819b04e21af4101431f87fe00341b5811320fa45743d9864106aa0fd41cc838883e7003405481c520fa0dac089915d0f6607cc11f913504d61b94107839f0b5214fc98287eb0ece209a0f9c1c5291e17c4089836b0f66449c054907d15fe190474a819b063d02a600681c5291e0dac08987b304ea0f2489381f3010602ec064806301520dbc80a87c10dc6467c3d9836b010601f44ec869307ee503c2a7820713da27ac4f193c113cd0d7e4a5895512ae4f3c4a641f382260dac00681c5291e1ecc13a9127079241f40958461279a3a5437187c103e50c5e001824980720ee442a8853110220848908f77049236dc2448f7283e717c421d833e81ff1ecc7c890cd068a1e9418b860103e60d7c07f89c688c32bdc119823b13fd)) (q (ReplayFast.packedGroup 6 0x468426082e5073e02ec0628e57000616740fe824907a6107401a8467052a2892085c0f503e6012422e8543280a17c40854049819604d4302804883e7032c30087b313ee007c85083bf01ea00349a988070c3e0d141b387110e8e1bdc0f980491156043428c813111d60dc200fc7b3003e03461e483c2803f034400f80f501af42d406b40d1819618043d989f7003e03d49a98711009204ac1b5942922ba0a3c3e080d080930e341c882390575007e065880b026a007c4968605046a0e34a598048852b14ac31440cb856a032a134c46b093d07866858d07040e49e2065c3c90195051632a9037092d032e0a281e101961ecc1e1869c83c30dac065923b0cba003484f907d01ea051496a87b30786093c08e82690f5212fc14a81e10d6632cc9b88cfe852b324c14a8c5083c312fc3d488ff11fa20544639229195e2a4461181e119510a5663d8c95190a12bc8a041458582032c3e18145052a1ecc1b742c185820a54006824f01ea0c7a160c0f5028a032c25f8295001a093c1b5923b0cba09a40d587a90c3a1f9491488f1196e32bc6598725196905161b585c701960034127829506ca1f0c3e090150b6a0d9c3d9807b08ea41f410982c1023a117435685430dd603d4130837d03020b4c26082e5241e0424142814507320c5a1b2c0cb0f660dac03d80f5001a0c7c91d866d20fa04740dc897a863f11742a181ab0dbe120c6a48fc11faa12745588365196d0b4e5258475001a0a540fd845d0a860b4c13f42e58f1a0f62169c03f053626d20a2c1fb07a60c440a2830b193e2a2a14ac0cb213e187c16988e109860a52169c0cb213e1ecc1b5807b06ce187c23a8295a4e62a8a148c655097e244c47e88d7118e0a4424989c5240e344c65b921d19b10a466858d0d1a0e081c9ac4269849e32c46858c39155633d41038171095e1bd2103c4cd1a1507ce4fe8a2f137a27844f78a270a2a28ca07dcc9f01f6317a0e5c7c90f96303207dc269193e126206bc45d1972179c2a1810a8197032c00687b301f607ec1b585c720fa035c3e092d5202a345c3258543052a16242f4857f073209fa06bd07d01960dac3d980d70227084c08940d781ea032c1e4819120fa029c006824f06d6185c07d81fb13f21ecc09781372852094c258897b088e3dc40e083990bde077c06b805f16da0a341488e4883830e7477087da81af12542f781df1e3234cc7918f1f1c8a1964268847d135e32ba03cc24f03f627e4202849501ae1ea448986590c76235c03c8089196e32cc61181c119690646518893b137a25e44f78e33142100d620f84171b8a1c8c01a40fb81f6032c3d9836b0c96094c83e81139496185207dc0cb001a1ecc07d907d06d6192c2e38625137e06c43fa915d051e0a341a7854101aa07dc00d831481f70f2406587b30e322822065c36b0195034636f865a8197518c00687b3071a047405382d30426292c81583c308be0c7c3d1865d02261f0480a8d170d5a17a42da86250fea0e7c123828f052a0a4c07d864301a2148432880cb0322317c0f98c4e832306446268c47066a31120c8c08708a227c2065cc59151a319c0658c8681f716d42f4824f032216d412781cb0f52034429086450fae1c6c3ac84e911e103460f380d102aa354c6ac80fa839716d4546831b0a56034432287d70e3642fc7ae88f30f561df4462868b1999034613f820701a21302089d463001a093c07a83450caa16f40e582e511fe246444d88bf0226119438f4269993e522462241918a1a09a433a88c9102a226c2b68a971852330c0ed81908a1b1a5455443d98f921f2c3c7831b183607cc61242d3871a0474a3180f5001a1ecc09781370b8e0b4ca1483c30046020405d80c5096207dc3fa81b90f820a5428683d904fd06e649d89bd13c2289c50881db03711a660b28d668d2b30dc667946919e516f667484df0b7a334228ac45510450b0e67a8c3919a2540c2a98514843308648bb821305851a3e2f88475067d11fe2f8854308ea11fa344cb2b068519ce2f6845d1dc60cfa32dc5ed035611741ed84831f85196624a8a9d154e2a842e192b88c772df45bf8b8326924ae20e5c1cb192d0b9655881db05c9178e55686af155517360fd87a9062234d229fccd119d230e466e85bd0a2b0f741ab450b99a233a468585bd19a233d46838f831d264d6206bccb119ea33a468580d719f912fe3e587c71881101664b8c8d080a324a122cfef048a1f6225cc3e907ba29d218fc2c120c20b463a387d885774d0c18f41cd8df214fa0e5cc8d0972324c6288c3b18c106060c081cb039a1f6a07ac3c901e9063619e82bb031a04c43fe9203097a0b44031418d8c0e06348fb41cf897e1d14381415b9ee247b207ac00d039e03d4285872d0e1a20f428a40f581ea326c0e740f5839e03d498181cf01ea1c4c6b5865902b516963d9869c89cb0a3c8ae415b839e03d40ad86030d79056e0e780f50f7613940ad8cb889cb073c07a815b001a18ec07a81cf065a093c0a384e48abb189439d44e589ca157448244e58f7a45fc3c487b719d6338465e938f19cd03d62ee80f50c76523c4fc800d049e051c2d2821d09c9169607a85cd0c76523c0068391023a27e484f824f028e420c2d287a711fe420c19988150f6a307c5478ca7189a078465645cd8bba18ec07a948f13f200341278147077503d68ae82390462) (q (ReplayFast.packedGroup 6 0x4bc1b587b30c4a17f427f814d0c464394114867f0dd223443248314848b09142f7431f8d92006c12786cf0322420c1d987b7129d0c5e01180250cdd0c0600187b3106501e6053824f023a0c044f483bb00f10c063d1824f0a4a43dc1dd81b8848b1ecc1b5907d0ae61e8c001827506ba04dc09783010cca4c341938245047e19fc374807d001251fc4b383b312f10c0683e8003025e18940a6857306d61ecc141408f828e2afc2ed808e85e300240a5c14b1e790b96a738517218d0926322913f0a69056e82d815a811719fc374808a80db01b437283cb04910b4600187b305a102fe05f837a85a7260493a42d181625022167d4b905a252f20d0c1a1079e1f62066c6e7067e46440664145828a2c742e18b268587000c56d42c196662c1c5968b17278a2c72080c76502021cea15dc6652a1d0a6e6588cf5095e342a124ccb90bce2d3a11cc5711f35003e1ae8db1001d08361068dce846b070c9b042318e8e1d1406a40f581ea02a210cc7151815081e9b09373008e1d420f9cb3115d62cb4563835316661ea486841db82e217e20ddc70d1e0d06c6372880e81ff051c07f81b103761b145218b17164e173c5938b1f03ba204a0ddc1bb1555076665785cf1941071622f915b071d06ee67e8cf50ad633420d8caeb18861b1461c41ab8aa62c620c6c6b503171154a83403b80760e2c1198a78831314b445d410d962604345804165957e088c0a5c5d70b922dea0a2c5db0b922c6a054c2230152124a086cae31ece2c2a07ac9cf1ecd02a67a989c4801f2cd45998b31158e2bac31f800e811f023c7cd88c111ae02a42e48b7b185a3d9c66d408f8b92338a001c7b3000603d41b6808f279a22c457f80f506da023c0a2946301ea0db43d98003279a22c410c8665021a2072030c8070c3e01820a2c85b01eb000c916800306d61ecc047800d279a0f2407a814505e22bfc040808312f2121c51390c727ba201c51882cf146505161b5800304b20e7c0c1808f02960f2407a800d028a020404180bb127625e44de89e11422431c0fb81db02e23d14518414596d2000a04dc6c3193d023e49a8002803f12e454483e31831007629f8c8c800700343d98003003a026c850808f0c0e395c57f814506da4df4a31801e822731cc62c85530225051600e808f001a000c303809b2142395c57f83c9031612448ae836b085e00a496a84cb01ea09843d9837d0f8240542e38f71232e3a541478299053623ac1cf85a10fae1d348ce851307a600e406883b910aa214c440882102ca44843268d8903b236e2047c01d01361f043e1907d07920dac8ae8239051e023c09d40d181a2107c1e941138d9a0d5a04dc09b003a1f041b587b309ca192a068cdc50376359a04dc01d202a000c3d9850f094617a200ec01d07920db445887b3013616c457f409b856a00760898003028a026c07a8145097e007400180d1065a044c303800d0f660f841b5907d22ba04740988655043a08c406b8e570c9e101448c865d058622fc0d5867681af062447089c70dbe449c26190c10df900760898003028a026c0a2800301a20cb408980f5001a41f48ae811d043a035c32a83e1097e063400e84bf12320e2445f92070fe5063668682070a1500769d4801c81af30ac66a80d718c1051606880030f66143c2c3800d0c0e395c11a8095013a016c0c685328227000c5ce80d081e708741f740d1800603441b585c702261a84a82814501e616920a2c7130e5e3d0c29b8c048227034483e8003028a03cc1b587b3022505161b585c702a610448ae87130e5e3d0c29b843a81e74c0c00140d18792034206bcb7919a2336466b83310d5e1102068c0d701a2000c07a800d0f66457410e80f30bfe143c5eb40d781ea03441b5800d049e427c8ae923b03561b7c1a2821d0cba17341f78c391556343401a8cfc81a3003412780f522ba08740a28655068a16f407d80d7206e288461e8c9301a22ab20a2d15d06d600340a2907d025e50a40fd81c10822269c0d585f6828b03d48ae821d06d6171c001800d0f6618940c081ab0dbe06c40e28145049207cc225907d025e143ca148397051a16ec46184b30dfa2d3c47886190d2109265588c4319f618b42db41459512324c6378c19028a31ea0f9c345049e40e20e2cc391556341c67a8ce9028b05c4085c46b1df903ee64b8ab12752076c18040f38caa093c1a280ff01e607149de891881e7540c26f40d78b7a178c3578c3d1926034666a8cf70fe651a2065c6df0bde077c7944049992a2abc6208cf928d2335a01ac5d91939007e33592448007032c001836d28c622c457f87b30b61000e1e48003019603d400687b3003e1f0496a90150d5a1c642da93530fa6150c4fc860501e60dac83e915d01ae04740cf819b043a0a3c14c829b090a04041cf85a30b420f4c3eb871b006a03ec63e8c5918962e5c6444035883e1a6401a401f8196457410e801f01ea523c83e800306d6185c3d9946f097e00341f08483280a17c47bc8145040d007e00180cb0f6618049a9836b20fa523c8ae946f0e3204c40958231003e201c30f8685108e1d8432b8025227619bc271401f8c9612c4146828f0ce61bf2001c7b301a20f2400f81f30dd6032c07a800d04c21ecc1be804920fa0474098812b02161f0480a86ad0a8611741b3836b0b8e457403d8eaf04620a3c14d899d27d6) (ReplayFast.packedGroup 6 0x1ecc014873d140e41f4095813507360e7ca1484112a0a51bc03382330e4e1c543cc819f2a1653643098025062e0834a0785a70b521f5c3b3833e80cf41f4004813506d6457400180290e7a281c1cd8403026204740208067043a0c042a783cb01b60f8406580b700da0762054c07d01764fda036c65513f202a414d81e080cf000c39e8a0706d61ecc8ea817301fe04c411f864b0046211a014c04122ba00241b580030f661b84014907d026a51bc0368233001a019c3e8819f0f325364a858c1505a61ff474a86fc80cf0034004907d026a00a48ae806d04661ecc1b5946f0262000c3708e570ffa04dc74a879d0506060c03380e501ee458c2f8833e81ef04ac0018489034a03f485d86fc80cf17ac033833e80db002483e8135023a00a400186b70082457410e827501b601b2045d093267501b61f08290805301048ae800906d6000c3d9860126a61c6411d82331a7a00a4095813501ae50a4a1281c0805318040d38901005204641064041a2ba00241b580030f6601b4458840b264a4c8c4d982bd057e1a8c0a9817d1e024ddc03d821107ae1ff407b86e108f60104045919d0d1d022e991840b0342500499b406da2ba0024001806d065a1cbc3eb81b11d660e4a036c0090f6609cc83e800900061ecc0368711028a022c2018d26828b45740368233001241f4098813502560434292813680db1ecc004915d20fa04d41b5946f0262000c370810d06b201b41b3847e80db000c036413786d6000c3d9864f02b601b2051c2351012011c051410d86d6000c3d9860126a6143c388817301fe04c411f91350602008c1cf94290b3a146207fc601120208d207dc00302e6180409a88091202081a07ac49d198a32847e78cd681970f840f940b7897e0f8405b8357198a33445bc8ca1185603d466b40b7960e2cb45999387162d02a632a88fd118e02a45c3818d16f1018655d810d161d013e2cd80b6803b199437980ca80130ad4004836b00061ecc00e804f00f2018483e81370e4e1c541c5823b01f6275c09d869300420fe207dd23b0b0215f434f8693011d01e61b587b3244e45545ac85a70161018602787b306d6002400e825b026e457411d8117248e41f4146800300f2275c664879d0d2601840fd80ff062901e612d825d0f660dac9e680032476427c4bd869f0d2601e438b80fa826f013c83e8003276a457208bc711022d013e3d9800906d600749e6800322ba013c119823b026e4f748c1872721d241f41cf9217029233242d0802d2606160405d940b015d04de1b585630006002400e915d009e08ec11987b306d64f3484f907d023a04bc4bd903b07360e7c040807d0176031c2018363215e0bdc38b85490372002484f836b00061ba445785dd05d2168c07d404fa2ba00241b5801d000604dc8c1873502021e7418081730096013c5519119106904de8ae8003001205cc551836b000648ec2ab909f060204dc08a8041009e20d434d86e90ead04069d183f6809b199439f9450803b00241b58003003a01348ae8209140e425c06382c320fa292c083404d80060074004836b2476155c10a82d1284a1f6200ec00906d61ecc83e804d0d421cf4a82915d07360e7c664923b0aae4c0c107801d0592040439387150afa19bc18b8e950c2616b417b87d5036d040600187b304d5033615581da809b41f4004836b00061ecc066915d009608cc1cd839f0dc2100c2078149199248ec84f804d0cde3a5454f80fba1ca150c1a7404d809a1492066d07d00120dac8ae804b073e33242ab8300811f43a419f404d81760132045c0bb018e01361b18e72801300241b58856801341f41b580030f6600248ae804b009a04ec4eb8cc90042043c1cf830105061a4c431404d80961cf41b580030f6604bca1481c1140e08242089183086240ec31585fd0e6501263b38100803b04dc09787b31e861c3429287eb0aee1e8a004d07d06d6000c3d980091496023c8ae804b0276275c664810f0cca2d641cf830101620a34349801d0e2e3f8c2f58cb9009a022a00ec21d1496456c1ed801d003f17ac045401d8fae007c4fc8655023a033400e80fb00920b0481b8f8a819b051c1ca86470629032e33282e50f45007e200801e811f41f4004821306d6000c047825f284a033c3fa839c811f41f4001836b0f66023c08781090505023e1b5942880f301f405d8b0280131ecc1b5907d00f210c40048137025e023c8ae8233285229e414680bb018a05345ac8620814f020403e80bb018e2392047c07920fa04dc097836b00061ecc2b987a3114202ec062801b215e05345ac81f728521a4c18a4079a0fa04bc1b580030f66023c0668078811f41f4097836b00061ecc2b98079a2ba50a41418a07019e1fd2004d07d026e0dac00187b3048a08a40048079011e1e744bf915c811f04dc097836b00061ecc3d182b1261a19948d1828b0dd20b8c27088d080f31ecc1b5907d001210c411482750006023c3ce80a700f2096c2094079800601e44bd40a78dd20b32047c009045209d483e8137025e0dac00187b30f462284332807983220c7c04781650289002613a822903f60914001835d20fa04dc097836b0f661b8435b80cd0602002415891a303be032c7d08dff04f225f2004c0a700f20b3c0a589110011033600185590af2439406642cf814e01e416782f084530914001827520fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9445c833314aa366c845407780062edc19987cb26ae0ab45c9403d8f4e01e401e87b122aa489c086860b0e3601dc98e808f8f4e1f2c3c28b9b01ee1ef2045c7a7210642f43da8bfe80ef1e9c5328a6101ee4a4202eca5b03ba136402e403d81d201dc01e8bb302461d5405e403d83ba00f203ccbf117da10643e48bde80ef295c19d8a5480bf089ca48404f86661e143de832b120900f63d393b309b21e142a64017828e457400b803d009e100c8aa80e7244e147c02f88ad0852109c323801300420c640e081391dc21e841d0921b0d2e01dc4988eac809f051c20180e70dfe489c38d83af01161fdc0668527053a0edc0508add08322b6201ec0170f7600f400b915d0806455431286ff244e182c047804f075e1c6c02189930461013e201808f0dfe189407383af0116100c8aa8165244e051c293804f0f6201e42c4823113160c0c4cc408f83ea25b2027c9dd132a420a00bc14722ba005c08880e7244e07fc38d804f0fee0ebc066404f8e7a005c08881ff0806023c913915501ce45743dd8355016a10940528647009e0f6c19c40a1876e172456840179f66110c21f885d249207b40fa83fb07fe03540508539002e216408d943080f3100c8aa8165244e1d1c12a80790ab5059612c948727f23b8201ec3470ffe247c1fd803d11660a7a01ec347007a406c30482f3002e50c205ac355031a17f420191550c4a147c39e842503ea191c8c480b502c906362ef898e83071cfc40341658b0a1b4c184858282b7000c68e414b8cca1bca0a2c66b039d04de42f8008826b19ac13841278ab2201208cc7c90b19044e1f182d4821b0f4496841058d860cd2080c7af0d0503fe011807d1d9e1f445fe40fda5520bbc9a940fb811a431c3e781cc81ef2414485833701ed017e388805f0102004c17a40e981d22ef207bca55132e2e3207ac3ed07be28e2066c0330cc2033407a8a3f04462b345688ad304f62b2207ac239035e0aac5c684af1721033659d8a45167e2d0413d8b3680872d145dc8a5f00662e540668be080330af452780150032010c3cf92c10f99010e02184d7098103a65f8833b179902c60589083056a2b9a070c3b51115037692083a91395036e7eb83a9269d035e20586d12645007e3d3801f120a1ef43c2935c803f225400f40cb8ada47cc06e40bda10604143da8200816f1edc3da8505183902c69ab83a918ed02be3dd91fe81471e744e4408fa48e13141cd408b94a228ac1f685f4810b3ec421985570bbe03842d7813880f31e7c20185c70b1101de2ea944880c34d7c1ce405f8806489c28f8625110e08c202ec05d17cd013e0f684e6809b182c83f40479d960ea44ca4029a3e6049c569401f94c61f92007c7bb00131ecc1b58009001e007c4589325264605f401480e905722294175804188162142014c40b053a491200fc02900121ecc00f86070082395c80b82748083002400f8607065a003c00186a30082027483e812b008e1fec02d8533034a0c4c21e8362808f04ac1b587b304661ff4108844500c50106004801f065a003c1b580030f6601049e6804d20fa04c43fe88a104b60e7c374899a80830024007836b00061ecc020812b026a013a020c6a30012007c303802906d6000c1c888b502e620240458047082244d41d1401f808200a4007800906d6000c3d9801f279a018439e81992a0a460c38a835b06a21a8460581c504661e64a858077017607f42f8805f2092080a03bc7152a0a134c309902880c3007c0208029001e0024001806100da100c03c8f9680db020472b87d118290186004800f0082007c3d9836b279a118200fc0410052003c004836b00061ecc00f909123060d6c1a88411017e18ac2f58341215e146c2888e9b015d007e014800906d6000c0308013004a02ec496830d038a42bc00f4061808200a4004836b00061ecc8ae823300c217ac83e946f0ffa1ba43d98e950006023a030d48f0011010602080230006004c4084041801e00241b587b300da4f34026804123061cd483e82050ffa096c080404d80120054095855f06020e42020c02904ea1ecc007836b00da4f340048041000641f408e8131040a1ff4450825b0a9e0134a28867f098e1d243a58fef010a08741cf839b1e8e1674a0280770caa27e448988d706ba0d5c030824b01f203d4a4883b3022501de24083e080db0dac0048041001e000c3d9907d0256013e09888a108b62042020c003026a181447d8173014500a6004836b0052102c992937702fa0702014c02900121ecc9a9915d05da180469e821d23aa1d0c388800f04a21644312836b000621c48c68021004a02ec00d892d268642ec0e2811d008201b403b82df017a1bf41af804f1b6101b600180090f6600a48ea86e880831584a1487a301621a4c34f87d70c8e0cfa014c00f04a216443128009000600a48ae8173212618040e19067047e008c06a40298f664d4c300800322ba04341ac817301f61c649ee85611202070c180400f86d6000c007840b26463c041cd400f80121ecc014951300da457483e8009026204ac014860706d6000c13a913507361044849800f22c6529c0d2400fa2ba002483e8131000644d4014832d04ea010409a86e1043a003c2ee857480db457483e8009026204d409580290c0e0cb4020836b00061ecc3a180d700cf44d4a14402980824574004836b0006) (ReplayFast.packedGroup 6 0x16d414f87bd048e4daa042c00301c21ed432f8147043a02144ad85d108a63fa43de408780061eec4938a23010e211c00b4087800603843da8715043a02144ad85d10da902160018819010901c6a7a87bb0dbe00bc018800307e618c40218071012a201c312896480e3000c3dd8031005e0fcc11782990e2e201c31294f1030625943cc8da08087000c3dd81471446010c00b86010f760fcc84f85190c3e0c944ad85b51035010e00187bb14461144295821d0cfa230c47893db0eb100bea7a80310006051c3dd8043005e02bc052895b0be2114c03886d90696038432f917f120a230c44a8679043a016c065407180061eec22981470dbe18c412c852f24f6453416b871b10f2182c25284690b5a1aaa017c0430f62180c42280030062010c05287bb0c621b7c2eb83f30f5253c4017807109ba2b9c2a28c8a80e31ec42ab83cd0e2e064c6108117011a12f4439402f8f761b7ca7882590062010c0018631014a0fcc2ab87b1043a08dc14c8053223601c422c888f058a00ba038c6030e2e479c08d812d026a0682029cae70efd010e00181470f76059c021803100061eec3d88557014a288c1ad80030f7611440a385290bae1b7c31880530652147447988f910f622f4031d12f0955014e12c814729e2014c10e829f21d61644038405388a214a42eb819d00a61e1c4648087117a44ba021c003002e0a3c01ec1470f760294511803d02de2b9a018c0b1006226b40188043016206440d387bb032217b400183f30062010c05886df00c60cf4312865280c70964001809d0c0e016c72d81eb03e20634a788062832300c402180b78e2e5302018c0b10086027438b80030f7617bc05b83472542446c11782370102043401881910dbe4b8ca18924883234baca188190816f177405880430e2e000c0a380a50642256c22981af0db20d2c05b80e100b61ef432f821d1fd106be00187bb028e1b7c318825924f6453438d890505761ef43b187891fc1010e0588043135a010c05880030f76288c2ee8451035e17b44ad845d1a8a475441c8630835f02c41ad87bb01621b7c0d6c0030f760fcc31294f104a216444384043a9ea1eec0588003028e288c052833b12b60d6c1da83af0085069e1a58922834308bc11b82991106446ca63943105921f7406090108333114c2288c44816353d4058419184b21094a4393f9246d0636388919f0e820aea058c003028e1eec3d483f301621b640138631009e1c5c06e871729e20944312859100ba1e641a48da101a9037600180a5000617740a394f100ba2b9c06e927f0b825272027c5dd0f76137400b8a23043a1144027819d07da0fa43db8ba28163063400187bb0dbe0d2c05b81470f7617741f9873d031202c20c6c00301c2197c2ee8147002e087425b4179802605e209ac603026a116425e82e709e5062639781bb02a61f5c0e98536808f1eec05b895b0c62038402388370f7a197c25b8a23120a242c10e88c30fce13da0c2cd570a4206143ae821d083628845d5417f89f62e2a0b7c40b2465059e4ad8a23067602920b2c0810a0d02961da80a4804f009c1ba82532851052e33082d8828306ec39795051e861a2208dc22f046e2564281400589161ec438780050296155c10b819310ee1cfca73859f102d04464e08ba08063027438792a10c0e00c472d410d824e21da07ac9190f260fba069c70f01a612ec0e4870f0976144c4f94063a23603d402d403183de07a438b809d068e4a8488d82b701aa12ec0318031110a480c93740f78f9612d2066c0cd07ad03d6105879881d314ec95d899e81b3197c08c40cd857e222205ec52f1691016602c8f9a81431774a484019927e0f9452f4017a2ba005c94b8017014200648ae86328033457405080cd07ca0fa405e801914b102f600b80a1019a0f941f48639150a02f49f785b3119214a42eb88bd083a18f2066c0170142033406c8019802e028457392d308a2171400c8a8481b32e8c1f68a7a819b005c05092d315ce02f46098019150a14a40d684af14f902f600b80a126ee2b9a050d15d0141007e229801e8143005c3dd80a1144502d65d385c11745022e0459082814b0ebc5d340a18bba023e0a3804e81171f2428440898c4a08c43eb87d90c4626e203cc40b2122103410d817e80bb1cfc12c82ba80872ebc5d18ba503122e9a00bc043002e45743fb4017876e005c021805d0dfe03d202ed15d146e0f8c37f8ac8807b175c0274017876e010c00b894b0d45005e00b8043007a457403c805d028e1e9c91386ff0e361cfc50b87e511e2059c4d04079833200f602187bb007a050420192270a3e109c4568319010201f406c405d875e2b5201ec043002e45741d792270e36051c02e85d7244e1c6c37f807903fe00f203cc033248229c484187b529bd0176110805d15aa2fb45a18bb714ba23043da865f0112233484a816e80bb08845108b23075a2fb2021c05d00f2000c975915529ea489c305871b0e7e0ebc021407980f21774913871b22aa182c37f8147002e017400180a1099e0ebc5dc808f011502868aa860b0dfe100c00b805d00060d540ff8425058e075441f84ce80bb017403cc00329ea237435140778f960fd202ec5dd29ea1b1c1d78003002e1e9c203803d00ee01e43e487cb0f0a1f1c3de8033121a241c39f88bd00ba1f641fe8b8c80f3005c00180770f4e)) (q (ReplayFast.packedGroup 6 0x49fc45c949b060a078c0eb815f00224272058c4f9190902964348420802b262400a40a196960e9c5b64015a9e20052021d3cb18c1005600180050c5e1b0c0ef8015004e13ec1d387cb193e2f3a013cc6118321f2c04d40158006001431786c30bde077c01382590f52028400a88650b06161400f80430271007e1bb8109003d010e086813310ee150c02184371a9a412c7ae40a18c0618141a28543008607ec4b98f27083e10b200ac0150da61e84a14409d8f52268c50d8a2d140626ec32f83690232283a02cc22700b1023e32f81b4811b301c3578c0080f701ec464408b8aa216e497d404788a6011a043c6d90549005e23587b9238e41ac44c860b11a6005c3eb405380a61c92026c7d70aa2013203dc89b0ad101d6126878d0f1e40c433d40738f1a1e3c97986c3036901c61f7838506ad017e1f2841b17e614745df405b99260f9460040558332114c22883e51765014e47787e280a32a54088404f80060984039804718fe0f945f640478d8614bc16b914d24f6172c43c88b911e2526c255863d0eba0144071841d03664c62021cfd519da340a01bc36901b1002e016800b0f5223f4463802d144200dc2288b76805b1ea40169507170d00de113867124522efa016c7a92642541c600400b88a232ca002c00b000a004c0118037047e4574002800b006e01fc0a387bb15be00b49688fa91256028201bc005000601fc3dd83f325a243dc005892b028e489c201871b25c2109c1948103075e268a002c6a3000900b61d783b71565007e12c839e8023089c007c7a901e900160078004800f0e7c0849428800b00444ad85d50022256c003800b000a051c00f937708d90046002909f000f0ed42ee800b1776051c3dd80471746237c4828917008205fa002c005076a02942eb800b0f76137496981470f520774284808b0f921ed483d927f01c2182c8c18630800b02943dd8adf0016051c1da800512b64d6c19d8a23002211b454d8373006e4c8ca78840b0b8e05ec15f850901c2154c8bf80750126001c0a280d48023051c00f4005814a175c1da85090f92181402185570f62002c5dd87bb15be051c3d48047009e24640ca9083011e22fc0708787144619d4a788005079a064c2258b8b0ec60044155812d249a228401684ad08de1122027c6050aae1ec42368a9b26460dcc983840b264a01ec7f6839d019a4a6413686d2808f0fac02f40438016010423680db028e0ed45dd81cb2922089c05a403d918622542b2856d0f22475a017d14716c1005e38d83068017003c01e80170016013c3e88ecf0d45002e017803d0016010c1a380710652051c02387170e221d8c351830f0cc21f1c943810311e2230c46c8f2d0dde0e044c184af1319011e40c8017807a010c1a380470e2e0bb400b404f807a010c1a38047810e1a8c01e4043807a010c8b486a2808753d401e403f88a62c5201ec02f028e1eec56f83f3008e00f401f825900a610cc11b895b2a3222dc15185d108a618c46a390eb1f86010c38b85ff175900fe01e8047028e038484f895b0ba2128201ec0470f760fcc56f802f028e02940278259019618c42978053046e0a8c150803f06521d74478914d12b6053c08a803c80a70964a4a88d510e6510c281403d807a181402787bb15be00bc0a787b1014a051c12c85d7019618c429783f31446150c2288fd11f820f34a5988b7052e02c201ec04f0f762b7c017814f04b200f402982a311aa00fc08a4053805e02943dd8adf009e096402380cb0c6252541f9821d0a06014c0a491bc809f02942eb87bb15be00bc0a380e10cbe421448288c30b2e288c38b804f12b6114c8a686790c620874505404f8f76038405285d7210a2414461859714461c5c48587e70f6a197c1f98adf028e180c02a809d011a18c41a5805b043a4f240278678811b14bc903925d0eb901563dd80e1014a175c84289051186165c51184dd00aa4c0c31840558bae421448688bd0179011e3dd8adf005e051c02a82590bba011c4ad85ed08a63f0c45b823724de1fb433386a6809f1d8c22581350235011e3dd8adf008e01540d68147009e02dc0234055808e051c04680550c0217fc027408d8f760fcc56f802f0e2a0d2c3bd87750a82157202ac5dd01c2197c2bd80470f760fcc56f802f028e18c494884b7120a242c10e88c311a61f9c046871f0b2e112c02a8a230ec61c5c31280890a6a4aba023c7bb15be00bc0a387a9014a036c02380cb0c6217bc080852f1fa2150c38b951301b9032e3dd83f310c5011e06d80a50f762b7c017814701c2197c8bf8905118622542f791531446032c4ad804708a60d2c931867912a203a2065c7bb014a038406d917f120a230c32f9153144617bc48587e707e62b7c301812708ee3f3423580cb0c620d2c0748157021a08bc02d40e983f6527479440cb8cbe14bc90386751fa21d7410e844b06520a9c490858a808f036c3dd85eb1aa215ec02381fb09ba04f48418f29031e3ab2058c7b10a06238c10840af8c4a092204ac7170d421cf4a8285370a01023612a8b66810f00c417c408586d60e2c119907d149633240839097073d00be3dd8009010a00bc3dd814315bd021601787bb0dd101c61db89a08063008c0098240805f00c401780710db253d41a587150006051c3dd80e10cbe1ed404385ff0a7603a438d8085012a0bec02d81c721d6) (ReplayFast.packedGroup 6 0x18ac8aa400b8d46002a013d3f9254d007e04c83a0802302e42978d3f0a5635645b9400b80061ea400592d5004e0044850922d202a1f043e185b50d5a00b400f8453193e49a43c79357011a049403d401f803e1f1c16e8070805b024c03c845323a6232444d91c924d200ca00fc81f18b90046013800b25aa000c80a87c1008216d435686db0022429404780b5003e00b40218c5317460494682402d874e026c5e0401f8006009c00590150b6a1f0435686db00224294020808f25aa02d40168d170f5202c400f804303321c743f185ff015e233c618871700b9007e1d3801f006500b604d802c816b0304049801700f1017646188d922de151a008c00b0f821b6c35690150b6a009c02080030f52017404782dd0022197c05a8c71181e32046328ba70aaa0da438e87b919bd02d61d38033003e2f4a047c9cb074e490202ec00300164b5401380410f821b6c80a85b50f5203049e1807914ce197c02e8c79016e2eba02ec3a700ba18345f3408d80660e9c647404398ba323c635803308a60494046402780164b5400187a9202a1f042da86ad0db6009c85087c30086023c05a80d108a631540668c5681a31c7c464887f113622f4031941a816b1ea41d380b508a62f0c0668bc4816b1c7c38088c90f921e3c44d8bdf25e62f0a047d3c30126114c05a8c79175e023c9b340b5874e4bbc5f3402780161f0436d86ad202a000c68b80b501a6429404480d5004e036400180db08a2114c5d9844b0bfe1c3c05784f501da03bc07880d081b702c438087c917a1009e001800b0f82034c06a8089214a1b6c68b86ad202a0e9c013844b08a6066462985ff0e1e02bc23584f5211203b409e826305f903665d081051745009e1d385b523a602c4464802718a50356069800b214a1f0436d90150b6a000c021c02d08a64bbc02140d3816a002c3e086db1a2e1ab480a85b525aa000c3d485e901b20374225845101c2036c0698bd317be1ee423585550f9223f448c8ff111a6228c2ca9381060d034e32f90150b6a1ea41d38c6518e21ee42aa87c901a629fc09080d511921e5c1bf920681ab155423587b9102a229c2cc907f02aa182c90092cb181d034e1d38c650f721c3c0208321181e034c1b480d50f2d03863e086ad202a16d429782dd0f9203841d381e50a4e203431a8b4081c31f2463181cb08d6102c6a58e65267103762da91d3119221fc45e806301ba02c623580b081ab11ac3dc87c10d5a40542da887f114e166483f81590c1612a43ed913f0a42104484480d481bb2f4c1d38c6481b731241d38bb681b302d400587c10db61ab480a85b500061ea40088043019b1f2416e40b580161f0436d90150b6a4b540018079018202d48528017012502de08c8369182d02d6001800b25aa40543e086db1a2e01e42f480c108d602dc2288267016903065ed83a718d902de00186ad016102d662783a7177902c62da87a92a0e474c6a088c9045a21fc21a8d2480d71c7c03588c90e3622f49b487d68143174c031c52f00c5024e8db8c5e811b154403dc07b0e3d01e664883a717fd01c69df8c5680bb07947d7404398ea0e9c5f1402d98b60e9c5e4401198fe0e9c5f6400b800a000c00580110085009e44d91c8802300140018453109a174c977400b8022427c020800a802b1acc134400b802217f43d88003000a032c00a800b108a288c04687cb0615002e0028015000602dc04680cb0f961ea4317800b253e007e2b787e28017001400180b70022005442680870c4a023406587cb01120304061801f10e2002c3878535210e00b200fc0c3000613740c081710dbe11e4085400b81860304438800a802b001400180b70f62004431282510b22035400a801f0c5e1b6439a83430a821de200fc005000621342aa929f00221644128862501aa032c2fe80270a6a1b0c00f84dd02e21f2c3d4891302264eac454860b089617ec32b84ad0699007e312859104a2007c06a4027800621342aa929f01961ea4511802713861372013c84d095e032c43888430141007e43380930352069400f8900802b096402e87210e7e1c4481a858f01f500460028003002a02340088027008602c40388079253d01c62058005000602340a9862f010e02d402187a90316288c38785cf00e22132013c0050006009c94f80110086005404680798d6649a2038c0430aa61ea43f288f11172244c4548919112e062c511870108ae1134225865f07de159c038811d09fa26a45d889a510520acc0cb81e5023e0284308860f122a087c298402780f20014001801100860054046865f280a009c35984530e7a0504350884d0a6e47cc1708a2280f300140018011002a023465c80b70086005e229801680231ec400880cd06e6102c398815307aa01e402040cd802200140018015011a000c06587cb06164c0c51140cb89f6306205ec451070e165a05bcbdd074e31ba008c015016e0042046c08d192502de0028003010e18bc05887a90a5e102c05a87e51eba25cc45c871b04de4a640b48782816b1f24426408d874e3002043c62f011a1abc9f640278c5e501401384fb074e1f2c04d8bce802b005405a82590db211c435091830e6a1cf41a184d30ef203e404340b5a9e2004600180050c5e02c40018261000a1ea4297801102fe2ec43e592de8023176429786c30f520e9c4ed89df18321f2c07b8f5d12e6))) (q (q (ReplayFast.packedGroup 6 0x91c908871b0d0e31fc355866519020b6c9228c0e805f0ec480a87c1026e16d4356802f18be114c33e88c9113647cc63c402f8a5e0194017832f27761d7422988f116a23c0a02dc8c9259e41f2017cb61005e114c9ca403f803a00541b580710d46002c80a87c1026e16d42f486ad0dc6016c1f8803f161a26dc3788ae4807f1ea401a8bf903ca01bc01f8075162901be03780a5267901be29791f1157500d65778c9915f9007600a836b00e21a8c3d7800b291e02343e081370f861ab437186270fae00d41d88b631906303c9b78441190200743328f7f29ed00d61d8813700160dac3d48065006a024454381dd182e2a1c0fd818118f202fc0b8806f1b0d00d65b58a49006a2d32048c6cb0a5e0cbc3ae88f111e6230c41686770512197412394f6811b523c1b587a912fa40543e081370b6a1b8c31387d90fae0fc4305808d164a2b0457a8ae506620de2046c08d012202645208ae90f96261204cc42110d60f1a048cac5146a00d455a408d95fa28ec01a8ae0802b01c4351800b011a40543e085b50d5a1b5c00a809107620eac5d08bab08a654345104091956e024455b8acb15de2be409284530f2a288200ac7c10dae1ab4005808b0f5e1f0c00a809787620eac5d18bab017a3e545cf409587620eac59c40158f861f0436b86ad0016022c68b808f0e7a1f0436b86ad001608f40f283a715a22b643dc80bd002a11ac566871b1e121c4c3eb906f091e1dda047c7c30f5e2bc457c80bd1f2a2bb2046c00b0d4601c43d4808d011e2adc80a85b501220164577408f8762023a049c3a70a7902463d483a700b22b3a046c6a300e21f0c04683b1011a002c047c4ef011608f429784ef06ba0eac0328b39065e3ceca568d9c811b002c277808b156e1764361800b09de022c0468f03256102363d48af10a5e095c579408b81160ec41d58ba681172b541d38af4810f0ec41d58a5280e308748ae807080f70dac80a87af0bd2017c0978415211e50a2038c7c10d5a40542da86a3001625841d383b1156e01c43e18acf193e1f24334407180e21a8c0058961074e1f0436b83b115b2088435690150bd22b4405e9303159901c610e86a322ba002c4b0822109de0e9c0f283b115661b0c2ec8b8e80d7084c02fc05f284a001a02fc39d073602cc3fa405b8f5e0e741cd8693281d0166229807480af1ebc02b83a0809f1f0491384030d2e009a021c697244d00e61328038803f3cd41408d9e8023004406f872b1b31004613b826504fa3692007c59d2059002e0028003001601fc0098021003600444d583f325a226f40078f91127604e4090801f068e0594739821d029628c200fc07d00260204011807f298625e412181871d1a39d42df83c108463a42007c003000a002c00889ab00fe0fcc96889bd07be1f2c00d8a1f001e28c4330801f068e03cc0b2401f8cc226ac00d94c312f20b6402c811d024a24ec49489fc801f000c1f9800f068e39ca007c00307e626ac00d80bb0026008ca6189790486003c5198355013e197416c901b02c2356a007c3df0f96006c3d4807b001d004696a800b0192031c06280bb004a00840098023000600448509015245a468480d91890bca118c00f874d0fae191c056827e803f004c0128463004204fc05d80c7018a032485091892036020480f831d008605440f34011a45a002c01080030026031405d801f03fa3bb409c801125aa032406380250e9a40543eb85e12022508480d804e8023002c06280bb003e07f404192d50f5e0084040800300221c4477687090f3e1f0402894290f8605e41574051851e0a4c0b24011803e4b5400580130046000c1b082430022096436d82a08023002c00f80032a424d14001800b0042004c09c92d5019202ec01280232342406c2a58011009f118c498807080234b5400580c90176152c009901b0046009401091a10006090c00f8361018e031403e80810f86099c8c480110139010e05d80132036031c0108081203e0c74038401f801600843e08403050a007a005c0050006002c02186a325aa4a14987804f0196000c96a8051253e010439e950502de10342059323264a086414787d90fb60aa40b6884d012a1c6c30585f9144501461b9834b0e2a148c3f787cd057a024420480930c81010e0058003000a1a8c021804f0196014402ad3770081014600280030d46010c005930f009e032c31a929f29e20014001804f01964c3c317928500b6021c38e932305524d64959823911b623642258381117e23c40c2805f1761013e1ee83df1761010e351800b009e428480a87c1245a16d42f286ad00aa01040018b5b00a2451c478804307ca106c35d87530065010e021808b1a0a0e0c5d14055a142000c020846d29562b9a027c6a300160234027805506e60104a7892cb202a102c2d0832280ab1ebc0018ae716b640543e0922d2a2616d4356809700664a9404786610a5e1c74029806b29122ed43e18054812f0f7c1f290fb16aa3024330871d2911013e0468635009d024e335817d0a4a140c04b816a809f023438882cb0f5e1a8c005800315ce2d6c80a87c1245a2064a8985b50d5a014402a9147009e034443c88b907ca0284952408f80061aec5d5408d8d46002c001846d0816000c236837325a60f541ce817d050901ee0af816324fd01e61bb944280e306f40d1405d8fe241a40a6402d8a3e) (ReplayFast.packedGroup 6 0xa63e18015018a00b2000c0150176002c00990af0192031403e8025004201fc4a183a71292405401490a1029a3e442f2894f124a04f4498847308c6253400084530c8e164a014c0150016250c1d389490156251480a85b50036254c014894d024a114c01e828710f222e47d48063127a3ecc4ae4029818a1f0c016401787620eac033803301d62e7a00ac0150f821ab480a85e50b6a428400580290dae00ac00b803700b200d497d812900d500d6850800b202a17943e086d70056016435685b5006a114c04a90c30ac900de0058015214240542f287c100521b5c0158017006e00d63e086d721421ebc312873d080607fc02e805680570dac01f907d00be08cc8ae4017802a1f0401486d70d5a40542f285b52142002c01581ab08a64bec2b28899118e005c09486a300b5005e00b8a2115b246e4561402b8f821ab480a85e52142002c3d4802b16162b3c5848b1101561f2423585550f72197c5718369061e05d2014c0150f82428400586e3005200d402a836b20fa01a4095942904ba0196312813700e1015600580550d4613ba02ac015214200a401a805500b240542da86a300ca52ac037407184a221c2037cfe100d70eac0194065801600ec020845315ce4bba02cc5530aa20eac5e84055802a40542f286a3006d00d680a800b0bca428402a836b006901563e086ad202a17942da90a10016015403280950076088c01b85531982114c0339031237100de1d5803680ab002c11e90150bca04f4027809509de0d740438223065e3a3c02a8123006d01561d28262809f1f04005804e8053005480a87c100161b8c35685e5214200a4006805920fa457410e8069295601540d586811132231c93b405580162bbc589938b07ba01545714069a02a0dac2f287c10f5e2a8c664810f296e0e7a02cd01506d617948508035803a2b6a014c015202a17942da800b00b200a4a55803509de00ec01585531fc2016e01983a715f500d63d780ab127203f48664029802a40543e0800b0d5a17942da90a10f521a8c01a803b00561f2422980291132225c46382ff0cfa2b2c5788bf7246101663e086ad202a17942da800b00b2019401d802b156e016a032c0ab12721e9486692a907fe4d3202cc00b0f821ab480a85e50b6a2c8402c803b0056016e3e48c9e80b31f04027c6e321421894027403b80760eac1d88ba480772bcc1d38ad2806b021c51b83a7147500ae01d8ace802b002c00a802b006a01260ad915d046608ec83e836b0f5e40543e085e9037e193c34d80e5008e021414186e30256545c880819b033e01243eb40478f821ebc4508693288500d635180350f821b5c00a802b202a17a4005808b008e0eac02c865f006e1ab42da83b100ca07445cf805b01ae2e2a02dd3b7174a15ac52940478f821b5c35690150b6a002c0238acf1596016c56680d7091a2b2451b856b15a5016e97688b90789011e3e086d70d5a40542da800b0076035c39e86a12a0a016c3099269074e049457c8afb0cbe06242d58aec80770e9c577403580560054165800b0d46022c27780350d9600ec1d5853c80770eac9d2803787622e8201ac4ef011600d404983a7159e2504229804700e61b0c7858791121d00ae00a800b006e0dac83e803b005601a41b587c10f861b5c02f4069806e523c00a87af06d600ec83e802b001610c4371939700bd01661d88058806f00543d7800b202a1f043e185b50d5a1a8c045804100d21b5c04b87c30f821b5c04586ad0f5e00dc5688ad9017a3e5456640378f861f0436b8037011501a63d484ef00d60eac03387a90756149c16e8ae7153e0ec43028b9f174a4fc42288069006501ae02d82dd0f962b841d38ac880cf0ec45d14037806e0e9c57840378f520e9c57c8ae1006e2bca02dc9d507ba0f94564405987562eaa00bc0590446089c5688acf002e2b6202cc059044a2cf45a38017167d016655e8ac3002e2aea01fc36b003a01ac1c78173005f50a484b8a07073a033c0a6401d86d6457483e81310256019a00ac0710d46002c00a801d0f82405435686d7005e00fc02c83b10bd216d462b8c7f00b6114c5108bef14fd016600587c300b100fe00a800b007e40542f4836b15b6016e1b587af22ba41f41ac81310ffa44d4107940f073d00fe3518071002a007401783b1007d01663e086d706d61cf40378173140e50a201fc01d002a523c3518071005e1f0436b86ad0016019409b824f007e07745348077150500fea478137049e40542da87c10dae1ab40ae8f031172501c62687c10dae1f0c68b948f03f60574623846b1e1243a46c7402fa02a16d43e086d70d5a002c0178b230cbe288446088c9119a226c01f8b0d08a64d8c2b6403f8f821b5c59186ad06d61f0c58d87b908d61a341239429025e05cc1c7402fa02a16d43e086d70d5a002c017803f00b6079478188b90c6e182c9c587a90fae1cbc02c8b1280b71f0436b86ad0f5e291c1f3907d278e2aec561811d186a2ae201fcaef15f2114c02d8a20805f1f0436b86ad0016523c523897d005e1f041b5800b007d01be03d8390807f1f0c80a85b50dae1ab43d78f03271622e41e2863d0c6e148430587db0fae1044397875f00ba2c1405184ea805f002c047401d802a01c4351800b003a00fc01783b116c6320c62b936f0d8a01942e984530cfa2324465887f105e2104253828908d2)) (q (ReplayFast.packedGroup 5 0x2fec8508030804700043518023006e1324000800525aa48b430d80170072010400487c10d5a40542da800114de00ec5d48b4517ea00a45ca403b874e00ea014c7cb005100ee2a887c10d5a40542da8001190e30440928f7d0f7211ac3e583691132224c3f0887d113e198c8e885991912182c0ac8089227e12a406185211155008e00086a3006e13240008a6f202a005c54985b5007215441ab8001004500e692a8c58806f00043518009214a1322004c009006b00043519296801300240008bfb0012000435192b48063000495a402d8d72014a014c7ab09e223fc38d88a700990026004800f8d46000426d40098f821ab480a85b50d46003c0008a6f0016186c00487c3000a0b74011c7c9275e2f8200fc1fb062204f45498d2280134054351800114de003c00488e7002e186c00587c10d5a16d4537831b05ba1eb45d48b4517c20cc43068cd2801348b468b90150002005c007861b001614bc2da81fb0622002493f82571a6211ac678401ba4fe186a00bcbd5074e319a00ac015074e1ae46434015874e321c6338053191100469648bb8801f000496a84da80172fac1d38c7c80131eb46978bf508d62f52002c7ab0f5a2f1a000c00500020022002c00100160014007895f075626aa007c00100161a8c56f4001802a01f4010801300fe002c000836b002e41f43e0813b001e42843009015285200ac21c81a4801f005c01080130046457411f907d02761f04006836b018a02ec041807d010201fc3d781fd1cae01b4a6d94d9202a1b5c00887671df61c1c7cb839f062e003a00bd0a50f860046011836b0192031c0628021285218ac3e094bb0fad000600a800b0026006c062802500421ebc00080112142053480a87c10b6a1794231802d0052114c00f8fa50dae028c04f8016803f00c405d8013215e031c0538363012a3ea400f4029802a000400890150bca00b40148fb3006900a602780118002002c00a80310176004c85780c500fa008403f8029027e00440fe80a9010e061c13e8d548023005400980290002002c01880bb215e03240638083004a020401187c10156118c01b8fb320ca41cc495825f08ea00443b687670ee21c1c01c808300260094231807d09da006c24d4037802a020c0148013004a118c03e80bb0192152c27687c100161b8c0558021027e000401880c5006e467c07f81f90756286201bc015002602ec3e0800b0dc6000401890af008a010c008402d8756261a014c7c300160054014803b000200c405d8013215e032406380c5004618ac01687c10dae097c8be8010805b00c406380bb010601f404080a709de0d8c04a8fa91dd60cbc72385f31e7d) (q (ReplayFast.packedGroup 4 0x441ac83bc8013001400380090002000c007800d00161f0c78080150e2a1c9c042915d033e3bec17b4015800a000c9da801080131a8c00280030002443400540078d460024002836b000600040058015291e41f400e800704ba019402440158002001400186a3001600241b587b30f82003c003801508621a4c8384015801200141b5800704b61ecc218897a801300240024011a2ba0012007d07d0009002e2158b2d07623232004c36b000600ac83e812f005e4572002c00f000a4b540008022800b005400290a10016005407380058d460024002800b80021352002c0150a861ebc000861b0016004414a87c3000a117401c85cf245a28f480a844f0d72350c16e873906e64b2c20580610b4250f2004c6a30002135400480150f86000400b800b0072173c0028311003e006c49f801915010056000801525aa008a00bc7af2a25005600a80010d46186c00b84d5214a1f0491680390d5a28f40148c69002100a635180010012005426a87af1fc90056000801500471a8c26a40158012008c00087af0d46002c30d8017202a1f042f486db0c0a28f49f8802d0029008e01186a303f6000430d8017062213543e086db0a8628f468b829508d63c72011c6a30012000426a9015153e17a200ac0150065002601a800f0d46002400080232142) (ReplayFast.packedGroup 3 0x280010006001c4e64003874e0ec44c9800312a9001e0068001000a032405d808300fa0094010801313260ebc1d58a2712aa4b5400390a10f86152c4fa813f08c613b4092817713cd001e0028013017600041d78a270756255480d87c10192031c0629189000e100c013400780fa0204028828f052608ac4b84005800e00141b587b30012000c00086a300160044007804b002a08cc17581bf008d0056000800500061a8c004800706d6003c008804b00161ecc0b99135114a0e7ca0790148013001c00280030002003c006800b21421f0c80a80090092001c002836b073e167403c80030f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32229 : (runProg 6 (evenMask 217) (s32229,get4 s32229 0) p32229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h91 h94 h100 h109 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32229 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4603,Z811,Z811⟩,⟨(R u91 Z1585 91),Z5410,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2390 126),Z6883,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3663,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R Z4985 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1821 36),Z5634,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2619,Z7074,Z2619,Z2619⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5138,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2764,Z7384,Z2764,Z2764⟩⟩,⟨⟨(R Z649 u109 109),Z4264,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1299 28),(R Z5292 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2180,Z6759,Z2180,Z2180⟩,⟨(R u57 Z2936 57),Z7672,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R Z4675 u114 114),Z875,Z875⟩,⟨(R Z1630 u64 64),Z5538,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2434,Z6900,Z2434,Z2434⟩⟩,⟨⟨Z295,Z3718,Z295,Z295⟩,⟨(R Z1018 u92 92),(R Z5034 u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z1837 36),Z5715,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2658,Z7147,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z452 12),Z3881,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u71 Z1172 71),(R Z5172 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6095,Z2030,Z2030⟩,⟨Z2837,Z7474,Z2837,Z2837⟩⟩,⟨⟨(R Z699 u94 94),Z4302,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5342,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2222,Z6800,Z2222,Z2222⟩,⟨(R u121 Z2963 121),Z7728,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3534,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u114 114),Z4918,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z6939,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z321 71),Z3775,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,Z5066,Z1070,Z1070⟩,⟨(R Z1919 u109 109),Z5759,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2677,Z7221,Z2677,Z2677⟩⟩,⟨⟨(R Z492 u76 76),Z4127,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1212,(R Z5200 u109 109),Z1212,Z1212⟩,⟨Z2076,Z6603,Z2076,Z2076⟩,⟨Z2863,Z7520,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z733 71),Z4430,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,Z5373,Z1461,Z1461⟩,⟨Z2248,Z6832,Z2248,Z2248⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7810,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨Z970,Z4947,Z970,Z970⟩,⟨(R (R Z1761 u100 100) u114 114),Z5615,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2512 57),Z7022,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3809,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1102 u54 54),Z5102,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨(R Z2714 u114 114),Z7295,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4192,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1232,Z5237,Z1232,Z1232⟩,⟨(R Z2131 u109 109),Z6724,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2907,Z7618,Z2907,Z2907⟩⟩,⟨⟨Z774,Z4464,Z774,Z774⟩,⟨(R u62 Z1509 62),(R (R Z5391 u109 109) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2271,Z6863,Z2271,Z2271⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4631 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1591 91),Z5510,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2396 u109 109),Z6887,(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,⟨Z993,Z4989,Z993,Z993⟩,⟨(R u36 Z1825 36),(R Z5639 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2634,Z7078,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5148,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5857 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2770 u125 125),Z7404,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z654,Z4278,Z654,Z654⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨Z2187,Z6767,Z2187,Z2187⟩,⟨(R u57 Z2940 57),Z7676,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,Z4695,Z885,Z885⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5548,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2446 127),Z6909,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3733,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z5044 u114 114),Z1023,Z1023⟩,⟨(R u36 Z1843 36),(R Z5730 u109 109),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2664 u123 123),Z7159,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z465,Z4060,Z465,Z465⟩,⟨Z1182,(R Z5178 u114 114),Z1182,Z1182⟩,⟨(R u36 Z2041 36),Z6151,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2850 u63 63),Z7484,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z704 u94 94),Z4307,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1407 28),(R Z5346 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7776,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u27 27),Z4924,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1706,Z5601,Z1706,Z1706⟩,⟨Z2489,Z6955,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z326 71),Z3782,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,Z5074,Z1075,Z1075⟩,⟨(R Z1923 u109 109),Z5769,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2681,Z7259,Z2681,Z2681⟩⟩,⟨⟨(R u91 Z535 91),Z4140,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1220,Z5204,Z1220,Z1220⟩,⟨Z2080,Z6623,Z2080,Z2080⟩,⟨(R u127 Z2868 127),Z7556,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4442,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1473,Z5377,Z1473,Z1473⟩,⟨(R u12 Z2252 12),Z6837,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7823,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3617,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z974,Z4966,Z974,Z974⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z7045,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3823,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1109,Z5112,Z1109,Z1109⟩,⟨Z1969,(R Z5805 u114 114),Z1969,Z1969⟩,⟨(R (R Z2718 u100 100) u114 114),Z7306,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4212,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u57 Z1242 57),Z5243,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2160,Z6732,Z2160,Z2160⟩,⟨Z2914,Z7628,Z2914,Z2914⟩⟩,⟨⟨Z787,Z4535,Z787,Z787⟩,⟨(R u62 Z1516 62),(R Z5395 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6867,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4644 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5515 u114 114),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2405,Z6892,Z2405,Z2405⟩⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,⟨Z1002,Z5010,Z1002,Z1002⟩,⟨(R u36 Z1829 36),Z5644,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2642,Z7086,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5152,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5866,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2807 126),Z7438,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4290 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5332 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2198,Z6787,Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7706,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z892,Z4716,Z892,Z892⟩,⟨(R u1 Z1663 1),(R Z5562 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6918,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z312 7),Z3741,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1047,Z5054,Z1047,Z1047⟩,⟨Z1893,(R Z5741 u114 114),Z1893,Z1893⟩,⟨Z2668,Z7194,Z2668,Z2668⟩⟩,⟨⟨Z483,Z4084,Z483,Z483⟩,⟨Z1197,Z5185,Z1197,Z1197⟩,⟨Z2050,Z6323,Z2050,Z2050⟩,⟨Z2854,Z7508,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z713 7),Z4384,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5350,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2239 u123 123),Z6816,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7784,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),Z4938,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u36 Z1724 36),Z5606,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2498,Z6978,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z331 71),Z3787,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z5079,Z1079,Z1079⟩,⟨Z1931,(R Z5777 u114 114),Z1931,Z1931⟩,⟨(R u36 Z2685 36),Z7273,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4160 u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1224,Z5225,Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z6695,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,Z7584,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z749 71),Z4452,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1490,(R Z5382 u109 109),Z1490,Z1490⟩,⟨(R u36 Z2256 36),Z6851,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3207 126),Z7844,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3645,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z978 28),Z4975,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1808,(R Z5625 u109 109),Z1808,Z1808⟩,⟨Z2570,Z7049,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z363 71),Z3827,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,Z5118,Z1121,Z1121⟩,⟨Z1974,(R (R Z5823 u109 109) u114 114),Z1974,Z1974⟩,⟨(R Z2741 u54 54),Z7326,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z609,(R Z4232 u114 114),Z609,Z609⟩,⟨(R u121 Z1271 121),(R Z5260 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6742,Z2164,Z2164⟩,⟨Z2923,Z7654,Z2923,Z2923⟩⟩,⟨⟨Z799,Z4556,Z799,Z799⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨(R (R Z2294 u76 76) u100 100),Z6871,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4660,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1614,Z5519,Z1614,Z1614⟩,⟨(R Z2426 u63 63),Z6896,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z291,Z3712,Z291,Z291⟩,⟨Z1009,Z5019,Z1009,Z1009⟩,⟨(R u36 Z1833 36),Z5710,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2649,Z7122,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z431 65),Z3876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5157 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6030,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2821 u114 114),Z7464,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z689,Z4296,Z689,Z689⟩,⟨(R u91 Z1384 91),Z5336,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2213,Z6793,Z2213,Z2213⟩,⟨(R u121 Z2951 121),Z7718,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z4907,Z904,Z904⟩,⟨(R u65 Z1692 65),(R Z5575 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6926,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3759,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z5062,Z1054,Z1054⟩,⟨Z1898,Z5754,Z1898,Z1898⟩,⟨(R u36 Z2672 36),Z7200,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R Z487 u76 76),Z4108,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1205,Z5195,Z1205,Z1205⟩,⟨Z2064,Z6469,Z2064,Z2064⟩,⟨Z2858,Z7516,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z720 7),Z4408,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 (R Z1416 u27 27) 28),(R Z5367 u114 114),(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R u36 Z2244 36),Z6823,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3032 57),Z7801,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z952 91),Z4943,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1743,(R Z5611 u114 114),Z1743,Z1743⟩,⟨(R Z2505 u128 128),Z6990,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3803,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z5083,Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5786,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2699,Z7285,Z2699,Z2699⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4177,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1228,Z5231,Z1228,Z1228⟩,⟨(R u121 Z2117 121),Z6717,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7606,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z769 12),Z4460,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5386,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6859,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3653,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z4981,Z982,Z982⟩,⟨(R Z1816 u100 100),(R Z5629 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2584,Z7061,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z367 71),Z3831,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),Z5122,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5833 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2749,Z7371,Z2749,Z2749⟩⟩,⟨⟨Z625,Z4248,Z625,Z625⟩,⟨(R u121 Z1279 121),Z5275,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6749,Z2171,Z2171⟩,⟨(R Z2929 u128 128),Z7663,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z806 u76 76),Z4576,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5405 u114 114),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2319 u46 46),Z6875,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4612,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5412,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u126 Z2391 126),Z6884,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3665,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z988 28),Z4986,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1822 36),Z5635,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2620,Z7075,Z2620,Z2620⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5142 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2766 u125 125),Z7385,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z651 u109 109),Z4272,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1300 28),Z5296,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2183,Z6760,Z2183,Z2183⟩,⟨(R u57 Z2937 57),Z7673,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R Z4680 u114 114),Z877,Z877⟩,⟨Z1640,Z5540,Z1640,Z1640⟩,⟨(R u127 Z2435 127),Z6903,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z296,Z3719,Z296,Z296⟩,⟨(R Z1020 u92 92),(R Z5036 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z1838 36),Z5718,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2660 u123 123),Z7149,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u12 Z453 12),Z3955,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u71 Z1174 71),Z5173,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2031 36),Z6111,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2847 u63 63),Z7475,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z701 u94 94),Z4304,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5343,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2224,Z6806,Z2224,Z2224⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7769,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u114 114),Z4919,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1701 65),Z5584,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z6940,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z322 71),Z3776,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,Z5068,Z1072,Z1072⟩,⟨Z1920,(R Z5765 u109 109),Z1920,Z1920⟩,⟨(R u36 Z2678 36),Z7227,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,⟨Z1215,Z5201,Z1215,Z1215⟩,⟨(R Z2077 u100 100),Z6611,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2864,Z7533,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z736 71),Z4432,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1464,(R Z5374 u109 109),Z1464,Z1464⟩,⟨(R u12 Z2249 12),Z6833,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7813,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3611,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z971,Z4948,Z971,Z971⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5617 u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2518 57),Z7023,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3818,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5105,Z1103,Z1103⟩,⟨Z1965,Z5798,Z1965,Z1965⟩,⟨(R (R Z2715 u100 100) u114 114),Z7299,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4200,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1233,Z5240,Z1233,Z1233⟩,⟨Z2145,Z6725,Z2145,Z2145⟩,⟨Z2908,Z7619,Z2908,Z2908⟩⟩,⟨⟨(R u12 Z776 12),Z4516,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u62 Z1510 62),(R Z5392 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2274,Z6864,Z2274,Z2274⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4632 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5511,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩⟩,⟨⟨Z268,Z3675,Z268,Z268⟩,⟨Z997,Z5002,Z997,Z997⟩,⟨(R u36 Z1826 36),(R Z5640 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2635,Z7079,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5149 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5858 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2771 u125 125),Z7405,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z657,Z4280,Z657,Z657⟩,⟨(R (R Z1336 u92 92) u94 94),Z5327,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2188,Z6773,Z2188,Z2188⟩,⟨(R u57 Z2941 57),Z7677,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z4699,Z887,Z887⟩,⟨(R (R Z1656 u94 94) u128 128),Z5549,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2449 u109 109),Z6911,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 Z305 7),Z3735,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R Z5045 u114 114),Z1032,Z1032⟩,⟨(R u36 Z1844 36),(R Z5732 u114 114),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2665 u123 123),Z7160,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z472,Z4068,Z472,Z472⟩,⟨Z1191,(R Z5180 u114 114),Z1191,Z1191⟩,⟨(R u36 Z2042 36),Z6210,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2851 u63 63),Z7490,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z705,Z4308,Z705,Z705⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5347,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2233,Z6812,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7777,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z4926,Z940,Z940⟩,⟨Z1712,(R Z5602 u114 114),Z1712,Z1712⟩,⟨Z2491,Z6957,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z327 71),Z3783,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,Z5075,Z1076,Z1076⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R u36 Z2682 36),Z7265,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u91 Z538 91),Z4148,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1221,Z5206,Z1221,Z1221⟩,⟨(R Z2081 u100 100),Z6635,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2869 127),Z7562,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4446 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1484,Z5378,Z1484,Z1484⟩,⟨(R u36 Z2253 36),Z6848,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7825,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3618,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z975 28),Z4968,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1773 36),Z5621,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2550 121),Z7046,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3824,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨Z1971,Z5807,Z1971,Z1971⟩,⟨Z2719,Z7308,Z2719,Z2719⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4216,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5244,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2161 u46 46),Z6733,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2916,Z7637,Z2916,Z2916⟩⟩,⟨⟨Z788,Z4540,Z788,Z788⟩,⟨(R u62 Z1518 62),(R Z5397 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2291 u76 76),Z6868,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4652 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨Z2412,Z6893,Z2412,Z2412⟩⟩,⟨⟨Z288,Z3707,Z288,Z288⟩,⟨Z1003,(R Z5015 u114 114),Z1003,Z1003⟩,⟨(R u36 Z1830 36),Z5645,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2643,Z7089,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z427 65),Z3873,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5153,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2812 126),Z7455,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4292 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u91 Z1378 91),Z5333,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z6788,Z2207,Z2207⟩,⟨(R u57 Z2946 57),Z7707,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z4724,Z895,Z895⟩,⟨(R u1 Z1666 1),(R Z5564 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6920,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,Z5057,Z1049,Z1049⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R u36 Z2669 36),Z7196,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z484,(R Z4092 u109 109),Z484,Z484⟩,⟨Z1200,Z5188,Z1200,Z1200⟩,⟨Z2054,Z6333,Z2054,Z2054⟩,⟨Z2855,Z7510,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z714 7),(R Z4392 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1412 28),Z5363,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2241 u123 123),Z6817,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7785,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3581,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z945 91),Z4939,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u36 Z1726 36),Z5608,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2501 u128 128),Z6980,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1081,(R Z5080 u109 109),Z1081,Z1081⟩,⟨Z1937,Z5779,Z1937,Z1937⟩,⟨(R u36 Z2686 36),Z7278,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u12 Z551 12),Z4164,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1225,Z5228,Z1225,Z1225⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,Z7586,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z751 71),Z4456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5383,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6856,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨Z194,Z3647,Z194,Z194⟩,⟨(R u28 Z979 28),Z4976,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1813 u100 100),(R (R Z5626 u109 109) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2576,Z7053,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z364 71),Z3828,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),(R Z5119 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R (R Z5825 u109 109) u114 114),Z1975,Z1975⟩,⟨(R Z2743 u54 54),Z7337,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z615,Z4235,Z615,Z615⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5261,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2166,Z6743,Z2166,Z2166⟩,⟨(R Z2925 u128 128),Z7660,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z800,Z4564,Z800,Z800⟩,⟨(R Z1574 u27 27),Z5401,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2310,Z6872,Z2310,Z2310⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,Z4664,Z859,Z859⟩,⟨(R u28 Z1617 28),(R Z5534 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2427 u63 63),Z6897,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z1012,Z5026,Z1012,Z1012⟩,⟨(R u36 Z1834 36),(R Z5711 u114 114),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2651,Z7139,Z2651,Z2651⟩⟩,⟨⟨Z436,Z3877,Z436,Z436⟩,⟨(R u71 Z1167 71),Z5158,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6031,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z7468,Z2825,Z2825⟩⟩,⟨⟨Z691,Z4297,Z691,Z691⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5337,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2217,Z6794,Z2217,Z2217⟩,⟨(R u121 Z2953 121),Z7719,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z4908,Z907,Z907⟩,⟨(R u65 Z1694 65),Z5577,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),Z6932,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3760,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z5063,Z1056,Z1056⟩,⟨Z1900,(R Z5755 u114 114),Z1900,Z1900⟩,⟨(R u36 Z2674 36),Z7203,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R Z488 u76 76),Z4116,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1207,Z5197,Z1207,Z1207⟩,⟨Z2070,Z6470,Z2070,Z2070⟩,⟨(R u127 Z2859 127),Z7517,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4412,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1447,Z5369,Z1447,Z1447⟩,⟨Z2245,Z6824,Z2245,Z2245⟩,⟨Z3071,Z7804,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z958 91),(R Z4944 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R Z2506 u128 128),Z7003,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3805,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1098 u54 54),Z5084,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5789 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2701,Z7288,Z2701,Z2701⟩⟩,⟨⟨(R u12 Z555 12),Z4179,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1229,Z5232,Z1229,Z1229⟩,⟨(R u121 Z2119 121),Z6719,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7607,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z770 12),Z4461,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1499 u125 125),Z5387,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2261 12),Z6860,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3654,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,Z4982,Z983,Z983⟩,⟨Z1817,(R Z5630 u109 109),Z1817,Z1817⟩,⟨(R Z2585 u54 54),Z7062,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5123,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5835 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2757,Z7377,Z2757,Z2757⟩⟩,⟨⟨Z628,Z4258,Z628,Z628⟩,⟨(R u121 Z1280 121),Z5278,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2173,Z6756,Z2173,Z2173⟩,⟨(R Z2930 u128 128),Z7665,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z807 u76 76),Z4580,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u91 Z1580 91),(R Z5406 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2320 u46 46),Z6876,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4616,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1588 127),Z5413,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z247,Z3666,Z247,Z247⟩,⟨Z989,Z4987,Z989,Z989⟩,⟨(R u36 Z1823 36),Z5636,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2623,Z7076,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5144,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5854 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2767 u125 125),Z7386,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z652,Z4274,Z652,Z652⟩,⟨(R u28 Z1302 28),(R Z5301 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2185,Z6762,Z2185,Z2185⟩,⟨(R u57 Z2938 57),Z7674,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z879,(R Z4684 u114 114),Z879,Z879⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5543 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u127 Z2437 127),Z6905,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z297,Z3721,Z297,Z297⟩,⟨(R Z1021 u92 92),Z5037,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z1839 36),(R (R Z5726 u109 109) u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2661 u123 123),Z7153,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u12 Z456 12),Z4052,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u71 Z1175 71),Z5175,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2036 36),Z6143,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2848,Z7476,Z2848,Z2848⟩⟩,⟨⟨(R Z702 u94 94),Z4305,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1405 28),(R Z5344 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2226,Z6807,Z2226,Z2226⟩,⟨Z2965,Z7770,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u114 114),Z4921,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1703 65),Z5598,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6942,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z324 71),Z3778,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,Z5070,Z1073,Z1073⟩,⟨(R Z1921 u109 109),(R Z5766 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2679,Z7232,Z2679,Z2679⟩⟩,⟨⟨(R u12 Z500 12),Z4136,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1217,(R Z5202 u114 114),Z1217,Z1217⟩,⟨(R Z2078 u100 100),Z6614,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z2865 127),Z7552,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4440 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1471,Z5375,Z1471,Z1471⟩,⟨(R u36 Z2250 36),Z6834,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7814,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3613,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u28 Z972 28),Z4949,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1763 u114 114),Z5618,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2544 121),Z7024,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3821,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1106,Z5108,Z1106,Z1106⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨(R (R Z2716 u100 100) u114 114),Z7300,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4201,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1234,(R Z5241 u114 114),Z1234,Z1234⟩,⟨(R Z2157 u46 46),Z6726,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2910,Z7620,Z2910,Z2910⟩⟩,⟨⟨(R u12 Z777 12),(R Z4524 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u62 Z1513 62),(R Z5393 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2280,Z6865,Z2280,Z2280⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3447,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4636 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1595 127),(R Z5513 u109 109),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2402,Z6889,Z2402,Z2402⟩⟩,⟨⟨Z269,Z3677,Z269,Z269⟩,⟨Z999,(R Z5006 u114 114),Z999,Z999⟩,⟨(R u36 Z1827 36),(R Z5641 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2637,Z7083,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z421 65),Z3863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5150,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5860 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2800 126),Z7417,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z663,(R Z4284 u109 109),Z663,Z663⟩,⟨(R (R Z1337 u92 92) u94 94),Z5329,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2189,Z6785,Z2189,Z2189⟩,⟨(R u57 Z2942 57),Z7699,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,Z4700,Z888,Z888⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5552,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2454,Z6912,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z306 7),Z3738,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z5049,Z1044,Z1044⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2666,Z7168,Z2666,Z2666⟩⟩,⟨⟨Z473,Z4072,Z473,Z473⟩,⟨Z1193,(R Z5181 u114 114),Z1193,Z1193⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨Z2852,Z7495,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z707 7),Z4372,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1409 28),Z5348,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2236 u123 123),Z6813,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7782,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u27 27),(R Z4931 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1720,Z5603,Z1720,Z1720⟩,⟨Z2493,Z6965,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z329 71),Z3784,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,Z5077,Z1077,Z1077⟩,⟨Z1925,(R Z5774 u114 114),Z1925,Z1925⟩,⟨(R u36 Z2683 36),Z7266,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R Z541 u76 76),Z4152,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1222,Z5222,Z1222,Z1222⟩,⟨(R Z2082 u100 100),Z6675,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2874,Z7572,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z746 71),(R Z4448 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1485,Z5379,Z1485,Z1485⟩,⟨Z2254,Z6849,Z2254,Z2254⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7828,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3619,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z976,Z4969,Z976,Z976⟩,⟨Z1791,Z5622,Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z7047,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3825,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1115,Z5116,Z1115,Z1115⟩,⟨Z1972,Z5809,Z1972,Z1972⟩,⟨Z2735,Z7309,Z2735,Z2735⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨(R u121 Z1268 121),Z5245,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),Z6740,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2917,Z7639,Z2917,Z2917⟩⟩,⟨⟨Z794,Z4544,Z794,Z794⟩,⟨(R u62 Z1519 62),Z5398,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6869,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4655,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1611 28),Z5517,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2423,Z6894,Z2423,Z2423⟩⟩,⟨⟨Z289,Z3708,Z289,Z289⟩,⟨Z1006,Z5016,Z1006,Z1006⟩,⟨(R u36 Z1831 36),Z5648,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2645,Z7101,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5154,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z7461,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4294,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u91 Z1379 91),(R Z5334 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2210,Z6789,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7712,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z4904,Z901,Z901⟩,⟨(R u1 Z1672 1),(R Z5573 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6924,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3756,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,Z5059,Z1051,Z1051⟩,⟨Z1895,Z5748,Z1895,Z1895⟩,⟨Z2670,Z7197,Z2670,Z2670⟩⟩,⟨⟨Z485,(R Z4100 u114 114),Z485,Z485⟩,⟨Z1203,Z5190,Z1203,Z1203⟩,⟨Z2058,Z6341,Z2058,Z2058⟩,⟨(R u127 Z2856 127),Z7514,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4400 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5364,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2242,Z6818,Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z7798,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3582,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z948 91),Z4941,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1729,(R Z5609 u109 109),Z1729,Z1729⟩,⟨(R Z2503 u128 128),Z6986,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z3800,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z5081,Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z5781,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2688,Z7279,Z2688,Z2688⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4168 u114 114),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1226,(R Z5229 u114 114),Z1226,Z1226⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z7599,Z2888,Z2888⟩⟩,⟨⟨Z758,Z4457,Z758,Z758⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5384 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),Z6857,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,Z4977,Z980,Z980⟩,⟨(R Z1814 u100 100),(R Z5627 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2581 u54 54),Z7054,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3829,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),Z5120,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R (R Z5826 u109 109) u114 114),Z1976,Z1976⟩,⟨(R Z2744 u54 54),Z7347,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z620,Z4236,Z620,Z620⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5262 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2167,Z6744,Z2167,Z2167⟩,⟨(R Z2926 u128 128),Z7661,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z804,(R Z4568 u114 114),Z804,Z804⟩,⟨(R Z1577 u63 63),(R Z5403 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2316 u46 46),Z6873,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨(R u28 Z1618 28),(R Z5536 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2432,Z6898,Z2432,Z2432⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨Z1015,Z5027,Z1015,Z1015⟩,⟨(R u36 Z1835 36),Z5713,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2652,Z7145,Z2652,Z2652⟩⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,⟨(R u71 Z1169 71),Z5163,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6041,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z7469,Z2826,Z2826⟩⟩,⟨⟨Z693,Z4298,Z693,Z693⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5338,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2219,Z6795,Z2219,Z2219⟩,⟨(R u121 Z2961 121),Z7720,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u114 114),Z4914,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1695 65),Z5579,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6934,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z5064,Z1058,Z1058⟩,⟨Z1903,Z5756,Z1903,Z1903⟩,⟨Z2675,Z7204,Z2675,Z2675⟩⟩,⟨⟨(R Z489 u76 76),Z4124,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1209,Z5198,Z1209,Z1209⟩,⟨Z2071,Z6471,Z2071,Z2071⟩,⟨(R u127 Z2860 127),Z7518,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4416,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1449,Z5370,Z1449,Z1449⟩,⟨(R u12 Z2246 12),Z6827,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3092 u64 64),Z7806,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3608,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z961 91),Z4945,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5613,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2507,Z7012,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3806,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1100 u54 54),Z5085,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1951,(R Z5794 u109 109),Z1951,Z1951⟩,⟨Z2710,Z7293,Z2710,Z2710⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4180,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1230,Z5233,Z1230,Z1230⟩,⟨(R u121 Z2123 121),Z6720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7612,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z771 12),Z4462,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u62 Z1504 62),Z5388,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6861,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3656,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),(R Z4983 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1819 36),(R Z5632 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2586 u54 54),Z7063,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z369 71),Z3839,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z5124,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5841 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2758,Z7381,Z2758,Z2758⟩⟩,⟨⟨Z631,Z4260,Z631,Z631⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,⟨(R u57 Z2933 57),Z7667,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z809 u76 76),Z4584,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u127 Z1583 127),Z5408,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2386 126),Z6877,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3443,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z4628 u109 109) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1589 127),Z5415,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2394 126),Z6886,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z263,Z3670,Z263,Z263⟩,⟨(R u28 Z990 28),Z4988,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1824 36),(R Z5638 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2632,Z7077,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5146,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5855 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2769 u125 125),Z7387,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z653,Z4276,Z653,Z653⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨Z2186,Z6764,Z2186,Z2186⟩,⟨(R u57 Z2939 57),Z7675,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z4688 u114 114),Z882,Z882⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5547,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u127 Z2444 127),Z6906,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z298,Z3722,Z298,Z298⟩,⟨(R Z1022 u92 92),Z5040,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z1842 36),(R Z5727 u109 109),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2663 u123 123),Z7158,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,⟨Z1177,Z5176,Z1177,Z1177⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨(R Z2849 u63 63),Z7479,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z703 u94 94),Z4306,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5345,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2228,Z6810,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7771,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z4923,Z917,Z917⟩,⟨(R u65 Z1704 65),Z5599,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6953,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z325 71),Z3780,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,Z5071,Z1074,Z1074⟩,⟨(R Z1922 u109 109),(R Z5768 u114 114),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u36 Z2680 36),Z7242,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R Z519 u27 27),Z4138,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1219,Z5203,Z1219,Z1219⟩,⟨(R Z2079 u100 100),Z6622,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u127 Z2866 127),Z7555,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4441,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1472,(R Z5376 u114 114),Z1472,Z1472⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6835,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7817,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3615,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z973,Z4950,Z973,Z973⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5619 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2547 121),Z7038,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3822,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5111,Z1108,Z1108⟩,⟨Z1968,(R Z5802 u114 114),Z1968,Z1968⟩,⟨(R Z2717 u100 100),Z7301,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u12 Z564 12),Z4204,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1235,Z5242,Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z6731,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2911,Z7621,Z2911,Z2911⟩⟩,⟨⟨Z782,(R Z4532 u114 114),Z782,Z782⟩,⟨(R u62 Z1515 62),(R Z5394 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2289 u100 100),Z6866,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4640 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5514,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2403,Z6890,Z2403,Z2403⟩⟩,⟨⟨Z270,Z3679,Z270,Z270⟩,⟨Z1000,Z5007,Z1000,Z1000⟩,⟨(R u36 Z1828 36),Z5643,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2640,Z7084,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z422 65),Z3866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5151 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2806 126),Z7428,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z664,Z4286,Z664,Z664⟩,⟨(R Z1339 u94 94),Z5330,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2194,Z6786,Z2194,Z2194⟩,⟨(R u57 Z2943 57),Z7705,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z891,Z4704,Z891,Z891⟩,⟨Z1659,(R (R Z5560 u109 109) u114 114),Z1659,Z1659⟩,⟨Z2459,Z6917,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z309 7),Z3739,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,Z5052,Z1046,Z1046⟩,⟨Z1879,Z5736,Z1879,Z1879⟩,⟨Z2667,Z7182,Z2667,Z2667⟩⟩,⟨⟨Z476,Z4080,Z476,Z476⟩,⟨Z1195,Z5184,Z1195,Z1195⟩,⟨(R u36 Z2047 36),Z6321,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2853 127),Z7506,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4380,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5349,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2238 u123 123),Z6814,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7783,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u27 27),Z4933,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u36 Z1723 36),Z5605,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2495,Z6976,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1078,Z5078,Z1078,Z1078⟩,⟨Z1928,(R Z5776 u114 114),Z1928,Z1928⟩,⟨Z2684,Z7267,Z2684,Z2684⟩⟩,⟨⟨(R u12 Z548 12),Z4156,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1223,Z5224,Z1223,Z1223⟩,⟨Z2083,Z6694,Z2083,Z2083⟩,⟨Z2878,Z7582,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z748 71),Z4451,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1487,Z5380,Z1487,Z1487⟩,⟨(R u12 Z2255 12),Z6850,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3204 126),Z7833,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3620,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z977,(R Z4973 u114 114),Z977,Z977⟩,⟨Z1805,Z5623,Z1805,Z1805⟩,⟨(R Z2556 u114 114),Z7048,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z362 71),Z3826,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,Z5117,Z1118,Z1118⟩,⟨Z1973,Z5814,Z1973,Z1973⟩,⟨(R Z2740 u54 54),Z7314,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z602,(R Z4224 u109 109),Z602,Z602⟩,⟨(R u121 Z1270 121),Z5258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2163,Z6741,Z2163,Z2163⟩,⟨Z2920,Z7641,Z2920,Z2920⟩⟩,⟨⟨Z798,Z4548,Z798,Z798⟩,⟨(R u62 Z1520 62),Z5399,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6870,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4656,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 Z1612 28),Z5518,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2425 u63 63),Z6895,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨Z1008,Z5018,Z1008,Z1008⟩,⟨(R u36 Z1832 36),Z5650,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2646,Z7112,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5155,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6029,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z7463,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z682,Z4295,Z682,Z682⟩,⟨(R u91 Z1381 91),Z5335,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,Z6791,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7713,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z902,Z4905,Z902,Z902⟩,⟨(R u65 Z1689 65),(R Z5574 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6925,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3757,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,Z5060,Z1053,Z1053⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨Z2671,Z7198,Z2671,Z2671⟩⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,⟨Z1204,Z5194,Z1204,Z1204⟩,⟨Z2059,Z6426,Z2059,Z2059⟩,⟨Z2857,Z7515,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z719 7),Z4403,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5366,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2243,Z6821,Z2243,Z2243⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z4942,Z950,Z950⟩,⟨Z1732,Z5610,Z1732,Z1732⟩,⟨(R Z2504 u128 128),Z6988,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨Z1087,(R Z5082 u114 114),Z1087,Z1087⟩,⟨(R (R Z1948 u46 46) u54 54),Z5784,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2697,Z7280,Z2697,Z2697⟩⟩,⟨⟨(R u12 Z553 12),Z4176,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1227,Z5230,Z1227,Z1227⟩,⟨(R u121 Z2112 121),Z6716,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2897,Z7605,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z765 12),Z4458,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5385,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u36 Z2259 36),Z6858,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),Z4980,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1815 u100 100),(R Z5628 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2582 u54 54),Z7060,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),(R Z5121 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z5830 u109 109),Z1977,Z1977⟩,⟨Z2746,Z7364,Z2746,Z2746⟩⟩,⟨⟨Z621,Z4240,Z621,Z621⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5266,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2169,Z6748,Z2169,Z2169⟩,⟨(R Z2928 u128 128),Z7662,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z805 u76 76),Z4571,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5404 u114 114),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2318 u46 46),Z6874,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,Z4668,Z871,Z871⟩,⟨(R u28 Z1623 28),Z5537,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u127 Z2433 127),Z6899,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z294,Z3716,Z294,Z294⟩,⟨(R Z1017 u92 92),(R Z5031 u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z1836 36),Z5714,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2655,Z7146,Z2655,Z2655⟩⟩,⟨⟨(R u12 Z444 12),Z3879,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u71 Z1171 71),(R Z5170 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6043,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2832,Z7470,Z2832,Z2832⟩⟩,⟨⟨Z696,Z4300,Z696,Z696⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5341,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2220,Z6798,Z2220,Z2220⟩,⟨(R u121 Z2962 121),Z7721,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u114 114),(R Z4915 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1698 65),Z5581,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z6938,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,(R Z5065 u109 109),Z1067,Z1067⟩,⟨Z1909,Z5757,Z1909,Z1909⟩,⟨(R u36 Z2676 36),Z7209,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R Z490 u76 76),Z4126,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1210,Z5199,Z1210,Z1210⟩,⟨Z2072,Z6510,Z2072,Z2072⟩,⟨(R u127 Z2862 127),Z7519,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4428,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1450,Z5371,Z1450,Z1450⟩,⟨(R u36 Z2247 36),Z6831,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7808,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z966,(R Z4946 u114 114),Z966,Z966⟩,⟨(R Z1760 u100 100),Z5614,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3808,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1101 u54 54),Z5086,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1960,(R Z5796 u114 114),Z1960,Z1960⟩,⟨(R (R Z2713 u100 100) u114 114),Z7294,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4184,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1231,Z5236,Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z6723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,Z7613,Z2905,Z2905⟩⟩,⟨⟨Z773,Z4463,Z773,Z773⟩,⟨(R u62 Z1507 62),(R Z5390 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2269,Z6862,Z2269,Z2269⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3658,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z985 28),Z4984,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1820 36),Z5633,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2613,Z7068,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),Z3840,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5125,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5845,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2761,Z7383,Z2761,Z2761⟩⟩,⟨⟨(R Z647 u109 109),Z4262,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1290 28),(R Z5290 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2177,Z6758,Z2177,Z2177⟩,⟨(R u57 Z2935 57),Z7668,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z810 u76 76),Z4596,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u91 Z1584 91),Z5409,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2388 126),Z6879,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32229 ok32229)
