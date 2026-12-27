import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34552 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618414134) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 864785693569187884) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 136353133035596) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 7674539163777948139528) (lf 16711999717) (lf 16711999717))) (node (node (lf 756683911430455428) (lf 1008923970718318603) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 8412724202890844700724) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 139654620758136) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147479) (lf 5903633720499123699724) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 9150404801462079504412) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 9371981917422762115126) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 1130514567077117972) (lf 5704933395) (lf 5704933395)) (node (lf 3211569) (lf 6493992586751244533782) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 7084387486198430908456) (lf 1269787) (lf 1269787)) (node (lf 12282282134) (lf 123158187999296) (lf 12282282134) (lf 12282282134)) (node (lf 794701) (lf 138000520953904) (lf 794701) (lf 794701)) (node (lf 3473785) (lf 999890383050096678) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204359) (lf 1144014369970962486) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 9150666019036560490540) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 125358553464916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 7453223270889304653832) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 17046757502) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121808009) (lf 7896044233139708969014) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062963875027697860) (lf 9150666050922397696102) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3187075) (lf 720652910354235404) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 8412634117704157593628) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 12482838586) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098997070629994644) (lf 1130491477735243802) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178821) (lf 909809593067487254) (lf 3178821) (lf 3178821))) (node (node (lf 2214830107) (lf 11274879016) (lf 2214830107) (lf 2214830107)) (node (lf 991285) (lf 1080969471202246720) (lf 991285) (lf 991285)) (node (lf 1008928926440472734) (lf 1130514570432561222) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 810740300963545128) (lf 936857579513495614) (lf 810740300963545128) (lf 810740300963545128)))) (node (node (node (lf 2483134469) (lf 1026926277217255488) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 8412580087702768582708) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151171) (lf 1035944469642133588) (lf 118211393151171) (lf 118211393151171)) (node (lf 13503521123394619293742) (lf 7674638242969750470664) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 1187979) (lf 139647037456490) (lf 1187979) (lf 1187979)) (node (lf 837764100167843978) (lf 9371810780636921724982) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 137997836599304) (lf 14027448523) (lf 14027448523)) (node (lf 3293453) (lf 693635710636474388) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248516) (lf 131951865233436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827497320592) (lf 9371954898024021098554) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999917878962176150) (lf 137999447212064) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3342667) (lf 7231844337501482516506) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 1080980466318344264) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062240) (lf 6272523563778688778248) (lf 123709958062240) (lf 123709958062240)) (lf 92368305733672))) (node (node (node (lf 319495) (lf 9060565064) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 9371864822732938641460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 126458870415456) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 8191327221019652587528) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 7084360458003596869660) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 117659958689846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 137998105034764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260709) (lf 7674728321559367811092) (lf 3260709) (lf 3260709))) (node (node (lf 2214780937) (lf 7822230227550390878248) (lf 2214780937) (lf 2214780937)) (node (lf 99517816152213) (lf 1116998268757803072) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1130500274633703462) (lf 5973385289) (lf 5973385289)) (node (lf 3539301) (lf 7674728328156437577760) (lf 3539301) (lf 3539301))) (node (node (lf 6509830173) (lf 7822230229749414133804) (lf 6509830173) (lf 6509830173)) (node (lf 1581232) (lf 139646433312840) (lf 1581232) (lf 1581232)) (node (lf 195719848296484) (lf 7674512142180183867400) (lf 195719848296484) (lf 195719848296484)) (lf 864790093830291508)))) (node (node (node (node (lf 155659) (lf 12214919222) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 11543314476) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999657) (lf 720650711330979848) (lf 16711999657) (lf 16711999657))) (node (node (lf 106507) (lf 1117010364392734806) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 8855464075059188760628) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 9371972933313251541088) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 675616914080448524) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 9371783744745506291740) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9372026953419035902006) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130491477466808342) (lf 14430134467) (lf 14430134467)) (node (lf 3473717) (lf 7231871356900223533078) (lf 3473717) (lf 3473717))) (node (node (lf 10404224882845128286218) (lf 7527136365566029725736) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 450613) (lf 131954281152576) (lf 450613) (lf 450613)) (node (lf 630813) (lf 1130522265537675312) (lf 630813) (lf 630813)) (node (lf 3416479) (lf 7969786166841337839658) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 864793387331960843) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 8264961099116549947444) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 136353669906516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676941) (lf 747672309095251976) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 123154631311456) (lf 112711552835717) (lf 112711552835717)) (node (lf 792726454291169416) (lf 837769593363054646) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027648652) (lf 1144046255204073578) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3318163) (lf 7969759128750899150860) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 9371864809538799108124) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 918836585679126586) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 1130500273828397082) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211591) (lf 7305793441184017317910) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 1116985074618269736) (lf 88521223397525) (lf 88521223397525)) (node (lf 991273) (lf 9372026958916594040896) (lf 991273) (lf 991273)) (node (lf 1144036915261587614) (lf 1130517869235929162) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 864783496492089384) (lf 999917870841004094) (lf 864783496492089384) (lf 864783496492089384)))) (node (node (node (lf 10000343173) (lf 1116998269764829248) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 9150449850652492824628) (lf 125905692565637) (lf 125905692565637)) (node (lf 963883583311200390) (lf 1117009263874359380) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 936823494652968968) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1144046256076603504) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 1116992771199664182) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130517864806744072) (lf 14966972619) (lf 14966972619)) (node (lf 3260687) (lf 6493974571253223391252) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 8855446047466539712540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 9150620990736868098106) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1130517866417356832) (lf 53332287348821) (lf 53332287348821)) (node (lf 3342673) (lf 7674728324857902694426) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 131952670539816) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705567) (lf 1008923970718318664) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913040483) (lf 7305541231908302716936) (lf 6913040483) (lf 6913040483)) (lf 1116985075893731368))) (node (node (node (lf 1368199) (lf 954875280248963148) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 8486457135990288580660) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101460469257547055112) (lf 139653010145376) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 8264952078723155656732) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 126456051843126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 1130517865075179532) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227943) (lf 5903651740395191353366) (lf 3227943) (lf 3227943))) (node (node (lf 5972877321) (lf 8486313014205142695976) (lf 5972877321) (lf 5972877321)) (node (lf 134152566636692) (lf 8855355995265201438784) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120967257) (lf 1130514568285077542) (lf 8120967257) (lf 8120967257)) (node (lf 3260783) (lf 747687702258040868) (lf 3260783) (lf 3260783))) (node (node (lf 106113677910173) (lf 810742498040643628) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 8265096220299510841420) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 6124994647185017716744) (lf 15906676901) (lf 15906676901)) (lf 12080701492)))) (node (node (node (node (lf 548883) (lf 1035927978913873974) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 117659287601196) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081577) (lf 7674566185375712411656) (lf 16712081577) (lf 16712081577))) (node (node (lf 1155211) (lf 15435874315) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 9150620987438333214772) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 1117015860944126048) (lf 130306155323595) (lf 130306155323595)) (node (lf 2089211) (lf 6125012663782550487052) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 9371810766343270563868) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 7896071256936496496698) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544182333624451366932) (lf 1130500273559961622) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3359035) (lf 8191102048734865047574) (lf 3359035) (lf 3359035))) (node (node (lf 6862900449933387776138) (lf 8265006128515753967656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 450601) (lf 9150593972437638709312) (lf 450601) (lf 450601)) (node (lf 12913153249393488019486) (lf 138002265882686) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 819740903148535836) (lf 7674737340853250474026) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1597603) (lf 1035930178205564986) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 9371765743541136310324) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 1008922871877861460) (lf 1630279) (lf 1630279)) (node (lf 7584178279) (lf 7674593206973476683784) (lf 7584178279) (lf 7584178279))) (node (node (lf 7527046280383705464964) (lf 1117018060974129252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 864791188845625398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1130484879457419272) (lf 6376005711) (lf 6376005711)) (node (lf 3178761) (lf 6124994653782087483412) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 954848890023739420) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 9371900854828492554298) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1130514567479771162) (lf 119311441748119) (lf 119311441748119)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663))) (node (node (lf 720662262378037388) (lf 8412634124301227360296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629402) (lf 1008918473160097864) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 1130525566220091472) (lf 53332690018385) (lf 53332690018385)) (node (lf 954855489039663144) (lf 8191327254005001420868) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 11074117765) (lf 1144019867797536832) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 1008905279020531764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 126458199326806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177905) (lf 7453367386077380771848) (lf 16175177905) (lf 16175177905))) (node (node (lf 1302663) (lf 7527028272577902870556) (lf 1302663) (lf 1302663)) (node (lf 1351106279510409228) (lf 8412634131997808754742) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843434569) (lf 1130484879725854732) (lf 62127843434569) (lf 62127843434569)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 7527046293573482151976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170899) (lf 1144016568390074426) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1130496975964553252) (lf 6510288983) (lf 6510288983)) (node (lf 3277151) (lf 6272640670563140157472) (lf 3277151) (lf 3277151))) (node (node (lf 10805829787) (lf 8855446054063609479208) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 16643981384) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 5682263782215928414216) (lf 15369789603) (lf 15369789603)) (lf 864785695515344940))) (node (node (node (lf 2751602697) (lf 14228217940) (lf 2751602697) (lf 2751602697)) (node (lf 127005875298467) (lf 117659824472116) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 131956831289446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 666609714825691148) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 9150395794262824747036) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 1130491477332590612) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162411) (lf 720658407912374294) (lf 3162411) (lf 3162411))) (node (node (lf 172041) (lf 9371756729744811786280) (lf 172041) (lf 172041)) (node (lf 3691307031) (lf 8265096213702441074752) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930391) (lf 1130500274902138922) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457393) (lf 7674638258362913259556) (lf 3457393) (lf 3457393))) (node (node (lf 123705863938193) (lf 100067101294636) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455)) (lf 98965107064884)))) (node (node (node (node (lf 1138821) (lf 1080963975187660854) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 117661971955796) (lf 117111747289283) (lf 117111747289283)) (node (lf 136354878750888) (lf 6272631650169745866760) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1155085) (lf 1138794) (lf 1155085) (lf 1155085)) (node (lf 11342766245) (lf 9372026952319524274228) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 1117018059967381604) (lf 130306155323589) (lf 130306155323589)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 1008892084880998428) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 864793390150582330) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098997070630109380) (lf 1130514567211335702) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3309887) (lf 8191120063133374562326) (lf 3309887) (lf 3309887))) (node (node (lf 837756402512576650) (lf 9150449844055423057960) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532533) (lf 1035933474525855808) (lf 532533) (lf 532533)) (node (lf 123710025162959) (lf 1130512371275055172) (lf 123710025162959) (lf 123710025162959)) (node (lf 1008892087766876188) (lf 7674737344151785357360) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1409359877) (lf 105562176553024) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 7527136372163099492404) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1026937270387376212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523751527) (lf 7305676339897124077576) (lf 8523751527) (lf 8523751527))) (node (node (lf 647185) (lf 1144040757645852683) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 8412580088802280210486) (lf 102816082665643) (lf 102816082665643)) (node (lf 647243) (lf 1130493675550572552) (lf 647243) (lf 647243)) (node (lf 3178765) (lf 7969669061156398088212) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 123155772080156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607889) (lf 126456320278586) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 1130493677161185312) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195211) (lf 6125039693076896153626) (lf 3195211) (lf 3195211))) (node (node (lf 87971467526284) (lf 116559507521576) (lf 87971467526284) (lf 87971467526284)) (node (lf 1126002723126591642) (lf 963886874261880904) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179297) (lf 5682227753418909384712) (lf 123710025179297) (lf 123710025179297)) (node (lf 1008898684568207400) (lf 8191327260602071187536) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 13221798021) (lf 1105992) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8265060178308352278580) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 139652339056726) (lf 48933703852103) (lf 48933703852103)) (node (lf 974899) (lf 7969885227341442498568) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 8412471988117571960860) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 9371864823832450269238) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1130493675819008012) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293467) (lf 7231862348601457147924) (lf 3293467) (lf 3293467))) (node (node (lf 7896026205551422750854) (lf 9150359772062875484200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 12885491776) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1130514568150859812) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391845) (lf 7969786161343779700768) (lf 3391845) (lf 3391845))) (node (node (lf 14966579355) (lf 9150666016837537234984) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 126450951569480) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 6493920521460625080328) (lf 1876069) (lf 1876069)) (lf 1080958477897957420))) (node (node (node (lf 79791760605864921497911300) (lf 1080980467862077524) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 12080463924) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 7674512144379207122956) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 7527091322972686172188) (lf 11879456909) (lf 11879456909)) (node (lf 385067) (lf 1026920777712959542) (lf 385067) (lf 385067)) (node (lf 1080978823360118928) (lf 1130500273425743892) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326251) (lf 7969714098252183502870) (lf 3326251) (lf 3326251))) (node (node (lf 5972959241) (lf 100066832859176) (lf 5972959241) (lf 5972959241)) (node (lf 100617327796375) (lf 9150539929242110165056) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221012) (lf 1130514568553513002) (lf 136354006221012) (lf 136354006221012)) (node (lf 3359091) (lf 765703200279183398) (lf 3359091) (lf 3359091))) (node (node (lf 1008894837821505680) (lf 837764095804915756) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 15503777959) (lf 7969669054559328321544) (lf 15503777959) (lf 15503777959)) (lf 1144013270459334708))))) (node (node (node (node (node (lf 155653) (lf 918834388602028086) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 139651667968076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023721) (lf 6125039683181291503624) (lf 15504023721) (lf 15504023721))) (node (node (lf 92368171745412) (lf 1035945571099918422) (lf 92368171745412) (lf 92368171745412)) (node (lf 2751782949) (lf 8855446060660679245876) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1026943867457142880) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 6051207673089068548108) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 9371765730346996776988) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1116992771199942710) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1130517865612050452) (lf 14430150867) (lf 14430150867)) (node (lf 3244337) (lf 738672806421889046) (lf 3244337) (lf 3244337))) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617260679318) (lf 125357211287616) (lf 100617260679318) (lf 100617260679318)) (node (lf 794653) (lf 1130512369932877872) (lf 794653) (lf 794653)) (node (lf 3506553) (lf 7305793449980110340134) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335431) (lf 1144014369366392843) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 7084369478396991160372) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 126458065109076) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 7674584199774221926408) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552868493) (lf 17046790270) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653541) (lf 102266795671606) (lf 11879653541) (lf 11879653541)) (node (lf 936861435992506508) (lf 9372026979807314968678) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139))) (node (node (lf 3557007381) (lf 918820093004709916) (lf 3557007381) (lf 3557007381)) (node (lf 132503030849705) (lf 1144016568389795898) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 3227973) (lf 936831191234363414) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 1008898681950765096) (lf 15944730714125) (lf 15944730714125)) (node (lf 532521) (lf 1116998268758081600) (lf 532521) (lf 532521)) (node (lf 1144037465621446814) (lf 1130517868967493702) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 810740301231980584) (lf 972886377069330494) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 4630618117) (lf 1026926277485690944) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130181) (lf 8486367063997741006900) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007486173379) (lf 8855473099850629562452) (lf 127007486173379) (lf 127007486173379)) (node (lf 13503584177088205799470) (lf 882780298319216648) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 1187975) (lf 139647305891946) (lf 1187975) (lf 1187975)) (node (lf 837765199679471754) (lf 918834384642572342) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448519) (lf 1130511267736879112) (lf 14027448519) (lf 14027448519)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 5838659603) (lf 136349911810076) (lf 5838659603) (lf 5838659603)) (node (lf 8855301943827497287824) (lf 9371972912422530613306) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 972895731106496662) (lf 1130511269347491872) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178833) (lf 7305631313796454940698) (lf 3178833) (lf 3178833))) (node (node (lf 6375612447) (lf 123156577386536) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 1117009263874179144) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709957996704) (lf 6493884492663606050824) (lf 123709957996704) (lf 123709957996704)) (lf 1080956278606266408))) (node (node (node (lf 581639) (lf 9329000520) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 116560312827956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 15033253984) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 5534689831825006821388) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 7527082315773431414812) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 9371909859828724056118) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 1130511268005314572) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326245) (lf 7674737328758622568468) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 98967321215016) (lf 270359) (lf 270359)) (node (lf 134152566751396) (lf 1144019866924679232) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120901717) (lf 137999849865254) (lf 8120901717) (lf 8120901717)) (node (lf 3441003) (lf 7969885240535582031904) (lf 3441003) (lf 3441003))) (node (node (lf 53328528777233) (lf 98967589650476) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581216) (lf 1117024657037197384) (lf 1581216) (lf 1581216)) (node (lf 15369789637) (lf 7969660047360073564168) (lf 15369789637) (lf 15369789637)) (lf 98965106786356)))) (node (node (node (node (lf 286731) (lf 12214951990) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081637) (lf 7231844327605877866504) (lf 16712081637) (lf 16712081637))) (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 9150611980239078457396) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 8855473106447699329120) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 7231799293808627335180) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 105563585773596) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 9372062982216054931510) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1130493676490096662) (lf 14430134419) (lf 14430134419)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869))) (node (node (lf 10404224882845061103626) (lf 7822284270745919422504) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120623157) (lf 136352327729216) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 882798990016888874) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 12483354682) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 8412535051706494795828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 139652204838996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 1117015861950873696) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 8855274924974350483510) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1144050653250650218) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 9371864826031473524794) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 137999044558874) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227975) (lf 7453367393773962166294) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 7822338313941447966760) (lf 88521223397517) (lf 88521223397517)) (node (lf 11511308769138041061416) (lf 9372062987713613070400) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1843297) (lf 1130522267282505802) (lf 1843297) (lf 1843297)) (node (lf 92368037019688) (lf 7674737355146901635140) (lf 92368037019688) (lf 92368037019688)))) (node (node (node (lf 11074084997) (lf 1116998270033264704) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 9371810779537410097204) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 1144030862041235540) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7583965233) (lf 972852292208803848) (lf 7583965233) (lf 7583965233))) (node (node (lf 1302667) (lf 1144050654123114616) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1144014369366540342) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1130522262853320712) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 720657308400746516) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488019) (lf 9150593952646429409308) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 9371981919621785370682) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 1130522264463933472) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473749) (lf 7674737332057157451802) (lf 3473749) (lf 3473749))) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 1117010363385823304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 7453115184498247565320) (lf 7181475939) (lf 7181475939)) (lf 1144006673658003496))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 8855392017465150701620) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 15301689444) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 12214681654) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1130525561656688652) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260711) (lf 693636810148102166) (lf 3260711) (lf 3260711))) (node (node (lf 729111) (lf 810740299017388072) (lf 729111) (lf 729111)) (node (lf 1499191) (lf 9150503900445091135552) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1130517866820010022) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 7453232293481722200100) (lf 3285391) (lf 3285391))) (node (node (lf 123705863954589) (lf 9371756731943835041836) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 8412670172889455689804) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 6272568599774962565128) (lf 15369543845) (lf 15369543845)) (lf 12080734260)))) (node (node (node (node (lf 548899) (lf 1035927979182309430) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 123156845821996) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 9371981929517390020684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549855972) (lf 7969714090555602108424) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1269899) (lf 15436177510) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 9371981916323250487348) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 9150666047623862812768) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056379) (lf 6272586616372495335436) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 918820090991411228) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 105565599039546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 137998776123414) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162431) (lf 6494019608349008805910) (lf 3162431) (lf 3162431))) (node (node (lf 711654513434574986) (lf 8412580081105698816040) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120623145) (lf 9371954901322555981888) (lf 8120623145) (lf 8120623145)) (node (lf 12913288357932668928030) (lf 138002668585022) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 864776899422322716) (lf 7969930282029413957674) (lf 864776899422322716) (lf 864776899422322716)))) (node (node (node (lf 7158066364012550996100) (lf 102261695397895) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 8855446078252865290324) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523751531) (lf 6494019600652427411464) (lf 8523751531) (lf 8523751531))) (node (node (lf 7527046286980976582794) (lf 1117018061242564708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 7822284278442500816950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 663631) (lf 1130485978969063432) (lf 663631) (lf 663631)) (node (lf 3227913) (lf 675621312126959636) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 8855392004271011168284) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751733905) (lf 117660227125306) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110881991) (lf 1130517866014703642) (lf 122610110881991) (lf 122610110881991)) (node (lf 3408201) (lf 7969885235038023893014) (lf 3408201) (lf 3408201))) (node (node (lf 87971467575444) (lf 918826690074476584) (lf 87971467575444) (lf 87971467575444)) (node (lf 137451504287914) (lf 112157300195400) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332689952801) (lf 1130525566756962392) (lf 53332689952801) (lf 53332689952801)) (node (lf 954855489308098600) (lf 7969930297422576746566) (lf 954855489308098600) (lf 954855489308098600)))) (node (node (node (lf 13221601413) (lf 112159514787912) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 1144013269854912564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 14362165334) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057660081) (lf 7674728314962298044424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 7822176177757792567324) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 918834386655871030) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 1130485979237498892) (lf 53331750395977) (lf 53331750395977)) (node (lf 3490073) (lf 6125057704176870785044) (lf 3490073) (lf 3490073))) (node (node (lf 963857191810515078) (lf 94569274638376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550856883) (lf 9372026955618059157562) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 1130500274499485732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 792721499508572192) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 9150593959243499175976) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 17046683720) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363)) (lf 954857688331354156))) (node (node (node (lf 4899086345) (lf 1008922873824018516) (lf 4899086345) (lf 4899086345)) (node (lf 127005875364007) (lf 123157382692916) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094859710474) (lf 136354877866086) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1126034062429536434) (lf 7231790286609372577804) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 5436219409) (lf 9371756723147742019612) (lf 5436219409) (lf 5436219409)) (node (lf 401455) (lf 1008906379203444790) (lf 401455) (lf 401455)) (node (lf 132506252353681) (lf 1130493676355878932) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195179) (lf 7231844335302459260950) (lf 3195179) (lf 3195179))) (node (node (lf 5972860937) (lf 7084369471799921393704) (lf 5972860937) (lf 5972860937)) (node (lf 34638307680295) (lf 8412670166292385923136) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 138000118300714) (lf 136904298930389) (lf 136904298930389)) (node (lf 3482023) (lf 7969786163542802956324) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 819749697295401004) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 6912794663) (lf 7305586267904576503816) (lf 6912794663) (lf 6912794663)) (lf 1080962875944468532)))) (node (node (node (node (lf 1204357) (lf 1080963975456096310) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 139649520484396) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 8265105231896812109908) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355549855912) (lf 6493992579054663139336) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 80999653353768227677749252) (lf 16107266160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 9372062981116543303732) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 1144039658134257764) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523604031) (lf 6125039685380314759180) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161207443) (lf 7822338307344378200092) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 9150449853951027707962) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070630109332) (lf 1130517865746268182) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3350935) (lf 792716001950433302) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 9371810772940340330536) (lf 1286173) (lf 1286173)) (node (lf 8120705077) (lf 8855473088855513284672) (lf 8120705077) (lf 8120705077)) (node (lf 140202833862871) (lf 1130517868833275972) (lf 140202833862871) (lf 140202833862871)) (node (lf 85771235967004) (lf 891820483057057854) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 2483101701) (lf 105557948629003) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 7822284277342989189172) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 8855464092651374805076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523702375) (lf 7674611221371986198536) (lf 8523702375) (lf 8523702375))) (node (node (lf 385035) (lf 1144040758518464614) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 8486367065097252634678) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 3195149) (lf 6051225691885624573972) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 125354795368476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7084346957107568115856) (lf 12483117114) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 118211661586583) (lf 1130494776672829472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244363) (lf 6272613645666841002010) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 8265096200508301541416) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 14227767368) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 5903588682303826657288) (lf 123710025113761) (lf 123710025113761)) (lf 1026913083077722152))) (node (node (node (lf 1105927) (lf 123154362794056) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 8412634130898297126964) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 9150593984532266614870) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 7674755336560062316552) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 9150341751067296202780) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 116560447045686) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843385361) (lf 1130494775330652172) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326235) (lf 7674584206371291693076) (lf 3326235) (lf 3326235))) (node (node (lf 2214780949) (lf 6715425583125804515368) (lf 2214780949) (lf 2214780949)) (node (lf 1482805) (lf 1008911876090298432) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1130517866685792292) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424613) (lf 936836688792502304) (lf 3424613) (lf 3424613))) (node (node (lf 14966579351) (lf 9372026945722454507560) (lf 14966579351) (lf 14966579351)) (node (lf 4362477601) (lf 1080990361923141704) (lf 4362477601) (lf 4362477601)) (node (lf 195719848542276) (lf 666607515802435592) (lf 195719848542276) (lf 195719848542276)) (lf 819754097288069172))) (node (node (node (lf 92918464454789) (lf 1117009264881107028) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707362447494) (lf 131953475846196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 927853687049044106) (lf 17046683754) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 7969660049559096819724) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 7822239228152575868956) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 9371972910223507357750) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 137998641905684) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3440941) (lf 8191075027137100775446) (lf 3440941) (lf 3440941))) (node (node (lf 729121) (lf 819747498272145448) (lf 729121) (lf 729121)) (node (lf 12282380454) (lf 9371900858127027437632) (lf 12282380454) (lf 12282380454)) (node (lf 136354476007638) (lf 1130517867088445482) (lf 136354476007638) (lf 136354476007638)) (node (lf 3252619) (lf 891803990382592038) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079196) (lf 9371783753541599313964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 8191029983444245594120) (lf 127008828350631) (lf 127008828350631)) (lf 864791193073483830))))) (node (node (node (node (node (lf 286725) (lf 954863185621057590) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 9371810775139363586092) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 6272613635771236352008) (lf 16712081639) (lf 16712081639))) (node (node (lf 92368641532038) (lf 1035945568885194763) (lf 92368641532038) (lf 92368641532038)) (node (lf 22542605918217) (lf 9150593965840568942644) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 8855464099248444571744) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 6272568601973985820684) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 7084387479601361141788) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1144014369366818870) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1130525562193559572) (lf 14295916739) (lf 14295916739)) (node (lf 3309873) (lf 7674584207470803320854) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 837761896781660200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362526773) (lf 126456722931776) (lf 4362526773) (lf 4362526773)) (node (lf 696397) (lf 1130514568956166192) (lf 696397) (lf 696397)) (node (lf 3187075) (lf 7674728331454972461094) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 1144014370239397942) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 7527091336166825705524) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 14227947604) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 6272640657369000624136) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293049477) (lf 1026943869403299936) (lf 95118293049477) (lf 95118293049477)) (node (lf 11342749833) (lf 8412553067204515938358) (lf 11342749833) (lf 11342749833)) (node (lf 1062963875027697804) (lf 9372063008604333998182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 5704491029) (lf 8855355975473992138780) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607919) (lf 112162668904506) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 1130494776270176282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3342661) (lf 972859988790198294) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 1026913080728682536) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705065) (lf 1144019866924957760) (lf 8120705065) (lf 8120705065)) (node (lf 1144037465621381278) (lf 1130522267014070342) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 819747500218302504) (lf 972888576092618814) (lf 819747500218302504) (lf 819747500218302504)))) (node (node (node (lf 4630814725) (lf 105562176831552) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 864790091615698996) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 9371981933915436531796) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503584177087937364014) (lf 891787497708175368) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 1302673) (lf 1117024658043895920) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 963870381587365942) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1130512367248523272) (lf 14966989007) (lf 14966989007)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 5838725143) (lf 139648446742556) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827363070096) (lf 1035930175990972474) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 999917328870719638) (lf 1130512368859136032) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211601) (lf 8191102050933888303130) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 1144030862041055304) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976446263456) (lf 630578718783406088) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1080956278874701864))) (node (node (node (lf 1122439) (lf 131950455947336) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 8265096207105371308084) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852041) (lf 131956428636256) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 5682263784414951669772) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 7822230220953321111580) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 123157516910646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 1130512367516958732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162407) (lf 7674755343157132083220) (lf 3162407) (lf 3162407))) (node (node (lf 5972959255) (lf 8264952085320225423400) (lf 5972959255) (lf 5972959255)) (node (lf 134152566751380) (lf 112163071557696) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769417) (lf 1130511269750145062) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162479) (lf 6272640672762163413028) (lf 3162479) (lf 3162479))) (node (node (lf 53330676293661) (lf 8264952087519248678956) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953452704) (lf 1144046255204073544) (lf 12953452704) (lf 12953452704)) (node (lf 15369789605) (lf 5903633718300100444168) (lf 15369789605) (lf 15369789605)) (lf 918833289358835764)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 9371954907919625748556) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175112361) (lf 7305631303900850290696) (lf 16175112361) (lf 16175112361))) (node (node (lf 352267) (lf 15033524320) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 9371972909123995729972) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 9371981940512506298464) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 7453160222693544607756) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 8412580074508629049372) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 864793387868880954) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 3227961) (lf 7674593214670058078230) (lf 3227961) (lf 3227961))) (node (node (lf 102815008792731) (lf 7896071247040891846696) (lf 102815008792731) (lf 102815008792731)) (node (lf 532535) (lf 139650862661696) (lf 532535) (lf 532535)) (node (lf 69825498701911) (lf 138001863180350) (lf 69825498701911) (lf 69825498701911)) (node (lf 100064618266635) (lf 972870983906476074) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 819754095341912116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 8412724220483030745172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906480301) (lf 7305658325498614562824) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 1035953267681312868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 9150422830154240180278) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 9372063014101892137072) (lf 5436465227) (lf 5436465227)) (node (lf 3482023) (lf 5682272796012252938260) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 116560715481146) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215052822) (lf 1130511268944838682) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260743) (lf 7674728322658879438870) (lf 3260743) (lf 3260743))) (node (node (lf 86322065875085) (lf 112161460944936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 954875276826345544) (lf 1531963) (lf 1531963)) (node (lf 6510338129) (lf 1130525565817438282) (lf 6510338129) (lf 6510338129)) (node (lf 92363808899083) (lf 7969885260326791331908) (lf 92363808899083) (lf 92363808899083)))) (node (node (node (lf 13221568645) (lf 1144019867529101376) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 963869282075738164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 9150666041026793046100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 202317723467824) (lf 999873890375680008) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433739) (lf 6641584557038233780252) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 7822338321638029361206) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480378728646) (lf 1130525561388253192) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3326223) (lf 7231844334202947633172) (lf 3326223) (lf 3326223))) (node (node (lf 118209782145171) (lf 9371954881531346681884) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 1080966172667363386) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1130525562998865952) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490133) (lf 6125057710773940551712) (lf 3490133) (lf 3490133))) (node (node (lf 6375596055) (lf 139649252048936) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608856825886) (lf 15033172040) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779)) (lf 819749699241558060))) (node (node (node (lf 1122313) (lf 1026932874555457612) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 9150539922645040398388) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829040083011) (lf 136354743648356) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 8486313007608072929308) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 1130485979774369812) (lf 132506252353741) (lf 132506252353741)) (node (lf 3309863) (lf 8191048005539336503318) (lf 3309863) (lf 3309863))) (node (node (lf 2214764553) (lf 8855247895680004816936) (lf 2214764553) (lf 2214764553)) (node (lf 4228309031) (lf 9371864829330008408128) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509781) (lf 1130522264866586662) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309935) (lf 7674593222366639472676) (lf 3309935) (lf 3309935))) (node (node (lf 123708011454623) (lf 6863008545114027376684) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 954875278302806092) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 6493929528659879837704) (lf 130307497435301) (lf 130307497435301)) (lf 1026919680415924276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618692662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1117004865827848268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664420122792) (lf 8191075019440519381000) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1400971) (lf 868359) (lf 1400971) (lf 1400971)) (node (lf 97318121824421) (lf 1144013269855191092) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871749) (lf 9372026976508780085344) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056429) (lf 693631312589963276) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 954848888547246108) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 8412580091001303466042) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 1130511268676403222) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244351) (lf 765694404186161174) (lf 3244351) (lf 3244351))) (node (node (lf 837756402579759242) (lf 8486367057400671240232) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 991287) (lf 9150611986836148224064) (lf 991287) (lf 991287)) (node (lf 105785658228184424395685918) (lf 138003205521470) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 85770967253020) (lf 972874282441359408) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1089541) (lf 102263910383674) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 837768493851426868) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687883331) (lf 9150593983432754987092) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584178255) (lf 765686707604766728) (lf 7584178255) (lf 7584178255))) (node (node (lf 7527046286980775231620) (lf 1080990363466727526) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 7896071254737473241142) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449))) (node (node (lf 117110136348821) (lf 9150539909450900865052) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607913) (lf 9371909862027747311674) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881943) (lf 1130522264061280282) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490121) (lf 7674755344256643710998) (lf 3490121) (lf 3490121))) (node (node (lf 87971467575436) (lf 8855355982071061905448) (lf 87971467575436) (lf 87971467575436)) (node (lf 137451504287898) (lf 1080976068271767624) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (node (lf 963862688294420520) (lf 7969930299621600002122) (lf 963862688294420520) (lf 963862688294420520)))) (node (node (node (lf 11074183301) (lf 116557292929096) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 7822338320538517733428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 131955757547606) (lf 48933166964805) (lf 48933166964805)) (node (lf 16174948529) (lf 7969876220142187741192) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695879) (lf 92369446043676) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8855355989767643299894) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 1130488178260787212) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195163) (lf 6272631656766815633428) (lf 3195163) (lf 3195163))) (node (node (lf 963870385950048390) (lf 8264916056523206393896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282388643) (lf 9372062984415078187066) (lf 12282388643) (lf 12282388643)) (node (lf 5973401673) (lf 137999715647524) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 7231916398394055458848) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 9150611973642008690728) (lf 14966595743) (lf 14966595743)) (node (lf 4362592305) (lf 1117015860944044104) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 6124985639985762959368) (lf 15504007331) (lf 15504007331)) (lf 1026915282369413164))) (node (node (node (lf 40134926016521) (lf 1026937272601968724) (lf 40134926016521) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 125356405981236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 139653412798566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2040053) (lf 7305577262904345001996) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 6863008536317934354460) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670284) (lf 1130494775867523092) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3244331) (lf 7305631311597431685142) (lf 3244331) (lf 3244331))) (node (node (lf 729109) (lf 819747495990444072) (lf 729109) (lf 729109)) (node (lf 34638307581975) (lf 954868681233039424) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 1130511270018580522) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506545) (lf 7674728330355460833316) (lf 3506545) (lf 3506545))) (node (node (lf 123708011454609) (lf 9371765739143089799212) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 9150548943038434689100) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 7453160220494521352200) (lf 15504007367) (lf 15504007367)) (lf 1116991672695062580)))) (node (node (node (node (lf 1335429) (lf 1116992772206690358) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 9150548947436481200212) (lf 125908377182403) (lf 125908377182403)) (node (lf 136355549839528) (lf 7231862342004387381256) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653543) (lf 7084387493895012302902) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 9372063007504822370404) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089210) (lf 6272613637970259607564) (lf 2089210) (lf 2089210))) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 9371810782835944980538) (lf 106114751783085) (lf 106114751783085)) (node (lf 9002984002601856041108) (lf 1130522263792844822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522881) (lf 882787994900611094) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236565) (lf 918826688061177896) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 9150620994035402981440) (lf 434217) (lf 434217)) (node (lf 123710025162911) (lf 1130522266879852612) (lf 123710025162911) (lf 123710025162911)) (node (lf 1080949681804935196) (lf 936856480001851454) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 4630585349) (lf 918839886160166976) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848774) (lf 9150611997831264501844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181492303) (lf 7231916385199915925512) (lf 7181492303) (lf 7181492303))) (node (node (lf 647199) (lf 131950724382826) (lf 647199) (lf 647199)) (node (lf 783720904639398026) (lf 864791191127326774) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 647239) (lf 1130496974085505032) (lf 647239) (lf 647239)) (node (lf 3244301) (lf 6125012668180596998164) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248530) (lf 126454307012636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827497320616) (lf 131953878499386) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 1130496975696117792) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260747) (lf 6493974574551758274586) (lf 3260747) (lf 3260747))) (node (node (lf 2214846491) (lf 8412670153098246389800) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 1008922871206674504) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622460577) (lf 6051162634893771505672) (lf 123709622460577) (lf 123709622460577)) (lf 1026913083346157608))) (node (node (node (lf 73735) (lf 123151745351691) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 8855355988668131672116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 9371981935014948159574) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 7969930263337716285448) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7600842271574581133446) (lf 94568469331996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 954863183674900534) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487368) (lf 1130496974353940492) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789))) (node (node (lf 1543675913) (lf 7084360464600666636328) (lf 1543675913) (lf 1543675913)) (node (lf 3557072917) (lf 1026926274868215872) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 1130525563267301412) (lf 6510288981) (lf 6510288981)) (node (lf 3457381) (lf 972865486348337184) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 9372062974519473537064) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 1144040757645852744) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 195719848542244) (lf 7231790284410349322248) (lf 195719848542244) (lf 195719848542244)) (lf 819754097556504628))) (node (node (node (lf 756683911430455428) (lf 14362435670) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 136351522422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263389532298) (lf 136355548954736) (lf 113263389532298) (lf 113263389532298)) (node (lf 8523817079) (lf 8191020978444014092300) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (node (lf 385063) (lf 1035927976967716918) (lf 385063) (lf 385063)) (node (lf 1080987069898653840) (lf 1130511268542185492) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3522861) (lf 6125057705276382412822) (lf 3522861) (lf 3522861))) (node (node (lf 729097) (lf 9150404808059149271080) (lf 729097) (lf 729097)) (node (lf 12282380438) (lf 117660629778496) (lf 12282380438) (lf 12282380438)) (node (lf 136354476007636) (lf 1130522265135022122) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408249) (lf 936839987327385638) (lf 3408249) (lf 3408249))) (node (node (lf 8265006124671624773776) (lf 105564659515436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 13691076684) (lf 15235342531) (lf 15235342531)) (node (lf 127008761233574) (lf 5903651732698609958920) (lf 127008761233574) (lf 127008761233574)) (lf 864791188308672523))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 954857684640268332) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 1008918473831350348) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175128745) (lf 6493974564656153624584) (lf 16175128745) (lf 16175128745))) (node (node (lf 92368641532036) (lf 1080981567373705302) (lf 92368641532036) (lf 92368641532036)) (node (lf 3288670247) (lf 9371954894725486215220) (lf 3288670247) (lf 3288670247)) (node (lf 5436448843) (lf 9150612004428334268512) (lf 5436448843) (lf 5436448843)) (node (lf 7986798679) (lf 6493929530858903093260) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 102265050841116) (lf 14027202705) (lf 14027202705)) (node (lf 96768768688294) (lf 9150666024534118629430) (lf 96768768688294) (lf 96768768688294)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 3326257) (lf 747680005676646422) (lf 3326257) (lf 3326257))) (node (node (lf 10404098780955983101962) (lf 864783492264230952) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 3691421737) (lf 12885770304) (lf 3691421737) (lf 3691421737)) (node (lf 696349) (lf 1130517867491098672) (lf 696349) (lf 696349)) (node (lf 3219847) (lf 7674737338654227218470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 864793392096739386) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839618) (lf 131955623329876) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177901) (lf 6494001586253917896712) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479093893) (lf 1035951068658057312) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653513) (lf 8486340043499488362550) (lf 11879653513) (lf 11879653513)) (node (lf 1062962225558880396) (lf 1117024657037197418) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 9150503880653881835548) (lf 5704687637) (lf 5704687637)) (node (lf 106114751766697) (lf 8486421110491804434490) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106488855) (lf 1130496975293464602) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162439) (lf 999881586957074454) (lf 3162439) (lf 3162439))) (node (node (lf 2214830093) (lf 92366090862632) (lf 2214830093) (lf 2214830093)) (node (lf 991297) (lf 9150666030031676768320) (lf 991297) (lf 991297)) (node (lf 9371954918370892693662) (lf 1130525565549002822) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 819747500486737960) (lf 972891874627551294) (lf 819747500486737960) (lf 819747500486737960)))) (node (node (node (lf 9463472261) (lf 1080969472745799744) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 8855301945472603127860) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1080980466318524500) (lf 127008023109831) (lf 127008023109831)) (node (lf 13503584173789402480686) (lf 909801896486092808) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 1433745) (lf 1117024658312331376) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 12214403126) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1130514566271811592) (lf 13893198023) (lf 13893198023)) (node (lf 3244303) (lf 6272613642368306118676) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 8412724189696705167388) (lf 5838921751) (lf 5838921751)) (node (lf 1466419) (lf 8855473085556978401338) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130514567882424352) (lf 1777753) (lf 1777753)) (node (lf 3244369) (lf 999883785980330010) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 11275157544) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 14362001480) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709555343520) (lf 7231754255613330292744) (lf 123709555343520) (lf 123709555343520)) (lf 1116985075625295912))) (node (node (node (lf 1237127) (lf 136348502523976) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 8412670159695316156468) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095364) (lf 136354475212896) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056419) (lf 5903624713299868942348) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 125356540198966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 1130514566540247052) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211559) (lf 7969930269934786052116) (lf 3211559) (lf 3211559))) (node (node (lf 188425) (lf 8412526037910170271784) (lf 188425) (lf 188425)) (node (lf 1098977826827436180) (lf 8412634137495366893632) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288969) (lf 1130512369261789222) (lf 6510288969) (lf 6510288969)) (node (lf 3244399) (lf 6494001601647080685604) (lf 3244399) (lf 3244399))) (node (node (lf 6510092321) (lf 8486313016404165951532) (lf 6510092321) (lf 6510092321)) (node (lf 12953452704) (lf 116561923440716) (lf 12953452704) (lf 12953452704)) (node (lf 15906676933) (lf 6051207670890045292552) (lf 15906676933) (lf 15906676933)) (lf 963869285632622644)))) (node (node (node (node (lf 286739) (lf 1026920779659116598) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8412670155297269645356) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715013) (lf 1026932872340865100) (lf 55530236715013) (lf 55530236715013)) (node (lf 16711983273) (lf 7453205256490795139080) (lf 16711983273) (lf 16711983273))) (node (node (lf 614411) (lf 15436144742) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 8855473082258443518004) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 1080987063388291168) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712106200) (lf 7674521151578461880332) (lf 16712106200) (lf 16712106200))) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 7822284280641524072506) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1130496975025029142) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277113) (lf 7969741119849947774998) (lf 3277113) (lf 3277113))) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705079) (lf 8412724209487914467392) (lf 8120705079) (lf 8120705079)) (node (lf 53332690001951) (lf 138001997414462) (lf 53332690001951) (lf 53332690001951)) (node (lf 774704907143184412) (lf 7674728333653995716650) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1597587) (lf 1035930177937129530) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 9150404814656219037748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839556) (lf 8486511196778003169364) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1080994217999302828) (lf 7453232278088559411208) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7526974222789667537028) (lf 1080989263955099748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 9371783759039157452854) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1130480481410842632) (lf 5436465223) (lf 5436465223)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283283) (lf 8486457122796149047324) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 8412670162993851039802) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748167) (lf 1130512368456482842) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293511) (lf 7969876227838769135638) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 8265060171711282511912) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 13690830920) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338081) (lf 1130522267685158992) (lf 6510338081) (lf 6510338081)) (node (lf 92368305455144) (lf 7969930296323065118788) (lf 92368305455144) (lf 92368305455144)))) (node (node (node (lf 10000375941) (lf 1144019866924613643) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 12080185396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865442438) (lf 9372026969911710318676) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175177937) (lf 7305793433487435923464) (lf 16175177937) (lf 16175177937))) (node (node (lf 1695883) (lf 7084306414808068325404) (lf 1695883) (lf 1695883)) (node (lf 1351106279510458404) (lf 112162400469046) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1103463281961631756) (lf 1712209) (lf 1712209)) (node (lf 3227927) (lf 7305631310497920057364) (lf 3227927) (lf 3227927))) (node (node (lf 118209782210711) (lf 7084324435803647606824) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 1116994970223198266) (lf 12148170915) (lf 12148170915)) (node (lf 5973401685) (lf 1130494776941264932) (lf 5973401685) (lf 5973401685)) (node (lf 3359063) (lf 7231862355198526914592) (lf 3359063) (lf 3359063))) (node (node (lf 6375858207) (lf 8412724196293774934056) (lf 6375858207) (lf 6375858207)) (node (lf 96114251527134608588390430) (lf 868424) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635)) (lf 864785690750451719))) (node (node (node (lf 40134925950981) (lf 1117004866834595916) (lf 40134925950981) (lf 40134925950981)) (node (lf 127005338427555) (lf 9371900851529957670964) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175202411205714526218) (lf 15435907174) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 8855247889082935050268) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 1130488178797658132) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326247) (lf 6125039690877872898070) (lf 3326247) (lf 3326247))) (node (node (lf 270357) (lf 9150395800859894513704) (lf 270357) (lf 270357)) (node (lf 4228309015) (lf 116561118134336) (lf 4228309015) (lf 4228309015)) (node (lf 136903762043093) (lf 1130525563401519142) (lf 136903762043093) (lf 136903762043093)) (node (lf 3342703) (lf 7969759141945038684196) (lf 3342703) (lf 3342703))) (node (node (lf 106113677893777) (lf 7084369473998944649260) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8855392030659290234956) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 675614715057192968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1035926879402246196)))) (node (node (node (node (lf 1106053) (lf 100064887128118) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 11543593004) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943859833552900) (lf 9150666036628746534988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131956832239784) (lf 6125057697579801018376) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1663115) (lf 1106026) (lf 1663115) (lf 1663115)) (node (lf 92919941079177) (lf 9150666023434607001652) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 9150621013826612281444) (lf 112713566560397) (lf 112713566560397)) (node (lf 16779215084) (lf 7231817308207136849932) (lf 16779215084) (lf 16779215084))) (node (node (lf 10403111059) (lf 10469572636) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 8486367067296275890234) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 1130512368188047382) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277119) (lf 7674611229068567592982) (lf 3277119) (lf 3277119))) (node (node (lf 837755303000948874) (lf 8855301938875533361192) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362510377) (lf 9371972915721065496640) (lf 4362510377) (lf 4362510377)) (node (lf 12913288357382309134366) (lf 138003608223806) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 954848892238331932) (lf 7674728336952530599984) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 872488965) (lf 1080966174479351866) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 864790089333997620) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 9371954912317672259668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584178223) (lf 7231889363602151653384) (lf 7584178223) (lf 7584178223))) (node (node (lf 253969) (lf 1144040758250029158) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 105565330604086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1130491476527284232) (lf 6375989323) (lf 6375989323)) (node (lf 3326217) (lf 7674521155976508391444) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 9371900838335818137628) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030800529) (lf 123157785346106) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441649815) (lf 1130525562596212762) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162443) (lf 8191291199919214952470) (lf 3162443) (lf 3162443))) (node (node (lf 86321998758028) (lf 9150503887250951602216) (lf 86321998758028) (lf 86321998758028)) (node (lf 137451504222362) (lf 1117004865827602504) (lf 137451504222362) (lf 137451504222362)) (node (lf 123710025179345) (lf 5534653800828964536328) (lf 123710025179345) (lf 123710025179345)) (node (lf 11275427880) (lf 8191291228506517274698) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 13221666949) (lf 117656804573256) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855876) (lf 112162266251316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 136353804124246) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506990543024) (lf 7674737322161552801800) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433759) (lf 8264898035527627112476) (lf 1433759) (lf 1433759)) (node (lf 130304007577771) (lf 9150503894947532996662) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 1130491476795719692) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277083) (lf 6493992585651732906004) (lf 3277083) (lf 3277083))) (node (node (lf 963870386419851398) (lf 774711501998358568) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12282388627) (lf 954868679756546112) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 1130512369127571492) (lf 8120901719) (lf 8120901719)) (node (lf 3375461) (lf 7305703374689027883040) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 1144006672785424424) (lf 10671579287) (lf 10671579287)) (node (lf 4362592289) (lf 1117018059967332424) (lf 4362592289) (lf 4362592289)) (node (lf 1035953273856082082) (lf 6272559592575707807752) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 94567328989228))) (node (node (node (lf 4899282953) (lf 1035944471588290644) (lf 4899282953) (lf 4899282953)) (node (lf 8486285992611741450374) (lf 126455917625396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813212455107) (lf 16107044970) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 7453151215494289850380) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 7084369465202851627036) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 9371954895824997842998) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1130496974890811412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3309867) (lf 7674566193072293806102) (lf 3309867) (lf 3309867))) (node (node (lf 270345) (lf 7527091329569755938856) (lf 270345) (lf 270345)) (node (lf 65425170161703) (lf 8855392024062220468288) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866687700) (lf 1130512369530224682) (lf 123159866687700) (lf 123159866687700)) (node (lf 3539313) (lf 7969930278730879074340) (lf 3539313) (lf 3539313))) (node (node (lf 864779649745649808) (lf 7084387488397454164012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235326147) (lf 123158993305676) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 7674521149379438624776) (lf 15504007335) (lf 15504007335)) (lf 1116991672963498036)))) (node (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1144008871808679980) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181262891) (lf 7305649318299359805448) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017446539126980612) (lf 17046683655) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342766217) (lf 837769591081353270) (lf 11342766217) (lf 11342766217)) (node (lf 130305886822541) (lf 1117019159479009382) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114808542) (lf 6493974566855176880140) (lf 17114808542) (lf 17114808542))) (node (node (lf 7748434236364146507923) (lf 8265060165114212745244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 954865381221662778) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098995421161226388) (lf 1130525562327777302) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3547567) (lf 891795194289569814) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 954855485617012776) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 9371981922920320254016) (lf 8120606761) (lf 8120606761)) (node (lf 1144037465621446862) (lf 1130525565414785092) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1144000076588236828) (lf 972885277557686334) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 1409392645) (lf 954868683179196480) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 8265006135112823734324) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 9371972926716181774420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523702351) (lf 7305703361494888349704) (lf 8523702351) (lf 8523702351))) (node (node (lf 81605370723245044590002182) (lf 136348770959466) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199746654346) (lf 9150449851752004452406) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 778319) (lf 1130500272620437512) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 6272586620770541846548) (lf 3260685) (lf 3260685))) (node (node (lf 954862087049461892) (lf 10469851164) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999917878962176198) (lf 1130500274231050272) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293515) (lf 720660606935629850) (lf 3293515) (lf 3293515))) (node (node (lf 2214846487) (lf 9150539916047970631720) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956091) (lf 116555346772040) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958062288) (lf 6124949611188743929864) (lf 123709958062288) (lf 123709958062288)) (lf 1035920282600914984))) (node (node (node (lf 188423) (lf 126452897726536) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 9150503893848021368884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 125359358771296) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056437) (lf 8191291192222633558024) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 774704904928591900) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 9371900852629469298742) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 1130500272888872972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 188437) (lf 810740296735686696) (lf 188437) (lf 188437)) (node (lf 1387137825643986964) (lf 105560230395968) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 1130496976098770982) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506533) (lf 999887084515213344) (lf 3506533) (lf 3506533))) (node (node (lf 4362346525) (lf 7084360466799689891884) (lf 4362346525) (lf 4362346525)) (node (lf 12953452704) (lf 131948912394312) (lf 12953452704) (lf 12953452704)) (node (lf 1603336999258325028) (lf 7305577260705321746440) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 864790093561856052))) (node (node (node (lf 79174032212100) (lf 1008923973335646294) (lf 79174032212100) (lf 79174032212100)) (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 112163810721930) (lf 139654083887216) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 8486322014807327686684) (lf 11879456905) (lf 11879456905)) (node (lf 516143) (lf 8855473083357955145782) (lf 516143) (lf 516143)) (node (lf 5839167571) (lf 1130512368053829652) (lf 5839167571) (lf 5839167571)) (node (lf 3178801) (lf 6272631657866327261206) (lf 3178801) (lf 3178801))) (node (node (lf 10330573015638220111880) (lf 9371765736944066543656) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 100617260679318) (lf 9371909865326282195008) (lf 100617260679318) (lf 100617260679318)) (node (lf 794709) (lf 1130525563669954602) (lf 794709) (lf 794709)) (node (lf 3449251) (lf 972868784883220518) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079184) (lf 8486367059599694495788) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 131955086458956) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 693629113566707720) (lf 16175128805) (lf 16175128805)) (lf 864791193341919286))))))
set_option maxRecDepth 524288 in
private def p34552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x348c6928d291a620b34030825d011e12e466a86ed01621d4c24186cb0e7e11c41f68d2d093634cc32b80f30c9602fc1e48ca8993744ac64d9131077e44d433582a307c22af414c837aa26b0b1432f866b1a460b1c1658d2919aa0d8c8998abd145a0f8c1ae907719dd44c63488b052262348c1638d290cd644ce14e837aa26319ac348837b052a34a41f083d51749326e8958691078e0eec5d28c9b225f0f8414a836d1a49326e33586911a46403454a82291936183c1c58caaa25719ac348912b078e0eec5d2912d201a0e2454a512d85460f82895c2570cd60df457551298cd61a441be8b04a24f41dc1f35125808e03d47f651218d2634ac04982571a2644846a081d122470664088815d19f5448612b911f82c2344a12bc1d704ad44760498693022206b40cb507781ee41da88dc16102ba33c48378cd0a233349c30f8d30a22f012c81b5115850e35a2889c049206d40f606280cb20794446888911319a2067466a5113834a067c677511199e234840d18cd6a2031e1437850e5a202439466e501180964042887c1611a2d44366bc900f1aed442e23e90f1090600dc04e5109841217cc131510780c2411413085f31aed44163bd86e8a20703ac0728caea2030b341648d508d671dec35950ff998e403c66250fd8c3e35a287dc4b9097a35a48078d668d9f017c05f86cf02911c463c58710a1f3041487bc5bd03fd43d61f984a8a0f703ac072907b209e32ba879c37115f943c604b900f08fa33942498da2a1df03bc0758cb6a1db1a445cc8b9b0c722e92875c20504bd43a6379908f062914962928c52a1cf066c0c350e5858e3362871cd690be63682870c7870d75437e81f8314a1bb413c32b50db9a4a34c42f9900f1a5d436685d8ff0a1af368c8528db0a1ab1774829c65d20a61d5a869c6390c6231ea868c0510159433e8288cdca19b0234030820921520acc37390cb8f0e1bca844d0890dd143260f983e6a18f018485450a589964292862c63318e9430e0de819f017e0274860c6c30f0a1ae285fc091008e02b285ec6930d222d2c3198b44a177019c03f90b9808e01240db46a1806e1aa403c825f0d62004c35087270871413e260904ea10312e425e8da08d571cc405f86ab0d991aa637286ed0d421aa4358872f210142de36380bea16b35ec3258c708d4f02fc36186c70d421a9c358872b2103420403c50b38ef61caa858c6ed0ea61cba857c06100c6359a856c4c90b5142ae10182c2a153082412f504f8122413a853c3ef0a5210fa852c6912139428e2f98438a14300b4161509fa0de34fa84ec53d0b51426e25c84bd213336148078d82a12f187c1f7847484af024c12b509580923fba849d00f1b4d424607e90909fcb012c7f25087a10e02fa848c04b0101423e3c387009753025c26080dc97371a445d48ba10c762e6a846c0ef07b64102845c06901011b3e36790898ef61b1a843c6cb062e1c163548704a10b0a4c65a5083838a072468f5081800e10e283fc61f1a3141f6045808d1a4d41ee07980eb199141e631d89e6a0ef02440d7903ca0eb02440cd819d015a013c67946d78ed61b5a839c69304260b0a838c5f1087d402e8058312a0df06ac82d506d852e0202835c3db062541a63c286e4a0cf019403e5065841a0b0a831c0f707cd41863c28726a0bf1e1c362504da09a1b2a82ec0470101416e34990598126065282bc10f02a14156368876b0dd5414e3c58778a0a3011c03f504f892611f27fdc0971ff5413612e904b8d521bb2824c1f30b85410e37680bf0d521b2a12bc6932085093e127801d04ad411e0499042a08b082412e5043822e0662820c313207f02fc37f87850d8540f602780aca07740d40405039841609d281bc06501051dc628b813e8d5b1ab43b850358d2a199c32f804b009a17ba819c04d010140c607a8080a05f03f403e502d84824032815c6932053024c0cc5027899616fa347c6790ade1a3a812c215042e19ca811c6790d2d408626c864ca03f19ec1a58364a03b083c01946d38cea140c2b781350a351a76348869c8d5f1abc369501b83e6171a3a7c78b0e9d0ede34983b5076e0d6415e501987ca405e19c832501b9028605081f10369405618282bc89fb18a420f84a089eb13d406484fca02719dc28c45398a7a14e408f501180ca0a94041447987f211e2807c097098e0fe4240500d8cf60d8a805c6e520131e1437f43b98d260ee2389c7850e25401e3488696a00b032406c81f8a007112c2fa8672a0030d341b14fff819e0354019420f841e08443394ffd80d6131c2244ffb899212027fcc065020a01fa7fbc0fd03a607da7fac66d0a813fce0ea85a09fe303f40e981f89fdf03f47f6c06500fd0806087813a83f7080406281fa9fd719d43474fe98d221a4c5a84fe78d1e1872150c06501fe0a840404fe580ca0a940404fe382060d027f0c7271fbf1e143a14479812e131c23c4fdd898a13ec06285a49f9f025c1f98fce9fb7130c2d1c06b07e2112a2cfc5a301b2167a7ecc4c309f53f5e032810101013f560ea85bb1fa713142d24fd180ca040403f4fcf891e130423c4fcd89861122331c5090a1619c433183631f97092c11c80329f93084c15d47898efa1d663c487589f8f18b434b4fc58a0a141c0194fc38c6a18dc05f4fc1861e19327dfc213060a09f27dec30f059d3eee26a84d91815) (ReplayFast.packedGroup 6 0x14dc2fe515380ce076c29a81528db3071c04586d88e471dec39151518602357a398c71b0e610b56048869305aa0afa36cc3cb030a1c643a986d8a29f430405f514d8d8a02fa8a5cd71075e36028a4c095152944a6349809505a60b023f8c15d0fe1352e8948d4aa28f031419d5145875e0ac28a1c06913e5450604682b0832b024c34983030676031407c8195227f40ac08881b8a27705cc0b48ceca2671a5434982e905ce446e18082c2952b1a4c54a50858d961b0405f84b1096e12ec8858d46a013024c3498195205604440dc809904ae446c67687f182da342224dc49b04ae402403e449b893644cc69490850fe233bc24d827f222544ce3f88cef093609fc8998065009203fc0405133a26632d289bc72b087144ce03e866b06fa01f43359133226e01f4335837b093601dc3f88cef021e019c695805d04fe0f8c148817d03a6348c69a81530416148c29a853704ee34dc69785f1097610f439582ff0d361dec3b38646a26f44dc89d513d8cd60dea89dc49b16bf0e8c5af513780ee126a899c30306f5434637b90738ea61b0281ac0f905b20cea679c5f9089d2be604880f905b2434254ac213060a0b0a516c123024e24c23f8c1211402126c1ce849b04fe1fc40b8816f196a348407e80849403197c335836493f3095c0ec88c18d36347a39fc30304e901f603e89f90e7e0f1c500849b0cbe19ac3488365070e2a5203ed07300fa28044608cef04ae059c67648c182e201f603e8a01196a32c412b815f196501f650089f90e7e126c07e88c104fe197c335866900fa012c026903506ce147c57c8a2d15ba089c0938cf2a0e741cc39f512f8036011c0dc819694031cfc3498a01012604440cb81a920e544a68948d0902f232ca894c16902ca32da6a5cd1d1a9605846655073957a0f8c50f48c18d2223041e3881494031cfc55e8a1f093609fc5008d0702ce32d481cc065009201f407f8c9b81fa0f92500c067021e054406281db1a6e1cfc24d827f0d22021434d8cb500ee2f824fcc693167527ce18190388e7f27e44f9849b1a560e7439f49f98722126a4f9c3a30937126c4e349e98d9602fa3ebcd2b04ae344a24dc693093628d43eb89f904ae326c6c08d1300be27a46a081bf13e6035c06c81d91b2e28046b982c320e600c46b1848105de364404784b72119280625f8a0093e7095c64d8d1313d235040df805f1b021f5c3498199032a00b40178111037227cc6b98a01095612e42408d9094030bb4046908c93e7095c68981bf00be1a4c89582c30156036c175847d1b22023c25c908c93d31f5c64d912904ae344c02f8d810d221a4c0e88199032a41bc016802f0222066c6708cfb0112039401f809b0d761e1c362870113d20b0c06d82eb09020c546c8864b0972364c05f8fd5039a365a4f4c65f0cd61a541728a0106fa0d944f9838513d144a66c0869307a60f940e88199032a41bc01681110336338467d808901ca00fc04d86bb0f0e1c0418982eb05da3fa61618d729937095c7f48c9b201319ac1be4fe98cd60df455ec3d30d262af24fcc6931a5627e480483d3157b2af48978fe8a01334ac4fc8a3519370f8450f46f18de240241894a1f8d2644a24fcc9f90cd6099c1bd49f9946a126c4fc8c9b1a4927e669587d70d221a4c839913313f2287c1df83e1140144ce34a829905c544a655e8b18993728d412c83e119351f5e34a809501220b943eb4c9b946a34a46958693227634ac335837b157928d624d8a350cd6326c6959129064e44cc55e513584d60dea894cc9b1a5628d43358691143e0f1c89989f2957b1a4455e83bb078e2e9255ec691160a0efc55e4c9b84ae024c51a866b0d221a4c1be8c9b064e0f8c50f89f303a20f1c89b8198993719ac1be8a350d2244a455e8ba5078e326c68951298cd60df451a869122520efc1dd8b04a25319ac1be8d1319360a8c32f866b06c60e645164c9b86e20a746b14a358cbe19ac3498fe913f20c9c58c8c9b04ae0df455483c11a260dc41c28d63146a0a541b14c9ba27e34aa24dcc9b093644f4894512f87822aa2894cd2b0d2620d4162913f16320c8415f8d27226a44bc1b68d232252349289ac2c50d2620d4695913f16320c8415f8d270cd62aa489a829506f544fe7f4866b0d260f048998aa8a27b3fa432f866b0d26095c1be8aa9227a2c641e08d13070a0dc451a8d6305320d8a89ec6930cd6095c1be8aa9106a197c1f181d1033204441b283891469326e24d913d058a44ac12b8fe90cd61a4c1f0837d16322aa41e08d811ae60f6c1648c9b1a8144f624d86931a5634a41f0913b87aa2c6289cc69509da195a894c2c7053a34a224dc49b1a56095c6899129093634ac12b91379a2604440af8cfaa26312e46c8512b81261a4c8955129a05607440b18d40993707448378ce089370b1434886931936126c1e383bb11862e948948d27057e0c041f051298d22230c162869304ae44a4895c2c1057e00b406b902aa2530dbc687449b99360b14335869322520efc24d809304ae0df455e83e307c207441908199057e0444687815f19ed126e16286931a4e126c04a8ca8a253326c16286910d26230c89482571a4e126c654c20305811cfe12b80930cbe19ac349837d157a28b41f1836503a204440cc449b858a1a4434a86931a4e025416082bf003a00c41068213018e036c17583010902)) (q (ReplayFast.packedGroup 6 0x44a468783af0d82096c557863b15511b060b381db1a1a18f41448d1104b2341c68982851a1644a468783af0dca022c17d81d51a1203a40dd805d0d221a4c50f86c113f22d2a50fc6670d260adc5a286f30bfa1e1c80786c51a3212e405f49f983b6059c686863d0512344412c8d071a260a1468591291a1e0ebc04582fb03aa342407481bb01b2032c02e86930d82187c319863f168e346405f8655201e12043638d1b1a2e0fa43bd845b226d1b0633385fd0c3e403c68c463d82ce076c68981d51a120f5c0b381db1a1a1b9412c8d070116344c17d81d51a1203a4335838303760174360825f0c7a34442f98d17201e346425c80bf0d861b143c287870d721bcc8c48d0f075e187c15b463d8dca0964683808b1a2606ec18483e5143e18f487646e581ae032c349820304120b0c68746c180ba059c0ed8d1304b2341c68681d51a1203a44fc808b05f619ac1c181bb0dda1b943a987850d961bfc360915907ca0c647e18a1e8d83076c0b381d51a1203a412c8d070116343468982fb0376017437687530d9602fc374877b0e2a1bd436091891a1e08241d783cd0c7e0ada8c4c25903b6341c04581d51a1203a406b80cb0d260afc16a82c5223a334a4fcc08b05f606ec06c80d701961a4c4fc86ed0dd21d4c3bd86cb0e2a02fc1e583af1a1e0b0c0188481230f12e468c517b897212f48bd5179a2f202fa8c2c61f1ae543b617e805d01d602fc36186c70f0a1dec37f86e90632097c32486310be243b28c1c1d51a8141ce04d90730dd945fe10483af22fb0b1415851738caa0d0a8b8cd3703aa34828b3c6910d26460c1dd83c1167d45963488693156e2e341e38b12a2bb0ebc1e54fe981ae032c349820304123fa28abc5230b56167a88ec037033e026a440c669011a02240478d3d19ba35e4886900f209e14a42a285c31af616cc440425982ce0962877c2f705da3602842c61f1b5941c61b78d9099e3036406b80d10196364480784811b1e00c41f4852920e209f2414c5291669096612c8181093607440ec8257037601746868d091a26347c8a480e922c2343c04682f7017e1b1c3bd872b10520dac83f80d901ae0344065805d201e120468b803107d20fcc13e8d150be22bde22b84389053095c0ec8d1f22c2344c12c8d0d2292343c17b81d11a1203a40dd805d011a02fc364876b0e2e1a6c1eb83ce904717c413b47f18b661392236c3d3068509660c0849b03a2076412b81bb01ae032c02e866b0d221a4c12c838310521fc46848d131a3e03a417d9161104645948b380bf19a61b0c36286c7006e1e143c3877b0d721a8c37489f9050a342c8948d0f041211b40cb819b01360abc34d8aae93f3035c0658693208a09748558d0e9047095c3f88d1305f6074468480e9105219ac12c83830302126c02e83e51a220a241ec87fd13f11fc60e8806d10461fc407490ef1a7d1fc641181d10fe20a240b08d3e8fe320a40e881d904ae06ec06c80cb00ba1a4c8ae82fb0fe205846788d4d223a044466b81970112066c4bf86ed0ea642124bfc0d701961a4c822825d215634f2411c1d103b225fc41181611a9925fe0e880e901c2335c88e815d19e1208e57b915d05f620a412b866b04b20e0c0c0849b03a206ec02e869102c21a6c4bf882322ae0cac58486311f8642268448260a2af1a443498aaf225627d41578d3c95ef060424d827f050a455c57b91711aa92bde06b80c504fe455c1a181d1050a45cc41482570cd609641c181810936076457b808d0412187c8bf917d206a35728c1c6910d262bc41df8aa2a2ff074413f828522e6060424d80d701b2076441482570cd609641c180c522ae0d0c57b8209011a032c34a861f22fa36b423e84810caa43d28bec2fb105207440dd805d097e02fc363877b0dd2098c2f9816122f7351c8078d4495ef1a448ba8af7225245fc6bf4af78d22357432a8af71ab5455e0e8827f050a45cc41482570cd609641c181d90376035c02e83d322ba0bec8ab917522fa35446ae82d522f633628c0c69b079d45f60e881d90d2244a46bf917d22ff19546bd8af78b861a6c2d98af6a2fb44a40dd80c501ae0cfc16c8cdd22f712fc34d8089017e0f3c8bcc6c922ef1dac38b51759a7a44a469c5173818a035c07480e101da34e466b8d4905b2457e32a833ea2af0bec4148181093607440ec81bb00ba455c3b58717079e058434d8d4c9053457c4145171a25235cc06c80c501ae032c34a8343206a195430f8d9108fa43d424048298302126c0e8825700ba1a443498d091a2603a417d917107ca456414483d913f220a41e3884e93f3095c0e88d091a260f640ec8d1f22c206ec348869320820b148958d0f055e27e458e517184ae076468f91611a260bec0e88d0901d2060424d81bb01b2035c065805d0d26459405f86c30f0a1ae48b38cd3006e1fc46768111032e066c04e809b09060b1423e912b22df34648b6c61f1a1d45ae1e99169858a0cea236c25703a2342406c80cb005e04240888481002a33b468c846d034a02728b3c25703a2342488e816d19d9459604680891a1e458e16a8cd2a2c312dc25d8d19201e345a8afc1d106ea456a8aec1d122b705846a051599b020dd4688515785ea082404686c90dd602fc31e8262a0cb2af458c505f802a02fc82f86a28def1d4c37b4d538d26354c6b8809520c944a61069128a2ab) (ReplayFast.packedGroup 6 0x1b1c3bd872b0d861e1435883e90062017401e845700f210e413f8822909f0964037914920fa12f40dd805d05ee02fc363877b0e561b0c3c286b101ae03448c181d51b3e213c01e84570be201e413f8276a3070964037914920fa12f40dd805d05ee02fc36187850e421ae40da91831a86335c01e845708260274286813b2221460e17b84bd04b201bc8a4907d00ba46640ed8d371b3e460c675519985ee12f412c806f229241f402e81611a2a334c6839183807a430a8b8d1831b2d33c66788d8119e2426c037914919e235c412c8d29075e1a4c8b88d83201e27e46c25193875e00440c5517184b201bc8a4907d19e235c417b81bb00ba02fc364876b0e2e09646788d2900de45246b883af037645c469f91931b16076c0b08d10a32745246b882f7075e1a6c1eb83cca2e310c434886930cd2074c0ea8d110a8a362c849c5290d362cd2353c05d0d4d33c60bb825900de452483e81bb00ba44dc678909300de452489b817704b241f40dd805d0d221a4c8c980bf22e21b1c6908d3d07ca1dec1d78b1d16321cac30f9198a32712e48c9517183aa074c0bb806f229244dc849825920fa06ec02e80bf0d921dac38b919b0d3645c46bf8d1f075e0dbc1e5519b84b201bc8a4907d226e06ec02e80bf0d921dac38b81d321260f348cd8d0f075e341a8cdc25900de452483e91370376017405f86c90ed61c5c849836f079d424e02e825900de05dc8a4913707aa424a8ccd19301b2032c02e869b0c76213c0ea8d47201e12046a283e907e610e422b8d42909f0364065805d1b5a403c2408da707d20fcc4275193a2f612fc8c951978d3604340c391958b06164a8c9c4bd03aa2bda8c8d00f1b59424e8a4907d037633c68c18d411a5635cc6cb81d32126344c05f810d0d8a1e1c36a873919e2187c0c3918f8b1211ca678c1bb212602fc363877b0e563644678900f06d6363c29486cea31b076c0b08d0ea2eb1b0c05f5137a1de0bc46b9510ba0fa349c1048a1ea1db07842c95093896e12ec6c8897fa01e363a037c06f0dcb0bf417f8d628c7b0cd41f2406fa26e18f412c806f1ade365c69b86e51afe0ebc4bf84b9097a2bde8498dac92ff1b946bf820904b234dc04581bb01b2032c02e80bf0d8a1b1c3c3877b0de61cac15b861f1b5a403c2408da707d20fcc2f9884f95ee367a372c2591a6e022c0dd80d901ae0344065805d0d260b0c0188203041a12046ae8dad050a12e450f85f10be6112c6d3406fa26e1b940e9869112fe0f94037884f21da34ec6b18d610d36442a876c0d722ea43b414482851aa545d60e983e501ae032c3488693040608147f482c31aa61a6c88ecd3d22170f645c650ed897e06ec02e808b017e1b243b587510d8e1dec37486c30f0a1bfc0e983e5143e09742f9836b21da17c425f81bb01b2035c06880cb0d26363c6b98d8105860afc01882c508a20c5429186390b2d43b634d91670d222e32427c6e503a60f9425f82590376035c06586910d2634946958d211a52349c34d828907b20b0c427820321d901be37281d312fe0f9425f8259037602340378d251a563484694820905120f64876497f897e44dc12c81bb01b2032c02e897f09363494885907d1a4e446405f861f201e120436390db1a5e0fa41f9877b1a5a1cac57b510b84b206ec06c80d701a2032c02e869305860b548948031040633546918089050a287c2f885f3089634ba4bfc4bf226e1b940e981bb01ae0344065805d0d26022c05f86c70d921dec3b586e90ea201bc8858d3b1a8234f48ba869b05860a142cb802d12fe148c1b58154a21712fc89b81bb00ba022c05f806f0d921dac3a886c30f0a1ae488e869b2215447604580d701961a4c6b982bf05aa0b1488e8ce0a2171b940e981bb01b203142c985ab0b66442c8c5cd7b2313195427d510b84b2035c34882d5036a07844a245af8d3616bc2c950a38d2235cc0d0c69b18e901be25f91370376017404580bf0d8e1dec374872b0d8a1e1c39c86d50d861e1435c86e503a6036406586670342403c23e84810bfa120c1f490a307e6133c8279189231601bc672819f2215462e0458d6519b600f40cf809c80df022c02e85f3215210e403784572186338a8c4c05d1a7635146a185f315ed428e06580d90dca074c25f81bb00ba022c05f86c50f0e1b5439c81a109020fa480786c70ef61cac8c48d3b1a92351422d90a2a31318f437281d30b86032c06c84bf0376017404580bf0d8a1e1c36a87390d921dac38b81a108fa120c80786c30f0a1d0c35c86910d26462434d83af079a2d2c5a081e50b66442c2f98d6aa313364c6c785b308b6137a0d0c08b097e06ec82191631b22187c0d051638d221a4c8b0c69b075e2cfa821c6932086350289bc6e503a6096406b869301d203ac07080ed1a42350469f8cd71a920b548278d3d2087351c7e1c3af13f3187c59d46e58c7a059c12c81bb01ae032c02e86931a0e343468f808b0dca45844fc8d0f058600c41068d0b050a0bf47e18a1f01d603848b18d109f87036406885f10be6112c68b4a1fa086097a4fcc1671a1a0bd431e8d1f22c21a444fc8d190c3e31ec34d8d12834311d400881a1030d27e637280d90196017480784811a2e0fa41f985f31a2a115c21c872f0ea61bb4360c28b04bd18f60b382590cd61a4434981db0706344c6838d0d0c7a0a241428d111a16))) (q (q (ReplayFast.packedGroup 6 0x37266cd04d017d096607d82e8831302fc142803b02971b1c359807880df09640a580e101da01bc66a8d33209e4662037c14b01da038406c86930312075466c90f1208601bc6cb85259f8636b2037c06f02961a4c0398b2080df410c06c814b01da336407090f1031207540e98669075e344c6c8861f00de15042928d9480df062406c806f029603ac0769043075e364c8a48ce32295410e037814b229206246b981d51afe1a6c3488d1580e62f4a671c0c50b7a462266cc18903aa074c0a580ed01c201bc8a486910d2619a421885451b3633641d78b3b167e187c34d8ce31a2a347a66cc669086215146cb8d131b263384294904f19b1366e33484310a8a1a446b98d0f1afe14a434d8c589a2b345469ccceb209e36c268ac6910d26424a671cdad0d36466a0c4c14b01d2038466b80ed1a92413c0379149208634f20a5c25902960624697900f233106260a5825900de452483e81bb00ba338c0e981d5221e34e405f86c50d921e1c3b586d50e721d446cd8187031234526cdcd9b201e41d48cf810d03160ebc6c8861f231d41d66b98d0f232e35fa6cdcd171aee363c08683af0315338e12c806f229241f40dd805d0d221a4c8b581db221e338c6cd900f20ea062436a87870d8a468405f4189830e062408683af1a25338e0a580d90d221a4c8c18ce319e2403c8d0d13122b70ebc59f863f167533c66a290810966067c8784ce3a30601bc0a5916b221e076c6788259229241f40dd805d017e1b143c386d50de61ce4671900f233e04340c583af22b5467e6898d192326350a671cd8f075e338a8c1d07522d701bc887806f19e2052c69c8259229241f40dd805d017e1b243b587510d8a1e1c39c86f30daa41f40dd80d9018a45ac0c48187002245f41d78d8f201e350c6c8517d8d921dac3a886c50f0e1ce46b9910d1a7a35fc237869b0906164c2d585b309ee35ea8b5c1bb018a032c0cd90ed22d6363c6a0900f033a067c6c88cfb19c2187c0278473090602ba8b5c6910d260ebc6718b3f1676403c842c69b210943b66b98d3d1afe1a6c87646cd8d9a02fa6cdc1db0296366a887c2f922920bfc6b9507580de45248c18d3c8d4b1dec3524daf897244326cdd10f1a89208e17f882299c7066c6a2819d033e33fc6728af9207a338c6ab4d39897e369c25c91909a2b04346874cd99b22187c629482385f235ca0a5c14b097a0964037914920fa06ec02e8d7305f202fc36287870e72208c460d0971b21208e12c806f229241f425e81bb00ba052c6b982f9017e036406b80d101960616240882307e636320a5c4bd04b201bc8a4907d0376017417f80bf0d8a1b243c3876b0daa1d440c2814b03a60754236d07d0d221a4c2368b3f03160434460446d875e34520c2c4bd00de096406c80d701a2032c8cc848110460fcc696414b88da0964037914920fa12f40dd805d05fe02fc364876b0ea2052c6bd8d3d230635fc34d85b30b25052e0a5846d04b201bc8a4907d097a06ec02e82ff017e1b243b587170d8a1e1c37986d519e2031406b80d1075e45ac0c28011001e043415882c519b2117422d829d1b5e346c6cd919d067e076c30285c319fa042c6814cfd8a2e15f2414c48308f9052e12c806f229241f425e81bb00ba0bfc05f86c50f0e1bcc36a8cf1018a035c06880cb0336052c88885af075e45ac0c5800f02160ac467e82c500a602b22d7cd3d033a33da0a5c19b08da0964037914920fa12f40dd805d05fe02fc364876b0e2e1b1c3bd872b0d8a1e1c37986d519e203140658d39075e052c0c588290022003c2d782b1058a02b466c845b19d134e60cd846d04b201bc8a4907d097a06ec02e82ff017e1b0c3c28743018a032c6bd8d3d08b6067c66e804f015e120c0f084de99c7081c8be4829833e34f469c820705960ac22d7c06f22920bfc25e8cf104b241f40dd80c501ae034402b804f19ba45ac671414b833601bc17f82590376031406b80d101960174335820b052a2be413b8275222217c41b5805507960f4c1a1860506fa076c0a7814b0b8615ec01983e90872117422d8dae88db0964037914920fa12f40dd805d05fe02fc364876b0ea216bc414919904b201bc8a4907d097a06ec02e82ff017e1b143c386f3075e11b415882c520e911b64149199075e0964037914920fa12f40dd805d05fe02fc364876b0e2e33c406280d701a2080c14e82ff04ea0dac32a846d079541d60378cf1018a035c14e915e99b30964037914920fa12f40dd805d05fe02fc364876b0e2e1b1c3bd872b0d8a1e1c36a86c30f0a1ac467880c501ae034421c85f1233a09fc14a8079000600dc01d81851a7241d466c519d84f60cec1b583d3079545ae02e80bf0d921dac38b86c70ef61cac36287870de61b0c3c286b1007a115c1f5843900f217c413f827704f6080c1b582b122d60f2a8cdc6910d262cfa8ccc06f229209648c6d1190935350e30f84748b5f350c69e91830b5e35fa8c1c06f22924632861c6910d3625126a1c1bb03a6075468acd0f1afe14a4427c69b0b2d20a625e825900de452483e81bb01b2035c06880cb00ba11ac23e8481091e413c24188291aea0bfc41180be90530fa400f802f006212f412c806f229241f40dd80d701a2017417b80bf109e208c6968ce30d360ebc01b88292186074c6a148298b1610c434886930cd215144148d149047) (ReplayFast.packedGroup 6 0x33c0458483090a12246cc8ce505aa014c6bb917f016111b60e3808b00ba001c8c980791aee0a148948d56886b022c02e86670d2210c4257845b1a161b942fe84351b2e358c0e485f3017e31d463786c30d8e18cc3c2877b0e861cac272858d23b110d668586e508b612bc045818100de017433581c7017e1b1436386c90f0e1dec3b586d50e561d448ec852308ea040c21a80970902009401780dd0602474423644358d8e1dec39586c50f0e1ce421886670bfa12bc04584352312438c2f9846f23bb350c24491db9abe0b5466d44358d220fbc21a87f1834236b223ac05d095e116c21886c70ef61cac8ec86c50f0e1ce436a86c30f0a1d0c0e386670bfa1a4423a809708fa120424183e909c2434c8c44475899e170c22d84af0862022c8ed918921c617cc23a8d6f1a7618c43f851db811600441f78435030e351c0f08c60a3b310c421b843d07d20fbc8e190e29a17116c25784310116017433386911a16365c6b181c90dca17f42f980bf18ea31bc36186c70c661e143bd87430e5613942c6843ca38347046704d0b88b612bc21884cf011601bc02e81c70dca133405f91d90a46475404581c700ba02fc364876b0ea21b143c386d501b6033c0c0869308da062489482c30a52342c10191a11a194766363877b0e561b143c386d50d861e143a181c70192033c22d84af011601bc02e8437087a0fa4008847f030e120c0cd84df0b5607842f981f91a75475e0168152a3ab03548e9c66b06f6055a2d7c0d50cd616bc8e8c37b02b116be0e380db019e022c349802d0212043c161818b030e0ebc2d751cf9b1e42942998d1302d236528e6cd930b6e36528e5c1bd1a8147262b68428a35f17c48d751c79a8247163488fd51b25359625e84310d2201bc2d485230b4a01746b283e907de470c8718dab0879470e04b84809acb12f4348806f0b52148c2d2805d086e10fc22e85f31ac946be21e8fe109c9455e363877b0e561b0c3c2874308b6017434883ef230610dc2f985231ac2167c3259156968f1a4c85e8b46a16b42d4045805d235e36146b482890c96437a85ac2f305fa3582594cd711abe17cc85a4b278d2a026424484a50d221a4c5948b2b0c762c9a8e0c2d51ae51aee01b83ef0912027435e86bb0ef61e1c395874516a546fe1ba91bd8c3e2aa28ddc4c50996368a8dcc0690606037269fc6911a7e3f546c34cd78d2246dc7ea8d3d05aa335a8dbcce905aa35ea6cec45d08ae36728d2c09709020fcc012847d0d2a0c0c8d191a501b9435e86b8d1a969b071c0458b4c9b57117422d8dab0b6e36a28abc5ab09c92d4e02e869108b610dc8ab84de84f7452402e869107de2d4c262827b1af635c4325845b236b13948ab843696a701bc02e86910b521694291843708ba116c5a9427b86060fbc8a4806905fe017434880c9098a35ec22d9183086e17c4291859f053a16ac13d84e506d6192431c834307a60f3a6b6c06f0d22359c85284cb1a1a16a429981691ad946ce6c481691a2146c604a86c70ef61ba436187850dfe0bfc037805d0d26360c14491b1058a0b04016820304ba0dac1ba81511a2d46c617f869106260c541ec864b1a8a3f546d151af8116017405f86c70ef61cac037869107de46bc6b0877101b616a42d28523086e117422d8d659ada16dc6b54771812a1b143c386a30d861e1436e86b10116017434982bf05860b1400e802d040608346a7803b051e0054115807902160d6c22e845719ea35b43b88d64a35f0fbc04a805d017e1b1c3bd872b00de1a4434985f3230610fc29185a901b613141618d870406424a8d6c691099616a42d280dd0a66041c08185c6a34301742f98285143d367e17f808b038e017405f86c70ef61cac03786911af2357c8d08d77214a132c6cf8d0ea34301bc02e869107de17cc21f91830a4635ec26285a89b3f16a408683750a461b3a6bec4c50b6e16926aecd7d02d2343a69cc2f105f635825a9cd7b0b6e35f25a6c10d06ea1b3a417cb4d0116071c1d7882e969b03840768d38905f0be48d6900f1b4e12f404b805d017e1b0c36387850ef61ae439586e9105e46846c58d5d169a36c482784c1233633aa5a6c6910d2a1a4c267864b0cae2d4c31d8b4c9abb017405f86c70ef61cac36287870de61a9c21c827f051e004c1f58d5d0562367c10585eb00b20b1412851a1a01e46b46d384bd05f2017405f86c30f0a1b1c3bd872b0dd220bc03486c90ed61c5c36287870de61d0c0378303234636c48d091890be20a7413b827b04060dac15b863b07a1468617c809707d2004c23f82b70906468431984e0905f0be46d384bd00de017433386931ade17f410485f304c620bc21e836b06ea148c0ab8d1ea35b403c6d3845708b6367c7e78db0a35735bc33386931b4e17f45a2c5f316890b5618082d4a3370b248cd51a98c622f828cdc8292335468e04b91a2a087130482151a787e6469607c84a8a34713040838ce399c612028d0c6930d222c8a8cdc037013d46662d58594968336a434886930b86351c2d98b40a31f0db46b45183895a01741f79182a31301748c1c45b0871062602e8693152a0b0c6b7820d05f606246ae4cdf81d6038466f414b829602fa8b5c74309c1424e1448a1e84b31a4c04a82c300461a543498095057e0b0c06e820d04b141d621b904d8a46054a821c09708fa12042788ce3804a)) (q (ReplayFast.packedGroup 6 0x2fc364876b0ea21a6c2d6859292ff071c0e48d968457422405f418985ea4112036c06f031201b46c98107045612ac898889312fd08ae0c4806d1b26041c037822b1b2e471c26288931b1e429488f422b831201b46c98107011601bc02e81c904561b9405f86c50f0e1b5439c88931b1e01ac8078d91142a03741808d730c3e350c23980110b12061a50ac095230a2262449cd630cce1a4434984310be617f4447889318de2ce463a80dd0c660c046388d73063e0abc50a422b831201b46c98d630cce1a442618d8f0bfa17cc6378c750c661954638406d831201bc335869100da08ac25e88a1201e42941c1918721f60dd4578863f15d52286255869100de16940c090811b46413c7e78fd50b6e06d46cc8cf11b4a118c48b422b895612fc25e84b9232247a2036c1c70312022c02e822b11421b9405f86c70ef61cac6b28d6d0456062445081c70116017403786e5017e1b1c3bd872b1aca1a442d285a90a46162c0368b4d21ae3f542db8d45214a352a6a2cd4502f23692450c6670d221a4c06780db098a132c26491bb1ad636a42fe85f318de2ce463a861f077e18cc6cf8b8518e210d619782be8457062403786910d2608ac21a8d6f1ad61a6c0838b3f1142228c06e83af22a110d60e3808b00ba062411586e5017e1b243b587510d221a4c21a900f1ab60ebc59d9085167d356e035806f1ab6430e6d88d7f020e33aa6adc06b038e01bc348869b1146164c2d58d5b01ba0c048c54d5b8302041c07c8103236e35240da819f21851b763488bd2886b01bc33386910d2617f48f485f3111e31bc59c8c75075e1a6c3198d7f23ce31c2115c1c70312022c02e86910d26033c06d86e5017e1b0c3c286b90dba10d46ab84c31b6235ac34d8b3f075e35ec8db912905860afc01b8d5b003a00b410182c5050a08ac04d835b0246066c09c8d02886b071c045805d017e1b243b587510cce1a4421885fd086a473e6b7869b109e42ae63a843317a510d60e3808b00ba02fc363877b0dd2036c06786910d2617cc59c8c75075e0f1c34d8d7f2156098a0c4c4b3086a358c0c4806f0d2247442d485a50a4616ac8e786670d2210c422d84750be617f43938c7518de1e14319874309c9474604584cb0992363c6c885f307de460c8f08d0b8e5211b63c38738886b12cc0e38189099e022c037805d0d2210d42d485a50a461b9405f86c50d8e1e1c3bd86d50e721cac23a846d1ada01ac80790a50a662d348cf85c71b3e040c675c09506020372236c69100de16a4291808b038e017405f86c70ef61cac23a86c50f0e1ce436a86c30f0a1d0c35885a50b56359c5a68d170a6a369423284df090611b46d08b53812e11f2236c08b08da12246a18ce505aa35da23ac05d08b6476221ac1c70312022c02e84cb09921b9405f86c30d8a1b1c3c287870ef61d0c39c872b086a359c6b483ef23ba2d4a21ac08b038e017405f86c50f0e1ce437986c30f0a1ae426484cb01b6033c349843508b6368423a847308de187c0038d0a886b022c0e3805d017e1b143c387390de61b5436187850d62199c26585fd099210d46d0847508da11ba21ac693086a0ebc360c5f3167110d604581c700ba02fc363877b0e56367c2f991290d4e460c1428d588313133c045805d086a06246d98ceb1b2e358c6c781c900d6403c6c886e5017e1b0c36287850f0e1ac436a873923c20fa400986c1089617c403b8a1e9b6712c42568af699d7071c0c48435011601bc02e86910d261b9405f86c90ed61d448f4806b19d635bc34d8b3f1146164c1d785b31abe34ec180810301b933ae807808b038e017405f86c50f0e1ce4348869319d647448eb86c90ed61d4436287870e72071c0458db2a3a301ac04581c700ba02fc363877b0dd20fa4009844b0be245fe1b6826299d71b143c386d50d861e1435881c7011601748e88ceb075e062c001917e99d7403c36287870e72022c34891df19d547a633386910d26369c2fe869b18ea2cfc63d88a10c620ebc63f8d7723cf0c0419851e580ba02fc36187850d6201e40028a1e86631a4c04a82bf066203728f1c10303f1062621a808b00ba033c06d84ab0312365c6c781c9201e364437280bf0d861b143c287870d721ce48f0800723c635cc243c61f090e11ca8f1c69305aa0afc67082c50912027a8f0cd4308de35cc24482d519c11b068078d910116017434a83e9000e00441f68079030e3634142819b1aaa17ac02c8af9094a10aa0c4c4ab086a022c037805d0d221a4c0e386e5017e1b1436487870ed61b5439c87511aae403c8f081890d8236cc8ebc3af1a862cfc34d8dac9b67133c348869519d61a6c2c984d308de300c88682d5094933ae6d68d7f08de0b542448cea8d8310d402e84ab0116071c37280bf1aae01bc36287870daa1b243b5875123c2062423286c70ef61ba406a83e90022004c0c583af1b66148c22685f10d8136ce0e384ab01b603540678693169a213c68f8d7f1b660b0c29b91d6a3c3071c255808b1ade213c291919723aa34320c4d00f0d8a1e1c39c869123a206248efc69b17a506260e384ab01b6033c04581891b5a350c6bf51d18d861e14358805d000e45fe14580789aaf036c06786670d221a4c6d38d670bfa1a6c59f8c7b18ea0ebc3188d7718fe44a415f832b1aae0a144e64d0b9aee0b5415f8ce5058a027a23ac2fb0192) (q (ReplayFast.packedGroup 6 0x1a4c6d282c3057e080c16290891aa635ba844c08b00ba02fc363877b0dd20a24820825d06d6459a6d2c4cf00da1a5432b80030a4a354e348864b0d3631fa44dc6670bfa43ea36ec4cf00da1a5432b80030d2236046c190891aa635846c5869b11361b726b0c06f0d2216a429e853323651b760e3808b00ba0bfc05f86cb0ea61db4364876b0ea21a6c2c9864509b21b726a9c06d012a2a546b082ab05fe071c045805d0d221a4c06d84cb0586354c6c58203050a1a6c50f889b98f618c463f4829a13a344a0c1d0c518dd000e267806d0d2a195c0c1845b00de01743488da522924224001897f0b52169432590fb0a4616ac8d740039b4a4524411806d099e1a5432b90890306116c045805d017e1b0c36287850f0e1d0c39c80031ae6192c84b889b09c220a46c840039b4a4524411808b00ba02fc36287870de61b5436187850e861ac403684cf0d2a195c844818308b601bc88783af0005443e348864b18fe139434d85ab0b4a35fa6d2c4cf00da1a5432b81830862022c02e86670dca17f48878da5017d443e21886670bfa133c34a865700de1a44363877b0e5611d429185a921ce43ee32586c0a1cf10c433385fd0d2236046b08d8b216b1a6c2f98c74a09b022c02e806d21de02fc363877b0e561b143c386d5055601bc349914b1056062c0848011021a10dc8268d108307133c03686950306452432b9089216a071c4bf8d730992192c86bcd910c3e31da85ac06d0306452426786950cae4224411845b0116017405f86c30f0a1d0c32584e50b021382001c08b00ba1a4c0c58b3d0006003c03c830d05614226348869322962cec59f90858c662cf26d5cd8b0a5234420c1c431099e01b433386950cae17f40c18da5838e1b043258d808d831a4463f8c770c7631c20c1c06d0dca060c155808b00ba02fc21886670bfa133c34a865708b636ac3608da51ade358c26483af22ae438c5a346c18862199c2fe86931ac2452c3604dab80da1b945948da522c6358a6d2c08b051217cc8f24b29a2c636020c1c06d01b6033c34984cf16520afc16182c5006210c4045805d017e1b0c3c287430306369485a84cc9b4b116c23f84831a8b192c2704b298862199c2fe86950cae2ca20c1cd611aa608148d0406d80de1a4403680690606060c25584b30972061408380dd114618fc44c4185a34a36a20c1c183030a33c60e391cb238a25fa0c2c185030601b4181914900d201bc4608d451b4a458c6784d459b26041c8d1908901b933c63488d731af61a6c08388a301b923068dd827b090e1aee8b18524890f364c2618d8e84f735ec2618d76830b060c03683032292022c037805d0d22121c41180bf0d8a1e1c39c86bb030a421441785a5234a09ec84b8daa830b022c02e806d2292208c0c24487830601b48a4808b00ba121c41180bf1182364c2628d9691831b143c38739030601b48a4808b1a8a20bc26284c9212e36a2243c18300da0c0c8a4808b00de017441180bf0d8a1e1c39c84870d7735cc6c991a31181121e045805d030b02fc348869322c21b243b587510d8a1e1c39c818300da0c0c8a4808b00de35ec34d91a30b2635e41f7858108dd060e036830300d2022c03786910d2633c40c281c7038a472c081897f1a2603742d4853d0122025c4168d8f19c236440c186ba830b33c4036830300d201bc0c284871b4a365c6c7900f235a422650a8d909b4b0c0c8a4806900de1a4434985250b5246946ae83af167620b430f91ad1b4135766bb853d0a663572292c6931b4e35fc8078524890f022c02e806d030a443c05f86c50f0e1ce48a48da5090d0616678806d2292022c037805d08b6061441180bf0d8a1e1c39c90851ae6425c8d28d90a10b1b1c3bd872b0d8a1e1c39c86d500da4524045806f00ba1a4441785a90a46469421b919304f520be0458d7f105e425c6d6418599e201b4181914900d2022c02e8823017e1b143c387391b4a35cc84b8d91012e06126d2ccf100da0c0c034806f0d22369408180dd0d36228a6d2c6c90ed61d4403691490d221a4c34d8b3f0b260ebc2d98d3c9b3331ec631858d18a533c66788d99038e25fc2658d8e9b3333c403691491046022c02e80bf0d8a1e1c39c8d99090f35cc6c7900f090e36426ccc06d2292208c045805d017e1b243b587510d8a1e1c36a8cf1019201bc34886931a96356c1d78b3b167e187c31d8b390bf2369c2648da09ab735fc2658d769a974524034808b0d221a4c34d884f167e164c29183af0b5616cc8cb8d3d1a1e054c0fc810921cd33c6036914901161a4c67881c7239625fc6b984c91b22187c59d81830d7624fc67081af02e233ea678c06d2292208c045805d017e33c436287870e72352c6cb84c91b220fbc8f04d4b80da4524411808b00ba02fc364876b0e2e1b1c3bd872b0d8a1e1c37986d50d861e143588cf108b6032418180691a8a0ebc0c580110006003c8c48079056217c413f82c5233935168a48d7f099209ee364876b0e2e1b1c3bd872b0d861e143a1914904f635e2678c45b019e01b418180690116017405f86c30d8e1e143bd86b10e5633c46a28d4b0be20a7413b820b1aaa00ec14880789a97017405f86c70ef61cac22d80690d4e462414883e907d635546c6820b00b205c4019810f19f535162c584310d2219a42a28d130a52314c21e863b18b133c6045805d0b5b) (ReplayFast.packedGroup 6 0x3840c2847301ba19ac03686c1130511ce3488693167e2cec33384c30bfa31c2038c00301d603b4074869100e234fc6c08d8b0d363452038c00301c203b4074869119ae470423991491afe1a6c038829d139911ce00180e123b603a40768cd700de037c335869108e616448f4806b21861a6c45180dd0d722734360c32106f6060a35cc0030d2201d45e945918cce1a4421885f30bfa223c63a869b218511ce037800301d6038407681850cce1a4426185fd1aae17cc6378c750c66195436041858cce1a443498d871b2646dc1d7916316762cfc6d8861f0c7636a459c900f099206142fe40b380da0a744c1406d80061a4c03a8b20800702cc348869300da456c00142b187b22c4a001c0b3097e000c8988d97201e12f44504259a27a062e1f08183a2ce4592036c0b3000601b4037866b0d2212fc84d8183097a12e46d78095152a2bdc7ea88a107ca45ec80790a5070636441ec9164830702cc25f80031b6212f425c88a1201e36a2059c6dd000601b4045806f00ba33c40c19149226e02fc36287870daa1bcc39c82590b22062c6c98d8f201e364450a861f1a8611cc00880130906061c159819b058a0b2467080fb0165062e460913719e2022c34983af1676062c007810d05620b24878919f22c6187c29290a51b41164612c800319e2022c02e86dd00da060c8a49137017e1b143c387390d861e1435c85911b26425c6c88097209e13048cd8ce08b2309640018cf10116017436e806d0306452489b80bf0d8e1dec39586c50f0e1ce436a806f0d221a4c1d78b3b167e062c00885910d96458c31d882f087e148c2d446cb8d260ebc3488b3f098a1a6c41745918d221a4c59f8b3b0d2a195c8424259800633c4045805d0dba01b40c19149226e02fc36187850dfe0962243c06919e509666b991370d220f841ea8293170e2e3431983188307000c67886dd0116017437280bf0d861b1436387850f0e1dec37f86d50de61ce4374818304b2121c6c98d8f1ac6403c1448d912152350c2f883ed1fb63632243c003055623043728cf101161a4c1d78b3b0316003c15882c921e243f41d786930d222cfc02e82891ac242a212cc183000633c4045805d0dca02fc364876b0ea21b143c387390d861e1435886dd00da01bc3658d931b1e121c6b18d7300d6403c12c82891b22031c4148fdb1b1a00f41f6807908de118c241844f1b2a13dc29185330b5616446cb4829812a02fc36287870e721a4c2f88a1f0406004c160846f058a120c86f864909f11b2e0c1800319e2022c02e86e5017e1b2c3a9876d0d921dac3a8806d00de226c6b38d5f1ada35ac03584c31ade0964427869b0b26031c29185ab1051226e0c1800319e2022c02e86e5017e1b0c3c286ff0dba01b434886930512352c6ae8095113632a406980db0be22cf46b08c7b0c62437c162844b00620b026b0c6930c7618e459d83bf06312cf614486c30f0a1bfc33586912362369c34d8c7b0c622cf26aec1830dba000c036806f0d220c1c8868d77118211ac0358d9f0a4a1a6c45180dd020a0f9488e4d4b8d221a546bd8657195217c486986c09953025405f86c30f0a1bfc349822b143e0dac101916705820b14189489b812a1b74349889a8307000c678808b00ba1b9405f86c70ef61ba436e8431030632a41d78d63051217cc8544ca98cce17f4348869316762cfc638c63b1671060e33384310bfa1b940018cf10dba022c02e86910d26060c6b18d73051202542f98c6f143e31d410186330ee30b0416290de830701b40018c710cce10c42fe8cf10116017437280bf0d921dac3a886c70ef61cac36e86910306357c3b88d65239d1dc606d84c10ee20fbc6b441838006199c21885fd19e2022c02e86e5017e1b1c3bd86e90d861e1437f86dd0d260a2465480950306192486f8319058a459c160836b040609720c1c667086217f434885f303061b02654c4310d221a4c88385f316720f1c63a489b8586226c15f4c718cce10c42fe86910d2a35ac32b85f3030631c259ec31906f6459a44dc203058a422236ec00300da361c045805d1b02071c17f80bf0d921b2c3b587530ea21db436e8d83098601ac6c082ff038e01bc6b08d8b1652213c34d8d710a46164c12c85ab018e20a67ec86490c8a17c422746dd80da36040e3808b00ba0bfc05f86c70ef61cac36287870e72000c6c3806f0d221b748a48d71209a2ca422e882f1afa362236ecd8721ce13146b240038966133c03686950cae000c03786910d261b746a58829229242743258d53167a14941d78d5d0b5120a66a586dd099e01b434a865700de1a4444d8ca9038e0714414897e99531b9436e84cf00da1a5432b8003011601743498da51ac6427432590fb051202542f890df143e0b146544da58dca022c02e80bf0d861e1437f86dd099e01b434a865700061a44349864b1aa631fc59e83bf06320a246b68d6e9a971b74267806d0d2a195c0018da52292208c84e81c71a9542766c78d730c96403c86b4d4b8116017405f86c90ed61d4436287870daa452406484cf00da1a5432b800300de42742658d4b0a4942763498d770c960ebc59e4da58dba133c03686950cae226c265897f099e01b434a86570dba226c80786e501b6033c045805d0d2636946b18d910c960a2463b90df0c3e0b1415f8d729b4b133c03686950cae226c26580db019e))))) (q (q (q (ReplayFast.packedGroup 6 0x42f41dd822a8b5b36148ac8d111b56023c3674039909e095c28084312102017401c85ad1b0a023410490e321251b7634980db0db9213e21886670bfa420400186910d2a34a46988d250be6213c0e080711a423f5432b8d33168e192c1e48ca2909f17cc04780031a520a24075805d06da08aa414c0950006017434980db0586080c50f825f00e21aa422d88a08eef16a4299913b1a390576688815d19f11ae6001806f0d2219a40e581c100e234242d485a50d5716e42a1450180de03a4075909f19bd00e61f784b5011e34e4349809300de0664088825700ba02fc36286c70f0e1dec35186e90d5600e423acd0d02ba33d201cc693012601bc0cc81110212095c02e8209002a00e467c8ced05120dd48224373a1de44dc6b842858eee346a03ac00300de1a4c03a8d2b0fae024c891407580de1a5403a828522920c0c35c89830342133c04b847d0902469c8dc428580ea000c037869306e60a1404b900f090234bc0178198850b0dcc372807500de0a1435c830108271a4c049806f0332044412b86cb07bb1a4c049806f0332044412b800309360cc630f83dc850b000c24d806f00ba1a443498d2f1a4a34c40d0806b011e12e404a912905aa0c0415f8331235a348c66a80dd00e234dc102828501c20ca434d8a1f06ef18c44ed43738dca01d4001806f00ba1a4434984750b52148c414846b012e11f42408483006200bc1f483f3205634b469290db007a115c25e843f0e4e1ca439787850f0e1d4c39086a30dda1054209911b0006126c2e5805d20fa349c10490a922120054142837706e6140486a482980ea1a4403784750b52148c2d284310dca19a44148257105f150c2dc9008905310c4840800300ba349469881a10be60fbc894843f1a461cbc10282850ea61bb412f44758cce10c42fe86e500ea000c037805d0d2201c423a846b012e120401783e907e640ac6968d3721b6115c25e869b087222e4395877b0d8e02fc0708829209e335223ac667086217f403a8003093601bc33586910cd211d442782570d720e0c2a283010b5a187c8718dad1a321a6c417484f8cce10c42fe800300de1a446998d251a6e0684083869b0be6025418088b701b911d62189081000601c43728075093601bc02e866b0d2603b444d809304ae066435c838302220c042d6884f011a02fc363877b0e5611d4294907e913703b421890810006349469885f300d91ae634986b88343000c8c6407580ea068406d80d52292260c12b8693019e01bc0cc802d0cd6226a4c1c003093601bc69991a32231068600180751142036c067806f0d26068454a8257033200b408882c31306403c8d18da2952b34cc2618d2e9143036c0678003093601bc34984c5099234cc6d481990c3e00b41618d7a8343199c21885fd00ea036c001806f0d2219a40d091a31a6635ac6d885f304ae1a6c68d8545105f14a462e41a1800601c437280db019e01bc34981a104ae066401681110dbb0b0c4c145ad8cce10c42fe8d7f0d4216b20d0c4ab01b6033c001849b0d2634946989119011e44a416a82c31a46335410180e1234101d606d80d5019e000c0378693034201d40388a9505fe228412b8199005a044441786dd099e17e42664a958006068403a80710dca2a5203ac0db01aa033c001849b00de46b426480750c3e368254ac0db019e01bc34988a104ae066401681110586260c36ed00f0dba345a4c1c00309360f7430f86ca914303b425580db019e000c24d805d0d2634bc80791191a6244a416a82bf011e348c66a82c5017e00ec24490c1013d068633581a104ae223c06a8693019e01bc0cc802d11370a7444bc37d0e7d223e34980db019e01bc0cc802d0586044412b80030936223c2648897039645ba44bc2ff0006126c44b86a10be643f244bc0ed095601b4365c6cb1a31223e12b84310cce17f434980db019e01bc0cc802d05860bfc088802f08b603b426784ab0006126c02e866900e213342a2847f0906213c6cd808d017e1b0c3c2874309c2137c318869118ea1634628484f9a3e057468246a18be6357a2d6c6911abe343c34d83751601068607684ab0006126c02e82ff0342452483e9119099201c42d68d368343000c17f845b086203b4255849b0cce1a442fe8d250be61a8488c84c9034234da350c00300ba44a416a8d2319aa0a1435043dd87ba343a417c66b06fa09f2415c2fb1abd1ae6049905b0332008408886b901b920a6001806f01d203840768d4919d241bc699477782ba340a38ecd2f04ae066468b81110dbb057467f46cb82ba340235cc0f9020606e2355c2571a1e1a4c049806f033204441eec15d19ed061621b80b3a0c21ac203ac00300de1a4c6978d7721420662038c1cb039e347c12b8d3680db017404786ab2305000e00180ed01d603a4038806d1a7e2ca46c5406d80e201bc00180eb01c203b40c2806d0606468c0598d910c3e01d414e89c680eb000c03880b301da01bc036830301d603840c291a300e902ce03883af00da1a4c059406d80e201bc00180eb01c203b40c280e901be01b46708091209e364430f889708e6130c06e86b9138e0c6c1918321142e31dc5c383dd0e3a1c7c3bb8fc08d7301c4037800301d60384076818519c2413c03acd910c3e01d45e744739ac6199c2fe8d8f0be631ba036c06f0006037c3498071075e20b441580ed01d6) (ReplayFast.packedGroup 6 0x3544102825c8663000c65e80ff00ca35ec0738cdd008e0c8e153808083431a446bf81738d362bc20aec6671aee17f43508ae8816f1a4c5518b33028e0db46864011802246340d080b701fe05cc008918d016e0c8c0d080ff00ce0cc46c88d41142a187c06e90bb02ba24fc0cf8ce086634294218918d07ba458c57b4323834203fc191817382e603fc033866b06f60544013801b01ba0c848174323834203fc19188931b1d0c8e33385fd01fe019c34983af066235a46d085f3168e20c406e832301090cc633385fd01fe019c34883310b4a16a429a827b0b8d0cc61d786910d26187c5a8869b235502de064801103420dcc05b83310996130c29b85bf21b10cc60d080b700ce0cc42cc8ff1217206121b9c011034212ac033806f20fa0dcc85284c5215e11d46c88d691b4200e405f86c70ef61ba48c7910888eb019c00881a106e642941ee84138c3e11ca1eec6931f850dce198843109860dcc6c88dad075e1a6c5a043738b860dcc2928d9686e723048b18d410b66187c63143318192199c2fe8285899a09ee15386552076185a0d0c0030d2633047e18cc6830b0a9c8174173a1763fda05bc06723a501d60238fee807336a40788d468023019c037907d00061a4465e8d791a4e357c07f80610972004401c8075017e02dc8528fd50b5235dc6bd852307de1a84073843f19ba1cbc02390310ea60a8413f86ed21d6354205bc003197a03fc6b980670d2235fc34d88a301ba021433586c080eb35e425c8d5f00c21a4436386c90ef61dac395875100ea02dc6bf4075800632f46bc84b91ae61a6c2c985ab21b100e60018cbd1af212e46af806100ce01bc3488039017e05cc7ea80751af505ce0018cbd01fe019c6bf816d0862230407390ce82db199c6bb85fd0d42428a01cc003197a12e46af806101fe35cc03386c70d921dec3b5872b0ea200e46ad83ef0d4210fc291807f0036054a01cc4b90d36165c29191d4802335e425c8d5f00c2000c65e80ff1a4e019c037907d1a7a00e400880bf01c6337404880dd02bb011c07f80672176020418d90be802312e46af80610d221b1c3bd872b002202de85285a91aee148c1f786a1087d0046364876b0ea21b143c386d51a7a12e40018cbd01fe357c6b98d7f0d36164c87685b3030e1644008917c807334f46bc84b91abe01840378667007202fc0788d7b04f6131426186a11afe17f485140398972357c0308003197a03fc363877b0e5600e46bf8d5b098a0fbc3508d7b0872114c6ba8087809a0a9c04340398d921dac3a886c50f0e1b5425c8d730d3600e42cb407581ce337402382a7206101be03782f705ea358a037c82b1ae500e629185ae8007000c8908075000601bc02e86910072025c807816d00d245241b9815d016e02f40e08071099216a42d291c308fa1ae429183e907e6120c12b85351a5234bc6908d9d0b7610dc69987271fbe06820aed00f012e11ac001806f0d2a1a4c0ae90991a5e06640178481098213246d186571aa62bda0aec09700de0174349818502e60664280802f0222120423f84ab09821324241815d050a02fc04680891a1e35fc66e906f11010a1636187850e860a140d0c45b1a8905ce001806f00ba1a446948d0720fa03ac25e80bf0d8e1dec395817323860fa41f98d2d08ae10dc29185290b5234da0c2c00300de017412b8d2920fa03ac25e80bf0d8e1dec3958173238600bc1f483f31a5a115c83a4173800634a434a84c1099234cc32b8d531a6d05b601c900f00ea000c037805d0d2205b405b80bd00e213242d491c30d72148c1f483f304ae14d46968d291a5e34946ce803d0512061403c416d8072403c04b800300de1a4c38e80750072403c04b806f0cd61a44349866902da095c0cc8383005e120444784c10992346c6b58db10a8a0dd434d852915c505b669c846b000601746948d2521b612f40758289221605b48e183f31a5a115c8f286a90016097a0b6c003097a11ac86d8d25201e199c2fe8891105100e601c914903421a4c049806f0332044412b86cb007245240d08693012601bc0cc811104ae000c24d9149066100e601c8075000601bc34886930dca05b40498257033204440b981cb00e2345c265877682e701d401c86e502da1a4c049806f0332044412b86cb0dca01d401c816d04ae19ac1c183dd097244ac349809300de0664088850104ae057423a808f00ba0b141449167208105b6001806f034234a46988d2f1a4a023c25c816d039601c48528d0682db0a2407580950006126c02e8693017e1b0c36386c90f0a1dec3b586b10dfe1ba43a8816d1a0e0dd4115825d0c62080c3b8416d851203ac04a800300de1a4c8528d370d36104c016810f05820b0c67782c5018e0c54189816d02e6192c1e98d211a6a43dc6994413800601bc8528d3700d601740a8815306d6148c29b825d0b2a34d4002856700f100e601c9149082606822d6cd850c3e35c201cc43100ea000c372884f04ae00e403886b9111e228201cc0750dca213c349809300de0664088802d04ae10c434886690dba00e42d4882f0b4900e63728075109e024c12b869300de0664088847500ea1b944278257110a1a4c049806f0332042433583830a0210c484080390b5a44ac162889a910b19a421885450cce17f40478d191b5a438c294888491370a2421886670bfa017482090df0be6)) (q (ReplayFast.packedGroup 6 0x1cac2398649236a4524034845304b111ce07f829b06060f8c1a14331a292000c3498fc3197909668198d74802b00448a4907d00d2000c4bf8015198236446b98d411b2e0a6c07f84b71046187c44a849b1b1e425c39c87870d8a02fc071905d19c10056008914907c600546a68d7f075e0f5c1984015a2c61a4469e869b07ae2e32008c01500220964695441383b6429200ac011002a104c0018cc101fa197c335837b07c23f9484a8d5506c633ec1ae8a27071a28f221ac04d1fa1104e00a8d6300223604177806101161a446a081bd01de44c405f86c30f0a1bfc20983db050e0c64324864b1b263f740bd91cc882735040de808b1b0203bc6b1806105de44c405f86c30f0a1bfc1f28003198210d40808fe50826355410283db143e0c643188b86886b365c6a08d810d2a195c6c985c30b66192c632441380063304032827f050202040258d5482e71a4c1d7817286e71a4c2d6914b20c90cc63498b1285ab1a4434d8b8c8563067c485428580c245fa13dc6070101060e1ea8a9c82db012c7e8415d8d9202fa05bc0030d2632f465f8cb7075e0ac200ac2590023000c34980110196035c06280d9037600546958d31196a3494047806105f6463489482d5057e0b0c25c8d2319aa0b1400e8041016e01bc07380e31a663fe469040b7800632d424184891a663f5c19584f8802b004406b80cb00061a4c05b8cc1002a060c6b94015816e00446b18d91002a19ac30f815d070605b20d0cd931b221a5467084a5036a12240cf892282db1404689415d8006330406281d3054e126a05bc01101ae032c001866b0d261b9405b8cc71ad205741c18d1906ea05b46bc81838d420b0a0b6cd6900c2022c0dd86910d260ebc1048aaf15521a6c31f86330c7636b4555826303aa1bb432a8753007227a20aec0b70022074c0ed913d1a8e36b434d815d075e35e416a8ce7036a067c8c783e30b5d05763488693231e2aba05bc01101ae032c335869303060e0c05b81d502da0b5416181b50d42000c65d8cb3196e0574657416d802202dc0ea866b03060e0c06280d1050a41440b641738c3e41920b6c66b07061a4c0da816d075e187c55e83e3163105b66af8cdd1a1e34f40aec375033e23f205bc66b03060e0c00a84310022035c0658693016e0b0c35080030d2232ec6598ccd06ea05ca05bc6bb1abe343c1ba81a0802b022c00881bb215e420437280b71b22358c6c78fe907de17cc0ae8d13021a05b430f8d73238244a46aa8041002a1a8c3c386c50e5202fc85380e322e105b60ae8d130cd60e0c6b18d8f0be6199c2fe90f282bb358c6c785f30cce17f40e98d4108e6187c6b991c105aa067c0da893c816f004433385fd01ae032c33586910d2602dc6b490e302da438c33385fd0d22076c3f840b7816e004433385fd215e022c06280d701a2032c335869303060e0c0ae81d506620aac89482d5057e0b0c0da82c504060dcc13d8d671a1a34ec8ed8d4f07de04340cf804101c60054292809a84f7000c1ba827b19650dce001837304f632ea1b9c27b000633146578cb70be6067c47f43318cce17f413d828482bb02dc00886670bfa0314068827b0b2102de00886670bfa035c065866b0d221a4c05b8d6921c605740b6c3831a320dd45538afd16020ebc1df86331af22aec21a8afe82bb36a434881d303b6351c2e18dad0b661a6c64640b78022199c2fe866b0d26060c1c180b703aa05b404c82d502ba0cc47e191da86630dd41b983af1a1d0576349815d075e46f2142c003197a0ebc198416d8cce17f43488695094a06d40b68d6b19b634ec2448b27033e23e41e3892882db1a5425286b90d4a2ba205bc66b03060e0c33385fd0d2a02dc0b682d5094a11d20c1c0110cd6074c1bd83e3030505b60b68d7e8023000c3498011012a0c0416182850d4232d2142c6930022025418082c300060a143508cc0850b022c3498011012a0c041618023057e0b1416a9129038e0a1424084130d4303fc011801d0645104e0018413198d120608384c301b9104e00184b91976018420942858d26004404a83010586008c33586670bfa12041c182850b2e1a846b48d1921c60dd457446a18d2a0b5425286670bfa11d635084750d731a54252869106ea346c6698d1709122c9c2f983c718251a8616a82ab0d222ba435291db0d4235aa352c6910be6368c67286a189122b4c31d8ad8850b1a4c008809506020b0c011912905aa0afc162808b038e1a8407f86670bfa0a1406e46a1a10242bc0018cc70826165c2c845af8d221a4c48188f5077e23da2cbc107098a0372240c6930022025418084810585164633385fd00061a4465d8cc5216a3332292c6a50d79120601680230cd60dec0a84413800632ec6648cb9195e0bec020848901ce01be8a7809e802300448c681c7038a25fc6c88d731a26429420940118cd600441c1918d00de12046c88d631a26187c280c37115d5126e0018cc100d6020402480472172444449f44818cd60e0c240836d08e912061d78693154511f647a83c1120911d61b78d0c86e71a4c1ba8d1722da2d12198c0030d2632ec8df8cb2816f0ebc33583830cd2151405b406fa31a19ac008838300de000c3488cbd1ae635e46af8d0f00ca03fc030810d06ea12e40ae81a1099616a42918b4d02921b443b586eb06623f5469e80e319ba011c04082a104fe) (q (ReplayFast.packedGroup 6 0x19ec1b3427580d209d223dc09708f511fe04b847e84fb01a413e427980d209e213bc06904ed0b0e04a82c28577025415d42bd812a0af215fc095057d1b0604a8fc88583025416043b58d260ed234fc6910d3d146e33c851a889701ac225415180ce05420abc06702ad05660338158810b019404240af812202ba056c09101590556033815482a7019c0a945ef8cee17ba290c6790a41147633c851c8a3319e428c451f8cf2147a1b2c67b06c90da633d836887671a4c1d941938126064a0c8c0930321065e0498196889b01ac226444f80d6113a224c06b08911aee23580108d7312bc6d94071838e01c2352c00321fd1a8e33d90008d430fe47fe465f809a3fba2d7c0691f7d16b60018ccc8b23000c665452580063322280c003198d126e0018cc488eb000c6614473800632fa228c0031979104e0018cba87bb000c65c4373800632da1b1c00319650cc60018cb08647000c65742d5800632d2158c003198106560d7819485431bc4159427b8c521a5a12cc1d30333019c82b419581ee02440578fc70159062e31682e2830b0db401f4183a11e1bca0b9c04b1fdd02de010802f0895020e0ea85b903f10206035845080fb1d4c38c403f85f601840e3915d208a1ba43bd8714802b1c6c3a04011800619ac34a86930022060412b801507c20df403e803f198e36446c28d1920e201941ea8a9d010245246bc82af02e60b94171804701ea41b2040c01104ae00fc68c80811a8e074482d81a902be3402040c03f002a361488a8d6907c219ac008825706fa1a4468c90711b220f545608693153a1ff40e5805f05e2060403e80ef010235e489582c50c7e4232040d045055e402a01fc011030219ac12b837d00fa020405b801101060744837808119c2416c0d48cfb007e06043eb805f002a36040018cc10d26024c0cc802d0336023c6b18371050e060c0c28d7322560a94899418585de039482282c920e5060e04080151b020a1c00881810fae0dc4335825706fa25e20b9c6910d2627bc4f683bf13e9020e00881810cd6095c1be807d002a0f840408d411b02020c6b180b7a2924612041c3db03021f5c1b88ab68103004400a866b04ae0df40c540158022060400a808104fe28d414d808281030054034801104ae024c3358693010207440cc802d112d020600a914900d2004412b81810cd61a541f1837d032a01f44f9873f05ce020c00e80f90101020e00a91490006331c30f8cbc802b004400a825703a2024c349819920b606a4041801b00420612041c0031966057c65840158022000c00a8cc1054e000c05b8cc0802b004412b866b0706005407f80831fd902de04180ff20cd020e02480930d2644ba03ac04b054100e602f80611a1900560c0807d04ae024c00186910d2632ec6638cb306ea187c65e8301058600b481581d915e21a6c6664011802245248c68011000600e4660829f0072004400a80751b0245246b98d910d2a187c0418d5505c60b1c14689568107000c0418cc080eb000c12c8cc08073004401c829f016d00e603a83af00720054008914900d219ac34980b704f60ac41be837302e6060c68c42b19fee42e48174183a0e2060a13dc03907c102de03a83af0072000c3498cbf07c20f5458940758022452401c801500061a5465e8d71016e0a5c1f082e307aa01d487289fc816f00540018011229232f407e806920ba00448a480391ae200541ea83e11af21a4434a8cdd05aa35fc7ea86571af61294325848916d100e60088015007202dc12cc29b020601a404240b7875e000c34989f9198d00e600a8103002245240348003197a0a6c82e8011229233740018cbd1af2005432f866b0d2a02dc6a883630072012485c804d19ee35d425381a306ba122c47140bf83a6037205bc29b010701a484840398536040c84540158022452403480030d2a005401c8cc11b2236046b9861f0106040405b80810092012c02390b905c6439488888de816f000c14f8cc0810700e46c88011229235cc00a861f1a8236041f286950cae364c32583db174100e6008801507ca00e404180b7075e02fc080807f80d201fa0d0c20b04a102de08083e5229201a46b88d3d07b202dc69e81b505623372041c011002a0f9401c829f002200541f28039229206841d780bf00d2020a0d0c6950cae35c469e8d7b07b2192c5c440bf8d26012402390b92222241a05bc047053e020201cd149016d00560088003002a330419180151b2200448a48d730c3e000c66080ff05363504034905d03410056008800304b2331c191801504b20f740018cc701fe004414d91491af2071c411830320fa11cc6d48039096602fc13d833087bb017c0318d1908263682198c0ff05360c0c36286c90f0e1dac3798717228a11d48b4427ba29235e40018cc700d2080c10382771ab2012c13d425980220cc412c83dd01fe0a6c8a480691a7a038c82e8cdc84b3004419882590647195423942598022452483e8015066203fc0e3882300d209641d784730936140426583230bf2007c22545018d26420405f861f1065126e1d780ff05360c0c36286c90f0e1dac379871708ea0cec162861f056911d61d780ff0536071c181806907a60cbc8ae919d06d609ec00e873e84b30a6c8a48823060601a46bd84b904b235dc35085f904ed096607f829b0d22018c1f780bf0d861b1c3c2877b0e86) (ReplayFast.packedGroup 6 0x1e6668b87dd012a3de41b88f148f2f343444e45a19a1a2274446880b0b421e5c3cc857f10e11e6604880930d1e06dc09a83890fcd1e5e2d087970d1e21f23cbccf70f2e1e6267bcd1710161f7406580c1004e00640fc813b19ed228e32883e08b4316842c5869f1145346668c8e8f090a3a2a68cc48909163cb22d0c5231016033c0658d190b421a7a68cc5231a2e1f7406780cb0b4e02540498d191a360ebc0a38f189a373c9c1b88f80914722342c688a29a333bb41b88f449a2f033401482750c1209f2327c64f09f5345619f83e69a2715dc7f54d1182ce394a687c5731fd515c62b88fea9a1b0e5440547978afe1e5a681c6251a1933de4128cf7075e340a384c6e90e1121460488095065e2142682c091012634125a2c56d1689340e04880931a0633da686c097012213b42524d098b961772412c095104a34240cf81a31d8d34264128091012a39b40ce8e9c9a0f025c0084d0583e606d2681cd0306ea3ab477481a51cfd340e04880931e723af40d28e9090a3189c1724825812202540498e931e76069475f47ff90a220941df87fe90a30eec1e388509a03228c1e3880a99ef02440498cf599ea33da3eec027019605423d3cd010fba0e7c3d34d0187160e4c3d14cf599ea3b2c0d18ea099ef33dc79f4cff80ea0f9a67dc4fb094933e60488093036933de76081a51d2933d60ce819f1ce133ce182821304ed33c6081829504160c0c128833f19df188c34b4ced8606082c14a8276933f014c058421b937a26ac205899e8433086410d867299d3023417689e899cf082c14c827699cb12e41f785f3087d338604784b70e2d337e17d81cf216d16562d88594892b125434b4cdd8206075406e4cdb8caa130c27c4cd9805e33047e2813a893f03f424f4cd78ada2aae2818aaa99ab172c2ef4cd38912121473941699cf605a4731409b8c3e026a666c10501ee39e2665c055027d332630f8642998f04748144cc58c3e37d2661c059006533062e9867283070bb41898183228132fe2f786290c5602d265ec2ed040e0b1c1594cbb81b6032413b801d20cd32e63258318996f14cc65ac4cb089d328e2638ca299670aac1d942dd85ba0d1607c80b0867b0d14063833c99630d4c1d94caf815606e2654c36f1e1d05062e485dc827b050400d813c99470fe422547638e321d8a217c21f2019109e213801f085d31c607d80b098df014c24b83f30851317633785ee982719f43464ba1869a0ee25b4c24706cd2d461a68364969b107c28f4b4784820da25a2c5030a352d0620f85ee967f19ec34b4b3d83e60f8a59dc23b112d2ce633b827a966704cc28f4b298ba2173c0194b2783e207ac06e4b21826a0d9a58cc32f07c92bfe33b869695fb0d341d94af7865e195a560c20d05792af609a8368955f0c9c1f04aab826a146a551c0610e5e42cc82590b70016097a54ec08f09721c5a54ac053015d0f461d783d0946b2d4c87a91c2943f28d40e28a1e946b28d477581cd1e8d28d60e581c7039e3bb20fec10503f9287e0e481c71e4d28568708728816710e4059807887970bc41ec83ca93f319ec33b825293e718b425349db8546457a4c1c11d069a0642043c0ff010d25fe08881d103520642482c24f04a20d3c1b2409b85ea082404d48ff81ce010c246809e8ea70b1c103875291eb0cfc06d84f891bf022c03082fb038e3362460d077035e013c16e82d9204620aa1fdc3fd07f619ca45cc731086d22de07f87369143130c225489b8a06146244bc34b2019225608391729127194434b488f8d6e1b7c272488583b60542440c01920cd213e13f9066817f019c05f4833820613e4329869690630b6c34b41fd8b7607f2417c2dd0d2d20ae09d814102264032414c3eb086d208e29181528ffb189434b47f182a600bc22447d787ee10b23c5c01b1fd91e1e1f884488f0b1b2c375477f8c92185a3bdc48d01391de6216862909491dde29e84488ee7193c34b47718a6611223b7c7170d9a1ac43988079000e10da3b6c6750d2d1dae38b916a8ecb148c2d0475d87e202023adc6b300f11d561f584388ea70bb487482b28ea300b408c836504a91d362f5842c8137026c86882b28543023416382070541127e025906687ef0fdc1fa867285bf014416f849f0161166e2cd869e8e9317a434b4195809e06523a0d0b108710a8617682a080df0224037473f80c2287a115c06104551ce603590028e6f01247f6406d896a01b2354c0630d511cd604691448e57023c84b472785f62d32392c06322111c7e25b90a6890301ac240471d895e462238dc2f5219901e602e807884bb018412e409f8112027a159c08d0565061e04581868877018c21d443980c610e204dc089013511c60478470886f018c21b443f80c610fa21ec0630879098e030826284bf018412f426180c209820a4c05f029111be047846e813b022404e42b7811a0ada15ac08d05691c663bf875a8e1b1dec38647178f0a45d2387c7850ec91c2e3c287368dfb1c7c38546f38e3e1bf2378c7550e991bb63aa87348dd31dcc3ae465d8f161972372c71b0edd1b7e38d87488dbb1c6c39246d58ea61db2368c76b0ea11b2e3b5870e8d931e1c36f465d8ef219720c4c3af038e0bdc1e540f580c20622023c0f5008e419a243c4c3090d1b1e034873e8d8b025480a46c380d63f3205ac091016902c604880b086cf)))) (q (q (ReplayFast.packedGroup 6 0x1cfa6b0c2f5218d218606a80c30932218427c4d538c4e1a5a6a4c2811a9122d628b887f0a2e35ca457c021002e19ec33c813e915b03540328025114f470c280c6bb0a01229672d848b1b99220e336854290ff008400b8b3f027d21e630e861b0b9a17ba3a6c0d30186194430e862b067d196e01280170e99196632c8f4303463a9232cc1a5033a3a62295c65b0cb214aa43bc5031699219631680ab0951218601280170c4a188c215485f90be374c6da819f1ba1217e42f8dbb034637f242fc1a5033a36e242dc2290bc1203606880c303fe1eaa3f7c8ad10191f8e1d187a48f87004c00280b28f4301a403383810f411ee603587b908b6118476e47b980d601943d8cddf08a637723d5c06700ca35823d0cfeb0fde01ac03387a10f621eac22d846102e2059c75a85171e511eae3d88feb0f4215bc3f7880110ae051c3dc885b05161eac3e1861110be219431888608f730344061806900ce05c40bb83891d623bbc3f1813503f11ec67f587a10fde0344061806b00d2019c03287b11c5a37a40af81631baa380c28b81f91c5604d42298d708f633fac3d0856f0f6220043dc88568f633fac3d0856f0fde01ac03287b109a6136443b87b91032200c30886050c4a2044219849b1ac91ee60a387b890ef221c308860511051ee6033806506da37ba3d8c06b00ce0194406887f028e0e446f987b90866182445347a18fde019c0328025002e35d445a87a1085a1ec4406885b10e6354c45247b1804a005c3f788b5085a21dc3d888010f77019c032836d06e237ba3d8c06700ca136443c86110f4a1ec46a987ba90f3019c0328879103222bc6a9c40d06e237c23e1c6090c0a1f0a43bc8b50cea21dc3028391100222b626c881890ef09fc0128017085a185c43b88ad0722019440084d3081a200c23a87fc90ef21dc3d847a18fde35d43d08d529aaf15fc42a47a188c21e8245ac60f116a355c3dc47a18006009400b8d79085a35dc30787a09af3059c03580671e52116c400836d1e3935de0128017085a359c2144d758fde19d4034806700ca104c68985231aea35dc0b38f091ae61a5a6bbc461100200f423080ed00d601a4033816707223c2c03c84af07d61ac483084369aeb01a4032841300d6019c01080171c5a37a4257815f02c63754701813f027606bc0cd8dbf167e039c6b98e2b08a60fac021848d086e285404e4d73804a005c2f3842c8f5720041c887aa9ae320041c487e29ac71f141294d578c161f0e3d584d90f8522d6300860b1ac6355c26c881904b622d26b1c6011ac522b6407825b115935be03580670a06150a43bc87704b620126abc80d04b6229a441c7b5100e096c4414d5182d637923f7c7ef1aae35426b0cd5b1ac205bc6b5c1631b9d35860338d5b00ca35766f2815f1ba5356e0bb817102ce3aba0a4c26320aa05226abc0d501a216926a8c0650b5a19d46a886970c9f0354061864e9aa3019c0328f3702ce397a3f7c6910cea03540618d5d0fde355c33a86911ac2356406880c3004a005c0fc81350d2e0da41b285e90ce2241428f862d08551fbe34786090c22035406184fb01a201ac03380651ab207e46a78d510fde3cc40b38e569aa3354440347ef80ce01946ad84331022051c1c48df70fde05c409a8eb69ac7200412d885e9abb358c06a80d10186357430584fb1ad635b60ff8d589ad73584061860b0d22034c01280171ace10a46b4833f07c135a6315824718bb31748064d678c522cfa6b0cd4f0f41357634886751ac21dcc6ae4d65967e1e866b2838907221e826b2c7a5073a1f6a6afc06900ce0d2c1bf4d5d80d2019c1c08025002e10b46ae8025002e10b4034806700ca357a6b0c025002e10b406a80c300d2019c03284fb1ac1358e06a80c300d2019c0328025002e184430784fb085a35866a78d5d1abf37dc7188e5306e22004402840d101d3576035806702ce3cc479684571ab735444004d5980ce01946ac8df702c638426acc17702ce3bda6abc77309f535560348d5505260a447b34d5580d20194713828d1c2d354e42a857f10b535460348d5106de0dc47be4d5180d2019c786836d1e45353e0348067070135361538084879707041e54d4b87aa0a1c18c4d4985de1cfa6a3c6a904bd350e1a983b49a8314dc0a94d3f840a34f617e825e9a77137c3adc75b0e8d34e602690368e471c8c39d4d379ffe112a69ac5f919cd34ce06c80c903fd34b610982d70d8934ae1f9847a9a53409413a4d2380be07344f44d2181ee06ac0564d1f8a1210043394d1d822600741a781389a2f0bd41314d0d87460e644b74d018cf63f1a43ec1f510f933de0da81b9022240a244cc27106f521f627785c290e3019c0a9802701b9207e03482770052037240dc6930d2d205e281867290271034405c5cb0bb51fce1a8812f06cd1f9e31680ab05c91e9e112830b05a1185630a87a70b4219d44288d070fce1f143de47e78bb2185a3d3c5a10f4e0e4440588128f8b18ac34b47a790a2206c3e287a710a2185a3d3c7d3070e1fca30ac5a110a218543e987a7103e1f9c3e4480b8c62205a3f3c3870fed1f4e04880950c56091c173479981220254193879784760b822d0c5a110591e3e1b78f688b43202c2d08d050f2e1e647f5878f0ae6161c3e94779812e024401580190ef2128a3ccc7e70f320abc44c47e79a020f8c7f585b90d3d) (ReplayFast.packedGroup 6 0x18ec6114af78c462d4c23f84c115ee24b215ccfef04aa413476c8c29057209546e8903085731894622832f0c4a0ae2826cfef04aa2d4c23f80db098200c460f82bd185232c4531903187162b6a60fc62715ed24ae60f858312553fbe12a8ed91fde0e845bc4fef87323b625f3cbe70b02307a76cc25514c53af61c28aea84ab1a7c12a4aff8c4a1db2505c6271035253e3118afe8bbb08a4113894e89e3161c2ee425589e23af4312847f003e00bc31380310c4609541f98a0b027e3c642c28229175e103476c4f198b0a2fe2505c4f10c4e18942c28a0a9db3049c76c4ebd8c4a414274acfbf1a4317f4303827489e33fbc2784bb3882210345d944f18b0e13c46908e9d14f231e449f90491d79348627889398afe318a2eec57f127113c67f78aff09e23a742c385dd1a423a5274ec4c12061348682685c30b7e34842a380db01923f0478c8e9d128607cc31d833b0c0e31ca74ecc130efa1d641cd8e9d03e6415274ece9d121541565ac881317053c666408f19128941362c2891d0b8630040f9904c9d2b13c42c3905109da170c82a8a7c9a43470c51a801f1036348474a505591ce07cc1d38a3c9f930e9c52545dd89e241647e4905b09da16fc2a38af70cae0cac82a8c130efa1d641cd8b830bba263a82dcb5309822bdc2c2904d209d3f2682c84f10b0e161453a8a7d11ce295c05584ed095216fc20285471f92202a82cc4f10b0e29fc2c28c81128a300c27685c31e3307cc78c504d87362d92278c4f1209a415c2bf8dd107162b92828c58514ad13c62c39051065e3f045a9857f12720ae63f382b909e14146826905120af15fc633505597160e5c4e550518afe0e6c5c0504f8b0a3002826c57f14e541162c2857f17ed40ee2bf8c68a0670e944b8503189da2d4a74ec0971d3a206c06d80d90cca0edc1d98193005a0af2817c0f701593a768e1801f1d3a21f405650258b0a249a491c585124540566a48e6aa0170cd41f04a658b062992804c2670701400e06b81f6a00315fc4a54ffd8afe23a26e8cdd119613fe627685be9faf3f5c5254dd18d8a37427fbd07913d529562c48a549fe3014405a492d8062007c4964fef8cea206a496c40107e617bc306824c923f10a42f7491b923e3fbc48d858112593fbe2c1858917d1247e2c2857f0b0e247a7f4c051015d3f7e49a858917e11c26384835e9fbb0e7c4c84f9187363e427ecc23d05c53f5e31d8a429f9b176c7e4c78918253f0e20085d6936f0e5c4db4989873e26227e0c4c10cad3efe349835319813e461cb89d29f1f041c1f24f81898213ea7becb87071e2baa518c39514613de68e184c10951375604b8033027237527b4c1e112192cce2108b329e8f03640a84f4586020b0a7a1c02d005e0b0c06d91c29e7707cc67b4ebf81ae036475f4f39874a258279bc39b073e266a78ecccb205206da78cc39b17193c261c58ab69def0e645d54eef87122bba763c0251d8d3bb619382e89dbb142401944f1865e13c43b1802523853b261c78a269d8f03548e14aff8d262bfa74cc4fb020a06d2278c097065e2bdc3b184f11d32063406e4ec18de21d7a75fc2c30062470a75ec39b170d3ae61be8eb183ae045c0c94eaf820a13ea623c327047a0ba22eec5cb0bb931066208c469d5b041c1a14c418c7231025edc6330c762f6a645c6330c76322a621c6330c76310a752c6330c762a3a750c50b0ce518862e5862110253a762768a34988b0cbc3b191c3005e311474cc6930d2e3a5633283b4988b064c0e883e48ec713a432b46218ec618825efc63118892f665ec8bde9d2311242fe4e8b8a8e3faa73fc4231cbf09242f74da5865e0f826cac213060a0b0a0f2cec907aa3b2a094c12903ca3b422a4c5590ab615245e54a99951e18ec54c4d3b81da34ea3a8c10f0ea121fe456887e9a970bc46a54cb981e632e266fc06119bd165625885949a6303bc83543d185ee0f42697c1010e6d01b6076806c9a1b0e9c68648178cf2205a3bdc0e70ef5336e0838cda93b7041c4ed473585ee1cd2395c4b50e551c9617c87248e3f018c38f4d2780b236920ecc1d91b2934960e9815283fb07540fe48918116023c698900f1a5e023469391491a4a199c4484e118d26065c01790591bfb03646fad1c3002119862fb86609bc715bc6b746c1860a1b026efcf911f1e115c71d4ddd8c0e112a6eac3f30a3d374e2f98d46912317cc2fe88909ba30d4c1bd45dd844e17726e7c02d0036094a6dcc20b04f136ce338837e9b630d341da4daf852a450a6a3c7c31a8d36b6102828304b9345e1048d16923b161c2c2891c82eb05d46e74bdd97b246a45ee4bd98c7218cc5ec4dab874e0e8451b4da9882210344ce4da7840a0bec12e4da585460b4c2f58da3841a09426d0c07713b9367e33983f71b3b175401946c584261b126cdc2fb06da08aa6cbc0fd0109365626485a49b27040c6c8c33b1aa60d0a6c7c09700ce0de48128673080200ca330c6610cce19b414e9025060609da6c6c20504ba08bc364c6c90dcd362e02980ac9b13378c0b38eb89b0f153c2a88d858aae30d26c1c04d1fd9353607f8d4c9b03021481b80c9003e112269ec5f31a7935e60338d7908ae116c7964d49840a35226bfc66d0a3d35f62bd85030a3d35ee7058e1108a638326bcc06700ca37c46bbc4531bed35d631486129ae319c42a24d658412)) (q (ReplayFast.packedGroup 6 0x1c2656e83a110e51b66114870919a9042e08586d895e742f47a3487390e60d341a9909f15bb2b744398353192a3bba56ec873069a325453e487395e62b7464a88731ba22bd2690c673185f174c6ce4af3874221ce56e8c2f212e348456e88731ba20e545794c2fa13a3482439c87315ba29ca439cd2121d62b740c790a30d26436c852900d075243bc31d85630cf621cc617906d217d429685290a7183543be2b189baa1b7348486d90eb9a422b748759097213b374484e50ed8832147a875cadd0d3a30da690cadd192a348454250e980b210ac86fc03104a1348684b8d2092970e9c4a54add95ba0e8486f4add9ba22b7484f90de9827304c3be87591026293a84dd0812135437e64a8add14fa0e246e88aee9ec33d8453e4adda12e15fc56e4ae18d021a0c57050bf846208fc0194add9a42374485f839515b942fe69090bf0ad2436e33e907c83530ed40d48364a19f0e5455950bf8d3a41ca83ec42f0f1136c61cd8a7e9a4334846d850718c4a12a2836c509198130f6643857f18793c26784839b1d913c267848a3ca0772bb476c8ace97470e345d14ec781e6192c17990de9b63325461447898d1a1e246844d21992a415a5dac38f15b51976208840d17690d261a485cb09fe1a2432e4ce3a08a317a64acdd11b6232548388a72992b348464a4c37a07630da64acdd11b6242fa572cae5078231a232ec65d0eae3422646c09719c5322e6458c8d192936c66e88db120da36c47638dd10d26433c57f838920f9433e6e883890c662bb24a9c22712a53b1e6d88dd10d3a0e245784db18d2636c4763905115fe422a828ca790c6629ea763cd211d8d36c634e8a7f0d3a436a690c34d1b6234841b24ec7a1d23b1c86790510b02295c5ff8611072e26b2874c34d219e425c5f350e780aa0682763d0cf0d3a3b1c82a50e38732299a867d0e30d262bfc87390cf21a642641cc8a7aa19f43a431990cea1d30d34319909720dd31562c68c54a1cf1a4c57f90e5971218cc5c350e38d3a435c86dc34d0afe425c61550d98afe283286bca7f07322e325c1c399170543563798760a1a715fc61350d18afe308263bc57f14c531ae6358a1718ee178438c86faa19f0e6453c50cd96e60e8c4de50c787ee10aa659ccb314c5431631786969773159c2a88bb8979315842a78bc8a18703242d34bc38ace2f0a860c5091f9542fe572838d17012dd61d18b74a17b13245a950bb8a1219ca85cc4c116a542d6098824b06cd42a68548053036d32ce6598b6ea0e715fc6154c0d986e161460650658b0a3022646c63119194116839906517cd302e605857f0b022fc2605cc350b0a302a23dc4c908f52f9e8228be6a15306cc0db80f7016110a600e80310851361e33b85cd0ce53616807853e96e315742b08bd496af09642a0456596e215945ab4cfb8afe2e0260ec39b073e262a2a5c091012e03040678cfa8a93152c2a485691b0e30722a5cd85214a152a6c2cd851835429e2a98bbca14b15342af8bc8a147024c1da454b97aa152c62d5091a12212a233fc67d0d0619fc58050a182a60e0284fc395144d42761ca8a28a13728bc1c68a48a0e741cc84cc34d212f04d41b25093a12629fa839d06520e6423a849c58d14e1424623b84faa11f422c5395033a066292a846c57b0a31422e2c08a5699f3030406581ff19f1063e0c783b4a0b7350c0c7905aa113155c2b58bc8a0b7350c82d818d02a542160498091036d42061cc90809e8f403c5a98f470a8942061d08389157d41f62c08ace9ef33de425342bd86020af2839c69d20e5416e1a98383a0b60e0a677c67719dd20861c58820a0eb0e2440e4af587122bd2839d07520e6253c832907d1d8f18cc763507f83520ed283ec58117fd0f960f783e4a0f3188c3b65075a0ca4152839cdd120e30e245724fbd8ba2173469b4cb3870a2b6a37dc6fb19663ef26cfd06f1b3d419633b9064a0df15fc6124d9f927230c21acc69300660d646cf506d87122baa835c3f308fd100628184009d7b3af45c350658c52206a818c04f01593fbe6318ec78b022ff21dbc583127d095612a83b71d8e15cc74e85be9d8f09541db8fef0c0a1a7c82a8dd59baa18ec6304dd58b022fee31d8bfa92ab08a41138954880315bc29f43b784aa19e434980971d8e100474e85c31fde2d4c23f80db006200bc00f83ff07e60edc6ea4401880240c474a4f6187322e2a74acc670b023002690c1a907c5307e5778b8b07823202543c5d50ce529860278a5381f202b2518cc67124f160c4a144018d3e40c423f840100622d4c26080db0742403c4938c1f057a32c4518863b1a4229da493d03108fe0fcc1ff8b530982036c12a86790d26025c49383a1206211fc1f9840107fe00c45a984c101b2032406d900f04aa19e483281ff14a618ec74a905c94a7292c5308a8703ce294c20584d31ec141961d0903120aa29d42ff863b14ed41761d38a42a0b71b141d9505994e6160c473505598d2160460149278b86249c1dbc51f03521a5c31383b6a0a316045b2504d8f121a324a9c22912a5249e06c8926a06309547f7c6791db3189440d4c459722160c4874a23874e29024a5c3951445249e06484c103ee170a490c921124e16044a549218b12160c60542b9857216042c18920857330142c4894684ab095415c8c24925b188c49642b985721a7c30282551856) (q (ReplayFast.packedGroup 6 0x164422f850f163e2efc1578a0682b7149423a85ab02b607c42dc857901621ae42918483094211ac35283eb08a610dc7f084dc82b70cc41b981b304ae056c1b14c1d818a3252085c2f7021530662768c708ab3156438c80910c4619dc6098c5d00a22acc4568696915721ec2bf88aa9637407c6a78b1a98270e5c2ff838f12d62f161d083a912b92f0e2be8590977315fc3fc410b875e042a5dac4cb08952e965aa83bb16152e8e4c5857f13212e361a5837a970f0d2c3394559969e188c38c85cf0bde2e1c2ac83a714352e1e018801f049a011c2be8b7d8b222cfa5b8ce411f2e115c7cc4b4f8c4619dc0558b4f0d2e2d6e23f8010969f02ac38c86230cee173c2f782d90d2e2d240084b1d8c4619dc58e496b87360e944b5863b12d12d267e08b52963b19ac34b4b1b82563f2a559cfcb155a2aca526ca9b0ce51e9e3d38a4c953f0efc54f4ae195c22de2587c3f115592bf658e82af17492b862bf8b908ad315a48444add8afe2b1660e8f3914752afe8398c36956704ac1b24a71825600ca38cca710e320fcc24b899f0192470a556c34f06a200ca50bc41d142d2a6e1aa8a9a954314c433945cb8b96286a54dc3570065158e2b18569177929c6055906b0e31285e09a8a16949f164434b4a4d96360f1c55f47198c4619dc38c4a458b1a315a50dcb71178630d250cc5010d2d285e3f98367069e00ca508cfd714891bee5a7863b16911ba637d86e893bb15fc2c08bf28e33004434b43978e323cdc4ee8397175527f628583570ce527c67e28033025a146a3fcc7f916f1159605584a48abf19c41bd43858aca157c1c2456597560e84525455f87363f222adc3bf07822a822acc55b16c22de42ac8b908ab715942af855b16b519fe33f868c93830efc596497d87aa0f5c7ac4971873225c22aec55d177121ce2c689c0871f0e3c686839d13312086410838d074625f2410cabf07222662409cb0f078e2aca3fcc9bf072e29b23d3c3c1077e2ab2089c113022a19ca3a5c35706f51c668198a9a8df73e447ee8b908dd32a144b283a5147d175e26985d68d1316740a785448baf10242ac8fae83d720843fc41ab8df637440c785470e1207ac31284ed1db2171c2df8665076a06ac2a9c4a5146a11dc7fd41eb83d6154c84c8f088b97158c2b58a068aa707ac0c785530b96158c2b58bbe8b97158c2b586888aa71c242e5859b0aa615ac2eb45538aa636aa1a4c0270691175e562838b1499172e1a690970e12166c2a6c5cb0abe15345e345cb9832154c5dd41eb83d6172c84d44e789221a5a0f5c5d7031e07ac3a584110bae063c0f5874b0e3107ae2a381a90e1207ac273834d076a17040c685a88d132f043198bc48baf1c242cd9099031e0d642e5ce8b031d10465d18b0283530d340d441eb8e12171c1a6870903d641fc1b3841101b616a42df441195822bf21accc290a9e315a168cf2d1be2116c794418f8df6063a12ac543110a14fa0c7c18f0742063c1688dd11295063e20882550cf21c2434985cb06a6428c0c78689168a140c40b81330a3235bc1fb83590bae08641d94689a0b6172e168909b1fd6104616882550e1215cc7b0438f9a1a29221c2cef715350b4684c8254857b0af41d942558df60b441a9834d1e120952168c25505a20e9c5c342d18b9609541c282d1071e10446d8839b1825172e4fe8255070a0b441c78411147a2e34114887288230e9c33d8ed90b962e345b284111f990e3e12a83a71ba2433a168c38504aa374478482d10d121ba433d86490b0a0e3c81d46e985a22ed2344c2d1219e19ec76c858516c90e161c282550d120e6c6e88ec88d1309541c28a3d0716374455b438584aa0e141d386888db342fc8064689a1ca2e321c2c2d11efa0b44384907d0b362b821c1c4ff16f90b46384859b20b5095612a82d10df60d4c1a6909a8693006409f908485a31c242b88709167a0b441a98ebd069a29e2168c709167a0b441a9834d068e172c1a48a1113e20e0c50443498d1208a41a48385158e103409386d88d13172c5388a27149e0e0e27f868920a6204a168c353069a32ca12ac2d104aa1d2c573425585a21d2c63c87a704aa1ba4384838309da1c621c1c70903e6063c82485c722a60e0c7778a7c8f4f31e433d8ed9142d095663c86e918521c243498a170c4a2cfc12a8099171628646408a7d04522f442068cd50ec21bcc31d87a718e6181c4e54a178dd21c6242dc39914d91d2e2b887088dd3166c38442d185a21bec6e88add0b0a2b3c1c68b6485a31a743748c790e121a4c38c8625167e09543498625167e13b404c8a1914fa08a432b83091a1243541684719990218cc63e42558c4a13b42528255099228d2374c6e90df72cf438446e98d262bfc37d8c53142e2e1c61284ff179e103438c81210a221d2c37485e110b6087c8068a788e33285c635821f04520d9c53c46fb8df618cc6e8869315fe2e241c68aec8df71a4c57f8c5918f6286c6158b8d18fe13fc5e9840d10261d7c38c86f10a22048437d822906ca29fa64ac0c90b512b9e8278c2895bb2dbc1c68ada86932adc1a48b7c945713bc27380dc8e131c246718ae706a60d3456e8709208a28aa573c709208a32546e88ae6992b2b743849045192a0e2c53a4c95a12e3252515c395074228aa64ac709208a434257ac57f16e52b763848c95208a31b2439c67d0f11) (ReplayFast.packedGroup 6 0x1a825d1c34b22692e6620f8518962f2e8c01949ff93fe2e641578b169e83017402f80631be51c8e1f684710e461052751c3f300213a5e5a2856d00ae14625cfc4ed09412aee5cf8b17078e2aea6e9c4bd1ba50696261844e833b06940d1819d1d45069674b81a51e813b167628e7485370a6c1ef4ec59d9e067c76248638c3e218a13ac0dd005209d26fcc16302ee05ec6fc4f6f84320aea695c4c91a553d7638283129eb30b2417683129dd707047754f479c220b527a1c0c501b213e275ac45b1d693cb600d8f2c9ad705bc0ee8d5b1ad53a4e046808b1d253ce6179903f1971060e10382c703053cde7378e69054239b2796c02f08553c7604682ed058e410277ec36d1df935be1b88d6e9e2304040424f0983b63f4a77bc213060a09d2777c3030685172e08b85ca8f17055c0aa80c50f153b6626383f901013b2612781a117270d2c02a83648e7f0034009873e929b25345c981e1122125360f381df12993afe89282a89d7b043c0aa44e1895a1382755c135203d3aa6338854098a719ec629478586da31e43c283aa9d4f41342f04e9d84d60e02745cfc50a311c46120889687631c441d84d859ff636126a2c0f31a89052e02e814a9cff17e42d14e41812a0c1406e4809896a0fbc21b47e98fd2353c1c488089bfb0e241cc87fa9b6303ac03c4dab89b235626cec4bd040a1d026c4c3810fb535be1b78f7a9a1b0dbc1b68f1099c741d43fa4cd98c5635fc2f74cd596a6189474e8a349983407c1294cb985e632e21e8c1c707a124ae05589f289e313c44954cb38c5a39fa5a0c629168132560878d24991b403c0084c7b8062336263cc36d1b4d31ce2f98ce5216209823a0c5f30e8234f2638c32d063a0372637c62b103531ae11d900c98cf0d441b24c57843e178261bc23b0d45306617482e7063a0b0a609c091012e129a5e2c14d0a862ed42a04bb984d62eae0a6837e974b0e8482e4ba395363a82038c60d00e12c6e42583990fed25f60f9863c929725f47ca83db1eb90c7e84d9081129507fe337837c82b707cc0dc407182b6188c0ff8071048e1a8c806834f063d285e2128a1695bb07448144ac5837206d40888cca9567015c09f4a4586ae40a24dbca4518cd26265d28baa92d7030c06a84f68dd31424201431f85ce0ba418f82c283ff07fc0388397826a0da41b286710bd6147a038c071071f0e3c6868bc483ff17fc038815b072e25ac3748a1b131215f441081ff203d2626374815b00e20e5c4b58c0a92e7092c55946e9874e056c03883970dd225ae31186770d2e19ac45690b506ca4034095823900223a7460c8af7095107fe889859103fe106c61b41ff9a9e225c11c834b216a2c6c5df80c1019607fa374c0710dd11fe61d4839512e51ba61d48ba2872f01c40ad86e9072e188c27684a50952106c60991c2872f01c41cb87f9136e2b721cbc397158a25ac2c28988936f16144db8a5e95bb16145b54989931228e2374c0710dd22ee40388add0dd12efe0dc81b502562efa629c34b19810b3e15782ce986f188c33b8773095130665a983391691304e19c8fc0981b1074282851e977f024c01949dd93ba303257bc09715ed2e1e5c38f891d560b2c7b94b87970e0b1c1668ea8970f3a9c1648f6e93db0f041df89ec969f15fc4c5494f8d363ec215fc301057d24b634b913f03690ce606d83388ef70c0415d45cb83ae054a2acc39515610cee06b91468673032419d4071967a0f4c0ad86230c9219dc19c881b0d2e1564162832f129e0b941248237002245241618f43206e11ac8078ebf1f8242bc175902908e60ac435285a5097a22448818071210d156633b86230d2e19a40cd83e303de07a404283230ab2172c0088b491f82107c8e1851f026a24b22e5c089064a0044158846b191a410c17f86a509561324292806300e2039c2f5914d08ea4384021877a8ab3199c5a08a0100210ce60ad86230cee156440d86970672091c19782e500223afc7a18f1c86730f8c0f4857d0672127c2c884730646172c1648451041b083416043398cd201d419c8325002216448078c8d0a92132429f4a2f87220e745174b4d9b1205c40af8df8963f075c08b81508ab3056c3118677129e206c34b86670bde15640f7857d010a164419183dd0b960b34165847308a20c9415f4559915a06d40dc80930ab2044402b801115ef0fcc0194a0188fe173c1f985ee929f0cbc174415b8c4619dc048815b129e2c7c50081f30d2e2bdc4568051048e306482485c70af216742cc9018963f188c33b81350d2e19a4335851f0bd60d9a500c94f008e188c33b8b1f035e280434b4b1f8c4619dc34b83730afa05ec2c84af78c4619dc34b866b2019253e0ad894f0cee188c34b866907c600440d78b4d15ed253e311894f0cee1a5c33385ef18de00424a7c05102b6011c31186770d2e253c0f98b19049a306401890491ff614024a7c15b0cee188c34b894f140f2bdc008494f82b619dc311869700a2011c055824d005a00c4105857d0b221524335866907c60dec00881e902a23fec2a047198c3e0aca2acc031005a37f4814415b8e32056c609850f826a137628f82578ce20d920f8c677170e19dc75090c082b7253c38c80470c46192433b8b4f0ab2304c34b86670cd617bc85a823918320b04228815b025606bc2e385c306e6454c0b1836282b7149423a833102b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bce7438db49dcb03140424eb182f6399a743c1771cce074c3224e83897a12fc25c8e751cfa3dcc73b4d458a5210f265dc2d3067d31e617f8e708f0f1e1c7394aa5a0ce36d2404c2631cc51fc66768769852239a238ac103017d1c0e0bb8e668d9f192c14e8e6e84c7012c07ec1631ccd012e02580fd04c639ac14f8cbb003e419a131ce7106da1b3c731826302d639ea367c0fd1fca39a46cb827f1ce231e48828703054e39bc1ea8cb91cf2130c37586d103a61fc47f6801f1549190622583f11ce5098e0b181671cce36d440480fd1cfa3f940428e6904fe098c38a91051b4e0a7c735426382ce36d40b18e6701fa02140e58d4505e205261ea918081e71d9c27c400f8c9612cc07985f105d6036c29187691cc6017c0e580091cd60c147368ce90daa190430f870e8013072c02f8375001242dc3679105001e098a004c009001605223b4c4450ed1384e0a88e62954f148c2948aa69b0714f473e4cbb8bf232ec2254d8188b6117473c85b71cf50bde04682f7216d330e14986611cdd0fde1fb8cc29acb05f470948098b722024025c04b1ce9202665b85331b021d96304857a83bb018c256808f01e2077422984591aca39cc73d8e7d010e39bc1798809216e1c5c85991050ec920260dd81bf037a398c7328535022e054a0eec0f103ba018c256808f1a9a39bc1798809216e06fc0de8e631b063992709d1531cf5360e0dc8eb099a7076c0a94ab9838239c2404c809202239a2404c309220a077455c83db051a0f7c4c34765895a023c8088e691b0639d46698ab90b5634e40428e73018a032422987651011360e65b85f10bf24052669d0111cd212b43a18ab91a7239cc669845309bd2ae613f829f1571359604784531ce6021c73782f30b1e399c07884af00c6070c4f4904b08a639cc0269037202209fc14f8ab91cd13546737828f01e60bcc580864b19e60c541638e6c83b307642724aa782b2398a293cfcf1ced0f0e0e58e7080970f0c0258e6e87870a9c6cb404b81fa360c73983eb00963f4483383c31cf1012e07e8d831ce6149c0258e69050239ac14f808485030a0455385f30e5e412c69f46f99a9a39ba293c0fd0a46149c7318d511b060fac73945278a52149c73e8d4d098a39bc37c8e789aa303f40e9815300363f448338e79078635161538e6e8a4f148c29385291cf639f42dc8ff295f703b403c4ab99cd61c0663c8e708df3197c73983eb0786365a2c7c45b08a636d432f8e7287872ae457d8db483b3116c25e871d230610f43b58e770b1e076473e43178c3e0bb40468cbd058e1be486586e50e0245345bf83c3062d34ae0468d6496d70db47384b4b85020a247348db5169605b473c4b4b962a40446da4b1581e60bf41448abb88b6374a3b3c48f1ce51c3e8078e768c8b059c731447b99a2333c34b41d9895e07643b3870f21661d0c21c8d4507d6120c6958e7283b30bcc32580f3095e191434c847b087242cc3a384e50b56076424ace65038e39c223dccd1199e0fa41f5847b092a39ca3b5c00d05e6192c07984af00c61b343b586df15752c067378afb85e603cc13f845b1ba639ac32584af053239a401d80790d6e1b7c6a28abb8b02139255cc2f30c9609fc079829f054a39ac73485f31b3a34fc22991051ce61c0c32f831907b6399a3b4c2ff0966112422585230a7a14dc2f88e7d1cf61a6c0e786450b2a1b443b44aa78be60fac25e843e954b148c29e8ddd1cfa13ec25f869b039e4662355c6ab0a89286e50d8e5508b63eba50dc45308ae39722b1ca1b0ad6158a52fd00d203e28e602a813a93f727ec1d0839916d527ee51c83a714bd27de55d8b4b07762c024facafb172e0eec5a143c187822ae41e38b1487830f041df8aa493df2aec1e083bf154d14be297867293db27b44f789f7078e28124f6c9ed13ea0eec4fd49899312384c0b38ef8931305f46a847a78f4e26226b5cd6b05960b1c7434d6b9d060b247804d5d829e15023adc17702ce3bca3a2ccd31dc1122e3a28ee5091639e23a2c48d090a39da270c0ed0eb61382236c48509c2187c3a2846d08e1356e1b5872489c312142704d1b8cca0dfa686c04d20cd33266798ced05cd2dfe17c8cc8925f343468d48ed925e049c47648f3824e04944794b318afe160c4694a9f87822a7a56fcadf16620eec5bd4b35966a2b8c1dd8b7e988f25742ee89929827356c6b58d5c904b04d484247d98c52304a0d8c091012606c43ce87d91049304e20f8c12911b18ac623486b90d6160444647e1874e0e843f04ec580222cfa74fc15306f91e6641b87990b41068e74f81a31e79370e314854a8cb319647624dc19b823f046de82c71b853f0616482cb1c3522060608880998b33146f54e338c3e38925d0c517085922f6337837a906f02540498ba08fb31f6445e82af106d37066e08e19059a38ca7d8c1631c1935fe313876c98d3107c6bf8b40926b400449a4907920e161c5964b81928a160c634490b9216160c5c04e5f8c56109472f4f9985ce3e5e07c80ae98c7174411b8b40876f0edc6314c6f8cee31ba471c8e30b0a23927cad125037130d62c18c349f2317f43094a1d8bfa18624aac965150208944f2422392aa287411189ce8927124c07d84c109f13e260f985c08bb7414c2ed4721a0c21c827bec27d05513dee49a812711e13ce60798f3886530ca41744f738a66) (ReplayFast.packedGroup 6 0x112a045c1571cd6084c6da8293022e399405c8e71060a39b41d7808b07aa03ac0c182168117045c73280b902ae39ac73883051cda0ebc10a80eb011631e41098db500ba12f40ae917702320a4c1dc830907aa0f3479c89810d321a6c73c83df1faa39f2109c1171cca02e40ab8e6b1ce20c1473683af02320ee4063801b109e39c40258e6707b203ac18481831cd20a5c1ef898082af02e4063801b02ae09fc1448aa482af03ac1098e7d097e085403081171cca022c63c90b7216627a48258085055639d42f98d3d0456004c1b5843f0a46055a155c0b901b6046c08c802f19a2333c39c4285a3ca052c2f8803d0c81084e0178285096612f473c82131ce90a160758e71042a045c732808b0172036c01787771cea17cc6cd4215822e1252109c53d0d85078e1458db4817302e47384109a38639da05cc1171cca071c08c81090042009c01680850426037c07680dd1cf2130c26284c11cea39f473b869b01721cf439582ab1cd902e60768e79098a39f405c86d70da2061c2c9819b0b56078c8028e668427045c73281c7042639ac030808b18f20aec1e589e902ba42dc82586d12166085429183d11cea17cc21f801305090f4629181171cca071c017853d0a6e39f473d869b0b2a228473c4215822e39940458c79038e084c7358061079627a4825802f042a17cc2268e74842b084c7358119022e00b41558e6d1a2e0dac10a43cb8232045c25f84bd097239f473a8e770a723b6210ac1171cca084c735811918f200b41558e6d06da085215dc5f1022e39940e382131cd6018408d811918f200bc00d802d19a2333c33985cd055639b41dc8209075e0aec39a82b7058a187c73b83cb1a5609fc1288e691ff6089473e869f0d362d0a1e5c119022e00bc25f84b3097a39f473c8e750a721b0a15dc08b18f2432c8a684bd09721c3c73a42ab876a0b0a10ac1c700c2022c15583af1a2e0ee455486eb220a45dc85b863f07a1084e08b8e650116046c08c8c7919a2333c10a836b0ce639c40e386471cea018c15d826b0426365425e8e6d075e0f2c4f4807d03120f4c1ea83d71cde364c73343cb9b2a39b400d8021004e021406f80ed01ba419c73c84c11b6a39dc661861f13090aee3238e75042a39c40a68021004e021415d80df01da037473c84c51cfa1a7c34d90ab18b10aee01682770c8e39d408b8e65042a39c41b5827f00c6071c0458c790042009c0168085097a27a40ae807d0e0a1b5c36886cf1cf21bd406e8ccd020e399c7378d3107ae0f2c1628189075a0aec73646f59cf212f40e38109098a39f434d9195030d1b3e14f8db5053a2c02323c1171cca085473881c70232046c6688ccf0ce605341b5808b18f200bc01685fb04ee020425584c3099639e473e869f01da1b3c34d889f18fe27a4308807d19020e9c1e742fb8bf619ca10ac11b023200b410a827c842f0a647344215999e33442fb867284270d5c08b83b480ff0bec6688ccf042a085c2978e7b042600c400e844b1cda03242638e770c3e0f2403f8db4879311945e742fb8062113217bc4b3097a12e473c8e751cee025c24042b582061c0a07ac06104120234076828b06da237c07a8e65220a337c17b8e7d0396398c08b8d6485670c044ed42a7851236c2077c0ef0407073c73840ef88b603b425e806305f2023438b86b101de080c2f98e6b19da39a401d87f100f1080e04682f9097a03bc03180ed13d2412c366873108b602143538d45087a398c29187f11cd6356c0ab40ef80c603b4366873108b6021466885f10d4e351421e827f1cc6148c0a9815706ae046c1488d871cd2407c6e740bb86060a7419f82c5095e132405d8e7723061ca439790cb0daa03bc73682f90c3e01b432382b5079239c2077c4c91cee460c39886b708b603b41698e69007603ba0edce6d0406059617c8718817703b404285f1017636d422d85f31cd60c0c14e8ced19e6207c13b833f1cd239b42648203058a00ec73b82f90c3e0acc37a86b301df0a4403c40bb810a012c1538e671102077473b84c9237217cc7354085817639f40ed8e631d0e36d40258e67010a39d406c80c502ca3fb473d801f0ee102ee7438db501de39e407680851cea3b9473581bb01b203142588fe51fda39a400f844b0be202ec6a486f8817703bc73c80ed010a39d47728e6b01b2023c04580bb1cee39941fc81d71cc639c40048523089103f636f84de81e314dc73140ed81da03c478040859dca39ac07e8e631ce20bec0778e7903a6399c07880851b6a116c25785f30516351a042cee51cd601840778e7901fa398c0e98e6701e212bc0eb8e65011606ec73882fb216e441485980c5010a3fb41b5804d0f1639cc29181d188a620a2042cee51cd603147f280851cd209fc6d340fd83a203f2131c2631b6907460778e79095e3b94735804b03a207546da8e651cfa39c407685290e4d03be7438db50096399c7728e6b19a2333c7a18e6f05de03bc7e64f43818a035c1538655067e3f1c7a14fcd9d0e36d40b68e690096399c7728e6b02c6398c0eb81db1f9a39c47328e7d220a022c25f8cde9f9b3b947358e7106da36b24edc2d313b53f2617d8e709f8308641614ee59dca399c02581d31ee719146da4ee59dca05dc14f8db49e7b036406284fa81d703bc0758f019cce012c6da4ef39ce63f6c73a4ee59dca3bca77cc5f904ed)) (q (ReplayFast.packedGroup 6 0x39cc1f580ef042503b624784f881d339d403684bd0caa02ec078804b1b6a0fbc07680e91cce078c21c87290426432c13f8343067a0c041628e6d04120592109c4bd0e8236741048e69056639b20f1c04b1b6a117427d85bd1cf503b6047806d05fa39d425e8655017603c40258db5011602140778d4708ba13ec73d8d810b7a39f473381c30456046c1b58aa680db02ec73a80f1010a39e40768e7703c639b404a8ceb237239ac0338e63009636d41e18fc900d9078e0768e771cea012c6da8e7908b602ec04281e31cd6218c8dc41e381e2012c6da91830e5e412c1458d6081db39e405d8085012e46e473580ed1ce9076e1808cba81db012c6da82fd0516012c6da80ed157503be02581e2817703c473a821501b6012c6da8cd1017603bc19f8651167e0a441458e691cd6093c0c1c5ff19d903be0258db508f60b6c3b440bb895639d40258db501e2060c73c80ed08b61aa43e18cd1199e34f473580bb1cee132473e80ef1cda34b434b40bb895639d4078804b1b6a060c73c845b01da1f0c3548d3d1cd63344667846b099a224c05d418381e2085425580db01aa033c0258db5010a334432a859709820cfc73e8e77030600f401d8e731cd217ac16d876d0c39060e1628655030639ac0ed8e69056639b430f871a83b734fc364822c83070fbc0c1843f0e521cb4865917704261b1c77b81da8427080c63c8212830714a40c1422d858a334469f82050dce08b486585d90c3a05943b682d71cd9085606d80d5019e012c6da808504fe0a8c14e8e691cd600ec69f86ef20d21cc435881191cf2165c2608e7d1cee1c7c67281838306398a08cc45b15f503c608c8e6b053617c40788e790caa130c66d8fdb034a13ec65184a70ae235d2078c04b1b6a03c41518e69007609fc08c8e6b0be20bdc25584cb098e39f473b82fd067239cc1f8844d06ee119410a8e7a86ef023c076804b1b6a080c0a54339899e118424584e107da2bec31886b10e1611c217bc04b1b6a03c41518e6900760464735827f0be2168c739846115f61ac4834870082bb350473140f1823239ac2f8815d0be639d465180f11cf2195466d8fdb13e60cf2078c15d19a2333c07883011b210a0623285b1111e2bea078c0ed02ba046473585f31cea17c46518e770972023c17e804b1b6a39b4104861f04b639cc1f885a3089a2ed419c8e7d058a05941e486f71cf6348c078425b8c3e133c25c803d08c2122c1f6872308da17643bf415d823239ac2f8825b0c921954192832f1cf20bf42f98e7501da021417b83d3009636d402e82811946132c73b8e7d011e39c434d81cf02ba1b348bb86e5079a2dfc1d682bf1cd9096e08c8e6b0be2096c19f80db060217cc7368e750b4639cc30b844b19461a741f48e7706ee39e466d8629094d0dde25c804b1b6a03b42308bdd08d9096e08c8e6b063a096c14dc5f31ce9096e2f881191cd60a6c73c808519460a042658e7d1cee12b404780ed07a6012c6da805d05fa1a7c738869b039e27a403e83cf04b60ddc4eb428180d60a0406e429b8be202142f98e7509861204140c02b089504662f8829d060633b467981191cf2195419f82e70c56185a08cc5f1053a33cc73680850606207c08c8e75009636d422d80ef1cfa132473b861f009636d46768e69053a0a444d34119860601fc08c41dd9b06398a0b6c2c7062901360c28e64809720240bd8523009a39e40b68e69009639ec29b8d4d1e2210d473a8e6f053e39cc1408e6a8097012c758404d8096399c55c804d0df105ee045808502a50136025804d1cea399c045808502a614dc0bd8e7a809b012c73381dd1cee022c14d8e7300ca013457b84af00c603b40428cd1199e0f6c1e584591cf6404469c81531cd209fc2988f1d043239b21e5c3cb0ed610da1e5c04b1cce022c2d985b5079510de0258e6703ba39dc045829b1ce601341f984af00c60bcc04284e52166208c21b44e581da022c0428747216e137c42e817b0906054c8e48e7a853712bc03182f30096399c076808b010a114c1f5901102a60544734852306d610dc39790b3209642dc1ed828d1b5a20ec3d6829b1cd5125625784530ea90f460e18e66842b14dc322407f853a01fc77c4081810a132c0408303056a0852040ccb7099639bc1e880810a7a05a21e8ccb71cf6119407683e907e20fe47398e77095a0f4413f8cf31cda192c23643d187e239cc01e83f91cee32dc73d84650c9613821e5ce7b22a639f21dcc2ef011602143599105017205a41b5815085f7192c27242bb88ba118c77942ab80760bcc0758dd300f239ac3588069220202141798cbd1ba639b47208e6a854f05f46da426389f605f473d85bd0e05085614e881e84270dac32a829d1d5a39c41e991808307022c04288228213054c731408b8116398c084826282af17cc5a5811b95461cfc21f4119898639e208bc3711cd50426045864481730a24153800504b902de17d844a811702e40458e6f06020c0c7388e6d1cd6042437380b70be20db468b40b782121b9c05c808b1cde0c0c7358e71060239b405b8e7506da1c9205bc0b901b602da084c1171cca02e40458e6f1ce20c0473683af060639ac10480db18f200bc86582b70c3e0422045c0b901b6046c08c802f005a334466781571cd6022c73a818305f602040a682788307022c73a81571cd602e406d802f04d2) (q (ReplayFast.packedGroup 6 0x12c6da8289011602140ac836b007a1ac4834825d04c200142f88ed90eba39dc19c8e72807b003c0048e7900f239d40258db5009a01b47358289011e1e1a007ce71001601e473a81cb039e0772005c0091cf201fc026806d1cd60bbc0258db5051203ac0078e73007a1184047814b0d62002c8348b6b04b9003e03c8e7507e202ec7368095001239e403c8e7500d6013404280bd08960374224800f1ce102f6738804d00da39ac17780eb009636d402e80791cea131c73b84cb1cfa338437f80091cf2192c6a540bb801239e403f80791cea01340368e6b05de012c6da828901d6017404682091a5633a42f886f70daa328c73b861f0c963ce415b8643077e39c2047c03d08c22bea004c0791cea02ec0048e77011e03a405e8e7081d301340368e6b05de03ac0048e77011e012c6da805d00fe1b3400a8a9d0dfe01e473a84c305120a1404285f10896069415d83e91cf614dc731816101da399a05ec07f009a01b473582ef009636d414480eb01160214115836b06ea384a05dce71098602140e581cf0382398c73e8e670a7a16ec34e85a6801301e473a8ca30be239c403c8e750d4201fc02680eb00da39ac17785230012398c29b80b39cf6020602582a680ff012c6da807f1d0605a203fc0791cea022c04281530a7a12fc73e40798116021403c80bd00fd01e6045808500f20dac709807900da045a03cc08100f239e40258db5009a03ac0368e6b05de0a242f98d4708ae39cc0598c730a4d02ce04580850a46051408440818116021403fc07d1046020425a84bb1cee01fc73e4081809a01b473582ef01d6055a03fc0791cf213140258db500fe115c6c0876709ed01fe026806d1cd60bbc0258db5051203ac6e9407d80963dca03cc04d00da39ac0258b151b6901b6026804b1b6a01b4175807d1cf202cc73a80790be20a4c03f4079809636d402680eb00da0bac1828e6d1ce201f473c80b31cea116c03c8e6906122c040798e73007a0a4c02580811b6902ce03e8e7900da39c41828e6d05d6036c02680eb009636d473f85f91ce6328c01e84611cee03c412d408182321ad41ea8705197101fe184804b1b6a2c0432580bb01d101e6046805d00760a3c163820700f21ac435a91010e0a32f48a0807f06260ef431a871680fb01b41828e6d1ce201340258db519a2333c03e8e750bf2121c4508ca307fa39dc30f8081053236e485d83790c89020673680eb009636d4734828f07aa0a8203ec0b30a4e01b473883051cda013407583090c3e01f413f829907aa3cda03ec06d060a39b430f80b3010212f473880db009a03ac184804b1b6a017403e80f31cd23cdc18b82ab07b219240f18e6681e7082c02c85eb198236e2078c0eb009636d413f829900f239a435a83d5058e3d72059c04b1b6a39cc22b803d00da12f41828e6d011a0bac02681771cce0a4c075804b1b6a052c1018e7d0d3a3f52040c06d097a0c1473882eb019a01a402680eb009636d42f8826904e609bc0408e771f9e39cc01e83eb08ae01f40594081897a39b40468309009636d430f807d12f6269c22b8e73010239a417082c712ad0206075804b1b6a01740458cd1199e01642f583f704a609441a682c5130a0f541e2904080fb012c1498db480db01a4026804b1b6a02140368e79175239dc0408e75052601f2040c06d1cf201a404284c301ba00ac2fc88a080fb01b473c8069009a021403e8e7d098a390406e8e6d0c3e0204262804d009636d427d8d810556085c3d740819cda03ac32487531cd20a643e0407d80da39e4026804b1b6a020422e8e7b04060bcc1f784b5011e03ac0258db500ba022c04290b713d242cc03e80f1087e2a9c1b581491ce103c617980eb011e012c6da805d0d9a005454e86ff010a1c0c076c2f30b7a43e41e983190c9218c427a848308e1020625a808f009a03ac0258db505e6080c353814b0be200ec6738e6880db0134184804b1b6a01b473a80810be22c04179864b01760a4c074c0eb009636d408c8035000e00f401d871d1ce639a439785eb04161c1412882c5062902ee32584af009636d422d80eb0d621adc83086df03b102060368e75009a0c240258db519ce39a401d828f02321ad43828d5080ff0bb40b6406d809a03ac0258db5011602142fc8d35010239a473e803b051e12c4325828101750136737804d00da39e40748e6b060617e403f40e9809636d4145806d1cf2012c6da80e91cd203b47368e71096603d2076c0ed00da39e4737804d00d6012c6da808519d6076c69384c70c9239cc73b803d08c21382074c06d1cf239bc02680f101d103b60368e791cde0134078827f05460a747348e6b01d303a435890691a7d03a60258db50076022c0428afb08ca02ee0b3815d1cf501b6737804d009636d432a84c304c50136078804b1b6a33446678e75017601b432a80e901da39ac27c84fb01de056c079804d067e09fc10981e30e05013624184bd009636d41808e6d009a124424c8e771ce6187c22b84711a1610e2026c3011cda39c41e9804b1b6a022c0428ccf10360644145804c81e70fbc1f580f31ced03be7e384f881db02ec0428069053a0c0c13a91b919d632c404980971cda399473b861f106a0ebc73840e980da19540748e6b053a3bba074c06d0caa02ec73a804b1b6a03a473b80ed1ce6115c73a80bb00da19540748e7701da) (ReplayFast.packedGroup 6 0x1940128017107a13e4215840b09aa34441684489915a408c43f44878c4e2cfa23ec2af104d11ee2bd807c88e301a4033838108e20e543fd4471909218443d483911a9e1fea237c6810d06201a236c6710a35119614c8f908447088c4aa445fa12629ca167c6f3059d116625984bf09723eda21fc075093e0f9a14bc297222d1056246804308a60fac24a872108290be617c8f16887b1e6c3ce86330f3d0c462a188830cd219c421c430b86160c4451042ef8d020bba21dcfc50a3d10e685d8b16886f0d2c1be43db87ae0f6c78d43ff87fe314a0bacd1902ea3a342468f34886b1a742d443fd9e3e3c543958f20861f27644ac830f133107562e381d50b7d06fe0df81cb874e0e8452341c589e6195a0dfcba707322a5a0dec1bd038a06fc0e58f3e837b0ff40de81c71de10ff67758ee887df059c0af8dda87db3acc0b88dee83cb08ec1b441a387ae0f540d181e487b3322c64743398d820dea071c0e3124a160c60441d183a2285447f40e181c2374a18bc339062e24221e8c3710f1d0f3e112822713d50f362c4858512290f2e7ef858720490cee0e983e306750f2608384fa840f148c2b4855117a907c610381f0878b19c42828507217e2c821e1c5691796159c62d43c1805e470a1dec4a51b1612821dccb990cda2d021d6ca9f16450dde1d08a3c86eb16746ae435981220b82091c8f3126e048c537411f829a047a19cc47d062f0c5c48883c711ed04967bd8125024629b218cc3991509038e2c085891291027e071809e862f0efc1dd8902860b0c1447883a711c10c161d08399121d0c061828300862b0c544cb839d148d0c561d1839912d90c4e14e8d9505c10c161d1839912cd0c06520839d13250bce17982fb8742288a17bc3c113e90bce5ca839915150bc6332866b0ce23f0208ec11d032d0bbe341867d15c50b364db8c80858f136426a8bf681cb03947ac41ab8bb206aa0c7c5d9031d0aee45688b483a312bc0e842b78c4a2e7a0acc1af02b102260448e92856b140c74b41d783ae411a159c02b18f50aae2598ec6854f188c48f42a180361d4214dc7e116350a3e2a683588513173c7de428586aa2a1a140c6250ec509be5e38bd30b1a2f3207bc0f71529098e02a901c8117022c50d845d08b21154729408b8116098c231845f1cad098e7d584651c9d022e0458fac84c304cc0968c2e84bf1a44079425d828a1c2210ec2710439096e2b9851a845b350c1a98eb8845718b4811421b8b9a2d020a2c62d1035050e0a2814320bd085e33c87fc842b141407590ec8117022c7d942138c560c9c7ec42078406328431d8ca6840718cc31c8c9e83e3329465686311955078e2ae8bc9177a155460d41dd80ae2e82020c0411ad63a120edcb570b8107662a1810f04a902163498353010a350a0e7c34b03e1073632e8bc108162fba0e1cc4d0afe324a078c4c901e107060358b0e82f7394c2448e5082eb3464795409982ea05ec4d84041813235ac77f82cd1e2500de01b8041008638720c8c01d005a04ea0c3c0c7200505ee10d8175081226920bcc131025630ba0bacda9043505b64768125024629a20b4cf4d1d360b2c7a8416587760f1c5b14161896e11ba08ac1151db90576594824700b9056607b8157809e02ba0a5c39d14fd05262ad8ab4823700c41604119805a006c12841178842147a084cb93112d04161d08a7e81eb18b417440f38cf60d2c44b901f07c20f8c1bd805519e103c61f991c281db161c48b40eb805e007c09c40e981d2049409388ee81d324cc0918a6a81bf037c75b81711bed037e0af81671bc102f6628858d18c102ee6328c5518fd02e61a98a44816f02dc77d81671c2902de0bb81631bf502ce33b87c4813b035c13b408f9cc21a6c725408b9436118472c40858cea3fac1bd837d07c2198455085ca81030a741f0407f8c4e18b427c400580d2001203ecdf9131101e62818b9880db0d440958b6880bb18ac2f7404d880a315a025c245026e0d9a01ec9350b0e30d2009c0331f8a43b2007d05718510036316856480172d340b5817d02e9001e25880e70912061c36d86d7002a1afc23780070139002631684a88003000403e400584160fda000c005009636d415a817b001239d429b8e7b009636d40008465001639e2000c17b001239d429e8e7d0a6e39ec0258db51cde0004735800501be0ee43a3800b1cf212c42d882fa801705ec0048e750a6e39ec0258db5000a04140bc8e66801339bc0008e6b05de012c6da828902f6148c00586b120c241a400485f304be004c21d400980161ac473780011cd60bbc0bd8523009636d422e8e7b0be614d40048e7c8017022c04281511cde0004735817b0a460dac0058e7d0a6a02ca005c2ef009636d414480050976002c0e18e67199a163c08c80b9000e22e4377400b800a037c2f9811a800339bc0bd8523000a037c0258db500ba022c73882f10526002c73a800d0d6235940bb8e7d1cce12ec1018ccd0b1e1dbc0008118801b39bc38980850116054473883d505e20dac0408e7b22a639f4101918080170214045815106f205ec00280c919a2333c29d83fb016d002625d9061000a037c0258db500ba10f421f845b001a33341e88716800b022c04280791cea002c00284cb1cfa0734731800f02a5001600580050786398a002c00f001239e403f80791cea01340368e6b05de)))) (q (q (ReplayFast.packedGroup 6 0x846a780ef00ca005c02d87a10b16196c04184c706ca019c1c38675115a035401280231f8e09448e182a3094606541f3406780b622b406a80c309f62bfc4b540659116016c06880c300ce01946f18535100e0e440bf87b503f2184409a88870287136406f40ef80b6222c01088571bc6355a010c05b1fd60b243f4802100b60344061857301de2d4409a81f907c503be010805b0ae61fa429a88ad01a2030c07781350a1e0d9459f82df198e06da077c0d1018607e40bf885880430b24077802107c621540a182c881df148c041cd1300b5008602d8021097e12ea010c7e900b6196c0f58675115a0354061801700460e1c12880ef010612dc1648021002e07cc09d815f07250e1e02d88ad0bd21db20f5d12d0591050e0f9853a81a7115c7c2408385920f9c15180d280d30f4477e8f0280b7016c0348b3d059101ae16e81b880d313dc06a82c9070e0cd41e4806b0106016c034806700ca050c1d0839507021f6c3f7813501bd05fe033806500fa1eac28b817e82871304041406b810613dc1648387066a22b406a806b00d2019c0328143079215f400588af07021a5c6b9808b08f9050e02d8083059207cc27b8387066a22b401080170f5622bc09f86971abe35cc24f80d501860e54400880502fe103427c8529101d020e02d82c900ce0194041814303d604d4455857903e601f20f5c08300b60b24033806500161eac0f9857a82ff127c03580651ab212dc22984611f61020e034806701060e04671408390ce016c16488ad010621ec45581f3167e35cc24f8409081a21bc29488b08107219c02d84f705920e1c19a80d519ae04d41e484f280b713dc1648387066a035403380650042005c02d817f080e231404181eb10ce04ec03e856d11160f246d54407870e0b240bf805b1abe13dc19a80d500ce01940108017010604ec0f5807d0ada0f2423e8395099107ae02d8021002e05fc041813b0a060344061806b00ce1aac0fc40838186019c032836500161eac04184c682ff050c1d0806900ce0e546c4405b80b605fc0338069059213dc1c08387066a12e202dc0170042016c09c87ab00ce019400580c301061a7c0bf806700d2016c1c081eb044318cc0d3c3a114f105fe02d81438fea01a4033838120e9016e27b838700b60a8c1b4405b80d2019c1c0805a81c30bf4070405b891211bc010801702760e1c16480c309ee0c9c056833506120e543c888071032155c02d839500ce01940bf8177034d016e1ca88070aae13dc1648387066a206419387cd0f1a11bc184805b10021a343be87810eb21ab432684d509b613444018529102a128440785270c6e101c2078221028505fe09088010d1a12d43c186af02fd12d603580670d1a1e04356864d099e116c25b85171e6512260108017027622b4035806900ce222440e814710ce13942aa8b3f0a9a12241b68f0f096a3c2a244c54d00ce122425a8f248a9b01a403380650f7637a229ec3eb1b390e1e1c387c700d2019c1ca83810f4914ee2c387948a7316042bf88688a6b22b432790228a5322b46b344b780d6019c0328d7905a212dc7984527872a11bc4078789102913de1f082c888db11b41b244f3911622b4033806501be136426988c5042e21ba272c0d10186019c03287e9026a07e423d44c98fde3562260cd4f08fb0e54400439380d601943dc8ee31dc2115c6f0438784fe22b400b8023070e11f44fc86970bd2130430e438784fe22b41c3874d167d0e1e1c9827f115a1fd41c3881d0e9a13221c9c06900ce0e041c944b1826a12c459044cb826a11b459044c1915a005c01184cb090e0942069c2c9115a034c061801700462cfc1f382db09820cfa263c06b00ce35c21c9c393098d132e00b802309960932270c625167d13262648696899722b400b802313f2358a264c06900ce346a263c3a9103911f623e828b1aa913066778250897f22b483c44bb915a184400b80231afe094225cc395103112d6033845708b605c425a851710c23ada25bc4611be512d6035806700ca127c2de82d0896319c428f44af826a148207ac0ab01e91256315876c859301a40338381092a0b241d3838d103912566a78494894b13fc34385c9081a176a244c06b00d2019c24444959fd61254308860f0c1212944008811096215c42b98807086612ba258c80101aa034406184fb0fde35b2257c801101e01ac0338065004a005c2168805081a393c0b38f28894b0e341644495892a0b22250c80f1016205224ac38d0fc512266b78f1e85930b243ef8d4f1bf90b2616487a91abe0e443fd447d80ca35541418471850e386a164c83901a2030c0338065091209044208495059201f40fb8135107e196c2b0840d1e5e059c72a42c98912125412084710186034c11d83410fa2210441c8065004a005c0ee847d093e103441f81350f2602b425084a502ce381c6dd82c915823812252c06b00ce01946f284571de91286033806502ee058c0d3c1a71b6d127e03380650eb637c4247c1631c1511f60128489048212540ee8547091e20e4420823b0fa2034406190f903ee41dc09a84a3107e11ac422818f08fa188224ac471108e019c032800b0f5620342dc869f108a18cc426448988e2034c061806900ca0aa444b83410ff607941ca88490c1e11c406180d30682123c3168488891f210441c8471108e0354061806b00ce) (ReplayFast.packedGroup 6 0xba42d78ebe89632d043ec85cf18d10576313823b06560ba481190dd002101763f9815d00ba19bc02541e783ce077c7b48b8e822f19c408b432986522094258437586ea16723a9c4ed20e11d4628290ec83930d2c52f40078392001a3a6c2830f0905763e9815c893f127c37941e7921a079c4a3474183ce23a2237c0571055062e75e8c6702a902be0f28137186e0c9c0c580ae86532094237426984d20c6c15440a38c5a028c194472f809e012418982a8815f0c9c0f2823b157a04dc397831320c602ba39fc66f0e5211f239ec62d04760794635834f0e7220ac054873585d21cd4173473982fe03d439ac31b0585062e11d818b1b2a1cba398c66b20451cbe635823b055244947f68797018e0bc22edc6910bb51cb633d804b218d1c9e2068acc8d6f181c39345d58baa1ada026c04d0a1d1c9e5d18727072a2bb20c9c1930769176e26385da8e5720dc1a68b51025e13ca393cba30e4d1ca622285fc829b0d2c135837f0cf6053483683d08e4f1a743938633072a2baa393c39515e1045641b81148e4b0edc3198b8081e3403c07885448e4733e437b47218b0624ea38fcadb0b0e23f238ec395074e2ada1e2c825026a0f1238dc56107a20da2340c4450de9045e1a78561022e11f22cac6810e3624e415785948e371c6c1578b2c8e3741bc61847198ce2141c389c50501a91c3e49f858917f91b6e28285608b6b16d44dd8581135512c609a84b10a3e092c36d434585b20d12385c1551d7a141c28d4705927616245fc470391c6161c52a46b38d66248c49846b38b0e16245f646af8d5e1aca380c9ef13ed1bfe57a8b8e89a314844cf84d087772b7c2c28ad916da0eec59546f995fa281237bc6f3047e08c437746f58ce20d4412a46f3a01a0da4098847c8ddf11f403283648dd71bac49b858512511bae2c3858917e51b9e1ca83a711ed0ece1a683b30d451b968068365023228e221dc34f087519963328acd0b1223ea332c5870b0a23e2331c6650b0e198a354c6a9166226ea172c2e505c51b7e33b8623200e01c236dc23905751b664a0858917fd1b5e60e85c28dab40b4368c41d069e15822cec59d03b513ce33c84f28d9f04441da46c98b122b3a35ac3950d691afe23e86b78ac20d921d9cac107651ad61d0895a8d672fbc2c489328d63161c4a046af8b0e161449246a98b0e15fc46b46a78b0e2362346cc3b0afe3212343c58711d5082e10582768d0703241a04681a1b2284a32fccf30cbd19f6089813a8b17162c53288e48b2f10742cb42338a0e08ca339c3272191090e1218c330b022fba121c57f20c908ce1218233006519964d5858911a5198e2c288d08b9f173c2e885608cc3035c062833e8cbf09dc18182e28b2f173421285968cbb0e8432e43758a0615b41ba465d874e28ea32dc14d06f90b967f482e48c9f158c52742cf859e173c0e746478cee293a322cced07c1190e34984e08bbf3b042ef455987521562320c031003e09422e5c5cb070118fe48e8c228c6b0d2c44b8ec906f518860f483e28bb70aec33945bb8742117a2dac57f0b0a26ba2d8c95312c5169e06290c28b470e844af40258d160ea401245978cf20aec25f43798ce20de42a242b3803e0aca2b0c1370ac1081e1a982068b2b15fc59b45938cda17ec2a2458f82e618f22c5c5871ff915960d0837a8623297c0c8814d0621158609780328abb161c49d4559874e264a2abc3a1151115462bf89bc898316042bf8bea822b2d441a6900d046208fc33d8693022a15442608179025e0f322a8c1150ce5153628484c08a7707d429cc33307cd0f361a6900d047e0ed45a88111027506e60dc83cc878b0f1428d41db8a06076a29ac56d1135076e5a2856d03b514a61938ebf1dd90eb65e88395158d03b60768bba82cb0eb455883ad02ca2c321d6c3ad07762a7c565421984320b02293c395075225d227bc391159113ce28184c089cb13942c485831761139648c85811225136e06480d903ed134628d8507018512160ba8167004300844528485091a372a061c0c3036d0d0e17182e701f20d0a267c0591209132632f8f94887706441b343cd879a2eb200bc01708750c4600b83108873005c21c4263802e098a1e2c0170789098600b826082bb005c0ae4115802e0452263c017185d130600b8d2082f3005c0bc43f7802e0fda009c017002512fe00b8a4c8977005c59444b9802e3a2a13ac01704e912de00b8c70896b005c57b44a1802e2efa24fc01712e5073e00b81ce8913005c4f8447d802e2ab2237c017142d103e00b8a2a880f005c54d43d1802e42fa159c01705650f0e00b8cdc8727005c5934387802e405a167c0171f950b2600b866281bb005c06e4033802e00ca15dc0171f89063e6a9818e840f350c2e5837c835705140d541eb8d4217f20dcc5870b0a244a0cac6751f8d03be0778d0882ff18b405582e682f70ea44c340ef859e1d8206ac0170db1034610383c281872b740dc40838c5212a2033c4190a31019600b813114e1016e02d855916c1016e1d3838d159100964ea83a112cd008e0878152804305ec6e34017802e0b2402d802100461fa41b48feb0ae62cf4415402385920f8c02d87e9004240343d0858b098e3fac1b480d101860aec2bb850f03f1008602d80211a9e008c2b88807072207ac3da40238fd2353c010888b01de019429c82c90fd2)) (q (ReplayFast.packedGroup 6 0x12ce89683ea8957112404543eb87d612ac81c8368895710fc1f54435867e036c21a4483820607e406b833e87d70fac001861d201a19ac6b383ca886f0da4415878700ae1da408383e087d7000c30e85e905ff15e4165c28f16f900d633d87a48007000c3d7800305fe00d4165861685270a4c148828b1ecd0b2e2ec83d3201a0d3c44b800304f23fac335867106d21a8c33d835b07c60f844608c9502061e1c2bb882b067e08646b385bd003e015c06d844d23860b2c24187c701ca008439b874d050626742298e44859710ec4d083eb090a059c6ef843712a20b2c747449d8b7a0f9a241ce1f1b7a385c7118e1d0be610521e6ce210c3e386217ece1f1c46114c70e403585fe00d2030c3cd1c6100d61e983691056013c02b8035003e225c0c58feb0aee40341a7866f0d46000c1ad83e307c2040c2de85b912fe1b1c50f85fd1d221a8406d84ab05e20cfc162848301ca1f1c01087f500c2039c17e806e89070da44158057009e128c44b900d069e0f84363866308770a441458f650c3e3daa21bc1671e090bfe17f83e087d711840b382d085ff0bfc0018af91fd615dc30083e3020616f41f58b3f05b60cfc372862f060619bc1b084cf03d6128a1f5c6670cd600443ca86a1086e36bc2fe43cd9c56114c71642ff800619ec30b82470bd20f8457c83e302060cfc06b80db03f23fac2de869705f328d400842ad8516034e069846108b63e0a069c0d31f0d05a66e38dcd08a6372207ecbdd0f4103967198e2e81c30bfc714409f9c6238043f78e3a8007000c1528369009220aa001c6090c1e0be413f867b01ca069439783cd013e05dc0b3800301e6062c8968feb087615dc34b8a0907c20b042de862f093a0a74070409f87a6039439783cd0c120694307827f0cf60d6c896900d1fd6225c1b4843b0cd615dc2db8697031620ac1f082c10b7a18bc24c8491093a00d414e8483013d0396304860f05f209fc07280030e5e0f34079817702ce1e640c5912d1fd60da421d8577141220ac1f082c10a76007c01a804f06420a7422680fd01c305a477a80e11d0103f62d5800307a619ec1ad81ed0d2e037431784ab090634ec7868f050e9a3c8a072cfeb0c12183c17c827f01ca15dc397853b079a44b444b83690876062c3cc8a090fb20f84160801f009e0c8414e844d07c63d04806866b06d216ac1e9867b06b607b42dc897f01ba1a5c50f87f5011212ac317848301fa0fac07384df0e8e1d0c386871707560ab40348e390a7a38921f5ce23059638ea07ece3705963872072c60f05f209fc1e984270fb610b4241802f07e615dc39781c9027616ac29d83cd015a062c1b4811b05461f1c25987d101ca039c07e870685f33fac68982f902c316f41f1409f8e6e027c38683ab198a058c1b88e02813f1af439d80b70fd205840b1809f1bce0b2c6f541619c1a383c1f581608e6f38dc30f8e5085f3344c29d87e10e6e0f4c39783cd0fc2064416087e30c1209fc1ad87d9003e0424226818b07c20a7417c870d07560f8c4bf87f10ff7059c31b82d08fe31fc43fd84531ade37ca3fdc2d106de390a271c62f167d123e24782d085f30f4c3048d130fc20644307853b0fb2042402a83e1053a0c840c5801f089a3d0400d801901aa19ac027872f079a0b043f185ab04fe0d6c1f181ed0b7225fc06e8b3f143e0224255862f0906138c0b3807305a242dc23082f889c702243a387f109c61fd66de8dbf0e9a37123f8cddf1c0238c43f7c1851c9118de23084571e61138e07390b70c6e138a3f4cdb702c636ea3ecd12d105503963e887d902be37ac0728dec8fc7183c3ed842d005e04ec3f0d12d06d11f7e0b881671d691f6e02b805906d11f666eb80e51bb11f466db815f00011f36335876c8f8f396c30f8e3a820f041c47a47c58c5e294c25147c38a4a11d4229849a8f773f947f6813706d11ee683b853901591d8e28b856788321d8a2aac5670aaa316a38cc7190a32146c20c812f022f045c06a47b589ea3eec72e86331b411ebe889911706d11eb631490228f57036c06490051a291ea66d786c7201a34741b445d58cde174c2ea47a5a03e044c0e442af965e0abc50747a197b62f923cfc58712851e762698c168f2f0f2475783e68f2b40341b28055040117ee2fd837e8f27115c7a547918bd61b4480641dd80ae0774017813a8f1f02bc3c4861c8f1b4014757478b996e100a3c4cd690a2e01723c3cd69048e11be23783688e5f0c9c0f28c3704761cbc415478597b22f823c1c587127d1dfe25d8407102d13f63bf84fc81f703ec634477f8b12251431d893c89fb2fec60140fb8fb2107c3148c0d1ef2014400b8c63015a032407d91c309f90ade7fc84ed056e0754856477d91ce162452b477791ce161c531455d8aba30822a9c4ed0aa63fe2277d077015a13bc2e347718ee23362364c6c90b0a15fc60347718492005a3b7d0d118bd1dae0648156810f27842bf89e4808f011c04382e8885f0d1c217438387062dba02ec7d3048e01745b48c0d084a11f23b4c62910f11d9e2bf8a3a8ec7045c1b2404d809a2af23aec5cd102d1d6e22287558afa09523a0ca5109aa2962173c2e71e8a0ba225ac133025a12ea006c865096a00322eec5dd188e08944ef46c997da160461846278c722c12195c627065616722e7c6c911f916be0ef874086530904194459d85c6) (q (ReplayFast.packedGroup 6 0x17e28b805f163a0d920cbc03700860bfc01c80030cf6065c28c86690cda14147f58cef0c321dcc2fe84490b8d065e01c80370042000c26e80430cf615cc073826f032e0f82168c371041f0b4431b820e832f065c17a864119de11d429286bb08a61a9217ac75308fe14043289022850f18942a94043869600e402185ff04f319141bd40438072402c021422f890a30520cbc653093900e6010800300720164117820904ae00841178209000600e402c819704f208c438c86bf0c5e0fcc762427980b2065c33d8fe6845f00e42f580030072008402c81971fd608ba021c0210085065e28b901f06ca0824335847d0ec62cfc20e862e8073000c0108039032d082641b85a0832f14647f58669167e065c2f4861d0c5e1e6438c41978a3219a407940e781ce149c4d440e78a4e13da021cec9171900e600180370ae6008426e826f025e04dc33d816104f2062c14382390bd20bfc40d8b3f041a16840cb83e311220b5423a852506460d8c01c841308a21afc2dc90830086039c35c810d05ea08241f4905e850f15cc896861c84f308bc2ec82410bd2186c59f85f1171a11d42928323082a17e424d426f95f2449a117c61d00df0a645c6403780de40343358037040b228c59f409f890a25da01bc00300de40341a78369026e008444b86a30b421afc33580370da21064271403780de403433880030a32000c037900d069e0da409b8021112e1a8c2d086bf058219bc335867103160f4c33d835b0af61a2c34b81bb006e09fc304860f0f720f8414e862f09460474350869d01fa01843fd82fd0e9a027c72284531c8505a66bd826f091d00de037900d0ce219bc001834f06d204dc01088970d46168435f857b0cf619ac34b81bb0d160fa40c5850d07a60d6c3d582870c5e02d42ec8601089e09e427280610ff60bf40b48283040a00dc11786e10dc61b2c36e83ab06e20b446fb848d082d0a1e037900d0ce219bc001834f06d204dc01088970d46168435f867b0cd61a5c0dd84b1050e1a8425187c5224d0a1e03780030962185c806834f112e19bc2c7426f82c6083e6bb8df2837713d43cb84910986100a037c1bb00de15ec0688706837701bc8058feb00de1814010860b0c82113403780210c1606ec001805f0cf610d434e859f04de16b4107860b050d10d6305805f0cf61f0c21a820f803a083c28a8904886b182c02f828784a204dc26e41bb8caa0f82037c06f03760a1c16dc2410c250a1e0dd806f0c3506ee7f5912d0006008433d81bb0472092c14385170bda107440d901f0b421afa143c1bb00de000c01087ab089e1e5c12582390f5617a42f283e115f2038435f82bb086a100a0ddc61700df06ec00186b700de3fac14c8b8d0f321c6449040d18aaa03420ddc3e100de3fac010800301c206ec02c861d04af08e40f5c41d0d7d06ee001802101c201bc7f58257026e187411c82bb2025038606080cd067d01be03783e0815f018414382ad1c7e2dc42298e3c80df00842bd86090905017e02c85171209008600180af1b4a008402f80699fd6186a02fc7890c2d008600182db201a19ac6d280af004202cc235805e8043000c16d8da5015e176c315805f00420f8202fcfeb0c39008616d900d069e225c00180af0d8e19bc0f582db1b4a000c1b485170bb60b5c09b862d1f2e40341a78897015e1b1c19684f503160b141f181f900be06ec010405f890a26b2010c06905060a447188dbf1bd203847178021095a00dc073805f00dd01a603484ab08760f322edd00d069e19ac33886a30cf630642ed82e31f8217cc1ef45dba01a0da409b866f0cd636940578f971682065430e42db85b6091c00180af0ad3369430b40fd81fa1e1216dc0030ad20b6c6d28245046a025c35f83f305761464235c5730f1d0b6e2b48003046a091404b86bf07e60f841978af9046a091404b82bb0a3e0cb416d8235048a025c12380af0cf604bc1b085610bb6424427a8fe708d615ec3b686a508ea149485e845304de16b22b4c63d07c115562b4855484af095c28e463d80060cbc16d8247015e1874280876c8baf3eec60b8c4d0bae324a2c7c5fd0d8e0f82165c72715a1000e001858f05961c3431e8717a12a0da2386c7af05951c1e1f085910d85015e02b842c8b1f000c165858f222d1126224902720090b2e1f08003066a0cbc32887071fd60b2a383c5790c161f34372465389da194c34b90b90a010db6383837106da3c92383cca91efd1b0e3288b3e8d7b19ac6bf40d39892102460a406181a60182001c0030f0630922dfc4ab090a0e444d944ab890a2b4a21bd0df085910d62548b5285ff36bc1f040038cf6000c17f82a5201a0da4335866f009219f217fc7af00050756017801f027500d641583688007000c29e80350d6e09045a3882b00ae3174314869d09f900d6001853d0d16186c2e68579051e16443c3803505fe0da44158437003e015c25581d50b8e07d42df843507c112ae24183e70956149a241c48307c517ce06385f285ff000c29e85e90d160bfa2f9c0d703f116de314841b18b916ae2c885e9167d14f634586130d6e187226fc9bf0b0e236a259c17319fd0fae26183c88007000c1f584b30c061a740f844b389660da4415804f0092015c00f8897000615e41f5900d0cde0eb41f08613053a137c04586a109460f2a26fc6c30bf912ae802878d0955) (ReplayFast.packedGroup 6 0xa262fc82a884bf0c9419782dd070d017602e84f0829b03241e44115937e15fc4e9405d80ba138408a814d0c35081623b8796829b1384001814d0c3a21dc1b0875c829b12c430e411580ba138408a82db0962184a08ac6b714610176001867b00ba225c80f810906960454347867d0f2a0dfc2fb8644822b000c02e834b0212407c102867b029a0fec08a825f05122ed42be867d0f2a3fd2144c003040a017480f8109029a045412f834b0cf619f43ca85fa84bf0d2c40b812f0512187208ac34b000619ec1fd8109203e225c3888b3b0462045469b8bb5025e142c150857d0a810536102825f0c36097c001805d0212407c102814d06960eaa12fc05d0e22081408a8612829b04ec0138302822b2cec12f88970006053435b80e3918e22fc31988ca80bb0174001868f123502be34584f501c6045403b83910fea02bc7218e2b0e9a387208ac36305220a2c7b640e38d1613d404c806b1f3a3dd43a68f84815f1234165409f80c2083c0578371013d017648d83e100ba0a8c0018503022a0f141f0805d0f320c24102900d05be14642a3869d09ca07c433f87810d5a038c163864c878b246c02e83e1022a081400185030f320a8c3098369201a1e4409b866f08fa0f0e10b86e8822b01741f082050786000c3cc8445078a0c8408a832709ea19ec1518603201a109c1d686711ede15f42b186b708f2175c7d78f931f6a187c06943c58baa205c1a8834f0e350f0e02e83e10786000c151900d0ce20d443aa43c380ba1e6400185d5102e0d441a7871b003e0f8414e82fc80bb017448d43639c460a0c718405d840a186c1f087a9040a0d8c1b283690006187402e824b01c21cfa1b1c3e10006081409b872b06c60d841d5c75d0c390d8e30e900d069e000c1b184450ac21f4c2d04363a01a19bc3d485fc86770d2c188c79506f90c0e1a5867b0afa0c4217ec4c70bf90bd61e18ea885bf1f6c0e042dd86760f8c1e18544850f0964633815084af2aac2b18590845f403c12a802f1b09085e579802f08fd067e1818d288193036c064833e833b17d42974021833a008422b84611f4106767ce8e4308b63e6a0b9c2390b9a06ea000c65910be115c0ce800102e6067c76141bb9d42153401941978f6237820c5c48b0e8a3b7a0b9cecd08ae3b3a0adc4610f2501ae03584d309b226d2035c9d109aa26ba029c1730e2d000e001805309660da2001c053000604c484a91130a723fb2029c00300a601ac10b88250ec6143a035c003167a000c0298577026a143c55e839721320d94796866b167e01ac0f782df018501ae09a83650cd62cfc28787db00d60f9a029cfeb00a5039e41281350acd014e073805300062cf40ad818b0bd6106c6e186f28317014c30e800302b6184c5d1861d0f321c6459e853d001d056e029800301ce056c2f38b3d01a22df20adc61d078a109a073c003095e0a3c0ad80e70b56225a073c003095e065c80d85490b22056c6b3815b00a6062c07386030d3a03f20c5c15b000635a4104849f003e062c257819720361524029808b0d4206ec120860318ba0f8465a82dd053a1a7c1b6848509562b543198ad88377056c0018d690412127c0cb84af2036152400f818b00a61a7404586a120360f8c0f780b1090a06ec60b87b5182906ee1ca83a912ed065e0018b3d000612bc2a4859100a613d46b3815a82eb3cf427a802f092611dc8148e9882b7000c59e800302b612bc1478591167e3404029861d0c262e8c0c58209075a1bdc0ba808b0d42128c00581af00f905d630985d30c3a1e5c0dd84c30ce21194806415b8006014c0ad81f31f12406c2628f8f09f1056e02984f50cf6000c257828f0b221a5c30e8613174644b402986130c3a0eb404585f905520c9c317405997c62edc26b8bd480a705d402c80530c1605d4001805900a6085c4128135157a1d8c1b286110d7a43a2029c0030af215ec02988250ec5014e0f986df12fa014c58c90e880a704d40ad805303e62c843358b192046065c4cf40599fd605d400186df045e04d426580590a3508be00186df02ea0a3c213859109c105d60ba80030a1e085e59e8576832f0b741f241758006143c59e81e30e0d0166334850500b2085c21540219c8a114c7244003800600843dd87af0666326a072c7db012e0fcc35f404383da0f8a01cd00507c500de0f683e68043000c0108039112e40341b482090cd60d3c09b8b3f0d7e00dc20c86d10c5e402c01c889706d2000c0108209201a00dc36885171fd604dc1a786bf07e219bc0cb8a1c806f00dc01c8003201a039412b82a900861a843358b3f0ca219c428c85730cde17f430984b1217a1a7c27e870e8087010c072825700720aa401b8003201a19ac59f865100420da409b87b90ce214642b9889704120d3c35f866f0316100c3e28603196a1a7c251817509560e541174175894613f20b0c4a3090a2b5a072c3e1007240343358b3f0ca2008401b8039112e1a8c1f181f5067e036c001900d0ce214641b485730c3a12c45a985d905d619ac460825702c20d3c160818b008b0d6c2df8175079a1cdc66280e5008a0a0c1b88d8c82eb10ec04f839502e9095e01c88970102065e3d483e08087000c01b8039201a19c40b08518807300e4805804282eb059c02fc1751801010e0108043041200e40018037032e016402f825700b243a448284ef050d))))) (q (q (q (ReplayFast.packedGroup 6 0x824125826f83f605940f5424b80061c741b4900d0412145c1a781fb04960aa412f861304fa15bc06380db09f6113c02e425fa01a19bc33586710cf60a24201805d09ce13d2125c0030e3a19c410485170cde07ec12b805d0496184c2b7844f01b61a0a12bc4f507d601241e4424b8a2e07ec02e84450ec9082628b8ebd033215bc29b8f3d00b6307c01041eb83d605dc0b18dee83d73bc40b38e0883d308ec303832a83a319ec022912501fe031c01c41a3805e055423d419d81ae03141a04147963e0ed205ac6bf0ea202d41b2802f0576054458f888501ae03141a08147038214dc28e414783f610040a3818399ea05363738901071a243a0a3c3170346242a000c001062e0082084ce4b08ae3e8a079c3411ef903c6078816300823c6c79183db0f9e0aaa078cf530c963d6a05ec0bb125e2bb2057d0b90805027e2428c0080eb017c242814717e901b605e8c74809311dc20140459fca3fb4024836880733f0417040038072000c03a805307cd00e60018369212a0f9c00188b706d1000e01c8b3d008a225c04f83e10546000c19781828007011444b800300723aac04f806d203e0f84095834b021202bc3008278815f0a8c30b80af058a08d416c80f11ffe37d2078c323088a3a8c24d86670d26148c23a86e903a205d429240af81921904453409f80720114755809f09c22f9a04fc045112e00e4755834b021219ec04f82470fae02bc04b892b17cd02be022834b000600e433d8897013e091c59d820120da185a04fc0f3008b00e459e8039000601143358365201a04d403680af0c16091c04f40af800600e4022866b201a341c0578c6b04020bfc2b486670e5102be0018039008a19ac1b2813500da04c480686950cd2027c30884370c820f8c0d780111ef2085a04fc003007201143358365201a1a5433483e303d20a1c0d7801107c203c410b82a3029a12a2036c57d04ad011601c8003008a121c04f8397048e01b43158d690fa60b2437983f10eda1d5204fc0450072000c33d81eb0da63fac7e384f5084e082404a8091012e030406580cd019e1e6441b86150fba09d412280af05c2027c8428361033902be00181eb0072011433d8fc709ea1b4c21382090fba09143cc80c10196033c066827501220f4c1ad8831015d091604b8091090a214a057c427015d082601c8003008a08045578031005e007c30b84c7088a163a102c4b707c108063798235048a1bba0f5c045155e1872022c0450072359c1cb8be6839b00bc3ad41439a3e128c317404587c21b0c10480451b5e00e4001867b02860d94095813105460944108861d1fd614bc17e8616828701146d780030cde0d3c1b082a304a205342678051040a097c2518143075a3fac29b84850495050e10082a3029a0d84267834f04a201442518daf0cde0814218821f0612000c30e8feb0a8e14dc0a181cd0e661bb43ac87750bc207ac810868c84bf01146d7866f0546403c102424b933a0e4456141db990618cc64441cd88ce11a403b806a8287050c2608c2d081230120a1c1cd0286076a102c5fd0c2d080601c81350a1e42641b287db01ce0d441a280c2808b19ec4498044833f30e42048c0e808b00e4806867106d204c410480030cf601140cf873f0c2d07ae25184851809076e205840d17d1011601c900d0006082455e86f306d204ac022860902e71a74081c10302d32afc3198d9e8207434c1ec40458ce21d5422286128073000c01c8571008a19ac806816902062cec0b9410382d20114335900d06ca015401c80030ae2097c1f081db0e2208e40708103191a19a41f182010d55076e151861c82e7091c6d2861c82d3011433583650cd200e40018011201e0f8c083c2590d5501161f08003008a0d2c44b803907c607b408380f30a6a3404123872c820f0d2c084901f112e19ec0e4867d0f2a009c1bf829519da17342c9828b0b3212da022c3e1007201140018335065e08241f181ed070e16640ed8cef050e15c437286710d56111c30c405d8ff605a2022c039000615c402282c700ba0f82081c1eb0a690176104805d02060d940228039000636bc2b8861d04961cfc30d4103800600e41b2853b064201141a883d10ce20f8c0f680dd050e1104355405d80ba011402a8361041200e4001810302e615c430d405d8546011602280b30072000c02e81038ae21872022c3e106d22984351900d069e1dec33d805d0ce2067c01c80030ae20f8c081833f05d618746b381070bb2403401c800306d20f8c33882590d56403c10482df0ae2011202ec3e1064e0c841b48a61201a0d3c01c853b0f320d4433880030b360f8c12c81ed0d56037422384811946110416f871b00ba128c36c86330dd5017625186b28073000c02e866b007208143478310840b00e402e82051b4a097e1f0900b030719ac806837b030618d2102c05d0cd640341b282050c3a091c13787ab0f2e08be34a82f8840b0174335912d201900e602e866b06ca403402a80030a0208143478039078204ea102c05d0cd640341f08af906ca000c102900b1a0e1a543348011042e08bc807857d0a2e12a4274825f07c1081602e866b201a0814163c23b048e1872102c05d1a0e19ac1b2900d00aa19a400182c704620eb40088217045e403c2be85170d7e08143e1405d80ba000c34784f0858f120c1f0428b86961b920b9c67b02e5) (ReplayFast.packedGroup 6 0x35c1d940018012000c0008019004e030406580cf03ee017409d800b0ae615c42d485c08017000400180cb018207dc3ee807d000200640138003019603040fb805d027600242b681428003000c004867b00be00040058c6b047607940f4835110563fac0278057020e19ac338807d034a136c0c3828f05ea00e202bc82b009e075423781510332221406280d90b8a01fc7bc84f8801700047f5800300ae0da41b2823f08fa19ac000867b013e1ff400583691fe22c7c0a8871d0f4e060a04fc24100160d440aa86810c25015e00180570c1e183430180758e3a07c202bc05f03aa000402b8feb0006017c0ea800100ea027c26d815103fa37d405a828f0e3a1e9c0d240b58cf602d2056cfa50c3e3e3204fc07500be0754004809f09d637d405640b59d523fd475080d4815b19ec3b9409f8002017c05a807c80eb000c02d805f03aa0004045807509b605446ee800309b641dc11781870cf6184c7f185f5022e058a03ac0010b8e0022000c05f000600240008c6b04760794335882b08de007c04f85bd1a021c741e585710c1211340dc80750041027e0f28c6b0cd6000c004809f0ae23af468080f0813f31ac33580031a0203da000c05f0006002400084db0b7a02b41b483650462090411f83510066054404f85710c12113c076815901bd027e0a8902f0ce219ec33586970cde16f426d857900b61aac0e0809e82a3074c143409f813e03fc083c71d0f4d027e7f8862f0e3a092c66a809e815b000402f80ad0c1e07740c88003030e0024304827d0c1e16f426d9077045e19ec08387fd09463f8c7e182a9022f08fc33e4107801218242b885bd0006096426d844f03720084107836f0cc902b6001800109b6017c0048579015a0904164882b003e180c2258106815b0024000805f20ee16f4001805b015a1c743d381dd01ff128c8078020815b0024000805f0b7a000c26d907704b2109c07f40018012045c1b28351000215c40aa8c128003045c1b2835106d208c411f80330cde19ac338824100be000c33d857900b6304c29b8001084e1ff42324001963e14dc0a88403018a02b400086970922085a08bc009022e15c475e805f03d6000c0acc3170b0e053656f89c11025045e02f80030e3e05341c6858716dd03de38e83ca81e307ac03ac71f07760f1c483405f800619ec02f8c6b047607940ae86710cd60d3c09b856100ea03c428c8067038207643858feb00b6184c08b826909b603dc01c8833053a05f43d3856b06da173a08bc05f00ea07946358671026e14640e081d9034501d602f81e518d619ac00180090ada15cc28b8ebd00ea136c2de8d0102b203fe38e8b53013d01d6001857303ca15b407f405f80be11b402f8003025e04dc0ce851900ea1b5421583f3022e004412c81bd0eda184431741bd8e3a1e9c0b5c16b034b3c940b38e4a82fb06940b5c16b02fa37ba0d2cfa71c96116c7d1411780be045c0d1c70b00f906763388712822f017c004807d06ea066203ac419022d017e00480030a8e15b42b9805f06d20d9426e821f048208fc1a8847d080a1d8c1f8805b02aa304c2de80750f4e037e1f780df0fbe37ba03ac2ef1d4e1c1202fc0090ae615b400185171d7a017c2de90770e3a1e9c38e805b00421a840b084a300e9058e02d82a90c261b042fc802113da1fec6e04143800603fe38e8ebd0f4e07aa05ec0af0b8642f43c540af834a02ba02fc0090ada3af42b9800303d61c7460f40419b82059c0204009800600240608837008a1f740fd81eb0ffe20b202ec7dd1825002602f800918d60d3439e891a8013017c635866b047619c41a681d103d20d3c0f2800303f6158400480f11fd6184c34081a28013017c0f28c6b069e1584335823b0ce20d340e881e900060d440fd87890a2e02f42b7815504de03fc0f287890a2e02f42b78c6b069a000c0fd835102aa09bc02e866b001218242278d010ed503fe635866b047619c41a681d103d219bc27a82570c5a097c2ce400983f607ac18b805d07f20024242858317ed02f6635866f0cd619c400181fb0af6016c3098d01088a13d4125805c816b064400187951d7a06641b086f5018a02d202fc05f09e102d606b819d051203ca02fc05f00061c743088a3080bf017c1a68b51076604bc06b819280bf02d4152805e816b017c118823f0d7e00bc15d800303f602d405e851d07e2304c12a8154817b08c411f82bb000607ec1b0807d005e19ec0aa815101b23cf481e822f07f6076205ac05f00060904118823f016a07ec0f583170b062b9448540b58d7e00bc33d815502a215bc05a80d91e7a40f467e8361045e050c34b405f80061c740fd867b06d240343f981370ce219ac1a7871b0432017c07880bd008a03fc0b18feb0c25058e89280030c1208240688b871296280a05ec0bd00f903c633886d10a3102f675e819903b2035c062844501e5017e80687f30cde0da409b80030e3a017c02280c502a202f45a0860f124102f6892866b0cf619c410c80c51306000c07f8101069e058c04481fb037a031c13f827d0c2615bc2d380f113da1c0405e804106de18c4313416384121d92078c0f101763c9c0b18f5e84130a7c39f405f86d2145c8068671069e1fcc38d866f026e000c1048b41197e183c27a857b0496016c38e81fb00ba0fe40b0805f06de07aa125c537078508261b480030e3a)) (q (ReplayFast.packedGroup 6 0x4ac1a5867b046a01941fb83ff1255034e2bf87b2818b04c42b240af815e0c3a05ec34b0cb60b3a05bc821074e1fe2057c30b174e0c2c05740a18142270a05ac9b90afe270a057c30d140502b61d2890a8097012c80682350d7d02862c089ac813723542c389b88113274c2c188da80ff1c8462f407d826e13ca03dc14f0b4901d6087837c80df0a5c1bd40018d3a01d4037800080eb1a7444b800080e730042c4894280bb10742b0405b84ca0dea02bc3370389014e2e583b48063225c01840459856161c4a2403b8d62309a01ac8dd0b0e2832018c0030e39002e005890e803f007c6ed81771d95007e0b8816f1c11005609b84b8801300540048108802b3e6c721845d1f3d002623184551c89001e7c084a6800319ec000801f000e002450583b30cf60d3435183b50c86036c5a980c716a206b43498cef0352051c84c80030e3a109c02286110ee60a640b085c70b86151c2bc8533031e01ec5eb40098002007c33d8007007600243fe8d030cd6004437b861106ca0fcc09a8579056d00260018001000e0054120823b041a00ec01a86110e3a1e9c01881350a1e1324004403b8006000400f867b000e1c742b887a7007618943fe8d0309da004415886f708ee449451a403b8006007c2b880010e3a335c5734031884e016c2bc828f00ad00560008007201a19ac55e8611000619ec38e87fd15cd001e02e8007069a1a8c1188b510002051c001801f20fe090463586930cf60ed41d9818d018e036c02286130ae21db422785a90c5e170c0d58499016e07ac15e80fd002a1a6c5cb401587aa0f5c7038f5708ae3d52003c001003e001c37b9085024200a400c80910942341c3ee8825019e0304001871d00ba112c02281f10c1e15c43b6842d002a00c4056807f00420912018c62f0ef216f40b5401580ea10bc04d4007803e01f42b8860f005e000c02e800102aa001c1b280c30ce20d1c892825b013600261f783ec800f000c00f800100fa15c4029805d0c1e001c0908135201a087c03a82b10cf60fec000801f00fa001c001857100a601743078c6b024204d4806821f00ea0ac43b6862f054600c41608299060e00bc0aa802b03d605ac2dc85bd072611dc2664007803e000403e857100a604d401781550c1e00c402e8003068e0d847f5803b015a046c0049029014203cc06d82eb089e16a404d8a1f1e82066c0f580c5035e16f407e808901fe0fcc22c80151c8e37bc6ff8e491b8a0434003401580e6059c366801507f9026e0a682f70e0202d425281648077007c03e8feb000219ac3b683610cde19c42b88053026a00bc0aa860f0006017421380bd01da18bc05781af058a0c4c15482d7084e066c07880d9090a2ebc04f809b0076059c781409b884e38d47238e430c3e2ecc0cf403b807601cc0b38f211e2a3a2404d8f0680fb017400080030e3a184c19482410b6e2b9a029c04500a634bc36b4075829a0bdc0b2840d01a50176000805d0c1201d41a690990d462d446358ebd20fe0ecc06385791fca01f203ac00100ea0d9409a805d18d640348168035000618241528579037901d600080030c1201d4304835100060174000815501aa0fc42fc850f051e15e41b6871d16062c1c3198b0a81ab1824301866f01aa11941b440d586a201740aa80030c1219bc00081350af217f414f81bc80eb1bdc38e80e280bb000c00f85710e3a320463e86330821007e000801f069a31ac384404d8c66231a00fc00100061c8c00f80030002184438e804d00ba039c007405d803e0004001871d0c220352026c001003e07a4001871d00ba1834308860700ea109c09a836521520d1c0c0804d193a325c31d8c98809b037c02683b10ead037e37d8b5480eb1c742878c0a80bb000c3088106803f037c000805d003e039c081405d8002143c00f80750c1e017434681db0afe30fc3198c3880bb000406f8031015a143c02e811b01ee16547c540f78002007c07e850f081a027e04f8c43188103c601080fc80bb000406f801f000603c4073805c81e3000c000801f0a1e0172056c23b0e7101760a681690afe0f6200fc0df0c060004001871d0c12016c3d3801f01b20fc4222892b0a1e15242ba811b187a02b47cf840d1891007e001800101be1c7430487a700b619ec00f80e707e60fd40088b3f1f8e126408d81c300ba15242ba80ad1f4e1364648405d8c12073200fc6090ba6143c00f86e900b9007e00f802f005605d4010829f05f9037e00080df07e203c2069c14d016a153c06940df82020044000867b01be01d430780f7084e04d40f290c480eb000c03a40df8c12174c06f8603084e045c14c8abc822f007c017802b05f904061f980f7800203c62878be681db05342c28b65164a0efc60140df89ea143c001805b0bfa0a7c2be808a81b3025c1fc86f681ab143c00740d385ee053438080b509fe17242ef8510818b3c9c0b38e4c816b2cd40a483c70ab62c4204fcc4f17be312a03dc2d100c1017e7cc82e280bb15d42a4859f059a3ea202cc79f1851015e7cf8f8d01a6015c1578409081a304202bc40b081a2fc201ccfbb00b100d61508154801707840ef8b908013035c06280f2800300240008053008a04042e38001008a01ec00582a50069002e000804502020024029856d0dad0006000834d16a21a8c11f800b0d9e04ea005c00116a204bc1a68c6b0326) (q (ReplayFast.packedGroup 6 0x1d3c37e852d0a56057c1af40db82122d3c1cc80fe80ef011404f81470746051c00783150bb2042412780db09b20c5419e839d00ee277c1868f711e22386a0a3c00f023b263c087c39912c5042608483a3073a28fa084c96507322642080c3a3073a238206dc39d146d027e10f8045112e003c0c083a30b6102760c8808786fa0dec04e8022800f001c27a404580063fac00785d91ba21a74022860501b60f9c6a686510caa03bc34780870bb2003c7f583e71a9a194432a80ef0d1e093c2d883dd15fe027a077c24f0aee167c81183730a4a0f740a685ac81b70114302869d1ba2036c3478101010f1a7404383e106120e7453c8ff701de28ca043c225044e021a080c0db0d1e003c6cb85d9049e16c41ee8aff0b69036e7f5800f1b2e18142ec824f0aee040406d83cf044a089c4f3863b14f104062bb8d970bb2093c2d880db87ba228c811404587c6036c310800f0bb23fac080861707c207bc06491b9117a0112080cfeb0aee003c06d80fd8d1e037e1f1862103de015a06ec3dd0d2d036e00780c387c20f8c2f9900523c61c54330837d0702181408040a7829e0e0204fc5d9084e02647a781771c390206021827700b304240294043805a0d540d64037806e010a02bc3e100a603248dc4045a2aa0e02021c29308e2385a01bc28d05060a44713400f820a003c44e869d006e067a01dc299053a055201bc611001e18247f580371a0a15cc34e843d0b0e027a01bcaaf001e1844304869d006e232445d8631118500de00780cb000200dc1f0829d00a61a3c1a44037801e006400086110126350c06080cb004e04e40fc81b10c6622a42c1879a806b161c478401f86ae2eaa00bc6210102014a009c59f059a13d401c80d10af63ee2007c1a700260004082800f00862cf43bb8571002e241c34e80450c2200ec09e805b0c120f4c13f8aaf058200d411481af00ae07b401b8309053a0a8c6a680ef06f6007c516811d1da63aec0c28ed480af000409e857100a6099c14c829d0c72103c0b68edb0c963b5a029c74b2141010e082800f167a0162007c00f0c1218440b94013834e004c6878105167a014c557804280a7000407e8b45056a043c09c4043967a01cc34e8043066a13b43128057006e068c1de80db238600bc06e404380861764309404384d63a743a5804302a5005e557805280271a74053861100260edc5c08633028d004e05380c300b63fac33c825d0026141c2898515002d004e0d380a701862ccc1f086210d1e016c14e801300460e02009c74b0025030e30480de814f069c08281650369005e00b80a7018505968058a31036e176430983e104d6140c59983331fda05943338501201e17f20b2c503166619e4142816504c21ca425f41658a062ccc3a88165002506de2bd805b026506d60828e9481bb054c2d4887d201203720d7c6110c122cf431f86eb0c721aba0d6cd2506f903f659e80fc834f1a740d3819f8c12184400081ad21ae067c1cc8639171106b65c2839914ed06ae5ce8399152104ce0338489084204cc29041a986322e420d3c10500023d820ccc85b16f1043e1ab810f0331068e14080dc807300e4649879d17c5063e1d087ea820b063c001869d020a0e840d141a5875225920d1c3a912c5067e31c8a7a820b04141d0818f201641420cec63314f10666135837e832705241cf9058831f061c00083a70752263a0c6c68b060a0e3c2c4858713f619742b682b5168a03f40338139080e2ee20c3c3a706ed060e67d8b6e830317642ee411f9d4a29e205cc50b023d02b60568148814b029405c417d99da195a006c12b001905d61a5901f0196008c1be416f87520e844b6416b8d520e7c2c54161880e0dea0a1c1610285059e203865a82cb101c5d541638b0227ea0b0c57f0cb90576309826b07be3a743a58d2482b3242c1cd905882af0e843bb4155812a0d620a1c3a70285016e1aa805a822302ac65781110369054663b8a7282230444559414d8b66088a0a4c9c30b0623520a3cc650b062502027c04f05cd050e1d08a3e826b162418240f181e2225c08640f181e2000c07b40f1800203c208dc0010f5d019e2828066822f0a641894107905e3cea018c107016200c43458603071d041e05880310d160e3c5d2860d0396040e31881a681cf039c32f40e3860a16244fd404f809e038a07cc66d096a147a076cd9505e20dea070c425083a1dfa058c69d022e0f84345807101620c9c3158879065a046a058c68b022e050c09a83e101da02c430180dfa0aa37547f740b9803604cc06140b18e1201c407080c916a602e407c899f016200740998d7d020d02e603886610e12037c0eb80b906f9037e03886610192038438482bf036a06dc0f78011026604b48dc84bb0abe0e04081908d0a3214dc2fe80de8207186c081859682872cf408b41358d16045c0388b3d04861b2431989dc8237343431586771402286208bc031021b0e843be410983a60e02083c4d1026612e2081c355043904061aa827681fb2d1415a85030ada03ac5e2813880a70d4c65886c500a503ce6ca837a81db00c407980ed074203f2076c0f3006203b207fc57f12c103ce0798b3d0e3903f65128581145103de1d486b481e700c4078c5cf07161df2076c38b211d039e679826d0685038e02f8157018e0b0a06fc5ef0c46186a06cc69d00020e9c1d4899a81ab) (ReplayFast.packedGroup 6 0x27c59e8057006a055c314841f042a3de407d8a61224d015e0948035806a04c407f40518b0e0262022c0d7021d00d604f8b3d0262011401a814700ae0144022807280a318a410d841f042a014457c8f7880a30f7c0288f7881070d5c05c40578262011402b803589be0e7401a405787c6027c0a380570106188c33b8a070d2d020e0fa84ed083e020c81880fa80af0114098861a808b027c34e8b3d00ae027c6878131008a03220a5c39d14b90326687866280af027c0a3860b0262052c1f385710cc203242d4887d00ad052e305857103da07d402b41478262052c007811f013e003c6878b3d028e1a9c1ce86868297003c1804147937a0e7453340798ada01e2098c131028e183c7b04147826203f209dc1370b0e24341cc88ea826f438c5b94131826e1834098413782621a74301860f03e104c604f8b3d013e04c4007855c8263003c6878c6c814302844e9411f826e275208ec3a90b4502d61d081a4813f1a7408f80b5023a04c404f80710326047a05ac11f016a05bc08ec11d0276027c038814702b2047a0a3d00b0277047c05a83a114f504a600783a114e9037606e8a8c823f1a7408f809f016a324c0078c8700e228c2028c051205d047e34e800f013e02d463e892700e231b2005c5630afa06640fd8305024a04f4094800b1da102d608f83a9023e027c05a4137873a2a2a098c00f0049047e04f811f0243272c1d08962823f1a7408e8603024229fc324811e8243027c1d08c810c06080a033c067077208cc5cc411d801e29d404f83a10233003c63640dd87423272061c0c301b9041e084857f013302640a9409f813e041c07f40f98bc603e2083c60f020d006e00d802f02cd045606e86ff0afe438a083c09f01fb003c07e410594b60e645b340fd970629d2077c00f0c22182c18040df8b06040206eca8107322e3a061c58311d6160c1cc890c813f027c300800f0ede3fac04f86090c0a15bc06f809f0c12030a04fc09f0c16184434e8feb001e03741f386510caa3534077856f0edd037604f80dd001e182c3b740dd9fd615bc30883e1064a020204fc3e3020a03f406e8621013e19d40f783e1019246e41bd866b04f62f9a07ec105013e03f2082c09f0185037630b809f9fd6027c2b7860f001e1dba04fc3e1053a0222011c1d7004606ca044c05907c501fe007807e809b15444e7404b95020e744e740438836108c203400f8bb204140078043013e012c01480190f92225c12888bf009a0e8c425404d8d3a232c428804c8097022404f8043001e04142ec804b1d56225c80f813100ca08d4573800d09da1872025c09f06960c4404f8115112e0d2c083901f06f609cc06e8043020a022433d800f0bb2012c159861d00e610643a990352271045604f834b001e1764372809f0696003c2ec901f112e0dec09b81a0820f010c00785d90c31022606e8043013e003c08280891d5604541d18ae08113010c007810501120e8c622407d825e01f206ec003013d036e1ce87f6806b00d453640c5a3c60f8204fc043020a027c05ac39d14f902861ce8a84813f010c00781051395010e02180cb004e027c1a580a10ae23a7a050c0a1004e006480f813b000633e2050c68f02e9027e021809f073a1faa04fc043001e1eda022c39d0e05010e0218feb0ae615c433a800f0bb2011404f8605013a026c07f81f321922c64062409f808a010c7f585730a8e15c405a8003112e407c10f81210d3a027c050875f0de2036c288840d07462d6206dc3a3070502d602280431fd615cc00780ff167a026e1ce8776808b010c7f585730ae219d400785d9013602d4302809d01fe011486480c5818a093c6a6865101b902d6007869d1392273431989c6813b0d2c04e901f010e08d444b40a19a1217842068b5e813f000c5ba81550c66057a04cc39d029d01167f585730cea021431090c91e76041c6a680ab0132109c23a4043808a010c007800303060e8c05a4045801e010c04f800301b5010e0508045001e042434e8da5001e010c4e181690291010e0078109138605243928feb0ade021400785d9014a010c1ce908e8087188404286750c5a02ac076892d0086094a050c0a1008a003c6d280ff81fe0472050cfeb001e028434e814b13990286050814701ff0e741d18a3c8143003c07f80a113920e7453d40ff81fe0e740a840a1801e01140b2856f001e021405086990b3e029481b8119045616b43198d9882330e7484540a18d3202842cf8873014a046411541658b0623541ce9058820304044668399119d054e0a9896082bf0e8c5bd415587462dda087c10f1329054e1cc898a829f0e8c51d40d78746035a0a6c14d073a0e8c525414d92e2266a0a4c39d150505062cf85ac81db03d40bf831d01d9046681b85ac821f0e644b440d7873a290a062c5b112a608944f1409d8696019404e8367023201de1bd820b06fa035c0a9406586960312022c077001e01147f58577069619d42ec810f112e407c3209117026201946d181a104220dfc55086930b2a1142087c5d90dc9031644b80c5203d03fe2bf89b8808b003c0228077013e036e75583a31215027e755814880ef027c022800f021201dc07f80db07460e743b340ff8c0a03fc34e83a3073a284207fc69d001e1a3c3028feb0a8e042407f800f021d03fe4cd895d130e26344ca86850b1a050421987570ec2)))) (q (q (ReplayFast.packedGroup 6 0x1e429a8b45056a17ac09c802d009d005e00980070016005c1c78b3d0016004c00b838f006a003c012862b040e008c147857900ae00c400780250bfe21e488b864680630e3c2f580f115cd008e00780250cee18ac10385ff0d2e01cc3348023005e017c2f5851f01d62d6a017c66b01e5008e33580fb00ea04e200bc00b0c0200f2009c007001600d40098571071e15c400b4013806a002c009838f002f369430d4013806a010c3158677000e002c687860b0026125480386670cd6005c02283150c72053200bc6770c56206c86481f30c420c7467b802300960b641bf85ef085209da009c0071a1e002c00980510201004e0038043006a18ac005801300b6005a009c62b1a1e17ac0098429002f01fc0444013813e0ba46648088800f00d4005802f071e1a7400980430c5619dc00b80710c36173401888790492445c00384f5007200cc292857d0ac627f472e813f02e23b9a019c035002e010c3158013001600bc1c7869d00e200c443c8249000e445c02d861b0b9a19dc3b8812d00661114374803f037617f485e83788073019c01c8059023900fe27a85250f86047401c400781562194003832d07c900c6021802f0016005c01a869d00e2186c2e680130cee17ac69c803f006213d401c852513fa03845598046807f18ac33b821b0afa193a017c0130d1e002c0838043009218040174021804201ac4d14021803e332c21f84f500d20082017c013006a010c02d800b010a1a3c7f5809917cd00861e9836b07020f8429b82d300c200846ef806d005e00fc08582ad032d01b6770810b1e910126009868f0016041c00980430bd6005c347803500922f9a035c39d14a101a6035839d0e82052202cc4d909a6052c0354049810a03b2009c0130086002c1c786010016004c1c780ef006a010c3158017020e03e472f80490bd6107407381608093016c31587710e62021a009c0430092004c005803517ce081c2a4857500af007481b85911671004e0218017009200d434e80710016019c068857b00b2167c02b84f500263ee40b784d90239015e6318132809300d434e80430c56005c00586010c163fac1038577014a40dc02480bb00da117c3188639073a275a025c62d015624b2024c1412045010e005803d801e012a017c15b1c01005e005801701be042200bc0351b4a00d400b8057008601a402b813d002e02042e68601008600f401a862b0cee002c2b1857d008e21e41249117009216440178509088a150c2018d8f0bf9011e2be8563006a002c2f580468103010c02b8017006a01a401e80350016005c31580430102029c03dc0c507c501262038033087238440414043807a015c01a869d002e002c0508601006a005c2e68cb30016158c2be90370b22010c1aa8898808719dc2e689fd037600cc3388043088a01242a1807b0a7d028630d862b1fd6021404c823706aa016c04f82e919920dea04fc4970022065204cc01d0c5601fc053801f006612ec20d80990dd214dc1c0409988ee0812034c42900b5011e27a862b0062011c01c8ee71eee39741ae829112dd00f602b8069002e1804005803c810333cc13b80c7063a0b9201ec16b007901fe322865e803b18ac00e824901523062034c057001615dc0344057806a005c005805700fe03ac606407f80fe1a3c03990370b9a140c33b84bf080e3844040865b0271020643b808309ea00cc2928237006200e203fc68f0c3501ce3158249084a21e2024c4430091016e31585d1046e17ba02bc00b00ae016a033c0b50141016e0c98a3080b316ec166405787c6005c00586010be60202025ca75073a2712012c025023d005e005800f02ca012a005c00b0c22003c306805705e5002e01a800b00e619cc00b8571037e005c0058571006a016430180730ce6016c33b862b00cd01ce005801700ae06340398057002e002c2b889fb0ae204d2039c05900ae005c005857100f20c142c3819880b3005c005857100ae003c179400b806a002c02c823d0c0600c403f80ab111a01ca03fc00b006a016403f860300e7072c0818ba480b3002c0078557001e1a2c34e822101b9002e01a80730132002c30781630351002e01a8073013208f4051809f0162158c2be800b01ea016418d829d1a6602fc1c040b19682199c3d6409f8c1e01ca04cc23d042618ac294826504ce31bc161407f8c5608f4294826704ca084c11682c280e7003c02b82f3002e1a3c007811480b302ac3168111158a21940518006802f005c3068059001e0bec00b8da50069016602c860d002d016600b86110231005e00b860f006a18ac301867700b2016c0df8067a00e18e41c2405b974a06aa02cc62b00fd005e00b800f00ae0bcc687813700b216140824059802e003c02b82f300b6343c33a80350c5a051403380ab0e6a045c02c8ac480cf015c007801705e6343c09d4057955e00d200bc035002e015c033823d00621a740094057806a005c315823d00ae02ac103805b0e69019e307801780ae005c07e405780ce01cc02b860f01c5019e02b80730c1e15ec06880670286002e09e81fb035204940058ed10b5e2922039c057001e030a02bc057006a1a74039823d0162183c009407380ae003c15c405780ae00d4316832700e601fe33b823d042614a48a4869680e7344c0ae405780fe019c307857a806b015c0c3803480af027c59e8035021a) (ReplayFast.packedGroup 5 0x2400585ff000e00041a580050026225c334866706ca0024349806f001608e400680150006009419e8473067604ac24f84450d1240ac16a85eb0dd241ec24d806306721144176808d06d60ac425e83d5038e45e40c4401580ba15b400a400d800e0024009834b112e002c300806f001a158c5e1400d800e0024009834b112e002c0018601004a00040378eab0bfe0cf423980ad015d002e002800f000e000400580170d1e0032009c009000a001c00985cd039e225a009c00f000e00040058009000a0d2c00e807d002e00362b8876e801300240038001004a001480f800d06961a4c19c8003112e01bc009860b04721a4400d86df0392017400a856d03f60dcc4a6837b0d221a540be837d05623c2434d85ac80270cf4228847300260f5415840138d221a4c37c89ff0c722e6a006c0070012001405e889680130014003834b0002003c0048365112e015400580170c2e1a3c00d81c906f61a546798ced034200443f38b48801300240038001001e007400180171fd600342438005000e0d2c1bf8531003e000433d80230c82098a006c0070012007424380070002439c0114009800e000430b4005802600142ff80050026001c00780010016181400b4005801a001c0098005069600741bd82710c02000488980090cd21644008828f01ca1462004c0070696004c00e837b0bf2003400282710c021734005867b1b0e044c36d802f051e00048898025067a0d2c1be8c9519a6252c0168009171603644a7808f02ee115c7b1402f8bd6225a006c00b000e004c002834b003a0dec13886010002444c012833d0cf615e475585610a2a0acc7df802f1e8e114423982b107aa0ebc58940058026001c1a58031203e0dec13988970002019411a8055040205e4755800b000a17e401986690d2600bc006842708060df485c90bd192a170a006c001001a22543f340338026003c0038001001600c4032901f112e3aac86680d51e3100160038031112e0d2c009901f06f60a5c095800100ca3aac007800b0cf601340f185770b2217e400280d50aee13d404583a316b900c6003801d0676004c003834b06f609c400780010016005c33d85611a1e0acc0f381fb02360dca016c17b16c1009612388968027004c003834b0002407c0438239112d008e44b8006803b407c00340138026001a00bc55913aa0e8c5ca40138696000404e901f025e01dc44b400b8006001e00b800b000e15c41c78b3d0026003c0058007002e15c401285ff006a1a74315822d004600740188879222e04f42b8800f004a18ac33b802d0d2d007609e838f0c5619dc00e8697206e00b619880e9024a088409140238c56)) (q (ReplayFast.packedGroup 4 0x14513400b8be218c454c4007800e0034001800a801b000453e400b800a03dc5178120801300145774007800e000400280b6800f0c7c002c005012e004400480070cee1d2444b400980120014003829b0c020024002829b01de002c02283150c6229e41ce87c080170014003860f0535002600280070012180400580030019002e30180068013000c00280090016003600783a901b5002e0058005018200640049067019e032c066881f0126350c00380910052182c7f585710d1e1a74006862b183217ac2a5801303360084069839d0b021f92009c005019601ea006c0c1019e0334065881f003200a400987c10f7e18ec3e5400b800a030400c800920ce033c06580cd103e001c015802910e207fc005800d001e02cc12680130c46340c81182a680270cfc1268036801f1e8c1d087c8801b001401380190016341409c80cf019603040668009103e21c46d9825b01361eda005c005000e19dc13d886a80131a7400280070c1a183c0c781f0800f00140078009000e210a004c39907461fb400087bc800f000c0078005019e030404b80910056009c00c87ed07420e7445987bd0c22001c2b8868f09f621d409f842d0946049c0c5886c800f001400c80c1001e0e743de8fed019e0334065887100a6024404a803b05320a7402087d4800b) (q (ReplayFast.packedGroup 2 0x2ada004c003000f00241c48007001e258a003c00907120e54003800d0c221a740058a78801b00241c48395000e18443048a8f0d3a06745494009801a0024007800512f200143048ae8801b0024006869d0c220014008863915d90046584863116090036007800512f1002600683a10011003e1ce8391001b) (ReplayFast.packedGroup 0 0xe000c00280010012263c1c689788013002400283a30722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34552 : (runProg 6 (evenMask 217) (s34552,get4 s34552 0) p34552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h55 h64 h76 h94 h95 h100 h109 h116 h117 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s34552 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R Z5243 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5730 u45 45) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),Z6774,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z190 u100 100),Z4595,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z971,Z5397,Z971,Z971⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5837 u45 45) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z6902,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4964,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5502,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z6148,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3546,Z7204,Z3546,Z3546⟩⟩,⟨⟨Z599,Z5102,Z599,Z599⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z5625 u45 45) u109 109),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6500 u95 95),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3862,(R Z7602 u95 95),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z5310,Z871,Z871⟩,⟨Z1756,(R (R Z5762 u45 45) u109 109),Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),Z6800,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4646 u45 45) u109 109),Z288,Z288⟩,⟨Z1008,Z5422,Z1008,Z1008⟩,⟨(R Z1971 u110 110),Z5866,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3318,(R Z6937 u95 95),Z3318,Z3318⟩⟩,⟨⟨Z440,Z5006,Z440,Z440⟩,⟨Z1213,(R (R (R Z5524 u45 45) u100 100) u109 109),Z1213,Z1213⟩,⟨(R Z2188 u110 110),Z6236,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3632,(R Z7259 u95 95),Z3632,Z3632⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5130 u45 45) u100 100) u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5647 u117 117),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2449 u109 109),Z6632,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z4126,(R Z7777 u95 95),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,Z5346,Z905,Z905⟩,⟨Z1802,(R Z5779 u117 117),Z1802,Z1802⟩,⟨(R u55 Z2848 55),Z6834,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4718 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1074 u117 117),Z5442,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5996 u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3378,(R Z7059 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5033 u45 45) u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1232,Z5571,Z1232,Z1232⟩,⟨(R Z2238 u123 123),(R Z6316 u95 95),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3670,Z7299,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5157 u45 45) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,(R Z5669 u100 100),Z1560,Z1560⟩,⟨(R (R Z2503 u110 110) u128 128),Z6719,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4176 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4498 u100 100) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z5372,Z942,Z942⟩,⟨Z1831,(R (R Z5818 u45 45) u109 109),Z1831,Z1831⟩,⟨(R u121 Z2951 121),Z6878,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4939,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R (R Z5473 u45 45) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,(R Z6068 u95 95),Z2053,Z2053⟩,⟨Z3493,Z7147,Z3493,Z3493⟩⟩,⟨⟨(R u12 Z551 12),Z5078,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1322,(R Z5596 u100 100),Z1322,Z1322⟩,⟨(R u12 Z2257 12),Z6408,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3783,Z7463,Z3783,Z3783⟩⟩,⟨⟨(R u12 Z771 12),Z5198,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z5704 u100 100) u117 117),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6743,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4338 u45 45) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5250 u45 45) u100 100) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z5735,Z1723,Z1723⟩,⟨(R u116 Z2701 116),(R Z6784 u95 95),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4614,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,Z5405,Z976,Z976⟩,⟨Z1928,Z5842,Z1928,Z1928⟩,⟨(R u57 Z3034 57),(R Z6908 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4978,Z387,Z387⟩,⟨Z1182,Z5507,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6176,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3568,Z7219,Z3568,Z3568⟩⟩,⟨⟨(R Z623 u45 45),Z5116,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5629 u45 45) u109 109),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6520,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3875,Z7639,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4371,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z5320,Z882,Z882⟩,⟨(R Z1760 u100 100),(R (R Z5766 u45 45) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2815 126),(R Z6809 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,(R Z4660 u117 117),Z292,Z292⟩,⟨(R Z1017 u92 92),(R Z5427 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1976 u110 110),(R Z5870 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩,⟨⟨Z459,Z5011,Z459,Z459⟩,⟨Z1220,(R Z5538 u117 117),Z1220,Z1220⟩,⟨Z2207,Z6252,Z2207,Z2207⟩,⟨Z3644,Z7265,Z3644,Z3644⟩⟩,⟨⟨Z679,(R Z5136 u100 100),Z679,Z679⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5651,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2453 u109 109),Z6656,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z4138,(R Z7791 u95 95),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z5350,Z909,Z909⟩,⟨(R Z1813 u100 100),(R Z5784 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2878,(R Z6851 u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4728,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R Z5452 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6012,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3386,Z7071,Z3386,Z3386⟩⟩,⟨⟨Z519,Z5039,Z519,Z519⟩,⟨(R u57 Z1239 57),Z5579,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z6332,Z2243,Z2243⟩,⟨Z3696,Z7372,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5169 u45 45) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1569,(R Z5673 u100 100),Z1569,Z1569⟩,⟨(R u57 Z2509 57),Z6724,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4514,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z5377,Z950,Z950⟩,⟨(R Z1842 u52 52),(R (R Z5822 u45 45) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2959 121),Z6887,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4945,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R (R Z5483 u45 45) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,Z6084,Z2059,Z2059⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z555 12),Z5083,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5605,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u12 Z2261 12),Z6428,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3822,(R Z7492 u95 95),Z3822,Z3822⟩⟩,⟨⟨Z787,(R Z5204 u117 117),Z787,Z787⟩,⟨Z1659,Z5710,Z1659,Z1659⟩,⟨(R u116 Z2599 116),Z6751,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4282 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4350,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5277 u45 45) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨(R u116 Z2710 116),Z6788,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4631 u45 45) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),Z5410,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,(R Z5848 u117 117),Z1953,Z1953⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6919,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4990,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1200,Z5512,Z1200,Z1200⟩,⟨(R Z2160 u58 58),Z6192,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3589,Z7224,Z3589,Z3589⟩⟩,⟨⟨Z646,Z5120,Z646,Z646⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5636,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R Z2423 u45 45),(R Z6580 u95 95),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z4062,Z7668,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4404,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z5326,Z892,Z892⟩,⟨Z1765,(R Z5770 u117 117),Z1765,Z1765⟩,⟨(R u55 Z2826 55),Z6813,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨Z296,Z4686,Z296,Z296⟩,⟨Z1044,(R Z5431 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5960,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3351,Z7040,Z3351,Z3351⟩⟩,⟨⟨Z483,(R Z5017 u117 117),Z483,Z483⟩,⟨Z1224,Z5550,Z1224,Z1224⟩,⟨Z2219,Z6272,Z2219,Z2219⟩,⟨Z3651,Z7273,Z3651,Z3651⟩⟩,⟨⟨(R Z699 u94 94),Z5142,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5656 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,Z6680,Z2459,Z2459⟩,⟨Z4150,Z7812,Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4468,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z913,(R Z5356 u100 100),Z913,Z913⟩,⟨Z1817,(R (R Z5791 u45 45) u109 109),Z1817,Z1817⟩,⟨(R u116 Z2917 116),Z6857,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4910,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5458,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2036,Z6032,Z2036,Z2036⟩,⟨Z3427,Z7078,Z3427,Z3427⟩⟩,⟨⟨(R Z540 u76 76),Z5062,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5583 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2249 12),Z6356,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3754,Z7411,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z733 71),Z5175,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,(R (R (R Z5685 u45 45) u100 100) u109 109),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z6732,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4202⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4560 u45 45) u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z958,(R (R Z5382 u45 45) u109 109),Z958,Z958⟩,⟨Z1894,(R (R Z5829 u45 45) u109 109),Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z6892 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4950,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R Z5487 u45 45) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z6112,Z2072,Z2072⟩,⟨Z3517,(R Z7193 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5087,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1349 28),Z5610,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2274,Z6452,Z2274,Z2274⟩,⟨Z3829,Z7517,Z3829,Z3829⟩⟩,⟨⟨Z799,(R (R Z5214 u45 45) u109 109),Z799,Z799⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6756,Z2613,Z2613⟩,(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5290 u45 45) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R (R Z5753 u45 45) u109 109),Z1743,Z1743⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6794,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨Z247,(R (R (R Z4636 u45 45) u109 109) u117 117),Z247,Z247⟩,⟨(R u116 Z1000 116),Z5416,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1962,(R Z5858 u117 117),Z1962,Z1962⟩,⟨Z3211,Z6925,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R Z4995 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,(R Z5517 u117 117),Z1207,Z1207⟩,⟨(R Z2183 u110 110),Z6212,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3611,Z7235,Z3611,Z3611⟩⟩,⟨⟨(R Z651 u109 109),Z5125,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5643 u117 117),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2432,Z6604,Z2432,Z2432⟩,⟨Z4096,Z7713,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4422 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z5341,Z899,Z899⟩,⟨Z1788,(R Z5775 u117 117),Z1788,Z1788⟩,⟨(R u55 Z2830 55),Z6822,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨(R u7 Z306 7),Z4707,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,Z5437,Z1051,Z1051⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5976,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3372,Z7049,Z3372,Z3372⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5029 u45 45) u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1228,(R (R Z5561 u45 45) u109 109),Z1228,Z1228⟩,⟨Z2226,Z6296,Z2226,Z2226⟩,⟨Z3663,Z7294,Z3663,Z3663⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5149 u45 45) u109 109),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1498 u94 94),(R Z5663 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2487,Z6715,Z2487,Z2487⟩,⟨Z4162,Z7843,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4482 u45 45) u100 100) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5366,Z917,Z917⟩,⟨Z1823,(R (R Z5795 u45 45) u109 109),Z1823,Z1823⟩,⟨(R u57 Z2941 57),Z6865,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4915,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5463,Z1114,Z1114⟩,⟨Z2047,Z6048,Z2047,Z2047⟩,⟨Z3447,Z7087,Z3447,Z3447⟩⟩,⟨⟨Z545,Z5071,Z545,Z545⟩,⟨(R u121 Z1279 121),(R (R (R Z5590 u45 45) u100 100) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z6380,Z2253,Z2253⟩,⟨Z3776,Z7440,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z746 71),Z5190,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R (R Z5698 u100 100) u117 117),Z1614,Z1614⟩,⟨Z2560,Z6737,Z2560,Z2560⟩,Z4244⟩⟩,⟨⟨⟨Z164,Z4578,Z164,Z164⟩,⟨Z967,(R (R (R Z5393 u45 45) u109 109) u117 117),Z967,Z967⟩,⟨(R Z1919 u109 109),(R (R (R Z5833 u45 45) u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6896,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4955,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5495 u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R Z2079 u100 100),Z6128,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3525,Z7198,Z3525,Z3525⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5094 u45 45) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1381,Z5615,Z1381,Z1381⟩,⟨(R (R Z2292 u76 76) u100 100),Z6472,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3833,(R Z7569 u95 95),Z3833,Z3833⟩⟩,⟨⟨(R Z806 u76 76),(R Z5231 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1698 65),(R (R Z5726 u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2649 116),Z6760,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5245,Z811,Z811⟩,⟨Z1706,(R (R Z5731 u45 45) u109 109),Z1706,Z1706⟩,⟨(R u116 Z2696 116),Z6780,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4602,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z972 28),Z5400,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,(R Z5839 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z6903,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4965,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5504 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z6152,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3547,(R Z7206 u95 95),Z3547,Z3547⟩⟩,⟨⟨Z602,(R (R Z5107 u45 45) u109 109),Z602,Z602⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5626 u45 45) u109 109),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6508,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3863,Z7605,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4367,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z5314,Z875,Z875⟩,⟨Z1757,(R (R Z5763 u45 45) u109 109),Z1757,Z1757⟩,⟨(R u126 Z2809 126),Z6801,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z289,(R (R Z4648 u45 45) u109 109),Z289,Z289⟩,⟨(R u116 Z1009 116),(R (R Z5423 u45 45) u109 109),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z1972 u110 110),Z5867,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3319,Z6938,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z452 12),(R Z5008 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1215,(R Z5531 u100 100),Z1215,Z1215⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z3635,(R Z7260 u95 95),Z3635,Z3635⟩⟩,⟨⟨Z657,(R Z5131 u100 100),Z657,Z657⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5648 u117 117),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2450 u109 109),Z6636,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z4128,(R Z7778 u95 95),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,Z5347,Z906,Z906⟩,⟨Z1803,Z5780,Z1803,Z1803⟩,⟨(R u55 Z2849 55),(R Z6848 u95 95),(R u55 Z2849 55),(R u55 Z2849 55)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4720 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u117 117),(R Z5443 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2010 71),Z6000,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5034 u45 45) u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1233,Z5576,Z1233,Z1233⟩,⟨(R Z2239 u123 123),Z6320,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3689,Z7300,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5165 u45 45) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,(R Z5670 u100 100),Z1563,Z1563⟩,⟨(R (R Z2504 u110 110) u128 128),Z6720,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4178⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4500 u100 100) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R Z5374 u45 45) u109 109),Z943,Z943⟩,⟨Z1833,(R (R (R Z5819 u45 45) u109 109) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z6884,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4941,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z5480,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,Z6072,Z2054,Z2054⟩,⟨Z3496,Z7153,Z3496,Z3496⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5080 u45 45) u109 109),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5597 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u12 Z2258 12),(R Z6416 u95 95),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3805,Z7470,Z3805,Z3805⟩⟩,⟨⟨Z773,(R (R Z5200 u45 45) u109 109),Z773,Z773⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5705 u100 100),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2589 116),Z6744,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4340 u45 45) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z5260 u45 45) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨(R u116 Z2703 116),Z6785,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4622 u45 45) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),Z5406,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1931,Z5844,Z1931,Z1931⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4983 u45 45) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,Z5508,Z1193,Z1193⟩,⟨(R u121 Z2125 121),Z6180,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩,⟨⟨(R Z625 u45 45),Z5117,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1398 28),(R (R Z5630 u45 45) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3881,(R Z7652 u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4390 u45 45) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,Z5321,Z885,Z885⟩,⟨(R Z1761 u100 100),(R (R Z5767 u45 45) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2816 126),Z6810,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z293,Z4666,Z293,Z293⟩,⟨Z1023,Z5428,Z1023,Z1023⟩,⟨Z1977,(R Z5871 u117 117),Z1977,Z1977⟩,⟨Z3328,Z6988,Z3328,Z3328⟩⟩,⟨⟨Z472,(R (R Z5013 u45 45) u109 109),Z472,Z472⟩,⟨Z1221,Z5541,Z1221,Z1221⟩,⟨Z2210,(R Z6260 u95 95),Z2210,Z2210⟩,⟨Z3645,Z7266,Z3645,Z3645⟩⟩,⟨⟨Z680,Z5138,Z680,Z680⟩,⟨(R u28 Z1416 28),Z5652,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2454,Z6660,Z2454,Z2454⟩,⟨(R Z4142 u100 100),Z7798,(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z5351,Z910,Z910⟩,⟨(R Z1814 u100 100),(R Z5785 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u55 Z2888 55),(R Z6852 u95 95),(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u71 Z324 71),Z4732,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5453 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6016,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,(R Z7073 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z531,Z5040,Z531,Z531⟩,⟨(R u121 Z1265 121),Z5580,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2244,Z6336,Z2244,Z2244⟩,⟨Z3712,Z7378,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5170 u45 45) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R Z5678 u100 100),Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6725,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4524 u45 45) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z5379,Z952,Z952⟩,⟨Z1871,(R (R (R Z5824 u45 45) u109 109) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6888,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R (R Z5484 u45 45) u109 109) u117 117),Z1129,Z1129⟩,⟨Z2064,Z6092,Z2064,Z2064⟩,⟨Z3503,(R Z7179 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5084 u117 117),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨(R u12 Z2262 12),Z6432,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3823,Z7495,Z3823,Z3823⟩⟩,⟨⟨Z788,Z5207,Z788,Z788⟩,⟨(R u1 Z1663 1),Z5711,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z6752,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4284 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5285 u45 45) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z5746,Z1734,Z1734⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6789,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4632 u45 45) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),Z5411,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5850,Z1954,Z1954⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6920,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4991 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,(R (R Z5513 u45 45) u109 109),Z1203,Z1203⟩,⟨Z2164,(R Z6200 u95 95),Z2164,Z2164⟩,⟨Z3606,Z7227,Z3606,Z3606⟩⟩,⟨⟨(R Z647 u109 109),Z5121,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1403 28),Z5637,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2425 u45 45),(R Z6584 u95 95),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z4070,Z7678,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4405 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R (R Z5332 u45 45) u109 109),Z894,Z894⟩,⟨Z1773,Z5771,Z1773,Z1773⟩,⟨(R u55 Z2827 55),Z6818,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨Z297,Z4688,Z297,Z297⟩,⟨Z1046,Z5433,Z1046,Z1046⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5964,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3353,(R Z7044 u95 95),Z3353,Z3353⟩⟩,⟨⟨Z484,Z5018,Z484,Z484⟩,⟨Z1225,(R (R Z5551 u45 45) u109 109),Z1225,Z1225⟩,⟨Z2220,Z6276,Z2220,Z2220⟩,⟨Z3653,Z7274,Z3653,Z3653⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5144 u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5659 u100 100) u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2463,Z6692,Z2463,Z2463⟩,⟨Z4152,Z7823,Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4472 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,(R Z5362 u100 100),Z914,Z914⟩,⟨Z1819,(R (R (R Z5792 u45 45) u109 109) u117 117),Z1819,Z1819⟩,⟨Z2920,Z6858,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z4911,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z5460 u117 117),Z1103,Z1103⟩,⟨Z2041,Z6036,Z2041,Z2041⟩,⟨Z3437,Z7082,Z3437,Z3437⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5065 u45 45) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1274 121),Z5585,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6360,Z2250,Z2250⟩,⟨Z3756,(R Z7435 u95 95),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z736 71),Z5176,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R (R (R Z5686 u45 45) u100 100) u109 109),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4216⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4562,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z961,(R (R Z5390 u45 45) u109 109),Z961,Z961⟩,⟨(R Z1895 u45 45),(R (R Z5830 u45 45) u109 109),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6893,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z344 7),Z4951,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5490 u117 117),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2076,Z6116,Z2076,Z2076⟩,⟨Z3519,Z7194,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z561 12),Z5089,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1352,Z5611,Z1352,Z1352⟩,⟨Z2280,(R Z6460 u95 95),Z2280,Z2280⟩,⟨Z3830,Z7518,Z3830,Z3830⟩⟩,⟨⟨Z800,(R Z5218 u117 117),Z800,Z800⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u55 Z2632 55),Z6757,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4360,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5291 u45 45) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5754,Z1744,Z1744⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6795,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨Z268,(R (R Z4640 u45 45) u109 109),Z268,Z268⟩,⟨Z1002,Z5417,Z1002,Z1002⟩,⟨Z1963,(R Z5859 u117 117),Z1963,Z1963⟩,⟨(R u55 Z3231 55),Z6933,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u65 Z428 65),Z5002,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,Z5519,Z1209,Z1209⟩,⟨(R Z2185 u110 110),Z6216,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3613,(R Z7239 u95 95),Z3613,Z3613⟩⟩,⟨⟨Z652,Z5126,Z652,Z652⟩,⟨(R u28 Z1407 28),Z5644,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2433,Z6612,Z2433,Z2433⟩,⟨(R Z4108 u117 117),(R Z7769 u95 95),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4423 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z5342,Z901,Z901⟩,⟨Z1789,Z5776,Z1789,Z1789⟩,⟨(R u55 Z2836 55),Z6824,(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨(R u7 Z309 7),Z4708,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,Z5438,Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5030 u45 45) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1229,(R (R (R Z5562 u45 45) u109 109) u117 117),Z1229,Z1229⟩,⟨Z2230,Z6300,Z2230,Z2230⟩,⟨Z3665,Z7295,Z3665,Z3665⟩⟩,⟨⟨Z705,Z5150,Z705,Z705⟩,⟨Z1554,(R (R (R Z5664 u45 45) u100 100) u109 109),Z1554,Z1554⟩,⟨Z2489,Z6716,Z2489,Z2489⟩,Z4166⟩⟩,⟨⟨⟨Z88,(R Z4486 u100 100),Z88,Z88⟩,⟨Z926,Z5367,Z926,Z926⟩,⟨Z1825,Z5800,Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4919,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,(R (R Z5465 u45 45) u109 109),Z1115,Z1115⟩,⟨Z2049,Z6052,Z2049,Z2049⟩,⟨Z3449,Z7090,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z547 12),Z5073,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1288,(R Z5591 u100 100),Z1288,Z1288⟩,⟨Z2254,Z6384,Z2254,Z2254⟩,⟨Z3778,(R Z7456 u95 95),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z749 71),Z5191,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1623 28),(R Z5699 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6739 u95 95),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4254⟩⟩,⟨⟨⟨Z179,Z4582,Z179,Z179⟩,⟨Z968,(R (R Z5394 u45 45) u109 109),Z968,Z968⟩,⟨(R Z1920 u117 117),(R (R (R Z5834 u45 45) u109 109) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6897,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4956,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5498,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R Z6136 u95 95),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3530,Z7199,Z3530,Z3530⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5098 u117 117),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z5616,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6476,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3854,(R Z7598 u95 95),Z3854,Z3854⟩⟩,⟨⟨(R Z807 u76 76),Z5234,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5727 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6761,Z2655,Z2655⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4330,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u116 Z2697 116),Z6781,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4603,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z973,Z5401,Z973,Z973⟩,⟨Z1925,Z5840,Z1925,Z1925⟩,⟨(R u57 Z3030 57),Z6905,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4966,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5505 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3550,Z7210,Z3550,Z3550⟩⟩,⟨⟨Z620,(R Z5111 u117 117),Z620,Z620⟩,⟨(R u28 Z1395 28),(R (R Z5627 u45 45) u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6512,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3866,Z7607,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4368,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,Z5316,Z877,Z877⟩,⟨Z1758,(R (R (R Z5764 u45 45) u109 109) u117 117),Z1758,Z1758⟩,⟨(R u126 Z2812 126),Z6806,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z290,Z4650,Z290,Z290⟩,⟨(R u116 Z1012 116),Z5425,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1974 u110 110),Z5868,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z453 12),Z5009,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1217,(R (R Z5534 u45 45) u109 109),Z1217,Z1217⟩,⟨Z2196,Z6244,Z2196,Z2196⟩,⟨Z3641,(R Z7261 u95 95),Z3641,Z3641⟩⟩,⟨⟨Z663,(R Z5132 u100 100),Z663,Z663⟩,⟨(R u28 Z1412 28),(R Z5649 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2451 u109 109),Z6640,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z4130,(R Z7783 u95 95),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4454 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R Z5348 u117 117),Z907,Z907⟩,⟨Z1805,Z5782,Z1805,Z1805⟩,⟨(R u55 Z2850 55),(R Z6849 u95 95),(R u55 Z2850 55),(R u55 Z2850 55)⟩⟩,⟨⟨(R u71 Z320 71),Z4722,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5445 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6004,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5035 u45 45) u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1234,(R Z5577 u117 117),Z1234,Z1234⟩,⟨(R Z2241 u123 123),Z6324,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3690,Z7329,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5166 u45 45) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1565,(R Z5671 u100 100),Z1565,Z1565⟩,⟨(R Z2505 u128 128),(R Z6722 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4180⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4502 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z5375,Z945,Z945⟩,⟨Z1836,(R (R Z5820 u45 45) u109 109),Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z6885,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4942,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R (R Z5481 u45 45) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,Z6076,Z2055,Z2055⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z553 12),Z5081,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5600 u45 45) u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2259,Z6420,Z2259,Z2259⟩,⟨Z3818,Z7489,Z3818,Z3818⟩⟩,⟨⟨Z774,Z5201,Z774,Z774⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5706 u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2590 116),Z6749,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5269 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5737,Z1726,Z1726⟩,⟨(R u116 Z2705 116),Z6786,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4624 u45 45) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),Z5407,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6911,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4985,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,(R Z5509 u100 100),Z1195,Z1195⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z3583,Z7222,Z3583,Z3583⟩⟩,⟨⟨Z628,Z5118,Z628,Z628⟩,⟨(R u28 (R u12 Z1400 12) 28),(R (R Z5631 u45 45) u109 109),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2407,(R Z6572 u95 95),Z2407,Z2407⟩,⟨Z3915,(R Z7656 u95 95),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4392 u45 45) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R Z5323 u117 117),Z887,Z887⟩,⟨(R Z1762 u100 100),Z5768,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2818 126),Z6811,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,Z4674,Z294,Z294⟩,⟨Z1027,Z5429,Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z5872,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3335,Z7037,Z3335,Z3335⟩⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨Z1222,(R (R Z5543 u45 45) u109 109),Z1222,Z1222⟩,⟨Z2214,Z6264,Z2214,Z2214⟩,⟨Z3647,Z7267,Z3647,Z3647⟩⟩,⟨⟨Z683,(R (R Z5140 u45 45) u109 109),Z683,Z683⟩,⟨Z1447,(R Z5653 u100 100),Z1447,Z1447⟩,⟨(R u46 Z2456 46),Z6664,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R Z4143 u100 100),Z7799,(R Z4143 u100 100),(R Z4143 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4466,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z911,(R Z5354 u100 100),Z911,Z911⟩,⟨(R Z1815 u100 100),Z5786,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6853 u95 95),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4905,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,Z5454,Z1088,Z1088⟩,⟨(R Z2024 u119 119),Z6020,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3390,Z7074,Z3390,Z3390⟩⟩,⟨⟨Z535,Z5041,Z535,Z535⟩,⟨(R u121 Z1268 121),(R Z5581 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6340,Z2245,Z2245⟩,⟨Z3713,Z7398,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5171 u45 45) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1577,(R (R (R Z5680 u45 45) u100 100) u109 109),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4194⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨Z954,Z5380,Z954,Z954⟩,⟨Z1877,(R (R Z5826 u45 45) u109 109),Z1877,Z1877⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4947,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5485 u45 45) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,Z6104,Z2070,Z2070⟩,⟨Z3505,Z7185,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z557 12),Z5085,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 Z1346 28),Z5607,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2269,Z6436,Z2269,Z2269⟩,⟨Z3824,Z7496,Z3824,Z3824⟩⟩,⟨⟨Z794,Z5208,Z794,Z794⟩,⟨(R u1 Z1666 1),(R Z5713 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6753,Z2605,Z2605⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4354 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5287 u45 45) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5748 u117 117),Z1735,Z1735⟩,⟨(R u116 Z2714 116),Z6790,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4633 u45 45) u109 109) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z997,(R Z5414 u117 117),Z997,Z997⟩,⟨Z1956,Z5851,Z1956,Z1956⟩,⟨(R u126 Z3197 126),(R Z6923 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4992 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z5515,Z1205,Z1205⟩,⟨Z2166,Z6204,Z2166,Z2166⟩,⟨Z3609,(R Z7229 u95 95),Z3609,Z3609⟩⟩,⟨⟨(R Z649 u109 109),Z5122,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5641,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2426,(R Z6588 u95 95),Z2426,Z2426⟩,⟨(R Z4074 u100 100),(R Z7701 u95 95),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R Z4408 u117 117),Z35,Z35⟩,⟨Z895,(R Z5336 u117 117),Z895,Z895⟩,⟨Z1779,Z5772,Z1779,Z1779⟩,⟨(R u55 Z2828 55),(R Z6820 u95 95),(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨Z298,Z4698,Z298,Z298⟩,⟨Z1047,Z5434,Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩,⟨⟨Z485,Z5019,Z485,Z485⟩,⟨Z1226,Z5558,Z1226,Z1226⟩,⟨Z2222,Z6280,Z2222,Z2222⟩,⟨Z3658,Z7278,Z3658,Z3658⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5145,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5660 u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,⟨Z4154,Z7833,Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5363,Z915,Z915⟩,⟨Z1820,(R (R Z5793 u45 45) u109 109),Z1820,Z1820⟩,⟨(R u116 Z2923 116),Z6859,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4913 u45 45) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5461,Z1105,Z1105⟩,⟨Z2042,Z6040,Z2042,Z2042⟩,⟨Z3443,Z7083,Z3443,Z3443⟩⟩,⟨⟨(R Z543 u76 76),Z5066,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1276 121),Z5586,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2251 12),(R Z6368 u95 95),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3763,Z7436,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z740 71),Z5181,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1611 28),(R Z5691 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2548 121),Z6735,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4232⟩⟩,⟨⟨⟨Z160,Z4568,Z160,Z160⟩,⟨Z964,(R (R Z5391 u45 45) u109 109),Z964,Z964⟩,⟨(R Z1897 u45 45),(R (R Z5831 u45 45) u109 109),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6894,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4952,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u100 100),Z6120,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3521,Z7195,Z3521,Z3521⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5090 u100 100),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1358,(R Z5613 u117 117),Z1358,Z1358⟩,⟨(R Z2289 u100 100),Z6464,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3831,Z7541,Z3831,Z3831⟩⟩,⟨⟨Z804,Z5221,Z804,Z804⟩,⟨(R u65 Z1694 65),Z5723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z6758,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z5292,Z859,Z859⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6798,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨Z269,(R (R Z4644 u45 45) u109 109),Z269,Z269⟩,⟨(R u116 Z1003 116),Z5418,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1966,Z5862,Z1966,Z1966⟩,⟨(R (R (R (R Z3259 u95 95) u119 119) u123 123) u128 128),Z6934,(R (R (R (R Z3259 u95 95) u119 119) u123 123) u128 128),(R (R (R (R Z3259 u95 95) u119 119) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5004 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,Z5520,Z1210,Z1210⟩,⟨Z2186,Z6220,Z2186,Z2186⟩,⟨Z3619,(R Z7257 u95 95),Z3619,Z3619⟩⟩,⟨⟨Z653,(R Z5127 u100 100),Z653,Z653⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5645,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2434,Z6616,Z2434,Z2434⟩,⟨Z4112,(R Z7771 u95 95),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4426,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z903,(R (R Z5344 u45 45) u109 109),Z903,Z903⟩,⟨Z1790,Z5777,Z1790,Z1790⟩,⟨(R u55 Z2837 55),Z6831,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4712 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),(R Z5439 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5984,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3375,Z7055,Z3375,Z3375⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5031 u45 45) u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1230,(R (R Z5563 u45 45) u109 109),Z1230,Z1230⟩,⟨Z2233,Z6304,Z2233,Z2233⟩,⟨Z3666,Z7296,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z707 7),Z5151,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,(R Z5665 u100 100),Z1556,Z1556⟩,⟨Z2498,Z6717,Z2498,Z2498⟩,Z4168⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,Z5370,Z938,Z938⟩,⟨Z1827,Z5810,Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6874,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4929 u45 45) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,(R Z5469 u117 117),Z1118,Z1118⟩,⟨Z2051,Z6056,Z2051,Z2051⟩,⟨Z3488,Z7145,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z548 12),Z5075,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1302 28),(R Z5592 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2255 12),Z6392,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3780,(R Z7457 u95 95),Z3780,Z3780⟩⟩,⟨⟨Z758,Z5192,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5701 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6740,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4256⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4592 u45 45) u109 109),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z969,(R (R Z5395 u45 45) u109 109),Z969,Z969⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5835 u45 45) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3019 57),Z6898,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4958 u45 45) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5499 u117 117),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R Z2082 u100 100),Z6140,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3534,Z7202,Z3534,Z3534⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5100,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z5617 u45 45) u109 109),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6480,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3859,(R Z7600 u95 95),Z3859,Z3859⟩⟩,⟨⟨Z808,(R (R Z5239 u45 45) u109 109),Z808,Z808⟩,⟨(R u65 Z1701 65),(R (R (R Z5728 u45 45) u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2665 u119 119) u123 123),Z6764,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5248 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,(R Z5734 u117 117),Z1715,Z1715⟩,⟨(R u116 Z2699 116),Z6782,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4610,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z975 28),Z5402,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u46 Z1926 46),Z5841,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3032 57),Z6906,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4971 u45 45) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1177 u95 95) u119 119),Z5506,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3551,(R Z7218 u95 95),Z3551,Z3551⟩⟩,⟨⟨(R Z621 u45 45),(R Z5115 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1396 28),(R (R (R Z5628 u45 45) u109 109) u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6516,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3868,Z7613,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4370,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R (R Z5319 u45 45) u109 109),Z879,Z879⟩,⟨(R Z1759 u100 100),(R (R Z5765 u45 45) u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2813 126),Z6807,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z291,Z4654,Z291,Z291⟩,⟨(R u116 Z1015 116),Z5426,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z1975 u110 110),(R Z5869 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3322,Z6955,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z456 12),Z5010,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1219,Z5537,Z1219,Z1219⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,⟨Z3642,(R Z7262 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z5134 u100 100) u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5650,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2452,Z6644,Z2452,Z2452⟩,⟨Z4132,(R Z7787 u95 95),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5349,Z908,Z908⟩,⟨Z1808,(R Z5783 u117 117),Z1808,Z1808⟩,⟨(R u55 Z2851 55),(R Z6850 u95 95),(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨(R u71 Z321 71),Z4724,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R (R (R Z5446 u45 45) u100 100) u109 109),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6008,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z503 12),Z5036,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1235,Z5578,Z1235,Z1235⟩,⟨Z2242,Z6328,Z2242,Z2242⟩,⟨Z3691,(R Z7367 u95 95),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5168 u45 45) u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R (R (R Z5672 u45 45) u100 100) u109 109),Z1566,Z1566⟩,⟨(R (R Z2506 u110 110) u128 128),Z6723,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z4182⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z5376,Z948,Z948⟩,⟨(R Z1839 u52 52),(R (R Z5821 u45 45) u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2958 121),Z6886,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4944 u45 45) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),(R (R Z5482 u45 45) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z6080,Z2058,Z2058⟩,⟨Z3500,Z7163,Z3500,Z3500⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5082,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1339 u94 94),Z5602,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u12 Z2260 12),Z6424,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3821,Z7490,Z3821,Z3821⟩⟩,⟨⟨(R u12 Z777 12),Z5203,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5709 u45 45) u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2598 116),Z6750,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4346,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5271,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1728,(R Z5739 u117 117),Z1728,Z1728⟩,⟨(R u116 Z2707 116),Z6787,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4630 u45 45) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5409,Z982,Z982⟩,⟨Z1951,(R Z5847 u117 117),Z1951,Z1951⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6912,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5511,Z1197,Z1197⟩,⟨Z2151,Z6188,Z2151,Z2151⟩,⟨Z3585,Z7223,Z3585,Z3585⟩⟩,⟨⟨Z631,(R (R Z5119 u45 45) u109 109),Z631,Z631⟩,⟨(R u28 Z1401 28),Z5632,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2408,(R Z6576 u95 95),Z2408,Z2408⟩,⟨Z4056,Z7662,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4402,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,Z5325,Z888,Z888⟩,⟨(R Z1764 u100 100),Z5769,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2821 u117 117),Z6812,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z295,Z4682,Z295,Z295⟩,⟨Z1032,Z5430,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5956,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3337,Z7038,Z3337,Z3337⟩⟩,⟨⟨Z476,Z5016,Z476,Z476⟩,⟨Z1223,Z5545,Z1223,Z1223⟩,⟨Z2217,Z6268,Z2217,Z2217⟩,⟨Z3649,Z7268,Z3649,Z3649⟩⟩,⟨⟨Z689,Z5141,Z689,Z689⟩,⟨Z1461,(R (R (R Z5655 u45 45) u100 100) u109 109),Z1461,Z1461⟩,⟨(R u46 Z2458 46),Z6676,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z4144 u100 100),Z7808,(R Z4144 u100 100),(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z912,(R (R (R Z5355 u45 45) u100 100) u109 109),Z912,Z912⟩,⟨(R Z1816 u100 100),Z5787,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2916 116),Z6856,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4908,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5456 u45 45) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨Z3425,Z7075,Z3425,Z3425⟩⟩,⟨⟨Z538,Z5060,Z538,Z538⟩,⟨(R u121 Z1270 121),(R Z5582 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2246 12),Z6352,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3716,Z7403,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z725 7),Z5172,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1578,(R (R (R (R Z5683 u45 45) u100 100) u109 109) u117 117),Z1578,Z1578⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4201⟩⟩,⟨⟨⟨Z157,Z4546,Z157,Z157⟩,⟨Z956,Z5381,Z956,Z956⟩,⟨(R Z1893 u45 45),(R (R (R Z5828 u45 45) u109 109) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2962 121),Z6890,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4949,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5486 u45 45) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6108,Z2071,Z2071⟩,⟨Z3506,Z7189,Z3506,Z3506⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5086,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1347 28),(R (R Z5609 u45 45) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2271,Z6440,Z2271,Z2271⟩,⟨Z3825,Z7508,Z3825,Z3825⟩⟩,⟨⟨Z798,Z5209,Z798,Z798⟩,⟨(R u1 Z1672 1),Z5714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6755 u95 95),Z2611,Z2611⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4356 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5288 u45 45) u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1737,Z5750,Z1737,Z1737⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6793,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4634 u45 45) u109 109) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z999,Z5415,Z999,Z999⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6924,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4994 u45 45) u100 100) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,Z5516,Z1206,Z1206⟩,⟨Z2177,Z6208,Z2177,Z2177⟩,⟨Z3610,Z7233,Z3610,Z3610⟩⟩,⟨⟨(R Z650 u109 109),Z5124,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1405 28),Z5642,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2427 u45 45),(R Z6592 u95 95),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z4084,Z7707,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z5340 u100 100),Z897,Z897⟩,⟨Z1787,Z5773,Z1787,Z1787⟩,⟨(R u55 Z2829 55),Z6821,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u7 Z304 7),Z4706,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R (R Z5435 u45 45) u109 109),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5972,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3359,Z7048,Z3359,Z3359⟩⟩,⟨⟨Z486,Z5020,Z486,Z486⟩,⟨Z1227,(R (R Z5559 u45 45) u109 109),Z1227,Z1227⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨Z3661,Z7284,Z3661,Z3661⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5146,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5661 u100 100),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2485,Z6714,Z2485,Z2485⟩,⟨(R (R Z4160 u45 45) u109 109),Z7834,(R (R Z4160 u45 45) u109 109),(R (R Z4160 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4478 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z916,(R (R Z5365 u45 45) u109 109),Z916,Z916⟩,⟨Z1822,(R (R Z5794 u45 45) u109 109),Z1822,Z1822⟩,⟨(R (R Z2928 u119 119) u128 128),Z6864,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4914,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1106,Z5462,Z1106,Z1106⟩,⟨Z2044,Z6044,Z2044,Z2044⟩,⟨Z3446,Z7084,Z3446,Z3446⟩⟩,⟨⟨(R Z544 u76 76),(R Z5069 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5588 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),Z6376,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3775,Z7437,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),(R Z5189 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1612 28),(R Z5696 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2556 u117 117),Z6736,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4570,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z966,(R (R Z5392 u45 45) u109 109),Z966,Z966⟩,⟨Z1898,(R (R (R Z5832 u45 45) u109 109) u117 117),Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6895,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4953,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5493,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),Z6124,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3524,Z7197,Z3524,Z3524⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5091,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1359,Z5614,Z1359,Z1359⟩,⟨(R (R Z2290 u76 76) u100 100),Z6468,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3832,Z7557,Z3832,Z3832⟩⟩,⟨⟨(R Z805 u76 76),Z5222,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5725 u45 45) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),Z6759,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5309 u117 117),Z864,Z864⟩,⟨Z1755,(R (R Z5761 u45 45) u109 109),Z1755,Z1755⟩,⟨(R u55 Z2735 55),Z6799,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨Z270,(R (R Z4645 u45 45) u109 109),Z270,Z270⟩,⟨(R u116 Z1006 116),(R Z5419 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1969,(R Z5864 u117 117),Z1969,Z1969⟩,⟨(R (R (R Z3260 u95 95) u123 123) u128 128),Z6935,(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩⟩,⟨⟨Z436,Z5005,Z436,Z436⟩,⟨Z1212,(R Z5522 u100 100),Z1212,Z1212⟩,⟨(R Z2187 u110 110),Z6224,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3620,(R Z7258 u95 95),Z3620,Z3620⟩⟩,⟨⟨Z654,(R Z5128 u100 100),Z654,Z654⟩,⟨(R u28 Z1409 28),Z5646,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2448 u109 109),Z6620,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z4120,(R Z7772 u95 95),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,Z5345,Z904,Z904⟩,⟨Z1791,Z5778,Z1791,Z1791⟩,⟨(R u55 Z2839 55),Z6832,(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4716 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1073 u117 117),Z5441,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5988,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3376,Z7056,Z3376,Z3376⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5032 u45 45) u109 109) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1231,(R (R Z5565 u45 45) u109 109),Z1231,Z1231⟩,⟨(R Z2236 u123 123),Z6308,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3668,(R Z7298 u95 95),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z710 7),Z5155,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1557,(R (R Z5668 u100 100) u117 117),Z1557,Z1557⟩,⟨(R (R Z2501 u110 110) u128 128),Z6718,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4172⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,Z5371,Z940,Z940⟩,⟨Z1829,(R (R Z5817 u45 45) u109 109),Z1829,Z1829⟩,⟨(R u121 Z2950 121),Z6875,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,(R Z4933 u117 117),Z334,Z334⟩,⟨Z1121,Z5472,Z1121,Z1121⟩,⟨Z2052,Z6060,Z2052,Z2052⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5076 u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5594 u100 100) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2256,Z6404,Z2256,Z2256⟩,⟨Z3782,(R Z7458 u95 95),Z3782,Z3782⟩⟩,⟨⟨(R u12 Z770 12),Z5195,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5702 u100 100) u117 117),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6741,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4262⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4594,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z970,(R (R Z5396 u45 45) u109 109),Z970,Z970⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5836 u45 45) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4961,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5500,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u57 Z2086 57),Z6144,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3545,Z7203,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z568 12),Z5101,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5624,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6484,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3861,(R Z7601 u95 95),Z3861,Z3861⟩⟩,⟨⟨(R Z809 u76 76),Z5242,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5729 u45 45) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),(R Z6770 u95 95),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34552 ok34552)
