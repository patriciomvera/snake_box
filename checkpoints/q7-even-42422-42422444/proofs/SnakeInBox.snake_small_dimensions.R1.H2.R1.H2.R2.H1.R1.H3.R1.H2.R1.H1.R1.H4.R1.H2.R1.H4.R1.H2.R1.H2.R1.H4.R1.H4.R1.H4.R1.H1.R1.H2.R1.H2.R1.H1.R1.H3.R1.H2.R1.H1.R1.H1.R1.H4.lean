import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s45038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 112162668904506) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 1044949472155140108) (lf 105015911309487) (lf 105015911309487)) (lf 1876069)) (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 1026919682631073954) (lf 126458870415456) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 5436399625) (lf 8781415873493153955862) (lf 5436399625) (lf 5436399625)) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252833928) (lf 9371783742546483036184) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417387) (lf 127557308473424) (lf 1417387) (lf 1417387)) (node (lf 62128917192781) (lf 8781541979780278698016) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6863008549520194945170) (lf 5534689831825006821388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509721) (lf 7674737351848366751806) (lf 123709622509721) (lf 123709622509721)) (lf 3391789))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 9371999934020294885434) (lf 1318945) (lf 1318945)) (node (lf 401441) (lf 7453178241490100633620) (lf 401441) (lf 401441)) (lf 128108608643271)) (node (node (lf 7526974222789667537028) (lf 13691347020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005875298467) (lf 936823497136144392) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 7674755344256643710998) (lf 129207314784459) (lf 129207314784459)) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 1044916486537379848) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 7674701309857208188966) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195139)) (node (node (lf 119307817394327) (lf 8412670155297269645356) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642841255) (lf 7453160222693544607756) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 1071984267817238596) (lf 120410617757850) (lf 120410617757850)) (lf 3277119))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5704818755) (lf 8781415872393642328084) (lf 5704818755) (lf 5704818755)) (lf 132506789404841)) (node (node (lf 1695889) (lf 15301640203) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 855768599447978010) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495237412451287052) (lf 7453250302382673575962) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132506789224625)) (node (node (lf 117108257235077) (lf 9371783744745506291740) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288703017) (lf 1044923083607244808) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 8781505956480817807402) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 8043735278220454035508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 335897) (lf 7231844329804901122060) (lf 335897) (lf 335897)) (lf 17114521759) (lf 3342667))) (node (node (node (lf 1630343) (lf 1053928084040663068) (lf 1630343) (lf 1630343)) (node (lf 12013887651) (lf 9371972927815693402198) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 972886381095862292) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407411765419)) (node (node (lf 2214731785) (lf 8486204919017992585240) (lf 2214731785) (lf 2214731785)) (node (lf 129204361715875) (lf 118759067918384) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731147) (lf 7305703374689027883040) (lf 7449731147) (lf 7449731147)) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 128653330300956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 972874285662470152) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419007622332438) (lf 972885283463266352) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473693)) (node (node (lf 18143888236557) (lf 8412553067204515938358) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532085) (lf 7674638245168773726220) (lf 1532085) (lf 1532085)) (lf 123709555343520) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 117660227125306) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866527) (lf 5903633724897170210836) (lf 140200551866527) (lf 140200551866527)) (lf 128108474425541)) (node (node (lf 24740957921293) (lf 12080734260) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026919682631073924) (lf 126459138850916) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 180325276237832) (lf 1044931880639922198) (lf 180325276237832) (lf 180325276237832)) (lf 132507192090799)) (node (node (lf 1812127763) (lf 9371900836136794882072) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 5682227753418909384712) (lf 11879686285) (lf 11879686285)) (node (lf 123709085573325) (lf 1044949473497317408) (lf 123709085573325) (lf 123709085573325)) (lf 1007707)) (node (node (lf 1677910037) (lf 8486529186987256873000) (lf 1677910037) (lf 1677910037)) (node (lf 1482931) (lf 6272559594774731063308) (lf 1482931) (lf 1482931)) (node (lf 119311374647448) (lf 972891881472655422) (lf 119311374647448) (lf 119311374647448)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 2214830097) (lf 8634031101774372962380) (lf 2214830097) (lf 2214830097)) (node (lf 5033746499) (lf 6272613642368306118676) (lf 5033746499) (lf 5033746499)) (lf 128108608413863)) (node (node (lf 253969) (lf 1026938372113596502) (lf 253969) (lf 253969)) (node (lf 8486322021408760414342) (lf 792710508083281932) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043708269824413548682) (lf 127557845565462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9372026984762365821102)) (node (node (lf 46732801187861) (lf 8264898035527627112476) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 7305586267904576503816) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7674737338654227218470) (lf 6107619411) (lf 6107619411)) (lf 3383707)) (node (node (lf 119307280490633) (lf 123156845821996) (lf 119307280490633) (lf 119307280490633)) (node (lf 104465887019174) (lf 6272586616372495335436) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101288607) (lf 1044949476047454278) (lf 15101288607) (lf 15101288607)) (lf 3473729))) (node (node (node (lf 1155205) (lf 3383707) (lf 1155205) (lf 1155205)) (node (lf 1008894837821472912) (lf 8486529211176512684116) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5704818693) (lf 972874286467776532) (lf 5704818693) (lf 5704818693)) (lf 128108541542568)) (node (node (lf 1302663) (lf 15435874315) (lf 1302663) (lf 1302663)) (node (lf 15637815465) (lf 855771898385514528) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1044942876024799258) (lf 112713566560397) (lf 112713566560397)) (lf 132507124760752)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494582086001678942224) (lf 7305658325498614562824) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531287650685190164) (lf 8781532978078582079530) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3162391)) (node (node (lf 120407060603027) (lf 9371900851529957670964) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957909018) (lf 972865489837752332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1144037465285836958) (lf 3342673))) (node (node (node (lf 92919001325701) (lf 774711504212951080) (lf 92919001325701) (lf 92919001325701)) (node (lf 15369314467) (lf 9372026971011221946454) (lf 15369314467) (lf 15369314467)) (node (lf 6912925767) (lf 127557845549076) (lf 6912925767) (lf 6912925767)) (lf 130857655943338)) (node (node (lf 5436088337) (lf 8264898033328603856920) (lf 5436088337) (lf 5436088337)) (node (lf 8633859947400709554314) (lf 118760007442494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712335) (lf 8781442900588476366880) (lf 1712335) (lf 1712335)) (lf 111830139851395718072385586)) (node (node (lf 100615582834835) (lf 94569274638376) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 7305766411889671651336) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 972886382974910512) (lf 119311441748167) (lf 119311441748167)) (lf 3244321)) (node (node (lf 1279039888305635340) (lf 8412670160794827784246) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1482909) (lf 7231979437793722482700) (lf 1482909) (lf 1482909)) (lf 6778806307) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 12819112095) (lf 9371927876426256826426) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196298414) (lf 7674521155976508391444) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 127558718603460)) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811084653856798556166) (lf 139653278580836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 7674701301061115166742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203907735759)) (node (node (lf 14161191059) (lf 119856968712216) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 5534689829625983565832) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1071984265401319456) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884832141422)) (node (node (lf 18143619751945) (lf 128654135607336) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309043) (lf 7305577262904345001996) (lf 4228309043) (lf 4228309043)) (node (lf 50033349713947) (lf 972886384317087812) (lf 50033349713947) (lf 50033349713947)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 8412724216084984234060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 7305631310497920057364) (lf 15235326147) (lf 15235326147)) (lf 131407143297191)) (node (node (lf 385055) (lf 14630871130) (lf 385055) (lf 385055)) (node (lf 3288670247) (lf 891789699885613068) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478159274122) (lf 7010483408616565243930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856716849)) (node (node (lf 99516071190675) (lf 94568469331996) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 5903651732698609958920) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7231916403891613597738) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 972865490711134356) (lf 131952938975276) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 855784546461073558) (lf 7305604284502109274124) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114603727) (lf 972891882277961802) (lf 17114603727) (lf 17114603727)) (lf 3227975))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 6644129827) (lf 8634112170965712289876) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182403) (lf 7305766418486741418004) (lf 125908377182403) (lf 125908377182403)) (lf 61030076801099)) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 936839990213214246) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 972891879056736282) (lf 114362968260748) (lf 114362968260748)) (lf 958547)) (node (node (lf 7822230218758660702340) (lf 8486511165991677591580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318390276241) (lf 1044926382142177288) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708356) (lf 1044943976610185258) (lf 118761551708356) (lf 118761551708356)) (lf 3293463)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325099) (lf 7453232280287582666764) (lf 12819325099) (lf 12819325099)) (lf 23623114832) (lf 3473749))) (node (node (node (lf 756683911430455428) (lf 1053934681110429736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15369347241) (lf 126458467762266) (lf 15369347241) (lf 15369347241)) (node (lf 127008023109831) (lf 972862191973908502) (lf 127008023109831) (lf 127008023109831)) (lf 62129856929895)) (node (node (lf 11879456909) (lf 98966247473176) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 118760410144836) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 972881983854592032) (lf 16040714443) (lf 16040714443)) (lf 15168323762)) (node (node (lf 100615985488019) (lf 9371765736944066543656) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 8781505937789120135176) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 8781587024572645507120) (lf 119311441649815) (lf 119311441649815)) (lf 3260711)) (node (node (lf 10537361557) (lf 123157516910646) (lf 10537361557) (lf 10537361557)) (node (lf 4228341815) (lf 1044942875085275148) (lf 4228341815) (lf 4228341815)) (lf 15369789635) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 1302683) (lf 9371972912422530613306) (lf 1302683) (lf 1302683)) (node (lf 9371806279240076607646) (lf 6272586620770541846548) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13208400242012121219110)) (node (node (lf 112711552868493) (lf 12483354682) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617059377319) (lf 131957099724906) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 7453367393773962166294) (lf 120410416455883) (lf 120410416455883)) (lf 131407411994799)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 7231790284410349322248) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1044931881713664038) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114718399)) (node (node (lf 88520954929301) (lf 100067101294636) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691307031) (lf 1044916486805815308) (lf 3691307031) (lf 3691307031)) (node (lf 12765696388194831515674) (lf 1044946177378304068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 126457528238156) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 1044923084412551188) (lf 14161633475) (lf 14161633475)) (lf 1071984270166769830)) (node (node (lf 1187979) (lf 1035953267949748324) (lf 1187979) (lf 1187979)) (node (lf 1333091880732508168) (lf 127552745021452) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 42336231399437) (lf 7674566195271317061658) (lf 42336231399437) (lf 42336231399437)) (lf 202317723467824)) (node (node (lf 86321931657349) (lf 8412535038512355262492) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959783715651750) (lf 7231844327605877866504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 7231979454286396899370) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (node (lf 450585) (lf 6125039685380314759180) (lf 450585) (lf 450585)) (node (lf 14698602655) (lf 1071975472529522768) (lf 14698602655) (lf 14698602655)) (lf 3424585))) (node (node (node (lf 581639) (lf 10201653272) (lf 581639) (lf 581639)) (node (lf 1859747) (lf 139652204838996) (lf 1859747) (lf 1859747)) (node (lf 125908377182341) (lf 7305793440084505690132) (lf 125908377182341) (lf 125908377182341)) (lf 13355992209000575352874)) (node (node (lf 1140957193) (lf 6198808653873847435288) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 936842188833816618) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 6494019613846566944800) (lf 5436465227) (lf 5436465227)) (lf 974931)) (node (node (lf 30238650343447) (lf 8855464061865049227292) (lf 30238650343447) (lf 30238650343447)) (node (lf 797232803100295312) (lf 7231916385199915925512) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 972881984928333872) (lf 118761551593620) (lf 118761551593620)) (lf 3277083)) (node (node (lf 8043618171440365453450) (lf 126455917625396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550758555) (lf 7453250294686092181516) (lf 12550758555) (lf 12550758555)) (lf 15101272273) (lf 3408215))) (node (node (node (lf 221195) (lf 11543830572) (lf 221195) (lf 221195)) (node (lf 15369412781) (lf 9372026973210245202010) (lf 15369412781) (lf 15369412781)) (node (lf 1035945575865442438) (lf 7674566193072293806102) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69826572574767)) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (node (lf 164929764409356) (lf 118760544362566) (lf 164929764409356) (lf 164929764409356)) (node (lf 1712209) (lf 972885282389524512) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 6715326495144419672198) (lf 9371783751342576058408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 1044943974328483848) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 7305793463174249873470) (lf 14430036119) (lf 14430036119)) (lf 3195179)) (node (node (lf 10805813389) (lf 9371981917422762115126) (lf 10805813389) (lf 10805813389)) (node (lf 8523341871) (lf 8781541968785162420236) (lf 8523341871) (lf 8523341871)) (lf 15504007331) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 9371864826031473524794) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 127557845483532) (lf 105015911309471) (lf 105015911309471)) (lf 1603345245797105732)) (node (node (lf 1400971) (lf 1053941278180196404) (lf 1400971) (lf 1400971)) (node (lf 1026915284316078212) (lf 128657893703776) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5436383241) (lf 7231916392896497319958) (lf 5436383241) (lf 5436383241)) (lf 132507192090855)) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 11611234445) (lf 15571026043) (lf 11611234445) (lf 11611234445)) (node (lf 7584096337) (lf 972888580924456992) (lf 7584096337) (lf 7584096337)) (lf 7986667575)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 5682263784414951669772) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 972886383914434622) (lf 123709622493337) (lf 123709622493337)) (lf 3440941))) (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 6509830175) (lf 131953878499386) (lf 6509830175) (lf 6509830175)) (node (lf 175926021586976) (lf 7674539170375017906196) (lf 175926021586976) (lf 175926021586976)) (lf 128108608643239)) (node (node (lf 7527046280383705464964) (lf 14227767303) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875364007) (lf 666609718516678668) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439491) (lf 972891878788300822) (lf 120410416439491) (lf 120410416439491)) (lf 9372026984762366017742)) (node (node (lf 29139004497941) (lf 128653061865496) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 5903633718300100444168) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1044939578295173158) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 119307280507017) (lf 116559775957036) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 7674521151578461880332) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101288663) (lf 1044946177512521798) (lf 15101288663) (lf 15101288663)) (lf 3350935))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 8264866511433774596240) (lf 8412697198885266473044) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5704884293) (lf 7231916391796985692180) (lf 5704884293) (lf 5704884293)) (lf 132506789388457)) (node (node (lf 1302667) (lf 15301959780) (lf 1302667) (lf 1302667)) (node (lf 128104984289447) (lf 118757591523354) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495239061920055308) (lf 972874286870429722) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507124957392)) (node (node (lf 117110136316053) (lf 112160655638556) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 6272640657369000624136) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650685304900) (lf 7305793452179133595690) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 8265096207105371308084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 7305631306099873546252) (lf 1531963) (lf 1531963)) (lf 1144037465285902542) (lf 3391821))) (node (node (node (lf 1122313) (lf 10469212167) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 126458199326806) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8781541973183208931348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 129207851638955)) (node (node (lf 3288473609) (lf 8633778871607937433624) (lf 3288473609) (lf 3288473609)) (node (lf 129205167055019) (lf 118759067967536) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 7453277327278972731424) (lf 7449731143) (lf 7449731143)) (lf 811091)) (node (node (lf 84023517546408279848181766) (lf 131951865233436) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961228892078224) (lf 1044931879700398088) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1540295949585793046) (lf 1044942877501194288) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3490077)) (node (node (lf 15944730714125) (lf 8486340043499488362550) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532077) (lf 972874285930905612) (lf 1532077) (lf 1532077)) (lf 1859683) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 4228112407) (lf 8412697184591615311930) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 7010438369321756573716) (lf 140200551833775) (lf 140200551833775)) (lf 15638241507)) (node (node (lf 42334217805837) (lf 1144013270459334708) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8781442895090918227990) (lf 1663051) (lf 1663051)) (lf 140203907735783)) (node (node (lf 10134659219) (lf 8412679151501408124952) (lf 10134659219) (lf 10134659219)) (node (lf 11879686285) (lf 5903588682303826657288) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595533) (lf 8781587015776552484896) (lf 132505178595533) (lf 132505178595533)) (lf 1007675)) (node (node (lf 18143619768329) (lf 125355600674856) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170901) (lf 6493920523659648335884) (lf 12148170901) (lf 12148170901)) (node (lf 123159866687640) (lf 1044949475510583358) (lf 123159866687640) (lf 123159866687640)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 6509830173) (lf 116561923440716) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 6493974571253223391252) (lf 13356277955) (lf 13356277955)) (lf 131407143526599)) (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (node (lf 8486322024707362447494) (lf 792710508485935116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634004080183119200394) (lf 6125039693076896153626) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762097385646)) (node (node (lf 83417800140907063963435012) (lf 8412471988117571960860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 7674521149379438624776) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1044943976341749798) (lf 14430150867) (lf 14430150867)) (lf 3178761)) (node (node (lf 119307817394313) (lf 125355869110316) (lf 119307817394313) (lf 119307817394313)) (node (lf 104465887019158) (lf 6493947545257412608012) (lf 104465887019158) (lf 104465887019158)) (node (lf 15101255887) (lf 127557845958726) (lf 15101255887) (lf 15101255887)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 1008894837687255184) (lf 8634103163766457532500) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55531042086981) (lf 1044931880505704468) (lf 55531042086981) (lf 55531042086981)) (lf 131957033582760)) (node (node (lf 1433735) (lf 15436177510) (lf 1433735) (lf 1433735)) (node (lf 15637749897) (lf 118757994176544) (lf 15637749897) (lf 15637749897)) (node (lf 114912724033677) (lf 972886381498515482) (lf 114912724033677) (lf 114912724033677)) (lf 132506722107568)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 7453232278088559411208) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530437) (lf 7453376411968333201450) (lf 119311307530437) (lf 119311307530437)) (lf 3211543)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957843482) (lf 1044923083875680268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1144037465017401502) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 837761898996252712) (lf 92919001391241) (lf 92919001391241)) (node (lf 15369347235) (lf 139652339056726) (lf 15369347235) (lf 15369347235)) (node (lf 98531217821735768159698950) (lf 1071975468502990868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207784521898)) (node (node (lf 5436219409) (lf 92369177608216) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695816810634) (lf 127556100464702) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 7231979448788838760480) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 7674701293364533772296) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748119) (lf 1044943977012838448) (lf 119311441748119) (lf 119311441748119)) (lf 3162407)) (node (node (lf 1279038238836817932) (lf 116560447045686) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1417373) (lf 7674701295563557027852) (lf 1417373) (lf 1417373)) (lf 7181492323) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319071) (lf 123157785346106) (lf 1319071) (lf 1319071)) (node (lf 1144019321196298398) (lf 972859992816402452) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1892455)) (node (node (lf 112709673787525) (lf 12214255627) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811120685952419553286) (lf 128658296356966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 972881983183503382) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203907735727)) (node (node (lf 10403111059) (lf 9371927857734559154200) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 5682263782215928414216) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 6494019617145101828134) (lf 132505178579089) (lf 132505178579089)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 131952670539816) (lf 2214797333) (lf 2214797333)) (node (lf 4228309031) (lf 7453151215494289850380) (lf 4228309031) (lf 4228309031)) (node (lf 1558312547387064394) (lf 1044943978355015748) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 123158993305676) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624729795) (lf 7453205263087864905748) (lf 13624729795) (lf 13624729795)) (lf 1071984270166999238)) (node (node (lf 647199) (lf 1026943869671735392) (lf 647199) (lf 647199)) (node (lf 26940786663433) (lf 891789700288266252) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 7231844337501482516506) (lf 1679437) (lf 1679437)) (lf 202317723713616)) (node (node (lf 117108257235091) (lf 8043591149838238384156) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 6493947543058389352456) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 7674638261661448142890) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 972861642219094152) (lf 139649520484396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 450613) (lf 7453178237092054122508) (lf 450613) (lf 450613)) (node (lf 17114603679) (lf 1044949476315889738) (lf 17114603679) (lf 17114603679)) (lf 3293511))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 1368227) (lf 126458065109076) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 7674701299961603538964) (lf 125908377247941) (lf 125908377247941)) (lf 61030076604459)) (node (node (lf 1695919) (lf 16107044875) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 855777395541000234) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 127557845598234) (lf 112713499443340) (lf 112713499443340)) (lf 958515)) (node (node (lf 7822230220957683957892) (lf 123155772080156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 8781397851398063046664) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761551708308) (lf 127557845729322) (lf 118761551708308) (lf 118761551708308)) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 8486529193584326639668) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325083) (lf 972868788372684812) (lf 12819325083) (lf 12819325083)) (lf 23623114784) (lf 3490133))) (node (node (node (lf 756688309476966532) (lf 11275395112) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12148088965) (lf 128657491050586) (lf 12148088965) (lf 12148088965)) (node (lf 963883583311200390) (lf 7010483406417541988374) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826572574827)) (node (node (lf 14026940557) (lf 9371756720948718764056) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 127556503167044) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 1044939577892519968) (lf 1695943) (lf 1695943)) (lf 958565)) (node (node (lf 118208171532435) (lf 8412553059507934543912) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 972885280778911752) (lf 12148170915) (lf 12148170915)) (node (lf 14430134471) (lf 127557845778480) (lf 14430134471) (lf 14430134471)) (lf 3309863)) (node (node (lf 10537361549) (lf 125356540198966) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 7674737324360576057356) (lf 4228341791) (lf 4228341791)) (lf 15369789603) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (node (lf 516145) (lf 7010456383720266088468) (lf 516145) (lf 516145)) (lf 13208400238163494748198)) (node (node (lf 112710479093893) (lf 12483387450) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338443943) (lf 139653681234026) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509478091) (lf 7674728322658879438870) (lf 129206509478091) (lf 129206509478091)) (lf 140203773485263)) (node (node (lf 14161240211) (lf 9371954879332323426328) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 7305577260705321746440) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 8781442903887011250214) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114710206)) (node (node (lf 84122774184073) (lf 102266124582956) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680295) (lf 8781316788803793485836) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569931) (lf 972891881875308612) (lf 14698569931) (lf 14698569931)) (lf 3473723))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938201) (lf 128656551526476) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 972868788909555732) (lf 15235375299) (lf 15235375299)) (lf 1071983720075411622)) (node (node (lf 1187975) (lf 1080989264223535204) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 127552745070604) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 972865490777276442) (lf 44535388872717) (lf 44535388872717)) (lf 132507192074449)) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 7305631303900850290696) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7674701312056231444522) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 50031738724379) (lf 9371783757939645825076) (lf 50031738724379) (lf 50031738724379)) (node (lf 434217) (lf 6272613637970259607564) (lf 434217) (lf 434217)) (node (lf 17114554575) (lf 130857454731374) (lf 17114554575) (lf 17114554575)) (lf 3490121))) (node (node (node (lf 1122439) (lf 10201686040) (lf 1122439) (lf 1122439)) (node (lf 11476983971) (lf 119861129461846) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 972885281584218132) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13355992207350703931434)) (node (node (lf 2214731789) (lf 6346382606463792283672) (lf 2214731789) (lf 2214731789)) (node (lf 129204361732267) (lf 855780694075883568) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 972870988738150432) (lf 5436465223) (lf 5436465223)) (lf 974899)) (node (node (lf 47830836387863) (lf 125354795368476) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961229026328744) (lf 7305703361494888349704) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 1044939578966261808) (lf 1761367) (lf 1761367)) (lf 3293467)) (node (node (lf 8043618172539877081226) (lf 128654940913716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 8781415867995595816972) (lf 105015911276715) (lf 105015911276715)) (lf 15101272225) (lf 3424599))) (node (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 15369347205) (lf 139652607492186) (lf 15369347205) (lf 15369347205)) (node (lf 8486466157489704943750) (lf 972865490508840982) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826438324327)) (node (node (lf 11879587985) (lf 9371765728147973521432) (lf 11879587985) (lf 11879587985)) (node (lf 164929965760524) (lf 127556637335622) (lf 164929965760524) (lf 164929965760524)) (node (lf 7583965263) (lf 1044942876427452448) (lf 7583965263) (lf 7583965263)) (lf 8523800663)) (node (node (lf 7895918115861830975622) (lf 112161460944936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 972891877848776712) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 7674728344649111994430) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260715)) (node (node (lf 10537312397) (lf 128655075131446) (lf 10537312397) (lf 10537312397)) (node (lf 8523341855) (lf 972888579582279692) (lf 8523341855) (lf 8523341855)) (lf 15772442819) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 8412670162993851039802) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 1071975467966119948) (lf 140200551866551) (lf 140200551866551)) (lf 195720855199842)) (node (node (lf 1663115) (lf 12080701492) (lf 1663115) (lf 1663115)) (node (lf 1026919682362589316) (lf 131956428636256) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 180325276237892) (lf 7305703369191469744150) (lf 180325276237892) (lf 180325276237892)) (lf 140203907735787)) (node (node (lf 1543675923) (lf 8265096191712208519192) (lf 1543675923) (lf 1543675923)) (node (lf 11611234445) (lf 130857453920366) (lf 11611234445) (lf 11611234445)) (node (lf 7583965201) (lf 1044946174962384928) (lf 7583965201) (lf 7583965201)) (lf 1040507)) (node (node (lf 18143619768341) (lf 8412724196293774934056) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187605) (lf 5903624713299868942348) (lf 3557187605) (lf 3557187605)) (node (lf 123159866687700) (lf 1044943977952362558) (lf 123159866687700) (lf 123159866687700)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 9372026955618059157562) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 972862191839690772) (lf 1597507) (lf 1597507)) (lf 131407277777095)) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6715398561535624495238) (lf 720652914045222924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 1044949472826228758) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017710)) (node (node (lf 46731190542357) (lf 131951596797976) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 7010438362724686807048) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7305793449980110340134) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 88520954912905) (lf 117659287601196) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617327796375) (lf 972859992279531532) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288655) (lf 8781560015069509140550) (lf 15101288655) (lf 15101288655)) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821505688) (lf 119860995244116) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6778626117) (lf 7305703368091958116372) (lf 6778626117) (lf 6778626117)) (lf 131957033582820)) (node (node (lf 1433739) (lf 15435874311) (lf 1433739) (lf 1433739)) (node (lf 128104447402121) (lf 792721503199559712) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 1044931880908357658) (lf 114912724082885) (lf 114912724082885)) (lf 132507124957360)) (node (node (lf 117108525670533) (lf 8043735265026314502172) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583703085) (lf 7010510420318724866056) (lf 7583703085) (lf 7583703085)) (node (lf 1531287650685304852) (lf 972885283060613162) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326223)) (node (node (lf 87421711769747) (lf 8412670159695316156468) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 7453205258689818394636) (lf 34638576050203) (lf 34638576050203)) (lf 1008926177661403294) (lf 3457357))) (node (node (node (lf 2751668233) (lf 10470088732) (lf 2751668233) (lf 2751668233)) (node (lf 11611218083) (lf 128657222615126) (lf 11611218083) (lf 11611218083)) (node (lf 1026937276964839556) (lf 972888580119150612) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130857656139978)) (node (node (lf 5435957257) (lf 85772107743256) (lf 5435957257) (lf 5435957257)) (node (lf 129205167022243) (lf 127555160940592) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 972874287273082912) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 9372026939125384740892) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 8781442887394336833544) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 8781532981377116962864) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522845)) (node (node (lf 18143888187405) (lf 102266795671606) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532061) (lf 1044931879968833548) (lf 1532061) (lf 1532061)) (lf 6913040483) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 8634058113476532584506) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 7231799298206673846292) (lf 140200551833759) (lf 140200551833759)) (lf 15369789637)) (node (node (lf 80999653353768227677749252) (lf 1144013269854748683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540153895) (lf 9371999957110039068772) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 7231979443291280621590) (lf 58829979623499) (lf 58829979623499)) (lf 132507192058063)) (node (node (lf 10403094675) (lf 117657945423896) (lf 10403094675) (lf 10403094675)) (node (lf 1417357) (lf 7305541231908302716936) (lf 1417357) (lf 1417357)) (node (lf 132506252353743) (lf 127557845647392) (lf 132506252353743) (lf 132506252353743)) (lf 25502367860)) (node (node (lf 2214797335) (lf 9371972902526925963304) (lf 2214797335) (lf 2214797335)) (node (lf 1482901) (lf 7010429357724455305228) (lf 1482901) (lf 1482901)) (node (lf 123159866671256) (lf 127557845893182) (lf 123159866671256) (lf 123159866671256)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 6509830169) (lf 117661435084876) (lf 6509830169) (lf 6509830169)) (node (lf 13624713411) (lf 7010483405318030360596) (lf 13624713411) (lf 13624713411)) (lf 131407143526567)) (node (node (lf 647185) (lf 14362435670) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 855760902866583564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 6272613645666841002010) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372022478413690945710)) (node (node (lf 83418980732527781374738436) (lf 92369446043676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 972859992011096072) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 127557845696550) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 720660063086346376) (lf 126455380754476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100617260679318) (lf 7010456379322219577356) (lf 100617260679318) (lf 100617260679318)) (node (lf 17114603735) (lf 1071975471858434118) (lf 17114603735) (lf 17114603735)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8781442893991406600212) (lf 117111747289283) (lf 117111747289283)) (lf 131957033566376)) (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 127554087198752) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968260804) (lf 1044943975536443418) (lf 114362968260804) (lf 114362968260804)) (lf 974965)) (node (node (lf 7822122132367603810436) (lf 119857237147676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 7674593206973476683784) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 7674737340853250474026) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 120407194820755) (lf 119858847760436) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104749883086422042) (lf 6494001588452941152268) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1144034166482518174) (lf 3391829))) (node (node (node (lf 6198790635083801870468) (lf 1026913083346157608) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15369412771) (lf 123159932829786) (lf 15369412771) (lf 15369412771)) (node (lf 118211393151171) (lf 5903651740395191353366) (lf 118211393151171) (lf 118211393151171)) (lf 1071985919098699946)) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 8633913990596238000266) (lf 891820486613844036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 7305766425083811184672) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 100615985504407) (lf 6863008542915004121128) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 972881982243979272) (lf 3557187603) (lf 3557187603)) (node (lf 14564384967) (lf 972891880533131312) (lf 14564384967) (lf 14564384967)) (lf 3211559)) (node (node (lf 1279039888305586188) (lf 117659958689846) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102266662387868) (lf 972881982512414732) (lf 102266662387868) (lf 102266662387868)) (lf 15504023779) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 8634103149472806371386) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196232862) (lf 1044917586854330388) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 12214951990) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 131956831289446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1044939577221431318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773485287)) (node (node (lf 12013723795) (lf 8412724187497681911832) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 5903624711100845686792) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 7453277330577507614758) (lf 132506252353681) (lf 132506252353681)) (lf 1720444884832141374)) (node (node (lf 1677893641) (lf 139649252048936) (lf 1677893641) (lf 1677893641)) (node (lf 4228309015) (lf 7674512144379207122956) (lf 4228309015) (lf 4228309015)) (node (lf 1558312547387064346) (lf 8781541999571487998020) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 125358016593996) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 7674566191972782178324) (lf 14161600707) (lf 14161600707)) (lf 1071984270166999206)) (node (node (lf 647215) (lf 15033491552) (lf 647215) (lf 647215)) (node (lf 2751782921) (lf 936825696159399948) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 7305631313796454940698) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713584)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 972862191034384392) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 972874287944171562) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 972865490711134344) (lf 100067638165556) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691421737) (lf 7674539165976971395084) (lf 3691421737) (lf 3691421737)) (node (lf 14698602703) (lf 127557845991498) (lf 14698602703) (lf 14698602703)) (lf 3342663))) (node (node (node (lf 188423) (lf 702645114081869848) (lf 188423) (lf 188423)) (node (lf 1400995) (lf 128657088397396) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 972881983049285652) (lf 117111747289221) (lf 117111747289221)) (lf 13355992209000575549514)) (node (node (lf 7600842271574581133446) (lf 16107266160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90067113590792198824411146) (lf 882798993305272362) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968211596) (lf 1071975468905644058) (lf 114362968211596) (lf 114362968211596)) (lf 1007735)) (node (node (lf 7822230220957885309060) (lf 9371954881531346681884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833297) (lf 6494019600652427411464) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 1071975469979385898) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 125356405981236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550824107) (lf 6494019602851450667020) (lf 12550824107) (lf 12550824107)) (lf 193520556703776) (lf 3539285))) (node (node (node (lf 756688309946753158) (lf 11274616843) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15369412777) (lf 9371999951612480929882) (lf 15369412777) (lf 15369412777)) (node (lf 1035941177349128326) (lf 7231844335302459260950) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574823)) (node (node (lf 10805715081) (lf 6863008534118911098904) (lf 10805715081) (lf 10805715081)) (node (lf 164929965760554) (lf 936857581996605510) (lf 164929965760554) (lf 164929965760554)) (node (lf 16040714439) (lf 7305793446681575456800) (lf 16040714439) (lf 16040714439)) (lf 958549)) (node (node (lf 118209782145171) (lf 8633913988392851816488) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 1044942874816839688) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 1071975470382039088) (lf 14430134423) (lf 14430134423)) (lf 3326247)) (node (node (lf 88521223348365) (lf 9371972910223507357750) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341883) (lf 972886380558991372) (lf 8523341883) (lf 8523341883)) (lf 15772475619) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1302679) (lf 9371981919621785370682) (lf 1302679) (lf 1302679)) (node (lf 516129) (lf 7231817312605183361044) (lf 516129) (lf 516129)) (lf 13208400242012120989734)) (node (node (lf 112711552966797) (lf 1144016569262653498) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410282221763) (lf 8781532967083465801750) (lf 120410282221763) (lf 120410282221763)) (lf 140203773485231)) (node (node (lf 7748434236364146507923) (lf 8486529178191163850776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 7674512142180183867400) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 7231979452087373643814) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162371)) (node (node (lf 119307280507029) (lf 9371783753541599313964) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 5682272791614206427148) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569883) (lf 1044949475913236548) (lf 14698569883) (lf 14698569883)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938193) (lf 131955086458956) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 6494019607249497178132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132506789404901)) (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (node (lf 11342766217) (lf 765694407877148694) (lf 11342766217) (lf 11342766217)) (node (lf 1495239061920104516) (lf 972868789312208922) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507192074417)) (node (node (lf 117108525703317) (lf 7822257242551085383708) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719405) (lf 7674566185375712411656) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 972881984525680682) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 50031738740763) (lf 8855355988668131672116) (lf 50031738740763) (lf 50031738740763)) (node (lf 434201) (lf 6493974566855176880140) (lf 434201) (lf 434201)) (lf 17114554527) (lf 3195211))) (node (node (node (lf 1237127) (lf 756690508633669660) (lf 1237127) (lf 1237127)) (node (lf 12013854883) (lf 123159664394326) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1044942875622146068) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411962059)) (node (node (lf 3288473613) (lf 6862891440528599253016) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 936845487368699952) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 8781415878990712094752) (lf 7449747535) (lf 7449747535)) (lf 1007715)) (node (node (lf 47832447000599) (lf 9371972895929856196636) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855234388183685070992) (lf 7453277314084833198088) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1540295949585891398) (lf 7305793455477668479024) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3375389)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 7231916387398939181068) (lf 105015911211163) (lf 105015911211163)) (lf 15101206689) (lf 3490135))) (node (node (node (lf 614411) (lf 918833289358835764) (lf 614411) (lf 614411)) (node (lf 15369412741) (lf 125359358771296) (lf 15369412741) (lf 15369412741)) (node (lf 5436399685) (lf 1044923084546768918) (lf 5436399685) (lf 5436399685)) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 7822257240352062128152) (lf 14027071633) (lf 14027071633)) (node (lf 11879686315) (lf 118761215402064) (lf 11879686315) (lf 11879686315)) (node (lf 6510223437) (lf 7674737335355692335136) (lf 6510223437) (lf 6510223437)) (lf 8523800631)) (node (node (lf 7896026202252887867526) (lf 116559507521576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 1044949471886704648) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 972885284402790462) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 720662262378037388) (lf 131953610063926) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705591) (lf 1044946173620207628) (lf 69823216705591) (lf 69823216705591)) (lf 15772442787) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 5682272796012252938260) (lf 140200551866543) (lf 140200551866543)) (lf 195720855199812)) (node (node (lf 1155085) (lf 12080021515) (lf 1155085) (lf 1155085)) (node (lf 1026919682631024772) (lf 139653010145376) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 180324605132808) (lf 7674638250666331865110) (lf 180324605132808) (lf 180324605132808)) (lf 132507192090831)) (node (node (lf 1812111379) (lf 116558433779736) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 5460866824533992112136) (lf 1450157) (lf 1450157)) (node (lf 101553901350691461298487312) (lf 972891879459389472) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007723)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387172460461703188) (lf 6124985642184786214924) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008925627905638552) (lf 1044946176975650878) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 6125039689778361270292) (lf 4765294659) (lf 4765294659)) (lf 131407277777063)) (node (node (lf 7527046286980775231620) (lf 14228217940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8486285992611741450374) (lf 720652914447876108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768067) (lf 8781587010278994346006) (lf 129207314768067) (lf 129207314768067)) (lf 8855513644349823500462)) (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 7231799291609604079624) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7674728331454972461094) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 119307817394325) (lf 119858310889516) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 6125012663782550487052) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603739) (lf 972891882009526342) (lf 17114603739) (lf 17114603739)) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821505680) (lf 123159530176596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6778691653) (lf 7674638249566820237332) (lf 6778691653) (lf 6778691653)) (lf 1080992019110461608)) (node (node (lf 1695883) (lf 15436144742) (lf 1695883) (lf 1695883)) (node (lf 11879653513) (lf 855771897982861344) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 972881983451938842) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367650955440)) (node (node (lf 117110136348821) (lf 8412670146501176623132) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703081) (lf 7231871349203642138632) (lf 7583703081) (lf 7583703081)) (node (lf 12544308434414017740820) (lf 1044942877098541098) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227925)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909034) (lf 7674566187574735667212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1144037465285902494) (lf 3490125))) (node (node (node (lf 79790579942186610048679940) (lf 10470121500) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12148088995) (lf 131955757547606) (lf 12148088995) (lf 12148088995)) (node (lf 1630279) (lf 972891878654083092) (lf 1630279) (lf 1630279)) (lf 130857656139946)) (node (node (lf 3288604689) (lf 9371648634557661675544) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 127555160989744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 1044931881311010848) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 87421443301523) (lf 139648446742556) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 7231979435594699227144) (lf 3691421747) (lf 3691421747)) (node (lf 14564384979) (lf 7674737344151785357360) (lf 14564384979) (lf 14564384979)) (lf 3211553)) (node (node (lf 1279039888305635348) (lf 112162400469046) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1482925) (lf 8781442889593360089100) (lf 1482925) (lf 1482925)) (lf 7181475939) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 7305586274501646270484) (lf 860289795624386718) (lf 860289795624386718)) (lf 15638241477)) (node (node (lf 81000833945388945089052676) (lf 1144013270727770164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88858040197222780681601030) (lf 131956697071716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 7305766419586253045782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192058031)) (node (node (lf 12013707411) (lf 8634058094784834912280) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 972854494452875272) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1071975469308297248) (lf 132506252353741) (lf 132506252353741)) (lf 2089087)) (node (node (lf 1677910025) (lf 126455112319016) (lf 1677910025) (lf 1677910025)) (node (lf 1499191) (lf 7231790286609372577804) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1071984267414585406) (lf 1794139) (lf 1794139)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 6509830161) (lf 119860458373196) (lf 6509830161) (lf 6509830161)) (node (lf 14161584323) (lf 7231844334202947633172) (lf 14161584323) (lf 14161584323)) (lf 127008828350631)) (node (node (lf 253963) (lf 14630838362) (lf 253963) (lf 253963)) (node (lf 1384489) (lf 855760903269236748) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 6493974574551758274586) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1974385)) (node (node (lf 86321931657363) (lf 8264916049926136627228) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 1044917586049024008) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 7010555475006696325162) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 7969714099905612644488) (lf 128654404042796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465886920854) (lf 7231817308207136849932) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101255839) (lf 1071984267951456326) (lf 15101255839) (lf 15101255839)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 9371972926716181774420) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 7231979442191768993812) (lf 125907840311491) (lf 125907840311491)) (lf 1925227)) (node (node (lf 1433759) (lf 15704612970) (lf 1433759) (lf 1433759)) (node (lf 1044931881915957384) (lf 127554087247904) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 936861435992506508) (lf 972888580521803802) (lf 936861435992506508) (lf 936861435992506508)) (lf 958563)) (node (node (lf 7822230220957885309074) (lf 8412724189696705167388) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849705) (lf 972868788104249352) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311307415701) (lf 972886382572257322) (lf 119311307415701) (lf 119311307415701)) (lf 3277079)) (node (node (lf 120409073901723) (lf 9371927873127721943092) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325107) (lf 7305658327697637818380) (lf 12819325107) (lf 12819325107)) (lf 1843297) (lf 3424597))) (node (node (node (lf 684626317392527492) (lf 1035920282600914984) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611218053) (lf 125358956118106) (lf 11611218053) (lf 11611218053)) (node (lf 127008023044291) (lf 6493947550754970746902) (lf 127008023044291) (lf 127008023044291)) (lf 1957999)) (node (node (lf 10805715085) (lf 6862999526919656341528) (lf 10805715085) (lf 10805715085)) (node (lf 8633913991695749628042) (lf 936856482887630916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695947) (lf 7674701306558673305632) (lf 1695947) (lf 1695947)) (lf 1728691)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 1044939576281907208) (lf 3959873587) (lf 3959873587)) (node (lf 14564384919) (lf 1044949474571059248) (lf 14564384919) (lf 14564384919)) (lf 3227943)) (node (node (lf 10805813403) (lf 119858981978166) (lf 10805813403) (lf 10805813403)) (node (lf 1564735) (lf 1044939576550342668) (lf 1564735) (lf 1564735)) (lf 15772459235) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 6125012668180596998164) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13208400242012121219142)) (node (node (lf 112710479126669) (lf 1053944576715079738) (lf 112710479126669) (lf 112710479126669)) (node (lf 100616656707747) (lf 139653412798566) (lf 100616656707747) (lf 100616656707747)) (node (lf 113813212455107) (lf 7305793441184017317910) (lf 113813212455107) (lf 113813212455107)) (lf 131407411994831)) (node (node (lf 14161207443) (lf 8486511163792654336024) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 7010429355525432049672) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 972874287675736102) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1720444884832075838)) (node (node (lf 2214797321) (lf 98967589650476) (lf 2214797321) (lf 2214797321)) (node (lf 7986470967) (lf 972858892767887372) (lf 7986470967) (lf 7986470967)) (node (lf 1558312547386998810) (lf 7674755369545411149892) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 8855473095452583051340) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235342531) (lf 972865490374623252) (lf 15235342531) (lf 15235342531)) (lf 1044962122311188646)) (node (node (lf 81605370723245044590002182) (lf 15033524320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670217) (lf 936825696562053132) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 7453205266386399789082) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792661942320)) (node (node (lf 117110136283283) (lf 9371756723147742019612) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 7010483398720960593928) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1044931881982099498) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 972865490711117960) (lf 7822257255745224917044) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 450601) (lf 972862191302819852) (lf 450601) (lf 450601)) (node (lf 17114554583) (lf 127557846040656) (lf 17114554583) (lf 17114554583)) (lf 3408201))) (node (node (node (lf 319495) (lf 1026904287253135384) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 1044939577087213588) (lf 125907840311429) (lf 125907840311429)) (lf 13355992209000575549482)) (node (node (lf 1187857) (lf 17046790270) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 891806192560029738) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 972868789714862112) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 1237015) (lf 8486529180390187106332) (lf 1237015) (lf 1237015)) (node (lf 132503030800529) (lf 7010555456314998652936) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112082825364) (lf 7231979457584931782704) (lf 117112082825364) (lf 117112082825364)) (lf 3244315)) (node (node (lf 8043618172539944263818) (lf 9371972909123995729972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550824091) (lf 7305676342096147333132) (lf 12550824091) (lf 12550824091)) (lf 193520556703776) (lf 3359063))) (node (node (node (lf 106507) (lf 11275427880) (lf 106507) (lf 106507)) (node (lf 15369314437) (lf 131956025983066) (lf 15369314437) (lf 15369314437)) (node (lf 1035945575395639430) (lf 7305631311597431685142) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856897071)) (node (node (lf 11879456905) (lf 7822239225953552613400) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510458380) (lf 936857582399258694) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 7674728328156437577760) (lf 1958095) (lf 1958095)) (lf 958517)) (node (node (lf 118209782210711) (lf 102265856147496) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 972886380290555912) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 1071984266475061296) (lf 118211661586583) (lf 118211661586583)) (lf 3408169)) (node (node (lf 10805813397) (lf 126456051843126) (lf 10805813397) (lf 10805813397)) (node (lf 8523341879) (lf 1044943974596919308) (lf 8523341879) (lf 8523341879)) (lf 15504007363) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1564831) (lf 128655343566906) (lf 1564831) (lf 1564831)) (node (lf 4228259873) (lf 7305604288900155785236) (lf 4228259873) (lf 4228259873)) (lf 131407277777123)) (node (node (lf 6346382602072256233604) (lf 13691314252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617059360931) (lf 765686711295754248) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206375243971) (lf 7674737329858134196246) (lf 129206375243971) (lf 129206375243971)) (lf 140203773452495)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 972858892499451912) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 7305766428382346068006) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3187075)) (node (node (lf 88520954929289) (lf 112161729380396) (lf 88520954929289) (lf 88520954929289)) (node (lf 65425170161703) (lf 7231799293808627335180) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698504347) (lf 127557845942340) (lf 14698504347) (lf 14698504347)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 123705863905425) (lf 139651667968076) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 7305676346494193844244) (lf 1613893) (lf 1613893)) (lf 128108608659625)) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (node (lf 15637749927) (lf 720660610626617370) (lf 15637749927) (lf 15637749927)) (node (lf 1495239061920104460) (lf 6494019610548032061466) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507191877809)) (node (node (lf 99516071190661) (lf 102265050841116) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703087) (lf 972865489569316872) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 1044939578563608618) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 112162266251316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557105689) (lf 7010483400919983849484) (lf 3557105689) (lf 3557105689)) (lf 17114521807) (lf 3244363))) (node (node (node (lf 1368199) (lf 810733704162213916) (lf 1368199) (lf 1368199)) (node (lf 15235080355) (lf 125358687682646) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 7674737328758622568468) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407411962027)) (node (node (lf 5435957261) (lf 8412417942723020161048) (lf 5435957261) (lf 5435957261)) (node (lf 129205167038635) (lf 936845487771353136) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 7231916398394055458848) (lf 5302214727) (lf 5302214727)) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 126454307012636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 7674638242969750470664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1540295949585891350) (lf 7674728336952530599984) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3440925)) (node (node (lf 18143888236565) (lf 139650057355316) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 7305703363693911605260) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622460577) (lf 3359067))) (node (node (node (lf 1155211) (lf 981883684142137396) (lf 1155211) (lf 1155211)) (node (lf 810742502202294404) (lf 9371972933313251541088) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 4765294601) (lf 6494019608349008805910) (lf 4765294601) (lf 4765294601)) (lf 110621361578709332299202606)) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (node (lf 11879686315) (lf 118761215451216) (lf 11879686315) (lf 11879686315)) (node (lf 7583965261) (lf 972886381901168672) (lf 7583965261) (lf 7583965261)) (lf 7986798679)) (node (node (lf 7896026205551489900678) (lf 8486466136592473571368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 127557845450760) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 1044942878440718398) (lf 119311441764505) (lf 119311441764505)) (lf 3375405)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 972891878117212172) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8634112179769926238370) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p45038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0a3bcc77905b137960418de49be701146f94f3386621ab22c8c5911bcd3cb602b8f2c8e83190403840b78e8202da765c0ff0e9b13a406a473f9d96024239dc053016e014c39d873f106a20c4395874d00ce3ccc0af4f358bb615ea799c2af071e0a92798c07b1db93c6e2148f1a9027204c05b4e9586323a5241bc0ff1e5d1ebe3d787bd906e1ef2797c083064a0352256c08509593cb61c982949e570d5406a4f298ade0eb275ac0b71d6a0582258c08509613c9e02f832701a93c8e10480791e453c9627485cc9e470424790c39d1db93c7e01a80909d3f3a7c05b47458e8a02da78ec0530316058278dc65309293c6639d80b69e2f3a5c1484ebd831e1dca413c83d104e1ba24b6c3f512d93ace36083609d4f062c07082b306261dce0298eb30fd61dcc147800f000a3a9a759c0530e621d4475e48139d660a4a3d0c8130f410d76360835c9e2b0bc41ac4eab9d6e1d5a390c013016e3aac390477d8fd61df2789c32b0d593c4602e821d0ade05ea3dac7a30f693b2e76580b69e1f01241818f0d84aa09fa39ec73d016d3c2e19586c29e1303c41ac4f0784a609fa782c0bd06b13c0e396873685ab0f1416a4f018a521652747c05f1d1d3bfe10b8efd8652105277dc84b0f2f20f43cb4ef990261dea77bc0f106120d62768c07f01e20c247684ef5864e0a92036c0bd019201b2779c66f0c753a3e1938e8e9de3212c3f0c83d0fc11d0e3a180b68f9b20f43e64eef85320ea23d2c29d07511e563d287949ddb143c3644eeb84360eb238ac6fb0e293ba61b783fd07913b9e27580d49dcb13dc2e44ec981da3b22771c2d70ef302dc75587789c6f010c71b4ee18bb215ea76fc24f0c2a0a523b7c8310edd1cb6418872c9dbb015405b8eb502c93b6e42487949db303f42ef82488e6b20dc39a4de78dd21c346f388249daf1c54423c70d1bce211a76ac7f70e531ca44238e209da737443fb4ea18dd23a843fb4ed18092027a760c07b00ae093c76082d70eda3b3e41b87789d673acc3b74ecd80ae3b02765c73b106a1cca764c07f007e027a763c73f016d1ec641887b09d8b1dcc3f587b28e4b1c941a44ec389de1732760c24f052138be0208e2e9d7f04243c54723808637da38fc05501c60adc0c780b70e761cfc38f87230e561d3475ec0670006057a701c0431c0501b6020806c9d77021475cc4e501a91e2e3c580b69d6f20c43a64eb58e9a3ace418873e8f171d04716815e8e4b1c943c54749906a1d22749c067016e3a4c3954ea390261d623b5cea30ed53ac6103815e80df016c0374eaf906a1daa756c05b00d91d5641b87549d5720dc39e4e9f9d3e1d0a0ebc08103ad3aa608581788e9f1d3c40987709d4f057c0338ea58e923a8e41a872a9d432124412428981060a2270dc0851c353a7e1478e9d8e4a1dca74dc33307593a66425880d907a203274bc773016e1c943a14289865e0baa140c28100360a220edc08103b53a56127828e83b7044c0ed4e93906a1cea748c05f06663a3e12982a480e7016c0394e8d80be0ccc12982a69d17213c40fc6b50e4f1c9c40f4e89803a3a1e017827e9d0b01146fb4e8389f21332209c08103b5104620980cf08213a0636584eb0d5939fe345871a9cfb097412f86f09cf705bc1d64e79812e135273bc097087e135273ac1bb03cd39ce07e82469ce31bfc737c4690ab9398e10f841501a6172a2eac70d0baa398c41d4e6d9c3e00c23d2c7290f4939ae2e98e698dea14943f887cf0a89399e37e87149ccb17443e68e63907a1fba730c52b0afe397e09e85529c431c1438a478f8e1a38843c7482990521ba272ec5130d911d7e3af87cf90661f3a72dc7e70fea1e7272cc7cb0fbf21243ef4e5781f60d6272ac55d0f961f5e42487d69ca7393c3784e5190661e3a727c02b005a17fa726c26306620ba2725c32f05cd392619682e89c8f114c2664e4589421332290c7050e221acc42388491031145e28b80c10a41390e37a85250a85390600c802d08b938fe0418255065e0ba271ec25506020b9a71dc5790ae6047271cc05b01ee0b1c0364e3780b60b2c0394dfd886637f271ac08509da10cc2584e33833238c6085814a9c5f016c07a81a500dd38b6409874e9c5711d4714c6210de1389e06380cd0061389637986071c471c343fd8e21906620fa70fc25704b21bc270ec06109da11ca70dc4ef0961386607a820f033e090270bc6c30d960cac70ac4f701a9384e088853c9c23084c2e24e0f87c62822706c0f500b606ac037424b817603241234245849602f41224e0b8bba3826274851e9c0f033c1234e0580b603dc16380709c07016c16580709c0303ec1af4dff86561aaa6fec08509da12a26f8c085085a37c26fdc4e70b8f018421584748b87171c06885c29bf3139c28f4df780b603e40384df58426177427485c89be7016c07c806e9be3131427284a89bdf139c2394ded84fa09b40184deb8e1212346f4c5930e1a1f7c6f3c8491071379619882ea9bc7096c1734de18e12123432c47f9907a1fe26efc2f51bbb1c343c288211081376e3778dd9853a0eb26ebc6ef042a085c1d54dd58e1212342cc4dd38c62371a6e8c849108d373e08d81d49b9b14bc29880309b970d1435c4dc98e160dbc1f883c69b8f096c19682ac9b8b1c2429485929b8713f46de4dc1868a0bd26dfc4ff0a0628ca6dec4690909) (q (ReplayFast.packedGroup 6 0x1fc07780d49fe3006413f4825901220927f7c04b01410ffe1e283fe9f5f12b4258842d09a92dc607e8fae96af2dc45ab832316c93fb610980fd0e993fa601d805501b63fa441e8feb8e921cca7f4c1e501193f9e2fa866496e30c5c18a8b709fcb35a423f8d609fc700fc0504fe1842a044c0e94fdf8b3a373a1aec2c906b93f761ca815e8e6b023439a8230859b03dc02282cc8277387c026813b07021bc470f80310be20a1a7edc60f08bd3f660bc81810ade06da7ebc0d30a353a7e03c8057063e082474f4f538bfa3d4a315c62b0de13f562ff86f09fa70ca41af4fd1886e10d4378477980f60c6c1e287789f9f3c6422e4fcd89ce11d27e5c52b0aa10b3616680709f930eec4774fc789ea11d2759c0ff1d653f167be83c88f1f1e3c1c34fc380ba086c06a4fc18d5e19f27dfc5ef0c213ef61f583589f771a143344fb987ca10527dbc32b06b13ed61c98e949e77017479d4fb38bca180a7d8c0d30a313ebe2ee82469f5b1c6c6fa4fab843e103a7d4c3c5041206fa7d3c329043e3b2a70ac21f1c293e9635586a91f4717d43354fa18d0e03527cfc10b03013d5610d805d1ea91d9e118808f0e6b1cd43b34f9d808601c27cdcf1908c13e6600c806e9f2f3df41e34f7189ee3dc27c4c4f31f113e5621584729f270e8c3784e15866e38527c5c4f31f153e462f7866a8257023409587478e8e1cda7c7c3991d623e363a782929f1715e423c4f8988563e027b6c0471ed93e1e27984729ee31c647b84f8586d20f1a7c1c4bb011d3e062bc84729eff139c28c4f7d9db620e27bdc42b0ada11ca7bcc42b08b93dde017845e9eeb387c1414f738f3e1ba27b8c3370d553dbe215847a9edb07ec04f4f6b8e3217327b4ce1f050d3d9e3b58e949ecb1c6420a4f638f561c327b0c1f9013d3d7e38c8337082d3d7671186029eb73a543a78eb09e831f744154f2381da01c23a9c10904021cdc3998eb70ea6057c0df838f0786103a78fc42b08bd3c7607984cb01453c6e0ca80669e3310c421786f09d4b019c7528eb09e2f211c388475983c61d62774c83f1dbf1fcc2e84ed781fa1462760c04300dd30ce02481f918651d6608387588e77017c39d473f80ee1cfa753c0571e2d204e02b88129ccf1c1476b4e2b80c238aa424c04100dd1d6618d875885ab01ec16a484580fa3c6a421c31f1e45210602c8ede907b080c7a0474180b61d0241dc2031e3920d61018ea6906701dc78f483186323b02414c70b1dd120863828e6680cf014c03346598e0e196232dc7070cb5195e38386568cab1c1c32a45978e12165a2c9c7090b2506fe03c81be851f015c147409180ee024216bc07b05ad070603c81c0838701e40e1408d80ee0232248c07d092111ae02c846a852b015c14a429180ae0a42149c0570525059602a816482c301540b0416380aa058a0afc05502bd123e03e848e892701f4249408f80ee023a40bc50109790e1e37b83868a931bd42a445478dea151a2a2c6f50a890b6603d82d8892b01f424a47118e0a1c421e3c70b078d166638485988b2b1c242ca43cd8e160f321e5c70b07950f2638583c88a871bd42a147138e0a1c4a38bc7050e2d181e37986068c071bcc30146058de6181240ac8331051201e41988068fb720cc3ed47b990661ee23fdc8330ff51fd641e883a8f8720f43e14781907a1e023a3c8310e8d1eb641a8f18802720d400947ab8f5a1eaa3cfc7ad0f3d1e4e3d687928f0f1eb43c347658f5a1d923f9c7f50fe51f9e3fa87e68fbb1fd43ee47d38fea1f4a3e3c7f50f8d1eee3fa87ba8ec71fd43b1481190422042404c82110111f1641087c48ffb20843fe471d90921c72405c8491015200e42488028f471e8c40b47c98f461f223f5c7eb10291c36422870c907f210c386483b90761c3241cc8390e1920be420870c905b20fc38646e9905e1ba2415c82d0dd1209641586e88e3b209437440138e3a004a74ac0571d293ac608480551d613bd602f8ef49e031c2478047158e0a1c52726c0831c9939260418e489c97020c7254e3d810638f26f7c0611bdd37e607c8df89c1703f470544a9810a12a2053c07f014d028e03f80a29ba7017c6e942a580be0a92255c085095512be04284ae855b017c15642a980be0aa2153c05f054d0aae02f82aa85df020c17742e781060b9a174c08305d10bae04182ea9bc7020c6f142ed81060bb223ac06108e905e602e817882ff01740bf418180ba060203ac05b00e9028603f80a0813f01fc04f40a580fe02920bec05d02f905ee02e817a9b9f02046e741d5810207520e9c08103a5076604081d888ef018423b447980c211e2239c06108e538762198e1c9eb303e47014e0d808a38326e3c05f1b8d3d5e01f80ed00dd3d5619b8ee69d53083c02e81991d513d4e2fd80308f0b20843c24f5181de0902619c0ef00fe0c3404f4bc5978a07840ef8b92978b2f140f18c328eb301ec10483c50eb206fa7a7c01f005a11d27a6c5df0a3d090e10985db04853d2e2ed824488f7018423d4ebd85663af23acc75905b13d262e485cb1df314cc2d047599df21d627a3c0fd0a353af60718ebc96bb0ac45ae4f45840e3d0e1cc877296bb0ad45ae47c18f461f0271cc0431c711d4e41a87529e8304140c2815e9e7f00b42314f3d81020864765407180b601c2702c0431c093cee10780d49e7305a408e4f3784a6) (ReplayFast.packedGroup 6 0x11f458c517d845633fa8bcc0cd0192018402e85cb22f217228bdc06100ba14ac2bd51798a6615ea588c18d16212c8e5918189162945de0a683e902a130260cb8195031e30228bac2950e9e0592833d0670fd93b7e7108edf10a145ce3d58852a2e3018402f868b0c7145be17e8358a2db017c02e840506ee0ec28b5c05f00ba0dc41d651698bda18da8b3c28522cb0f9c1414f418dfe3d04738516386263a9a7a1c18f1e85458617783e305d1457e1908290a2bb15440a8515b808a01ca8acce2708e9455e2fa866ca2ab18a48535153818202fc38c86aca2a313248a7c42d095145362ce8412a29739f41525149840e04240b25147841604140c48fdca28b14d48a1c43b0de145060cc817aa27f0c6414a513d809e117a89dc20b02c944e61e083bd12d544de0f88154a26b13c432e843b095544ce3158dfaa26320bc4088654a25f1e743f385948fcb20443f2512d85420ea2895cfaf09a144a602f82a7004e0352887c08b221d449e29586f0a24b111c8445123888a180a2a0c6e30a82180a828c5ef1f22414433251218942134a88fc5e50c0612f488ec7c70ffd410e30880512085446e2f782db0ccd44660459117905e1f1426144658ce6179c2328654a22b00c46e68553026a04cc12051138a22444604b84d0a21f07b43af85469e7f006479f510d8b064102885c04b014d3e8e04280831f4544263fd881ca20f036401a873e913b1c14383889d219a225a68dc6531a35441637a836f07fa3e5a881c7fb0f31440627f86b2974717943798de6973f44045d184b5173d440625b84b9193543fe2808ee8a10342042e950fd9ba21c4a60cc08501063e4403f8029002e3062415c82b21f71f4c2a150f9891a371287bc45f0aad43d63378712a1e71a0c36250f18cde0fbc38d4c1988c2134a5cecc1919620f145ce50ef8afa40aa80ad0150e192e7603f8081173a32c2876c08500fe143c26850eb8bce1812614c2d31833020c60c90eb03c2078c61450eb983201fc0418b8903be2eea874c5270a89301e0428081180d438e2f382d3091a196a636c7930fa9301e29685a0973b438c1ce8c0718da07945ce50e78a5615fc2a950e18e5e431e01a806695834384863889b004a030c0c080c5081e2b0444a50e58c3e1bc2560c86706de02140408ac10f3e0f240dd8ef911612b0642990e5116206ec56050e58b6e208446b4ac181022b04385870ca1c3438444d50e380fe02046558c1703ca2e9a870c3f11129437e41787270d654376408879aa1b7207c41750d98ffa180a60cc07f010602045d48cad03ca306286bc8110cad43561698caca1a717b43785001a002195a868c8470e25433e41787270d6d433604280831f753e5e3858f96996301fc0408bad99622eb285ccc5503c62fb2658d0b9185a078c5df4bad975a32c2865c51f09a1432604280811df1431e1f490c5912a0ecc4444bb583ca077c5da50c38e4e20ba860c527204542fe8108542a17b1c243fa50bb8d0a1b2260dc7f90fea1b743024bad983607945d650b983be07845c650b783c62f2285ac32d04b60a9a859c32704a60aec15350b18dae1b8c2ae50af82de14ac2a8857b09e6171a856c7050cf61fd4425909a9f2f0b4c7cb426184c2098c37850ab8fc242a63f785d2a14f094c15f82a6a14b411c1f580a08f5f137c214846b0f5e1252851c5db0b95147607f851ca1431384214861508d5427e0848eb4a13b085c1ee81d2a1371be4389509981f6425e10880d4a12b03ec849c21301a9424627a8478a11f1b04273851a9a330c9417e8b6384aa0b9a5a8cb5116c60ad468c4b5185620adc5a8508d888e3892845c535086e1bc2844c5e70c05365e222848d1b2d3bc67788594a10f03f40778b94a10b01340a850838c620ab2781c329081d0236781808ca1031fcc41f507f81060cbc06a507d820a04245c14eb580aa3ad283dc051006141e62d68410a0ef17dc378507581a60304153801b00e141ce10a8113030141c62b6906f89e611e2826c4ed209941b610b83dd065e103a3b0c08b09861d840f5506b8fce21443f288110ce61954834c6d70e210d8e07880a286b70d8c05f835a9a830b4c3398d40a0cf374438850658bca1812831c5250a89418630c905f90061fda82bc52520ad417638a905b8ba641663f98850a0af1c542a287cf1099055608681d2829f055400c814ea0ab19cc38950538a5a1542828c3311c79413e379882ea09b10cc23a44658c061fec407445b88b60074232504b905e1c9c35c50498f02206a823c0f30145411602584c9208710b422e50418a5a154a81fc6030dc6150a81ec52d0aad0f2e1fa83caa07714b481cc4530aad40de3e187ee8cb320e44058658a06b0dc481250338a561552818cddd05f140be41788110cb540b6375861100a210bc22e502b8a56154a814c4a10b41409e28785e0a04b05bc1d550238a8a40863e9883ea03f19cc32c501d8f9e1e6280dc5ef0cc940663b1883ea02f1fbc2e850158eca07aa809c32f0829404636b8602a01f05142ab500d8be617c4018500b89f21742795c34d1e55402634980d4a00f08f411a80d4a00b04a40f55003887e1332800c811105d3ffe76d875c9ffb0b7c3334ffb90720da476d83cc9ff3095417441e9845607a27fbc4e90a2a03527fac5270b311d863e287608f67015c3d987b11d3a3b1c00582909fe7))) (q (ReplayFast.packedGroup 6 0x1952971c5e70e0e3d72970c44b0c054b7e07f8358a5bb3a6432a52db8896179c38386f51eb94b6637a882d0ff6449296bc7fb22454b5627880d48983022c41f87c709814b4e21d842d0c22190c13f52b1a562271a965c7ff10021e4c3e992cb070d4b469568934a59f0ecc4f852cda54624d2965c6e70a8d4b2607980a0a58f10ec2ff52c58766279a961d23b09554b061dd897aa477139491d52bf89ca12aa95ed0210a914aee0949022a573112c72152b786ee41da95acd891b0611f46be52b389e21ab2958c3b313d54abe1dd8986a55b0ecc49d52ab876627ba954c96b076e26d2953c5291bcd4a9637c8a88a5470eec49652a18e0e179c94fce230c094a7619b86c8a2631c1c2f39130a537287c4b081bb14e52456115822512294a6636483530c914a5e0428dcd0aa2154c2169295826a00c2949c6fb1ccd4a4625884e509a94a3e11385d4a51b0ef448f528b82663ce2807c455201d4a2640792878ff64222942c10d02954a0e37989d4a47348e444252818dee221272dce5b079949fe10b8414a02f1f8480b527d8776264a93dc02b082549e61de8926a4ef0ef449152758dfa0fdc389527384660352938c8510e2149be79586c8a4db17b431d526b8fa61ffa8fad1f50d9e1b4432d87e50b3147d641c902f0fbe47d2934c43b085a1842933c21502260752932c6e70a89498e07e851ea4c308ac0f6525fa03207b292ec7d30a8d496e2f28f5ca4b3140c2ea5257901a495640d86b2a4a71be433a8710a4a3100c1d5524f85fa0b3a926c129024e239a925c22b12c149262938592a48f150c2ae847d0ba14916018837f248714dc37852418a4e3fd472c8542a47f0144230523d8776264291dc4f10d9147868f081b4a4730ecc4484f639ec6108a91bc2ff0d9148d62348616a4672054407865aa4630fd450b522f87ea08ac82e522d888e390a915c43f09f21352914c4730c7546ae094822b2356418a913c1570abd4896094846918c1488e02884d4a4430ecc4f9521f876627ea90ec811109e1c4a90dc9630252295a90cc6f5138d485e33a909aa42b115c26a5213835e476c48c502f8e0e40ba908c22b0ba9483e19886c6a3331bcc8cc41e78456079a906c5032095482e382904aa4130cc4362520784b60cb417752059856106c6165203825208ac61b5201821a054a8ffc20d048d466638385e7205d3fee3858ffaa02b1bd409490148cb31c1c32c4fdb80a23f6a39ac0db0e693f6610e8fd88ef308243bc4f45856a3d123b3c0db0ecd464637c91909e870ad47a1511f888a447a857c57f215d0ffe18d83fe9d7b0c4c75e484981f221228c4c4f923313e0e8c48daa81bf037c7c1508f81fe423a84cc3292131428e10990a286bb03fc1ae4fdd84163f7216ac31b05a9211626f884490830c744204f07857a3c1a8e5c051239546d610c91b4a34b08648d2408f8076023a8a0c20f2281420e19a9082a3fb0fdc4104f5f843e3d7a852c0f321492dc61098b70907b015441e483381b220ca8a6c219229946c631191b0a3470cbc8d1489d8e162272791c03f1e453f7e10c8fde9c9b197c7264de3865a378a8fdc049050d47e63208474a3ef12b4255852d085a155a8fac6e30b3147ce27b91f1866203527bdc4f31ef547be28085d0a3db1bdc385882ea3d7377417b51e986ee0ea28f3c6fb0e21479619382aa9ec303bc7b04f1b84a60aa2055c6ed0c6d00de1cc818f056a041401b80ab02be02c4054876b85261dac03340ab806e0ad43a88e2d1d3a1cbc14980ab1e35478e37783ac9e0f010c7834e8f85763a3a8f0c17f1f3e06da8efc0f30149477627b821f0e32172289fc24f227d46760268152a17342e466350b7a33a42dc65d51db98122cb40c48b1ea3b31bfc37d8a96a33312048cc51d78bda18ca8eac0f706c1461e5bf91871b55474e2bc83aca3a3294c2258a38811b00d404651cfa2121ad28a6c11b229947363a781629fc703b47f151cb85920bf430791c984aa0a0a8e3c21902a9471606f84dd0e7d470e3788f19238317e401851bf885637ba8dec6251f8d46ee11d90070b5605ea724c25b1c9146e618f83931025023606c808d00cd46de0cb80e100cd46d6277859f0b9146ce2fd849f0cc93ef607d8fbd0481457600e842d228a0dc48ae46a584a60ab2351c6a301a61a92830c5e520ca19d483051b18dd60b0c73e8327054d3aae75581c2a35f012c04f515f8c2a457a8d6c5270a8546ae3e687ef0bad1d9e01d8766a35317648d3c58f0b8946962cf81d4a3470f4471e51a18406039c75a506d871e41b28cfc53d0de146760f281df176d466e2c18240a333364c2418da8811f079406d808e8ecf07943b3412d8076036c0964b3d8c221bac2ab4b3b8a56155a59ccb39167a11f459d519788fa2caa8cac39d1069464e1698dc8a32319d430b518f87ca07528c6c22b0bad462e07182b306261eb475a872b0006019a8c4c47f1b3d461e2408db6a30b007c00a83e707d6052a8c1c24f1d4d3b3618c8ecc99ef42c430b4cf599ea120467b51818dd615ea8bfc22b10c9427e3de876c97632e141018b80825b07940964b31966232d40f18bc2966307940ef8bb0962b1b9c36d855c96271d240af4b0b89421992584c207213d1d1e3a38b15160e078458947478e8e2c2c0f18b308e8f07940ef8b08825b023c3a3812c963714947384b199636) (q (ReplayFast.packedGroup 6 0x4eee1f88900a27351fc89c93baa94b52941db83b911d5529647c83c112dd5106a2089eaa94725f41dd89c6a9430fdca4fc3f513c952760e385a0a9370fd41e38efb0e2d526608781110de149ce1bd83a8847308e4939549784221052775c3a91dd61052a4ac41303f9524e12481fca92308741d74779849e1de2a47c3f5242d523627f904aa90f13f4a43548b95ba412aa44c05d019210541d754878886366a954d399255152164ee834712d5326e02480a2892f13447d784971c35325e2939470964f326c5938481192d520e28685cca9031be4531547fa27223c293cd27913bd51f63268632a8f710ac23b54798bce1952a3bcec1059d51d63389234a4ab1fe492a5473877a271aa38d3ed10715096a1282faa8df1bec37e89ec9de31bec2948ef10e2151b606085cca8d70fdc4239216a8d3101ca33c6930e355196293852914813756288850901a91f963f28dd4a8c7127401854618de64d3a9c9c7072725517e375852f270151761de8918a8b71bc48e0c5f7238151669b18030a8af11342ab54558a56155ca29c05108be00bc14154518dce16529d5c11f28a14e869d093aaa8a310fc2ac5369a6d22732a27c26704e600c2a26c48b0b25512e4ef9449876627faa23c53520ed509ea138dc0872f4b3c4e843918fea1e9c2118391072e379aa22c68b0d8a3e9c361521fa43e276aa21d2c5137d50ae95589cca5134a24a1554418772241aa1fc4670c6543f687e8818a87b122c27c84d0a39f0d1c8e790eaa8771bec2948ef11c4150e637a8e66902b0d9c3818814a86f1eec3ff505ba0b63882834d0690cad50d60268f36a86714042ea543187de1c5a833d0670ba545ce8b9842294d329e47808a68a85f1bf4733542d877a244a90ed21d2857179c32b542985f2509e87594258f0e2002a11c503260550862239322a1af20bc2f390d6a83f13bc2e2541d89e2450c258541b8fca1952a0cc02f0a79505e3eb8838a82b3f4423d54138de64a82a08c44b235a503e9358606a81b15ec27985c8a81713fc25e5409866a452aa03c61100a209faa02c7030abd500e06085caa8031c1c41f47a98e4e1ea29ffc0d10a314ff62348daa8a3b147407f80d306bd4fee29a8deca7d74fac2e84e8389163a0a867c345219d405e80b8592a7f313bc25653f786861ad29fac5350de14fce27284aca007122c80153f1883a399a9f7c34521b54fb63ef85949ccb110c27e8e6523591f8e3f187cf23594fae3f98822a7d3110c85f53e7868a1ad29f2c43f217d4f8e30c93e1900620629efc7050e0e2a6a9eec7f510961c5a9edc4ef09554f662218e42a7af14cc9c053d58e0e1fd29e9c527091a4f4622184fd0a8612f49e7c7c50fa14f360b783b0a797123492053c9803600bc22e53c78aea1bc253ac70714e94f162938594a42b026c90a53c38dfa1c4a9e0c01d0136115c94853bf86860bd29deca6d0a4e291a9ccc3b327314eee1dd88eaa77313a424c84cca76f13bc2e553b5868a412a865c07f010a02e406390caa767149485f53b188e618e29d7d0171e014eb62f586710cad4eae47883b913694d9e2a893670aad4ea683981aca74f13dc70853a5818217129d1c37d06fe00c29d0c3b3077a23e29cfc5031b954e761a289aea7371c243838a72a7330eec4b75291a522134a9cbc32505d14e5606985c4a72720e43ef8dd4a7231bbc20283aaa71f10b4255538d86fa17cc378538ba02e371275fc0551d7d4e2614e85ed0c7e18d29c3c6750a414e162469334a7070a849c0c6370c6a4dfe27a8472a6fb387c13f537b8ce6195436b871294eb1c143848a74a6471c249915379887618429bbc6072212372a9bac03106fa470a8c8c4692321446638284fd22314dce2ae87db0fc54dc6023809ea6df08ac2e9536d8fb639c214fc29f08020eba91ed23d13b53c4e78986c2a6d70c9c3625369877a24429b3c13d0b154d964f783f714f54d8e2fc86f0a6c303c436453518dd64d429afc3f71ccd4d7604d845509a94d6e1159080a6b3190c308535789fa17429aac13d16794d4e1bb9126a6a30a8431d534f905a4d0672887fb070e4d0430153438a5a4d0a9a6d01903cd4d2e2f6863d0c214d262229088a68f08b44725345876626629a1c551208244f6216913ca68310fc08f8556a67f247c2bf8a5ea67b14b499dc05125cb01342ab509b87ee42b274cc67b25ca3a6484d533987c64b4a99bc37707bd4cd69728e9926494cce223912521f743ec3ff53318a4e4cbe2928a5aa65b178c308532b889642fa994c4470a854c662729318a64f111c85f53258cf61be438853238a4e42fa990c29d23d14c7e1c28de6a63b0eec4c1531b905a39443fd83870dca181298cc50f09594c5e04581eca597111c965531581de027a989c12511e54c4678592b2a61f13c436152cb82524b2c844530d9012185a985c3570d954c262f5867b24694bae33792eaa60f1bdc9504f0b9e161b2a982c6430d953c4e78986caa60708b42ea52478fe61f743e986fb0a4a491a980c37707594bfe07d835925fb033c12050bf8dea42fa97dc08705f54be608291a0a5ef1c143865265a4ca0e1a96cc70725b14bd62238546a5e7143c36152f186ae0d3c06a52ef89f219bc36452ed8092029a975c33b0d8d4b5e96b882ca28710e48a152e9905e204497252e78c7a475a969c02f003a4b4a972c5eb0cf6) (ReplayFast.packedGroup 6 0x9fcacac2531cf5564e1b8907687970b4c1e55007847617841f285ef200d55ae02781f108ba10bc2d05007a9be410cab586bb0272401aac8c6892aba1b22ac7c2d305e955ae2cf81fca80f551ca035513aad6536a74cc48d1d3112b6256954d2a255636aaf958baa9a48eaac4c13d2219561e2348a6aaad3114c26a50079e1a199a60cc50f09a2126c2508c1907d20f942f78f052aba1af480386672ad2178417381fd0b9a00ac2c0815094431c2c3838a2094231c243858a10ab0b11442978556ab071a0c33355818db63882abfc715139554fea9f8d19280d55f66f18634aaf70edc4cc527ba4f60b9aabcc4fd0ba955dea6886c6aa8b0214aa25575a5a64f6aab9c3f5079155c6a669562aadf3be4ab6c4e90b9555ae80d86bb09a155a625085ef0cce3fc471e80cf0825559e05c80c506b1559619282eaaac714cc3785561a5a612c2aafd2d309555536069954caabb0c941958666aab717bc3418d190ccd551e1f29546aab30c94173554f9d0e4d2aa58d4b12a9d4ffe05e93feaaaf533ca6886c4aaab08540bd54db8bde536c0288610a1e718f48794f05819e3c12743c0511d0e1172aa9d4ed2aa30ca41ac4fb7a9a23edaaa7ca59264629eaaa6c0c106b1037e01e80deaa7709541765407a9be5534a9d42578dda095ca03554d8d0e48ec80d554b842a044c0bc55498a321b22aa3cd190bde537c33386bd20853fc60158ff0aa8b10b40185543a47612a2aa0c0d305cd54fe2f786670cd61a1ca9dd2d3095152c6a588a3ea9ab539c4cb42d78ca60b5a82ec43909513c3e1f483e520ba535403f8f0f255252240fd80492a4f155c87785590dde14c46e6858304a6548e1d683a9043605eaa62c557027a44e2787d2a929124174a6a807f00923c3ca6285ef07d6537c333827f25a61a1c344825704a6548c254912703f6025c2ac80d50b1605b41d654c5a0ba535489c813d0aae1bbc375861100924aa4a4494bb255e4174a6a934b00fe155c2ac852b0a5a37342c5826b04a653141d683a902da0fbc7dc83290d9213e4a408edeaa4714b42ab8551027a53942c554c5a9a2549c051505d87ca4172a54d52127f7490c9fd54919c422084a54505d87d2535482e81f9255252241f5807f009209fc7879523005e17cc12994c50bc244e42c0946d0146133470d84ef0cce52442e6546d817a51b2a92c66f0ccd5316024827f2a46549495448278e0a5314425884d0fb654eca9f83bb104e26044c78469216154fe4e58b1b13b1209e1dd836913021494413553d931e0eec4ec54b392d20eec4cb532fa65e399a90cc6f7243152068ec9480a65f53cc1fa932f296642faa92c25304ae012470f83a90b365492a9dca091636286aa92c4cd29da028aa91c50f208d41761f4952307d63c8c03f92a9291241742f7804929be09fc78794cd04a6199c34386892a76549404b80d503f630cca9e8177075954f62c281b7227154ee25080a32a7353b41d4553782de39eca9ac3ab2a670ccc153505da5525224a9183eb00fe012413f94cd005617cc129905d0de24aa429e8e7b22714176024827f04a600ac791905d1c3d4ede9db85a0a0bb4aa495785230a660ea41d6858507de086c0bd94bb294648f437a9531023e54cc0db822120b954ce50489a529fe272aa98c6f50a8a1f4ca00552f866e1ab2a96c4691a9d54ae2798474a9c7538c4d95529944e0fc44ff55278d76507426655258146030425454df8bde537c80d552387d600bc00e83e904fd54861b886f0aa3f12742664f45894e406a6afc18f1e892d7e5af8d5f08fe359aa8ec53b0392546e9ed85a0a65f51949975519a8ca4cbc5225517a97648f4a8ad51707765452a8bd335131d545699a89d8aa2748ec25652f980fa138497c54d587ca5352a67c6cb299e1b12a86c98709fa25eaa6ad4d50c7a0fac78e950caa235334378550fa9b21bc2a6ad4d505e23c74307950d8d963c2c784550b8dea53aaa84c80b0cad541e215915892e325c41f8897892db0fdc4b655059fb206b2a81c2ed29ba406aa80c3f529ff0da47cb54fd8f722132a7dc6ad0d9153e64e594f787762602a7ad0ad150553ce1fa8a06a9e30eb4a77c1170de153b605f80bd082953ae1fa90aca9d31bd495e54e793720b4c4ed54e395360b4c51354d587d63c74a7180f106b20caca6a86c2a9cb159c70f54d587d6012ca7180f1014613241ac83251f22113c229860907d252eca6a92a8a9c70fac78e860f0d9553862f794df8cd60954a6ec66b0d120b9aa6dc5ef1e1a19aaa6cc37306ea00c2a6ac07f00965224a66843f0de2148c38294d4a99b0de4a66548980be032ca444f1d80963c72a6bc21d036915ae2b586f0a9ab26bc4d6899b132e268c2f586f906d21bdc41554d382d606b2a68c0bf01821ab2a48ce152921533e2758518a99b0dec01854cb89d21462a64c335054d531e6a98d8d078a334aa62c7110e2e1be41fa8a1aa317015c8c554c1875a53041d454c389fa175aa60c32f04361052a5fca1f0cf6286a957d2af13a152f60b483aea977277c1dd899484670714097823303f952e629b837b0de152de2948e70a96b373401881350aa552ce5038443140152c62218a58a95f0ecc4f254ad82de0ebaa55c6ef07513fee37b8ffaa93f49d4a4f94a98df227daa53ca0f1b9227baa4fd275293e1c4a672c41b083a3392a3fc3f5078d)))) (q (q (ReplayFast.packedGroup 6 0x18346ac549582d20eb2a03c3ab270b0a6493f4d5982763564040807f010a030c06384d12ade1722960c3b31129411637783aa9ab31f8c321813b089e09a40e382770062356496090450b8604bc0b59385099630cc36582c70359411608c811b0de1356629d81c90b42411426284991e1635629c2c12f02d614dc268823303fa142c289940d01aa38341a782cf261f0cd436252c1898a4c3c25841c782761f8c32185ef038e4af62298610838f1f8c09d83e50c8609a42f7861108ae537c82284c50936071c7bc8d59810a551411980d504720d5ca6241c7869e1a24363413b87d61f8c3218269027609dc78781c707ca3de46ac8c07296a16a42ec86cb06ae385a6acc7e3038e190c134813b04ee3c3c1f28f79257a4e8493c8d5925824dd62f680eca5830f94a9f92c1139a27644ed9385137d4b0637b83bd11fe2484a7589229a970b4c6a552bd904e160c03f94b49ab3071c1f287e30c8609a409d82771e1e3de4730857d252e52d20e3c7e30c8604ec787827704d2071c1f28f791ab2301c9ba4d598fc6190c09d83e51ef209dc7878d590bda07bc9d080ed224e533494bc85b077a2222076c29d2701028e07680a29ef3522491c4d598fc6190c09d81c707ca3564aab8357069e501cad794fc9e1f17c422886109ab304ec9d081ef9cc2170a0e3c7e3027609dc32182690bde184422881c7180e14b40f783e529be522494b9545094a55c4a66854f0392172c0b8811c83df04ec3f181c7180e190c2f7861108a209dc1349239274252d41f28031027a3984a6f81c9094a428c2e581fd017a028a0e3c3e52a7d04ee3f1864304d240b409d934b1ef209dc22e80292b3639041f28381238504ee3f1864325820f9409d94892a2e56c47878d59038e1b1436594d10a1a553ca3b41c787ca190c8168269069e071ca0381ef1c8246eeaa285a09ab34b0478787e30c860f9409d94892a2e56c411d81c70d8a1b2c28685d92a5e33966728d59084233c20e3c3e50c8609a41ab834f0146501c0e38e412a8a55aa787c13b0fc6190c96083e52a2e56c478795770d8a1b2ca68850d0d5a54bc0678299075e0b3ca3b8169033e066ca4a4f0f8fc6190cad892c107ca04eca448357069e028ca038e4108ba527c8dd87e30c864b041f29517027656c41ab834f280e1174a4f80291c8210fc05182c729124864acf959d023e0674ad683ef14ea52c43fa92bd2902212c7878712a93f00a4a44932f8b5e16ac06a51bb82a216248dd413b8fc6190c96093a102764cbc36583e52a2e55d411d902d0b4616842ec907303e206c2997c13b0fc6190c36283e52a2e19bc90c8a7529621fd4425949e82771f8c32192c1274248e41f295172b6240b41ab834f058e028cad1812f03e256642c0813b010a168499794b0ab3308ecacc8ac103694b063f186432b66555c3f18643069e56cc1ab92c0a65f29d490c9481265d56d61c08f18ab671f8c32183e52a2d56c613b87e2a7534ea40fe54078c220aeca0355af8fc60d3c068841504d203342288459018e533471394b52b5e162c0ba83aaab5f05a4ad654fd8d5a53f2ad6c2bb075d56ae37683aaaaef028c8239576ab530a6420a55a7875256960b68414ab4708ec0fe81b7035a160483955a183520b3aacdc015004611728ddc34f2b3608d420a82351c8209dc15d845d075e00a48dd559f869e0d5c72094892b3e117401482c72b31071e0fe8081038e07f2acec23b2b39567e11d8017008a013cacec1ad03fa05b40e38412ab37178479e81fcab3308ec2f081b5043a3fda47ac3f511e9071e0e385a501a9553e14c86acaa2f17bc82194de9ef3190c2f6829d0c6e09dc7bc5515843e1052a89d497035953f628c86c2a98b01ac08047e387d61f8aa60cdcd2a2150f629685310825501e3768eea82a3013c0a85375aa3a00c2960d4cb0d86401e27b86ac9e1f294c33d8a549d0f05ac08e4c1986ee39ea3f1c7e318324d2c31e85ed08a211641f492a9227209fc730938298330fa43f18f0f2552306422984d325a6531422984d50dd61bbc296861125221aec1f28667216a530260cc7e31e1e44e460c83e5104d30663f194bb22723984a40813d255e48ac1f28c19087e155c29695472a7e48f4246951698331c1460c86f7077620fc4c789810f76370a60cc9d9139626e46e183f529fa3882413c13d0476160c0fe914d0aa51f8e3f183e9269601442f6863d2552553c7f8825704fe0a842278021004e0eb41d486370c6a4e040bb85770d1e4dd420a47e387d2486495494bb1e1e1f8c1f294891d0e143c2689215091644e4a51823b0bc21604a409515104e48f433786c318321b22743c7e329761c1490c8f0f200e44e411d94a3247a48ac96085a30b02551c2f0848d09f23a1a803c3e50e0a4864a0391392946401c2c0922b258320fc3e992c107764f644e552c1a7b22602915d2c1137d3a1e3829219107e1f1c22184bc8fc74864a5d8f0f255e528c74387e3247a50043f99515287a17423f1d51309161284aa385270fc648ac80b5547a63a27323f1c7e324913a1e95794bb0e0a4864743923d107e1fd43f9884b264a4f462e884fd14713a1ea519139255e4aa478785ef2a8e52cc1f2948929be122c96994072b32161474393d107760d044df84431ac14f464c0897b0a4a4f42accc4a5010a55c48da813903fa08e476b9590ab2f) (q (ReplayFast.packedGroup 6 0x58fe24287b7235958f6029805500b22ca2945c52d06ee0744945563b8a5658e60b7857aac6f160c2ac40a3807e028ab1ad0ef0afa58ce02785509cab390c2928e54ac6305bc0d9562f86ae0a9cac1c5f52b05148633a86f90a4158b628784ccac571a0c7f356298726588a5d3c1e503be2e9ab13cd0d032631a2b12d5c3124d588e18f8292ac430af412983a706660a92b0fc4f70d4d587619882eea6f71c1cb0e88110caa4dec3678846ac3b213c41786cd0e25586e2738478a3eb1c1c8fa56198dea1fd2b0bd61703c6077c5e05617975e07946594c1f983e2e4260bcc17170d58565cb8c2503c230da613cc1d03c230ba60fcc3103c2307a60bcc1703c2309ab09c02d03012cb60c6819716591dc61598770ac2300a422f416182120582b07c5ef2aba3b2a130c26105cd5836277914eac1743bc2ec821d0aa614c40bd560984c2392ab03c11703014e3e272938eac0b120460755f7803257dab01c36f0791580610c81d2abff08740bf4b11832608846048b10abfb014401884512bcd57ee26e84e317e557e630695e6abef00b422f55b5805e00b4ada4d1f8732347a03ac0f900e957d60218611050925464a8822d11c1555612d832d05493e6608995549c630104718495582fe05f405e8f98923713b4219847a801b00340088ea691cf239c4aa82251235239e116822b11cd57ce21693daabe313742e855ef821605f2155c335055557b60b781b4abd71a2c31955e9abc6533473d55e780a20a1aaf2c2a104fd578e2fb846f0c6d57861b895952a6d577e37585a108764f6aaeec5b72bb713bc25455d98d6644243014825904a185a6f3c5251bcd575e38290d0abab17d431a55d389aa147c24d84d2aba30b447c255cfa4761a1c33255cb85160ea2ae3c809109d570e90b8ed320c956f63fa880483d30dbc0f483f10eba3b6c1e45257a4ae1952950c0512a89435e37990d6a51f1c2c947524f93ee0ecc4ec4eb9841a020407e8eb8855339f41544feb8c52171a41ec27f07c2392a3a6c0f900b6087c3a642eb81060cb406a41c1820e08040e0426385d60b9c1318664811f023c7f5883c898f03cc27284c70142007425448d18bde199a45fc6850d89227eae188852b96571c45a805f00ba0ecc1dd889110e645b41d783ad07de1bbc46888cd249e226437b95bd09fa227c950887907da0b4c09e8f850aae1e6421f84530ff6422445f52a184e24a8445f55bd8e161752927c05d00b60884ade917e91a356bc8b688b5019a032c06480bb0042493c46886852b9a199417385c506a61284aa4524fa2da2264ad7805f00ba0ebc28183ef249e1e6c7c282d10e32199a927c6af00c2017c02d87271b9621e4359866f0c76199c92782710c8957363428666ab972214ae3805f00ba016c2c281b3023e48e41d683651156229483195c98faa1e4c1c347b78f9a1edaae3c885077a2162ae2c5f51ff9570e06680c90b9557062458664ab7f198425555bd827a06b2addc1bb1e0156e61b483c89a3f0e5468f55b788fe3672ad9c1290a9156c60c38185168156be02f805d2b471bb41d6559f8e160da438e559d8d0a406aacdc7cd1c854c6698c8faeab3318c4a6450618df241821ffc20907fd3af61cc8ebc813b02742694a118e0a2842510c70514414a0e37b9282a283042c8a0515d887245722c8c7090b211e2e02a878a9d8b18548508ec5052555de1808e3d2a760a1c198901a8ee31dc43978067000a0a42584c079161155d60218e6caadf1bcc3fa4c1b8de6306aab5c097092d555e0278e410299553e112875ea9fb1a8438d54e18d1639fc31e8fa70d8953160a1932ca963013c22e532f81fa3b9a996c5830aa54ace38587f4a2a30d1421150098d2240223afc527024a15143af8e749ef30cac84a4de7905a1f3c2a290bf070a10fc9968de68fc7012c02781fc846702fc06086a882a3199c6f1863a82770fa41f5813b0fc6190c0a883e522a23de42298232a2a3143c78586c32696184426685ef256508ce3f186430276054428790ed0d960d5ca58827704d2113c0188233265e1622119c6430d960d5ca588f0b0d860f942c08e1709ee08cc2d4915129c21ab42f682bb270152c62f082351c2d4cbe28786cb06ae3c2c876932e82a31f8c09d82770c8609a41f2815108a63c3c30886eb0aae04d40e28f790061071603f808509a505461f28f79038a1f8c09d83e504ee190c13481512696184437685f129625314a7e93b90b9608749d08e63075554fe04080850b4153f62c690c9230200c40ba93a0a98b04ec0a8934b0fc6190c30885f1296217bc0e2858d25223d5c7c1cf8316fd52c68268fcd099905463068150a93f49fc1d54f4982ea54ac2bd41518fc6190c134813b04ee07142278151004a16347a4853b03921684262849927425334ab8949f0b9611dc05e8ec1230d527e0769493853a4d560ba83ac9e931f8c134813b038a09dc2278151004a4e84a6692430b853566a66924282a300c40a8808100fe02e40619492838b04ec3f18643038a114c9aa41c587ca3de43f1813b04ee190c1348d590c221bac37685f1038a527c0188e27038f020404280c31e9107163f186431ab218442f886ed0dd609a40e3813b04ee4a4403f8031025e071408e816b0b8507163f186430c2207142f88e1b099a142c2e4549f825e072408e85a102d6059c24c85ca9ab3) (ReplayFast.packedGroup 6 0xe7414a874f22915c6e5c897198ada2e5ab8bc3a7030253be08a94eeae2b03dc58380ff2e2712045ca57118306062cb17c1791701454e08c86f1005a00ac040833300be18b415697111f8e2e4470a8f7122a658bc5c584212df35be45c25711842e0e84199825b07ba0bbc32f95632486104ab87c7492e1e0e3c1d38b81031e058ab87cdc72e1b189c5cc570b9e862e1ab84c00f05215c1e314907508e95c1602d80f701a93ac61c783a71d622e02b81c41d17195c062408b950bb22e5a8dbc60f2ddd458e07f96ff172900ce5c582b70442018c08081b701ae46dc019800520e6183c8b18b8704a60afc8b343a380f60c6c763419f833e2c1c26b816f07462e5426d8b911f2a5bfe2418b8e8747067c58380ad016a135c0b781830ed60e8c5c8476b871e3e54b0d8473171e184c7e88039074a2e1c15a876a874705a41d18b8d2dfe3c467888b96906f0c4c18c8b8b106e2e221d1c16f02da017426b84df09c62e4c5cd80850e3238542e585d92e05067e0b7819f2e022e54b7f8b8d07465c145c884e32dca0cdc5cd57059fa237bab80c16f2e015c0e0b79703036e03e4b808b94ae07421cb80c4db09b213745c88b9317365b7448d56ff883a2e12788c1a11e2141ee78c907aadfb017c033803304a600e40188f19171d5bee10e817aadab38345c2847d2da95be67069086ada75b4c5c256f784a60af415356f59c1a2e52b79c2c517315bc618a8b8caddf094c8b34e0d890211f45838b971c1a2e3ab76c481160d596e277965aada305b41d54eb1831a3ac28c1c07b230541ce02881ff040a080c1008b8d17022e0c27485d90ade017404081130b8a41cc2ce83a31c3e5b42b3cc29310263abc0009678add73d645cc56e985662e6458396e71eb22e52b73cb9909022c1c70180f52d9d4e3e262938eadcb137c26d8b93172a02143a656e3898a2e3ab70c59f1c695b7e1c78416adbb18945cc4ebd9d7a2e02b6dc41b17195b661f28412adaf0af479b4fd984363f640bf856f172d3f660dc8fd9160e068c5cb56d5971e2e6416696d388422e2a7ecc21b00c611fc2408b97171e2e545cc81a10ade13a42ec8fd90b8a00640168115022e1bc4304845f098a1682b68cf1900615b3e2108b84ad9b15c45cb56cb8c2a109c271846aad930f441f58e4a82ab04f40aa56c78aa6397c0aa56c581aa402427486c896e75b145b984811b355b1623e847f16f528363838a0cad87240c1de89be943b0dbc7cb49f9943a0fc44fc49f593ea0fc450c49e187ee0fd44f049e387ee0fd44f156c18ad21bc29ddc5731cf923ee9dd88f591ea23eaa94cb3f031e31ea49bd4a12a51242649b8908ad7f53341d54a0d8e121c2c506559989ea5664318802f08f55af68e88a88ad77007423a56b9820a1e2ab5bc16f0b095ad60288462ad67011c0a956b1809e054ab57c3ab2d5b085c08e56ab808a01c2aeac42d08c14c4e34195d4a49b417425496890de124de9269313126d24a612b828091d323a41168225125123a6474822b11b15aa60e380d4ad4f04640e9569f8a521572778d55d18131a243624b2383763bc2588cc0916222c8a5bac48108fa2dd2b0ac461085a1342af5d04308b507de85b81f6a98708ac73a50b78bda1a2cb4f863283ef17b434581f70c6532de20a94ac985308aca614bd986de0fc47cb4bc5818602e412348978e161c1c44b4bb38e0e17525d4c6eb2bd5220e28085d683db022c09481ec90ff2d4c375953e90d301fc04081fd10ba21a46148bc490fb0b4c042807f010602040458bd9175212340dd889690bf21fc42f887d110612345d94c21a16e58525e2c8712d0621b25d9c08500fe02045e28c21196e07945d94c21810a01fc0408bc518415a9622981c4a83705ec1d5517790b622dc60388a7018602e40128017049208b48bb807f010207f461b812510cd3e26246941b0b2507de06180b926963dec3628f891c0a06d40d981f7048d5a8e375866a838f031c0e356a1a82e1572b4fc0c7005216b423951318de644c28abc0850106455ab4ec6ed0c655426ac782d32a121dfab4dc29d059d5a6604584c2ad2f3b6c6e45693844a30ae6158bbd977a078c6574bb983c62ee260fd69310ed2cc65988c1ead2b0314061840ead270eec444569181060204202933696a70214041866a96872d0c3298b52ad1f14ac2be857a84630784118568d8a9e1182b45cedb2b71592e2fa964aad1300bc0168380a8c7414c296858b0aae050409e964f0266518ab43c02d0a725806b0085a088cb1354268843f09161192b42c44d093a134ab41c083010a3e42b40c63b1c3a1992b3fc48b28f159f624d8664acf7167c70856798e56019a7f7c4cb1fdd59de28a966caceb252409389348d271a4c362567382522762b38cf790d8559be34786c4acdb08fc2f0566b8dfa1c141fe90d0acd3415476990eaa3cb17d433342ab8556479436256678bea599634a8666acc7087c2e2565f8c76597c1d086f0a84f0b4ca1356618ada3872b2fc33322955976206817aacb710e42cd84b0acb35264018565787520eb410d94f1224e05eab2ac6f325c5594e2029320aca314b42a9964fa38e1682b26c66f21bd592e34a86329eef006c7bb5649808e029ab23c4530aa135666ac8030a9c31a2c31e94e10d853de627b8f78ac8b190c361564389ee13bc7f356418d2a18d28e1d4cd2385))) (q (q (ReplayFast.packedGroup 6 0x445c68f6b170e044c5c182cd0c2a138c7ec44179546009400f970307fe035406b8011171a3dac5c3805702262e0c03c8117022a0b340168f2d22ea193c3d88b9322c238ec378865f082e2e241c78175049e3a543b6876f1d9e1ef476382d9037a38aa8b0c115022e45d43d88b930c2618ac8b08b90a2eb3cb41ff8011171a045c08a839f2a5d45865518025003e5c0c1ff80d501ae00445c68f6b170e044c5c182cd09be3f667ec82012df13f6603c8813071e3f62796c0110e322e32715c64f0bea1254b95842917212a8e1ff8117022a00b45cc8aa31c562e42551c0252e060ffc7b58b872dd22e2cb8287a1856a2c1a1ffc3ff0ef313cc5c843ff89d25d221cdd74f172d004600884f70022045c08a839b073f43945cc439b804a007cb8180d51e5a3a8c008877b02262e0c1048f6b170e045c08a8103005a00ac71d839b17265d448b08e1b1712163c8ba439b805a00443bd8113170608247b58b87022a045c012801f2e06035471d8f2d0f423a8c081802b15461de48b086ad17121c3c1e283ff0de2070c1cf839b0bc616423bcc0570c9e1bc432f8778aea3015c32786610ef31de45c44e3ba2a62e4426d8b951c76137c5c94e3b9c76144c89a86f0a2a715e4b954f2d80221dec0898b8304123dac5c3805700f2045c08a82cd016e3cb426d84d917222e4c2bc862b12353cb600881131706082403c82cd1ed62e1c02b877b016e009400f970309ae03545ca90871d965cba71dc6a70f631974378477b803e0094b8180d701d203542758b948023007c01297032c462e6c0898b8304123dac5c3805700f20b343bd8e3b0e863b1c74e87b122a6156cb668b910c2a11ac0088f2ca2a73dac5c38113170601e41048e3b005a11dc5c8861523725ba415a8b8b1f7b38145834e3b822a044c27184e117222e4c71d891a8ef7184c5cd8113170608247b58b8700ae045c08a82cd003200ac37885f50bda45845c4824f078a1dec16a82f11f7a460c15782829f7b0454089802d09ba138c5ca8b911c7637ba3bdc079059a040c3bd8ecf1d461cf40e184e309c2163c5c88e3517253daeb818f6b02d20e9c5c69153053a106c20e8b8b1f7a2e12b11c0d701d2588c06a57319c1a2e128a9d153172200ac153801f004a5c0c8d88b952c460354b76d08701fe5b4ab11c4e9172946c6b7996eca2a73dac08a81170de205d4016862f08ed429e31786f09ed7045c08a802b055a1bc4190c62317310b361668b9b06425c34190830f214e2e62166cf6b06420c3c015866f062e2e2c1668fe706375cd415342cd862e2e2c1918b8d06363dac190830f00565c0c16682ad054a0b0cb258416859b3dac18e8b890cc60c5c5c5866f06362e44190837b0de214ec859863322a62c1c7ac82cd1729454e23f8b8f1be25c4a18dcf6b06420c6c5c991b117360c8c8a98b8ca36300b401590830c6219741bd9756a2a70094187801f2e060c6c5c984ed01aa3dac190802d003200ac18e83172c462e245c586632132454c152835105ce49141f09717035a4e828a9c31b172613b47b5831d1712198c016837b2e610c6e7b5832109165d441bd831b171a0e9c8a98b9b062e2e2c33291b11731454e01686312e5614dc8a9811c86370dec7b58321005a0c8c18d8b9b171218c432f9757a4865caaba8c48b1ed60c84187802b055a420c7f34f6b86423dac5cd831d1712481c19197509ed73dac27584f52eab2e54b78d6d517213dae190830f003e0094015970301aa3dac1778b8906222e2cb8686a706ae0a9a7b5c025061e007cb8180d5064200b400c802b27463dacb6082ad0d4e0a9c3568357080a5bc45c556c18c5a1bc27b5c02d004a007c00c93a306425c0c29d811b0a6e3dac9a8c3e31c920f7a190cb87063e0c645c68b8907a22e1c1898b8b2e06009418796c12e0a2c1c18f8b8d003e4d445ca831917120c845cd802d00560bbc32f840f20260dec92186952e565c9ab60cb87063e2e3418797032d82105418c8b89063e5d461e88b8cad830c845cd831917120c4c5c5830f00561a6c17e82e8a6a30c845cd970309d620da12ed35104ba097cb608b96a6a300bc23b43a386f24d449b142c184161cb402a80e907462e2439580090f5a0c7c18a8b8717160b0458397512e6a42d2ba9c41d01f62e12ba8c6312e4d0b06160970d2169057e105805501d20004001815f1d6e42cc2408b910c622e6c788c4dd06463b1a74fc057049e03a415a83931d3e3a545c1876f074608141058b851702044c7884ee786563b9aba7c1a11db10b5e18e82d6ac475c0c18783172e0a2e2a8e6c39d239a588aba6ce9d227d5d2e8de8b9881d303940749744ae932e54b6ac4812daa2c1aba3c0d1017a147a071c0e701c65d165c28e03160d5d0e15f8b98ae83380cb69573f88f22e42b9ec629054d5cee0c68b84ae73138c5cd5703843e084cb818b84ae6f138c2708b912cc22e4ab97d72f17095cd61618b98ae67107c5c65731a48611cab97c41f17155cb60388b06ae5713d423d572981f63ceab93c48117215c961d396daae47017c1d286f11e32045c6e6853cae43171cb7f5707858a5c1a166c2cd08fa2e3ab8fc3951701380e7018b989f1b3e340b14e0381ea380ab8ec41f170945d61e281c28017082c02a839d00163b1c76e876f001e0a52005c009001645d23a7c30f064e0ca45c38b8d049e) (ReplayFast.packedGroup 6 0x1854b7482928643090c5c3839b172200445c08055059a0cac1928b9b1712185403d8e97227d090e190832717160ccc5c682432e390cb602b8b8307362e442c7859f108a2e4a121c321065a2e2403d82cd064e2e2c0718011170201541998b8d04161d143e083351736034c02b8b8307362e44121855b172e176c24a8e111726163c42242439c062c1c19083271716038c0088b8106662e34105832d171201ec19a80bf00ae2e0c1cd8b91059a040c75a8183172e090c24081c91f5a2e52190c417160e015c5c1811b005a006400f802500565bcc15282a70642544220bc48f082d18ce27b871921451256277967a891f0e6cb9344178d02015c5c1839b172200445c08055059a040c016801f004a00acb818b951fda13a45c280d5040603e4583818b082e156c5cb85d90b8a163c2cf8b9300fa10a439e873b0f7a00e42478b8f09663f6c5cc441780ae2e0c1cd8b9100222e0416681031d6a01f423f8b93171e167c6f8411580ae2e0c016802b00f601f45c4811517250c6e0c68eb483871984b0e41bf8c2a5ba4006411589e2198417781d1096100363d9800d08d5015e0df8b8d004a12545c58057003e5c0c20b80d506362e6c08a8b8700220e6c5c88b810e32070c26d96e5210e2c1c5c296df1069070e18d8b9b037e2e3438c8025092a2e2c02b801f2e06038c20b80d500222e041038079037201541668103005a006439e87550c660e3c20c83c32746070c08e858f0a6e51b2319c4951716038c3f541bf892a2e2c08a8b8700222e041ce81be892b0c6c5cd8115170e00445c08207059a0094b81832b0ef6105cb828f43160d105e18d8b9b07362e442759748837f015c071831b173604545c380111702081c03c839b17220154166802b2e06105c39e8843154606fc3de855b17120f0c5cb84f705de193c3308b93085212542c785c50bb65c7220bc39b172200445c0801f004a5c0c26b84db01aa2e5407c9087160e46545c2405781c60c6c5cd8115170e00445c0820707362e441668103005a5c0c069833706622e345c4839d078a015c55181c309be136c2c78b93172a12c434e85cd1dca14dc770431b822a2e1c0088b81040e0e6c5c882cd0c2a138c319874f1716038c20b831b160e0e743be8b8c8e9f18cc069839b172204545c3861500222e0410381032e060c941948b89171a1d3c1e2839d0ab6210418d8b970eda03a43aa8b952352070a319c68100222e0408a8b8707320c6e1cd8b9109c600445c08207059a01e408a8b870c2a040c3c588132dd22e2c0328fbc822b00ac08a863301c62e2c193831a8c6718cc0088b811c560cb4199832717122e345c58395154538ae03c80111702081c16681b9022a18cc1cd8b91020600acb8182ad054e0e3c1bd91b11dba04745ca855b0a762e5c27487438bb21712319c39b1722007c012970309c6136c5cd8b95066a4cbc76596d2822b06e41cd8b910022007c012802b2e06045419986810e862e2c31982a5071e0dec08e853b0a6e1fac26b84e301aa2e6c38c946c8fd700445c0820700f20b34081878b0e3e0634ba24633837200441cd970d057e18ca3a1c02b0e865cd477a474380f200445c08207059a0454199868100aa0e6c5c88743172a136c05b8e2d02065c0c1c78eb10f162e140c18b9701f6176c124474383720454199839b0022007c012970301fe3b9c31982c31d651a0600f80252e06588a08ac01100562e6408a80e30d0104565cc801100560454340cb8b05863bd41bd83aa822b00445c08613171a2e643138b9b022a01541cd8b9109c6081c16680790e861fac5518b89037e0f0c903864f07ea1a020dfc011170201e41038103059a2e5c3c5818300aa1cf43aa841f037e2e140ee8f4a954700445c08079040e040c1668b970f16060c02a873d0eaa3ea40ee841f1e962e12319d69d0c661bac08e477d86520cbc5c58b8901c60acc8c1475b856a2e1a3abcb8d20fe2e221ffc0111702007c01297031f4e03fc5c68f27073a2e1a1cfc399170d0e6e279802d07275c64239411580225c7a089c3350c620ab423d838f0ab6452202bc75b0efa1d5c3b7824f073a0b541a0828e802300b41c98b9b022a00448a98b90802300441c98b9b06562e2c19a8b8705620cdc5c6833117123ed4008839317360cd45c3805702262e0c19b8b8d06622e241e2824f06562e2c071839b01a601e41668103005a1db43b78ecf0eaa3b1c16c81c309be193c551411587262e6c08b8115073d0e4e00883ff17160ca41928327171a2e245c38e2b0eda38ec3098393227d38ee715876d00220ffc5c58327170e0ca45c68325171238ec5c88393108138ee00880d31e9d38ae0898b8300220ffc5c58329171a0c945c483c5064e2e1c127839b01a60b34081802d1d9e1d5416c81c30c9e194c551c58f09622e4a1ffc01107fe2e1c19996da87ff004405f801907fe0abc159972c882f5b9cb758b9487ff00b41ff84dd09c62e5420b8b9087ff015c071839b0022044c5c18079022e0454166802d0e863a741ff8b8d0736044c5c180790022034c0168f81172218548dc43ff81a60cbc5c4824f22be0ffc5c8439b8022034c0898b83022e0454016970304022e147018b0707fe2e44240839b17290ffe2bc8b991c5211ea008c02d07fe00447c08b90882f15e46f74011882e2e6c5518025003e5c0c1ff80d501ae)) (q (ReplayFast.packedGroup 6 0xb5c0548b9b08fe2e3c14987750f46001c0ad8ec5172613949c7873b0c9e3f020adc18300165c0c2ad815b05a9001e1618b872daa2e5416b82cd160e0974159831305263abc39587750f461ed41cd80e301522e6c23f8b8f172e019c003907308d62e142ad84e91c16428c357870f0cfd10660d0817a87370b0c5c396d5172a0b5c12e8313059a2c1c15980e300165c0c05681bf0ab606040bd838f030659e216bc61505d506fe0df84df05ae2e4a0dfd6d5172a09741618b870626038c0df82eb81522e6a16bd6d5172a13a41668b0708fe5c04b718518815b09741618b87059a02b216ac17b17010b0e1618333171a106c12e42c380be09741668b072e060b0c5ca8ebb17260adc1618b9500be5c0c24584e905d603545c480a91736194c0548b990cd20afc43842c397324554b78425d97162e6424a82c3170e0c9c314825c85870b3458382b505862e545c5849500c20e6c1668b072e0610645c48ecd0eda3b3c16b82d51726021406a832b06522e6c5c684dd1d3d0b5620c8b8917160e6c766876d1d9e0b5c16a82c3172a12540308b99059a2c1cb81848b09b23a7c5c6832901aa21bc31086250cda2e6c329887085af093c16a8b8b092a034c27684f517262e6c78a82d688330b0c5ca8b8b17320b345838361a3965bfa16ac41917150b0e5c58b9905925c0c5cc849509ce0b0c5c380611e5e2e2412786c101522e6c1cd836106b60ca41788b8d0d021db476782d705aa2e4c5c1904d23ca5b82340c2cd0d022c1a161c2c3064e18a4894473b898a146a24ad75517222e643608495059a2c1cb80851e8d030ad476646638ede44fa319c32522dd135e16687a0892b2e4420c80d317320b345838eb32e2510661648b9887370b34583839b170e10645c8848f8c2a2e6c054971288332e643098419172a423c6fd904d09a5106627982cd160e184cb904417ae222e121ffc06101aa00a423a439b97320b0c193839b1d662e521cdc6132de20c9c12e4179830605e2196ce7d054d0c86b8b8b8c863701c483a96ba859b3814ba0425d97320b0c12e973c848741c45cb40e99732189c85940a981522e6427c80e902cb421cb6940e981d22e5a08ac42b237903a635d84eb0a3e2e2c2ef96ce815b3af458340a9973213ac07f86bb172e176428f406580ca11fc5c84065864e5cf45cc4057ad924272008c4131705003658380ad016602d400880572e0600341958eca80af002c0138017005202145c98b9909be2e4431291588023017cb85400d970a2e2cb998b85160e015c5c384d72e06003438c80650b9600448da8b9309be5c6a008d70309ae1c642e5855b001a062c056800b20fa2e0c00883c31076106471683a10e5e0adcb7e4065ae0617647fb8f710c4e31a202bc0ad016602d47a140118e3202cc26b85cb23ba156c2c78eab1075003619a8337170e46545c6400b805a0e6c5c880571706046408d800b09ae138c26f8b9b1726167c3d884b08017015c5c1801117020b34081801f004a5c0c032800b001a2e6c08a84f701aa02a45ca90871e7a03e45c28b8b160e062c8d040a9801600345cd81150d0201940088b81059a040c0748b8504060c6a006c00b0d02019402b8b8307362e440088b81059a040c00c801f004a5c0c0548b8b1e7a2e5400682af02ca2e141018481160e5c1407b84ef1d5a2e4c0c1807d1d690596005801f00ae2e0c0548b8b1e7a2e54074c39b1c1a2e42006c00b003e015c5c180a917163cf45ca839b1722090c5c386150d0201940088b81059a0034101973081530e6c5c88243170e1854005868100ca00445c082cd003e0094b74800d0406105c5c2400b80ca090c5c3839b172200445c082cd064202a41968b9b0c2a002c5c68329065e2e2c5c496e92dce3b345ca87750f6a4284b658b931be22e3a054c0d300ca090c5c3839b172200445c08103015203a40718b9517160ffc195832502ca2e6c5c487510c2a5d32196c06504862e1c0088b81059a040c19b8331171a2e24105839d1e610c860328243170e015c5c1801117020b34081859f172601f4190832d17360cdc5c6820b1e410cb619080571706167c5c9858f00ca090c5c3839b172200445c082cd0c2a002c3d78b8d0ca60cbc5c4432181a601940088b81020602a407480e3172a2e2c1ff832b064a05945cd8b890e961ef4196406584862e1c1cd8b912e06156c5cb806501d2038c3408b951716034c2ec83ff06560c942e28b9b1712185489f909f065901961cd8b9100222e045cb855b00ae2e0c00f802500ca080c5c28321082f3fb4b7a43218bb602fc0698e11039247fa032c0111702090c5c3839900ca2e340088b81172e156c16681030642105c5cd81150c665cec3c5406587362e440088b8104862e1c1ce8321082e2e6c08a846900222e0416681030f16060c1218b8710262e640328e37160d105e1908243170e015c5c1839b172200445c082cd0206007c30a84170f16204c0c196e917163cf45ca84811c722c1a20bc39b1722090c5c386150cde015c5c1802d00f601f44648b89172613bc2cf84b10cc618ea190c243170e015c5c1839b172200b4069832100f601f45c48b930662167c2588b9b0cc6185431d88c886430c845c580bf04862e1c0088b8100aa0b3408180191d8e1e2c3b78183082e2e6c1988b891d2a0abc1598ead160d105e1cd8b91059a) (ReplayFast.packedGroup 6 0xc5c175400580122e1c00380bb01720b34583800b000a2e34747825305760e8402b4005800e03fc5ca8009170e00140088b81059a2c1c0018b850316000405a80b101ae0c8c0af8b9b00ce1cac1608b1280130004189831f06322e2c5c68b8900122e0c1ee8d18801300445c0839900020c645c4800706262e2c00282cd160e000c5c2818b01ae3a9401c8b8f23962e62002c2cd160e1d6c0008005171a0c541918b8b01d22e6a001c001000e03ec5c58313062a2e1c5c68003000b00140194003800e421c1668b0701f62e2cb938001062a2e341888b89062e2e6c1898b87016200445c0800701ae030405c82cd160e002c3188dd3074250540c7855b2dfa5c3c395400180222e0400380d7059a2c1c00080b30012000c05690868013038c5c582cd160e0acc0078b868007000416680e3000e04040048b93170a01945c8801117022c1c0548b8700061cac3a48eaf1c3a41342ad86132e1220ea004c01117020b34270800c80072e140548b8700222e041668b070316038c0038101171602bc00080651722035c033800900062e3c6fd91bf0c26156c3b88e2d107502a60718b8b015e00040328b9104a6420c0548b9a801f003c00040e3800202cc0088b81000e035c1668b0701fe2e54056c0ad2e1502be000806517220e3c0578b8701c6137426c8b9b172610ccba540e380222e0400382cd160e2e5484380ff170a20d45c540af800e02b4b768b94815b01945c884dd173618c412140a9800e137484396ce80cb00445c08007059a136c2718b95210e00360068b9a801f094c00380bf055e0a9c5cc91550c4e5ce45c84005800e094c15780bb01720b34583800b074241ec15b8b8f00ca2e2a000c007017602e41668b07001600040028b87001e0abc01983a1056e2e2c129805782b201945c74033855e3a42007c01117020b34583818f001e00040028b87006600445c0800701ae0b3458380531d26000c3c5838f00f900ce005807b00f22e245c1825b00ad00161668b0700222e040c784d7000200cc002800f800e00445c08203170a421c1668b0709062e3c7068b911ef62e5a002c00f1716135c0088b81000e035c06082cd160e014c7638e9323161dbc002855b052211a4309973e806700445c0800701ae0b34583807b00f202bc5c48b8320da1dca007c0111702001c06b82cd160e03ec5c282031e8500060088b81000e035c06082cd160e014c5c6820b00022e2c07f80fb172a2e140c580ad170e0e740548b98800300cc1668b0700020acc0718253170d000600380d7059a2c1c029801117022e3410580011d8e1dbc75b87ad0e5600cc0608009171e02b45c3839d102605940ad8613001e120489d8b910ab63dba056c03300fb094c00380bf2e860a92004c2cd160e00e4056400180662e340088b81000e02ec1668b07001601ec03e800100122e245c9825525422e3c07180ad0e561d240c78fdc82cb0e7414740e3800e02fc1668b07055e0acc1528b86815b001c06b82cd160e002cb81848300ce421c20b4033971a001c05d800b00662e1c071807b00fa2e245c9825b015a4a845c740ad800e0b3458380ad171603fc2418b94815b001c05690872e39056e0038b95210e03fcb9740e380222e0410582cd160e0e3c071871f17150566129907a815302a4763878b0ede003c2418295171e120430985c7172102a600380ff172a0b34583807b06c22e22019c01105160eba008c007002203fc5ca8033059a2c1c5cb85712e4d00460198011059a2c1c003848102c900ce0059703030205645c580332e4a2e1a019c0a917220b34583848f02b22e2c18982cd160e0acc0548b9100165c0c0c0817b033e060c1c7800701ae11fc1499679171e120475780af1732421c3958033170905660548b912e2a001a071d753000d02a60059703000e03041668b07172e10647ca80a922c60402054c00b2e0605ec0c18181000e035c06080bb059a2c1c07f876b171637bcb0d8837062a17dc1908b8680235b345c8400780222e541668b072dfe001c5c8842b000e2e441c980070ef1004605480071722139c03082cd160e09741618b870566038cb818179040a41fc5c480110c2637ec5c7803902b61efc396876f00ce056474a415b800e2e4427380110c2611d4212961b037e2e4c5cd970300c205e4102907f1712194c0ad849109663dfc2bc85dd176100460df8b931736001c5c884e72e0601840bc820520fe2e2432982c3170e093c0ad825d06260b3458382b300163b343b687751d9e1ef43d182d90cfa0f0c357851b0966124c2c781bd002105e60df8b9300fa001c5c884e702b6018412e82c3170e0c4c1668b070566038cb8182d5230605e43ab42d584ba0b0c5c3831301c606fc5c9807d059a2c1c029815b000e2e4415997030c2637ecb0d8b8f172e00e42b88e931702060c0c58ed9170905e60ad825d05862e1c18982cd160e0acc071805300165c0c7538813000a0e3c1ce8e9302f22e02102cb8d09ce5c0c105820517022e147c585791c16177473f85ca837f001c5c89661172d056e5cb97371736001c5c8856d2dba4242056c2cd09062c1a003c00b2e06001c05980ad037e156c0bd819f0301001e0059703172e001c1c7815b170215bc0c0415b800e0b0c1cf4159871e002cb81818302b258ba003c39b2daa2e541668b0704ba0b0c5c383130566))))) (q (q (q (ReplayFast.packedGroup 6 0x1b343698e211df655ca86ec3f50e0a20e47338edb0db655ca860d34712a542de509893f1372424e1159092a1575604ab950a19a4620c469f48299efa20a284fc3f12c05427610591cca12f58643f786f5088613f4a7485d703ca445a849c6f72101423e61c95b118f9421eb538e5303a5420e96e8716a0fb49f44ee5075926a0ef44725073931641c61dd89d4a0db3d5c8ad807509a941665408a83264a2a1a818c50f0d9524f6a5789b8824f40c449e812711b940c6094812311f9408685383aca033404c90383aea02357dcb004ee3a08214cc79e857b02163b8a7fcc3ad075656a44e04fef8a6654fc7f6c57f21ce45ec7c04fdd950a08ac4b14dc79b8e0ab419a88d08a931524636cc6d15453f661dd89769f830f9ca514fbd9db63ed24fac5ef208641424f0c9e113e9079e0f38fff1f6b0fd4adc4fad923e0ef44ea4fa9823207627d0d46f0e0627fa7cfc48d27153e2e294937321f13e06099814100613dfe0b491c281b7080406d41f78c7a07da7b5c63d216d3d8e24e96869dcf1bac7734e6d9cda39fa3b7c3a70edd3d3e02196d6800f03fc0034e31833638c27a5c5f52c813d0e12c95f89e7b15fcb1d4f318652525a0e0c1df03811cb6387948083eb07d439642158a5658d20edc21503b53cb60798fee9e430dc49fd4f1580b655d2415c6f510553bfe1bd94f09deb0954abb4ee78a724f5a40ac6f7102939b68b8944499230de49b1403798a600dc6484d21885610d42ab4037806e348227ac6650cd613d48f8425d8b3e0972118c04d1cd9036e06d82309dcb0c9c84a4ee38296053c027905282c3081c0b04ee18b3e386a5b9c3310cc23fe2127cb73049e364276cc6ed0e553b4e0a2813523813b3e3be8e7e9d9b0f4c77f4ecb8e163d8a762c14321cd3af62e88e830b25370ea1b8dc29d67179495c926b25c13ac62d081f309a13abe2298f0f0c221bac2f98557201e4a52755d05926dd3a9e28185d69d4b19d45964e9f8a46489c8224e978dea408a74ac6f521813a4eb038f9f0aa53a461fe8e669cbf160c72f4e8b87520eac71dd26726a138e60dd94709c573874266481f8836207a16ac6f505a9383610b81d69c171bcc2f292d69c13012c7b04e03a4d6180a6eed02127b1374e205871a99ef114c9a54ce38df614942ae87dd24e132660788496992f179430b4c118132125a127c24f1b4d2ec6296933d1ee92e6e1a286751d16494a5ccc6ef06ee0de40e991ba835f178474281ae94f3116c230804b09a1259653c81bb12c92e5e4ee8b95876627f25c9cb93152a19ec54c4b938ce619d45494b91952e2a743388a9a971f12840eb4b8d8b7603525c5c08b1bba0bea5c4c6951fcd2e1e1d4965d07590bbe2fa85f905dd2e16250964f0a760534027804722412e0e339925521112e06335866506621aaa596d0fd0d652caeb3886ca80f701ec7714b13809e5a32583c43f1286114c844895a95470da41c349c187560eb4199832c928b0ccc1564933837608941f88e751ffe580a32ac48d0fca195247dc1bb2c0523d634295c090e30dc4a54486f86ee4092422c16f1d120c84a66959686c30fbc1b048438e0a51aa420c82f1cce1ff48084837888e40fa41ac5e30dae43d4333481381521bac81447eb87ea1c523e0c1fd07ca50f23dfcf530cd51ed60c58b0e8f6715bcaff46e98bca1bfc37447b18a5a1284b2785568f5f1c1c90640658bde02a4890825500920c0c03247ad8dfe1f5c4018cf68f53212c3d1c7970fc251441e442eb89de0baa3d0cb9f19311e567e884728f13006c015814c8efb0ccc7d5477b817e4bf23bcc04f1f351dd607780a48ee7012c7cd47719da642223b7c21b0666103a3b6c4e509511dae1088247017e103a3adc2d327591d5e0a185530a5e14c4a2747558cae43741e3474f86e2564ca2c474ba03239d23a2c10d03a91cee02392c88e5b03bc02380a08e573f4423b471f8a7614e46f64693853a39ec0b786ef0dda15ec23783212a211a06a5089fe8cff42ac2ca467d87e237243ca84228c3b00bc17382ed066246ca276c4a11f75139e2fe80a889af00ac00c8282892b010c0394493a84a1812247c5c308d7087c73f44258d0a1c6a20cc52b0a5e03b220bc34f0d250e7e0b6837724a10e6e3448fa0872711542ab436185a20f1a1a4c371204a0f842d784148643013402181b2863f0f8420a431986e239ea189c3710bda52a2175c42d09610b661a291510f521ad216bc4ff21bd0b560929022859b00b400e814a85870b0c4a2812313810b0e092812712650b064d889a90a02267a14ac08500be0cd496a4293810a13bc8494291852230440ca8b2a852306240c78b1c851f155c2c4425d8432507a12dc4690c39093e5b9848316ed090e5528aa724bd08162f295d8837f16c4b3b80d482b3017c0ac41bd8e661e2441984ff0691067e07f8e0882f32cb4a9441658a56591a0afc08b2061056e33886b281d319bc46840e38b16154a059c7f921d502be16f866a815b00c42fe82e501531284335407d844a0d146718ce90ca63362032c09f017e03cc72282e880af00c46e6945680731334269803381e6027a008c6f5192d003e37683a8801b19c42f5950880170cdc84b400991ea0fdc47d400786561afc1af40058d461aac278866a8007126c7f3400180020e3c004807d170d000616680030002001c0028b8b0202) (q (ReplayFast.packedGroup 6 0xd2c67240b58a4e078410087350076408a033c0350b020fac1f383e30a5643bc7e5813300ce01740b78ac12b6a08c2033c5811f96177487791c70b5e04cc2d6852b0306156c0da8e85055e019c6388cbb0406044c6fd8613016a32f484e8399198e03847c641139e7a104406dc41d198d019e2c08fcb21de16b42ee81b51d0a3cb42d781330a56060c0338bc9174a036c79e8411021310745f640db855e156c6fd8613016a2f4c84e8f8f01c22fb2033c5811f963a1415790ef00b617742d781330b5a14ac0c185cf0ab65a3c6fd8613016a036c03383af0d26039e062841481b705843a88eb71d3a1da406d8cd72c523e3c67880e1861e105205ace7d214e0a741c040678822324c20e8c7a80a703648634035816e156c1f583e707c60bc475182290e1e039c10a90ef1f96052c8c282cd00560094081810b021e04340298ac318e202d46f98f2d1bea2cd45db8cbb0316038401a883b1c5a1cbc03390dd1f9102d602a8fcb042a14ac2f08cd10b5e16ac3bd91151fe6105484a80d701ea2edc6638cc3166a0c54105803511e6333c8a784b30e7e471426d8cd5199618ac23a405381ce43bc1f583e7042a052c087810b1d46014c05a852b224e18842bd40b58b5643bc10a814b02163f2c2e3968e80a70fac17883e7016e3a8c48480e721de4614084877b04521c3c10a814b021637d42d585af1fe60f8c20a81bd00560b34012911501ea42540878fcb0a56173c5958053016a36d47d7914f0966044c23a963d1b1a36dc6b98c0316fe36ec18a80352389044e1f1912705de479205ac1270af5014e06b870f0ab6122c02982331f4a197c89340539806014c05a8b57022612dc41987390f92141c33c8dba8227362418a8d6c80a706f408984d900a506f610482071925014e6518b7b1b72081c2708052824f18ac355411396fe014e03c8053006a3b1c4798eb7194636241fb9148821343bc10a814b021e042c08180251f9614ac2ad85e10b5e37c46f98f2d021237eca4c862b0bda3c7c2598dd5061e044c63d8d03167e2f2402a82071376441a089c07903c208045d28bfb180a2c3c3da84e101c23ad2084d0ef042a052c085968e81cf08a438789091d4602dc1f583e707c6053c2d785ab03ae039c02e857902123184446805907c60fac0eb8c2500ba0bc43bd85dd048238647f9841518ce035c07d8b1f2172000426d8c49006a082418a88f30e7e2404632410987c60fac0eb83e7029e1c3c084877b1fe6165c20a90b882130f8c1f383eb03ae053c44640e787c602dc1f585af03ae0f9c0a782290e1e2424751855b02261044a76841520260ca41c78241061e0cdc2f08c21098e19a407381270da606ec0ef82c3121e336c68786531a05039e61b8c25182631246358c6500f2080408480e709c23b72089c3e3016e0fac2d781d70b560f9c0a782290e1e2424751855b05e2223c2f0824101ae03d407780fb2172165c6128c131892319c58f800102260c5461d839d056645243a481bc8b2f0fd4093c597024e23ba089cc25182631246338b1f0002082402a8315006a23cc6328901238a1cfc4198c6b09b61cdc6308eb7277610cc0894901896612ec8a78c5a91e712dc479488f87c602dc1f581d707ce053c6fa888d861a3082369ccbb18e2333c6618cd5030a4be22cbc123024a26da114c59712123a8c05b855b07d60f9c1f185af0b5a075c44685e11202223c1128913037608a47e5814f0da63092114c2291be63cb459a8c21176e00d4027814b0206042c638883b1c5a1cbc1dd8066911f2404751888d07c602dc1f585af03ae16b42cb8909111e32ea480c3e30b5a24042cb49bb89be138467f91331a1d223605b83e30b5a0fac2d7859712123a8c12080fb111a24061de890091e7136439f488d8b5e16b43bd841503ae2234663888f837650b2446d42d0376222e20d8cc28b2f242475180b70ab60fac1f383e30b5e16b42d581d7139e223c47989bb111a222c112875f0376272465d821521de1dec2ee82410296047c7199095082a334406b8103126639d46388cc3198e1d7418a83f30fbe3b7426c85969d470fac1f390751d560f9c2be80b707d60f8c75183bd0382241c48888ff21d20da40dd87cb1db655ca755c57d016e0f9c1f189091d463aac2d68927144e553c53d4eab877a241a751c9c713722734aa788f092130fac1f3907490c706ec2ca40b78b4602da0e0c1c12cea049409189c68383241c472812911e102de1f183eb0b6e0f9c05b81c12432259c5438a270db708ac77d46d3824624220e0c0b70b6e0f9c93c83e307ce0fac3698ef9016e16dc2bf91790382512a05bc6d3016d08be4dc83bd11fd07067718579208214cc2a8804f085a54fca6695710b7216dc09991c11ff102de05b87050a663be41f183eb07ce42dc1fa822f0db6154421681c10fea399c7f787ef0dfa1be4431936f13e232445404863927632444af46db87ea08bc2bf81c0845f1b3437b8e2113a23aac49a41c18e0a0704111d45d13a107063fa87ef21024dbc9a340b787ce0f8c1f5858f24321c1441c8edb216e43741fa93dd1cce1b6436d83c7063a02dc52389d12576254a05bc0790fea1fbc840936f2be2088c1178863129202dc8118ea303811b4e1f583e30b6e0f9c3698967150e277c513822b0dee3bee38590808da70f8c1f581b907ce1c1485b83f521ba) (ReplayFast.packedGroup 6 0x20b43e785792652256a2bcc3eb006a058c07545499d06437a0b1c271254500d601a80b701d600441f18163142629b40dd83bd259e24648578a47277a04a42a487990f3a1f3c3b187e70a8e40147fa843f0972021c24584d3146515260dd95b9083a39d49f6875c87e71f4c8744163816e03ac1f9931d016e0f8c1f98a0f01d6058c094854887e708ac1f987cd21510fce0b180eb03cf04a48744163845602dc07586f707ce0f8c3b481e7148a281c38481bb077a4ac40b18f7d2b710e0637c8e2082c70f8c1f580b7120e15e40b7838f140e229c45282af0ab60fbc20d83f329e652b452c82990b821c6c27b80d501ae0d440358caf18de2ccc0778163175638b487041e78ed20fac05b80eb00220f9c1f187a30f6a0ef40f381bb2855079e295822b0702047c0f383b313fe23e42bf81330aa2076433c857b1d5232ea3dac7a3045600d41f580b701d600441f190af048a141c1de8911124206ec3da852b023e155c21f902b01d6156c1838271195e4cfc20d85e50c06440cadc47b58376216442d822b2986079c3ae89271db656e41f7841b0b821c6c65784f706a20d2c06a47a381d600441f383e3076608bc85789e48ed300441f38fc1227242bc95447498a0e043a39cc2270ebd1b4e0dd909e8b2b1bcc95940eb816e0f9c1f583e3126a27344dc81bb01d60f9c1f58035126a06f44e840eb8fc2165436892b280230f9c1f180eb13721b4c05b89cd037600d44e883eb00221e8c0dec7ef26dd00464dc89cd03761c244e8822b111222141f883f5136a277c2e081d70022271c3978245157e4202091c5270e16408a075c3e301d652bc1f180eb1136226409183e70e5e08ba075c123016e03ac45888af077a4aac397891081d71b4c01a80eb024606f445a88b7076627c4397945c824703ac01a80b70da60f9c1f1876902461ce45368a47277a4b3c95781bb04e20a7453e94ad07de1d220dec22b0e1606f23b4c22f077a244448c89070ea3530c293875d0fbe218a3a4c4472b7240742a3473982460eec07580b70e7229144c1854984e229bc22385488e731b4c11581230e1603ac0dec6f70e95048e1dd80b707c6283c503897704e2508450b40eb8dee0fac05b86d307ce0f8c08f8129024603ac0e081bd06d21c2c1f38381294605bc14e83af07de3f12091c6d3006a047c09481230e7208ac37b83eb016e184c1f383e305e214ac8738245122223fc384836903764e841dd91390a0e09c414e8301123e32ac65688310bce4d3a39cca4721ce246239ac503251d1b4e05b83eb129a0f9c1f586d3126a0eec384886710ca41d4496872f04e22524846895a8e5f14ac64886208da70f9c1f5893507d64ab233cc42b0b7e11d2315c5010d71188629590e70afe3cf47c0824b8856154200fc015003e016c02e824b035a06d42bf81528b8f1904736459781ea3e722bccfa903ae085c81245078432075a270d4cd006217f489344d9802e58421b0c6950e360d848f244c78bde1bc2219c50324210e069d090e725610c560dd8828861f2964094896685871fa43f3879f10a242aa159c3f1007d08a620a83292539080619b8414837b06ec5228129139905866588866822b19cc86f4113805a00740a9410f8dda1bac0ba811c81cb54ac8c0408d8d323f9a01fc1bb0a4e44bcb01403587c600d42c085af0b5a0234072803e821337f482e857a81cb05bc02f8061019615ec20a86ef279900fe07280350b5e160401f85e10b5a16ac11f808d07c602dc1f581d7021e04240b781b3022604542bd8127a08a0ccc8f14115818a05bc1c783e3016e0fac0eb8183022a0074219843709ea01c480c82af05320b2c6968cd319523d6c6a9411582de0c8405a411382de08fc2c0841501aa4114a56808300523cd4b8394c6821f05bc11f8581042a3f2c8bd8f3d085602d420a80d5295a020c7f594c681cb00d4046816f0b0200fc2f0823f0b5616b42d783e301ca522408482151f963cf421580b51136035205ac0c5299a02d2084c3e307d60f9c0848415066639ec1bd919c821305bc1f583e72b5652e48ce40e5806a023405b83e30b0200fc2d685e10b560fac2d781d707ce43bc07280eb927e26e40948a0681cb05bc0c1855b184a304c6338079040e058475b80e51e621054624830f066e03ac58484dd18d503960b78c1300aa31540728b1f00b652b420d8c4911363b92072c0e50902120c7888c6118b631ac08a8c68811b02dc1f583e707c650ac046893d03764b4206dc3b31269023601a858107c616bc83c80b707d6075c6638307111500fe1f180b707d600d42d781d7007e02345b885810b5a32ec77e80da811b00d42c085af007e0f8c05b83eb03ae330c2108b711975019e132826f006100fe01a85810b5e16b42ee808d024e00fc033842117c5019e1f18efd021100fe01a858100ce17742d585ad0b5e0fac1f383e300fe0c2c079811300b600fc06a810f2d6606c40b781bc821f00b40b581b1021e02d40dec41119c9049e1868bc8822706d40db816b2d6502362ee85ab0b5a16bc03380350b02173c04640e19c825ac2046c3eb07ce02340d881b500b6010407c8153004a00b408780d5016a0f8c20883e701c24aa205ace9b2d7d02361f39219016e0f8c508818305e205bc2088ac125624aa4a158527016a02340f19022811b0abc02e82f1011a2cfc07c80d501c3))) (q (q (ReplayFast.packedGroup 6 0x784662457b8af646043778c9499530d041a389b099471bcc37a8a4c994337342ab4c95a7ea356263dc9ed076e2602638cc7d192a107c6444c6f9f021552635c1d70239319e1b883aa98cb00b48d24c5b8de230ee29d8539006130964f983b71315304e4fe83f1144530161f8893e97f724b41db893a9743010c14285ed2be92e7e21c95928f432e7c3d08ba1097632825e9c71b0b992ef612991d71e6e0f9c1424bb793260d144b4406d8336042c036817a822304448ce4bab842617825d2c5ef011a2e025c8c54d1c252dee2f586711f112d5e384925a966b02bc2788ffc966727445518a12963f01ac584c23f02012c1e28a86c8958724941de89dc957f1c143858a26939f11a459849c98b164d0a4ddc5fd05ba199a4dbc18f03122c5a489cc0b032a2c92487c41d07de106c5de92049213463c1ef49019bc60a241d448f389e256fa477c1d1111f14ec08e431b858a5c1c314802f063602fc153488d810647ca1edc5fb0bfa3e02084c1092bb605bc2fd91450cce0f6c926488ba0163912441cda11a8e194c6cc42a580e202fc15248638732325241dc05b00825962419c6c9106303e4a65412b825e07f2083c5fb094e19b206ec03b01ba0bcc08381e302551fa67bc871a8f6f5a9c7d480c91ec653623d1cb9317211e3628786cb09a203c41b0471da29a471c2a946558dda18d21b0c4d1235e13320b1c5290376195206dc6bd11a102deb2185c48167390c3db848480c71eb43f685d0806b0fac01a89490022252c29283e3127e1c2c85f83eb006a25241f38935088e058c4ad403587d6036c01a83e700c615442c1907480c70fac03189630166250c1f3893507c624fc1b4870b0dee00444a585230a5a14bc05b827112b60d8438e895f0dfe20a42f28ea086c3250c4a6870b0dee25841b088388e3b560cb1582ff2a85018e1f5806312b61abc06d80b3128600444a5844509fe1c744af864508d23674b0d8d928e3b0fac031895b0166250c27f871d0d6619bc22283e3127e1c2c1f389350dee1e8c3018f7d0f191e8e38589350dee388a3c6c3e307d624fc1f389350bce1e8c4b0896723ca0fd4ae8471d87d60f8c49f870b07ce24d437b90c281b70fac1f3893501b64a8a1b0c7df21f1036e1f583e3127e1c2c1f389350dee20e41f5801112961e3429487e907ce24d41f1893f06d21c2c37b8edb01b6178c2fa871d0dfe257a06dc3eb01661e342c7960d01b624ec008894b0a521fa41f3893507c624fc1b4870b10ca219c33582d105ba0f1c1fa896706c2257c41886ff1746256a418c45108b2530206dc3eb07ce036a3c6c3e707d600d44a6878d221a41d2414c5e522451e361f5894d006a0f8c49f83e7126a00444a5811f106220a43c68aa290630fd42d38966905337442d3871512cd1fa61f5896107c61fa4016852f085a580441447e987d625843f48829929a0fac059894307ce00444a58529126a1bdc6f547e9816609c499e845e816700d41f5886510ce0f9c49a801112960ecc1dd9075127624b42c180b30dfe1bec4af8967053a16c44148455089a53341d4840d081603546ea966c816700d41f383eb20ea160c49a83bb125a0ecc49d806312b62194433801112961fa405989611062257c414844d0c8a11dc9fe4831853a17d477f88310aa214bc0334831889a019a059c3eb006a018c4ad83e720ea24d41dd892d0b061fa44b183b3127612cc1f1893f06d21c2c37b886510ce00444a585e701660a744148455089a2c1ca6687f7075a1c742918f7e90531544297853100cd02ce2f3895f01662014a3a47e987d62194433801112960d4c28786cb0d921784320866f046e08fc4af839b201211a44b08967192e1ed6ae393248ed312847f345798f2a18ea01ac063006902de1f583e7259900d61f583e7126a4a8c1f583e7126a0f8c49f870b0dee1c341f5895b0ed20f9c49a83e3127e0da438586f70022252c3cf803512c602dc1a9895f0dfe179423487c9129a14b43f483bd2b72239496881b90af240a421f89610f6a42223f4c95f12b624fc1f783f512ce1c6c212866f12c216f464b9087100a1684406967e8f9314a47a047b588d21bfc3fb87ff10061eec64b92ef1b7900d61f583e3127e254c1f389350dee1c2c01a92588f470f9c1f5893507c624fc1b485e706c225823b4c03507d6254c1f3893507c624fc38586f71286018c4ad87f50fde0eec49687691106258a3b4c3eb0022252c1f1893f07ce24d437b870b0fea212c3f5896710ce1da42e3895e8ed30fac1f1893f0cf31c2c705448786f63ce201ac3eb12a60f9c49a83e30dee00d405b8963127e1c2c075c5031dd102de1f583e7126a4a8c1f5895310ce0f8c49f8011129619041a98e6d0d96259c27c86fb07ea3b7a031c3eb07ce058c49a403587d60f9c49a83e3127e0da438586f70022252c4af83b30776107449d892d006a25342948f410bca02da01ac3eb0022252c2348953045a239411083e7126a1bdc432886707c624fc29680eb006a256c2bc843f25c6258425090292c9e06e47f081ad2b72018c3cc87b9090d15e6296886510ce414c2ab9463033a0de414b83ac806b00441f1803481d70fac1f1893f0e16250c70580b784e2256a01ac45304d6518a008c3eb07ce00440758035016e25241d99075215e24ea05bc3e307d600d449f870b016e253407586f70a4e) (ReplayFast.packedGroup 6 0x323242cd16b003d008600f916b00421d7644883b910b1008602e805b03660e3400fc8850042017402f9239075e0fbc02d83bd10b206cc0da811f044221e48b6801f113208ec2d38865115e39d40dd968b0eb921e602e805f10f248e2010c05d00be48e40108879a6025222010c885077a216400f8583114a00848b688990b4e22bc63690e88043017402d811f025206b411d8864803f45b444c83bd10b2017c02e83ad06ca0ebc1f795af2502032c010889f003e1c641f582e710f2199c7cb88cc80c3018402f805d10c50e661cc8d1c90c7347c647483d80be017402d8b4507322c9241dc0cd01763d323d0c05f00ba218c691478b8bea1a5431d47678de6496a39fc1bb275d1ac604584fd088a130a25dc4bb16fa56dc6d4462f8f46363a26ec6ed0dde18dca04969c89b71994335833104c112ee8c48b7516f112de3848e24867b142c28996a88637114c59e431789164cd215ec1d107d90a9607a81ab2d561562142cd8f1b0e194c69f4231a9321534118420b880a1092101c20303c6078461a42038002077c5e3410599f633240ef8c5c81231e1cac74055adb207f201dc05b0086094c15e8071054a02e405f80c12dee00ec18d862f020a10aca668c9508e500ee1298043057a0a9403880bf2dee0154313862d007602441f0804300e2016c05c837118b6319c3788dcd01f2030479194ed2c9604148958fce820b010c04740b19b3e36ac23e8db68123016c0218253057a01c402a80b9054a02fcb7b862d00760dc464a8c5b0c4e5c8c047c61122cd01de4878bac8077016c0218253057a0a9403880b9017e5bdc02a862d050a189c5d0807704fe0f8c01d407788a2530201dc253057a3c8c021807101f202fcb7b805504fe189c5d0805b054a125405c862d00ee0bc41c78597011e00ec6008ca51fd2342201dc04304fe0bc403880d7017a02fc2cb8f23016231f45e5803b020a024439b8eb7228e3d946794105896612dcaf58d048163010c13f82f11c0a3c8c1c780b11fd210845f240b188423222047c2bd1c0a010c03880bf2dee015431384950b2e023c0d48c390842312a047c05b0086094c15e82a5092a01c405c80bf2dee01543168627174201dc2cb81b11076343478c841d0742363203bc3a502de316cb914055857a1254702859709b601540d48d69084233fa02ac76709b60c5c02182bd1e46094c15284951c0a01c405f96f7177a46dc0588183071e03e406b859722ce4d2c02a8bc317f22f7c00082032bf61ac408288d30f1501563b384db062e02c415e804300e202fcb7b849504a60a945de862303060e3c06b859700ee01546188d01020a13743c58207041632d43d08cec80ab1d9c26d831700aa010c15e8f2304a60a9424a8e0500e202fcb7b8bbd236e02c40c1838f01ae080c0478c6318b2311426e84bb007a1cfc17882f3067a30fa047c20300ee0414047878b09ba32f23b3c4db062e0af40218071092a094c152838f01f238142cb8f231ace2fcc6d38cfd0352317c7f482f105e60cf46a644db857a010c03880bf2dee2ef479185971c0a03e48db84db0ece2f842108bc68ecf0af40218071017e5bdc24a8253054a2ef42cb8e0501ae03e41c78623016246dc18b84db0ece060c03b883d186a342c08284e30f16081c66787a1197120f603b82bd092a060c1298043054a0e3c03880f901ae381410184211ae2311c27196b88ecf06a43a9cd6d0842341a26dc47d09b6094c15e8f2300860a9424a85971c0a01c406b80b1062e1d4c2108bc089b7094c15e8f2300860a9424a85971c0a01c406b80bf2dee02c418b875309b62ef43118183071e01dc23e87670352108461781050f16081c1058cb319d61e86b2f83d322991d9e2108cf88ea71d4c0d4847d1ac11d4e0c1838f0ea611f45ee475389b601dc23e8cdf1886080cb5c431780860af403880bf2dee094c5de80f91c0a1d4c18b8767190e459c307847d19051d9e02182bd00e202fcb7b8253177a1d4c18b80f922ce183c3b38ca708fa32723b3c043057a01c418b80f90b2e1d9c2108c788ecf1d4c15e804300e202fcb7b8253177a459c30783170b2e1ac43b3847d18ea1074646476780b6010c15e8071017e5bdc05c8253054a2ef48b3860f26960c5c31180f901823c8c1d0965f18b6135482e87a114791d4e70282bd092a1d4c64281a31ad11d4e15e8597062e108463b4317857a125470285972c42068c67240b1987a02c418b833d9e0e0f846f143179c0a0af424a8c7f1902068c62040b180b6010c12982bd00e202fcb7b849501720a945de8623187a3c1c1b88c5b07d23d3c307818301f202f470285971e46055c633965f10e237346e7883d01620c7418b8cbf17aa34cc66c8d3103c21d4c06f40b18162060c1c78f2317b631040d485850b9e0cf45f38d7119d2359462684bb0ecd31066ba83111aa920f615e804304a620f261ec30105e20af4021849504a60a941c78e050b2e3c8c5ed8c7f1902068c68784211ae92f6e5ed831d062e33645ea8d351fd206a461e4bdb99160c446aa8bdb19ba06a47f48c40991735d45f38ce903523fa46264c819c0a31fc6408311191531fe7028323063a0c5c63f96211a5d333e101820b19dd01e603c8ebe9997166c277905c997b365425d8bf88e8b02046eb8c5b0e8932ee0dd943a863f030c18f4caf8ce64dea656cce717ca)) (q (ReplayFast.packedGroup 6 0x32943614ee582923b927a7cf4d0aa615442268d949e9b14bc6468d9508aa15622fbc5f90bed3d062e582190b41363e3758d8f0aa517de37585f71b2a154a63fc37723d231fc9a84773899a1dcc2684c99993240c279ac23703693cbe10a8f2e9e6358cc2a94f2f88be3f2a2bbc6eb0aee18da795ce7b1ada52b4980865500d21a2c3479497009a06b2790c6350c7217dc7c34057827a015a75fc52d1d7d3c7e79b8eb6821b04340ec446788ce055c2b24f118e0a4202783cefd059d3be611f800a9dcb04dc01842d58a4a0b52771c29d1dba09cc3a74edd86f65252769c1c9111d3b1e350869f01a93afe99e8f689d7737547004a8d8e0a1c1c5464a158e0e285275cc16900613ade77f95229043149409495c90a8914d629a8d708f530ff441081bb0f511d5e2c187569d6b15f47e54eaf894e1992755c2d324393aa60a1910c9d470b4441a4ea18d2e1a6406a459985a6166274ec377043a08649a883b09d3708ac121c08b04853a0e3798f5c9cfb57dc6504df59bea39fa17cc5e70f321e6c3fd87851022180c17c84b90cb52f6e45f8bdb0c9130fe34285f5187e58aa72dc2d324651f960dd85290fc9166624685290376396c2cc4e759ef618e2247c4f30f2902de24780b6982316c46084c6b82d231aa734c58b2081397634286c28fcb1f948714e59891616825fcc42517f22292720c6950bea30fc5c44e33ac3e1c6a716c5591c2f10fc7124e1584e6099c703cc8d0aa5380e08e8dfb872600c26fac21f272a103a6f6c345195937a605f8fd69baf0d2c1a880d49bab02fc7034dcd831e0624590461f8c4e187cb2b4db9a336091a6d0c5bf01a936669d3871a904f102ca7e4057a01e015a2bcc6951bc91066375841889971bac3778578806f209c72f813d0b0608ec2ac85e10096132c8a68036846303c40524015802a08c2650c0151941223600a888c8af700542bd4745802a1d1262dc01518b530ee00a8c3a992b005464a4c6f802a31ba1edc01507b5188600a86208e5f005439744e1802a13823f4c0150fd1019e00a80669b2b00547c040b5802a02d26c9c0151efd13d600a84f4908b00544224d8f802a3b4a5ccc01517312cae00a8b2a9b1300547574d87802a4bc23dfc0150f7d1d5e00a875686270054189471f802a1c7a149c015052535d600a91c09ae30054a2d4693802a1a4a6b6c0152bd1359e00a950e8e9f00543a741bf802a06fa1cdc0150735359600a8eba9ac3005483d4d59802a4a82005c0150015015e00a80569aab0054b5f4d4d802a5b12699c0152a2134c600a900c9a5b00549224d27802a538268fc0152c1d347600a95fc9a1f00549974d0b802a3ae2684c015201108e600a82389a0f0054aa24d05802a3c8267ec0152a4d33be00a957090e300544384ced802a52d2674c01529b1337e00a8dd499bb0054a664cdb802a513a66bc0152745335600a8f2e99a3005483f4ccf802a426265ec0151e5532d600a8ff2996700547fb4ca7802a3852652c0151f4d327600a8e16991f00546f640d5802a0352018c0150061323600a8dcc85bf0b7c4524c8b901a2012644c2c90d91321e2fd93f497c32f843354c7f9f320eaa5c6c377080a4092276c0150d0a43342768c7f190a16f416d8f2b1cba2e32642c685094213b41318c83865e1092640d1df26c2029263fc01501a603040688b8c98fb13e46e54c7986de179c169875498ef0b4c8cc4c7589422e22636c5d50842412a631c3710f29317e87d860298b30fbc2124c11802a43b428785b31e561b243428c1120113136ab386c4988f1bb41b984251c965732622c361188a027a077c50f0bc2125c0778f6106c2311600e8e1a82a317d40a84c43a03a580a620c839107e4c8c3ef87f3087e3af261fce1d02a1024604890ea987b400ca3c4c3994f2133261ad065068202460488800980300542d88ff724dd2fe6197826319965822373c6e71f2d22967dd88a52b992f6e73f868b0bea58ac5ed8dfd19961904b2f4bf3802a1a1436188bf219a3e9c2124be7a35a39642c94be199961bc25eec02b28312f6eb258dfd17112f562fa86950cd92f2e2f292a697830f6481440ad889a1154056433d802a40a40e784a12c5a3914289833d07360b8c33443dd802a40a40e884a107ba1efc3348e150a262ef604984d0974311649724047814e442c023855696fb2dd41ee902896eb128405486690bea3dc25a0c01507ca5a0c2f78b4100c92d1640d93e6968302a422b82e507aa316a056c01508be40a40e880ac967b1bc4589c0151ea5234e2bf9040919b1a54ae248c79cd24dba45ac01504ce513c2fd8c5a915f306c40d48ab8d3a1c6a452c5fb2bb5227e16880e891331b9432b48918e1237a2442c44d0aa121e6150863490e7042c0bd4865a9de05ea42cc47f1a4d20f62f5947490772cbc0cb8c7c8f434424832475d831e06345a043998a4a3a5a066c2750c89032e32586108193149c16a40bb88fe33f2030c2d32511017e22385e51c0648b202ec67127cd016e2c784a8806f42940fe40238ce2276a010c7091059007e2f290d8802b21643ae8021003e033406580c90176008c00a8891076e21cc1f0840f11320fc4030883d08fe12043d08399006e11a4455857f0b02118445a864307d245fc28f824719dd00de02f805d00b6008c46386410c7e2c4c0d6883b006d0e6602f805d0732) (ReplayFast.packedGroup 6 0xc52336d0910cd94fae6df8a3d14ae521c54253d7a392345a9e6c6f5171500160028666a7973874312901a9a530cc41734d178cce19a40428b129a27013c2304b5588b6093a5a1c2b1056a2d5215bcb43056e344a5a7cb4f05620ad45b04b4f969e0adc68b4b47a12210f241dca55088628ea3aec75d1075216642c8b46807f258452a8a1f007e29ca692cd9f16fe3e0c241961b1b6d2d963298dba829b00b400e814c96bb120c6f78db6969b1bd4a194b499fa2389c3ca4b47969a2d1c23e8b4896ab2d745b2865316a9346e15a885990b2120c2408d2490b321646944d139a26346c68a4b4b96b211f45ad4b4396862d2a64fc48308fe327a9dec291277706540c79604a68f140c9a353af930211a44c74daf9b5e368c3298d50a74f24344938fa1274719cc59653958c46597a947c5030de64a3a9c9c6ed087905760ae89f2a6f725ec2468982a6d70b4c800480390061f2a4d0ca0505a6268292cc949120e291c1138acb24b14d8616989a2a69f256c50b89f3007e29ba9a3d3eb0d714cfe27984731ec61712997c70b1d2d4c46223940f24594c3e27f92fd888602ca97ccd8726094bc66988cdd224d4bbe70d962ca5d35a94229958525220124650826b013e030407984b11c8d3b0e287962d17563b0a7a8d0270a1e4b845d58f50a5c716cc876913f037d30f63fc880d187a4222970c50f092d4b762969245085a168296bc3771ec6337296ad0771aea34ca790c29d0d16190479052d1868a4b2628192bb8e16412a95cc41b0d694aae19a871aa54f06ecab952a18682024294ec11f1d2d4a562f6863f0c214a2620d958e944b5a940a18a24a50309ec6504fcb8afe3f2a622c581204e143c2d1823f188a125a937c58124dd49060dd9240a4e309f4650526f8476409a935cd870d913d36b52826b1e9a591a92fc67322014946787912ea22f160c2ac9251054a445a92ac64320fe1e34979903109e2361c2d484b0a4a3160c2a981b7036614c411b8180944b114c8eb8a250aad326664c8c9ca49b41fc64752458a5a546a91cc43f2ca948ce227951ea44f17b489349bd89fa26f2528c45119d128a6528882914514876281815a9463140c5184da18b8236828c1c4691aa136266c49182a03317b480c520f8dee4f5274ec4031d39483637b959e9823169c60852078df65a7a43cc5f910f1481628784d4972310bc5c851f38e0e276a0fbc1f71a4d3dae7b58d26a3e300b4a8e507f8be241fa8ebc52f28ad47363858e38a0031c1c800474b8e161d2a8e5c7091dd14576016915c97330dec5cc4d058dd6341286bc70721ad1ba637986e8a38f50f4b634d89ad4a362268fd6831a3d20f637f883c929f18fc8bf4915922a237c116894ea38b36145b7847f1afd46de37691b719d13ebe7c78faf0955470e28d9186a3831bc478c854d296146fe298852f19b546ee29590ef042a04dc6b84ecf8d1619047678f20a37335d47c6431f818a0c7a8dbc46f0c7546d61b8829d075a05d4a238cdaa363179c3aa51af8dde515c1b98ee5072633a28d4c4f920954686337943ea3370d7c5dc436386120d8a8cac17d2bde14c42a94cab8a5238e260bc4eb0d5127e637586ed043a04724f1c9e313f12ee635282ce83970dfc20481cb07bd2e9e60b8ba7177232aa4bac70b0e0e25d2477c37f11dd463e167930f0d4920ae225882aa31706ec9e5518984563b2a8c2ce232111396e1b78e5aa307143c22990311da21352512c531191d25964b28a24a2ff17b495e4fed8afe14ac4428fec81c732340714e8f8d8a3a3c8bf459986de16628bfc6c3237e18e28bdcc3b039a16828bcc2d3217e1b8c8005175817e532a8b8c0bf053651da238c68d08e218e28b7c253054d45b60679394a2d708742e25169a27e16cc2c181bea133183484c5163881a5b428b0d14d0c21427677f909ca2bf1a6c2545155a93205328a9c117075545362f6916908564e028a4ce330e360cd41d851478dda27028a2c5371e9144fe2059466a2131144884513b8a6244ca423c84723cd397e72f93669da733740188169025e3b4a84ed09d226709dc1348030a25f32348835117836e3a142f051158336478a885cedd191d44262f684591ef9441e6ca932ca20708dc0d650fb860e40c287ac5150a1a3f0a870c5ef2971437610f85c8a1b33d5436250b5a16a5324333432585d20c9490750c782ea270285cc2a729924daa85bc2a72992446a855d497075d42a634782a30c692546a4c81b2922f2544112822b122d42960d881b300d647fa84ec42b0c2142662a586f0a12b4ffc7395087806234c483fc44f0c2141ee64785f110e141e60d985970361417680684d4a0473c3c229831b0c2217cc6ca501d8afe059280cc5f101c9403e2778360a01b144c28580d4a01703040688246a0131454365403787ca00da802c52526553ff61fa92929ff312349744ff7a5e6143c988878c9feb1c2c85f4ff382523a5a7f7cd8701aa144c3654feb9c9e52e27f4c4e90d853f5e7c483609f9310742e94fc58456416a7e0c02f003a0a0a50ac70b14293ebe2778f8e9f4f098c3344041836206d40208df69f4b06b4b5585569f1f14b4b274f8d991a1bc27c4c0bd28053e0629686f09eff06ec9c94f7d991a34ca7bcd59b10953dc60d083ac85df0cbc1774f6582da0eba7aec40b01a93d4e26b853c8803100420180d4994b)))) (q (q (ReplayFast.packedGroup 6 0x9cc1338f8c89470f8413a8d6514420e3413382730712128c31789e313c118be35184110c5d128e1f383e105da10441f48937107605846468ca108be57dc25185350b8535961f382750a2e09cc133838d07c210446b292592b0224dc21b95768cdb54446c5443788ea10dc2fd866cab0352a42ab525988be57dc68385fb2a3d359613a838904e6099c1c683e108223e8c5a185f5126e560465095f71a0e19ac0468e3c98a7104492c4c5189aa134cba380f91ac92c5e6288c5309022c5a424cec91092135292cc9370c5d43a6122908d24b1357658990e90106345a41dc83b1ab956062c29580ab2f06040d6559383ca2392ac0c45b2afb40146be55778c8a116c6c54437a09a11d421b846d170155d64918903123e4b6c4835557aaae2802856cfd11c4e50524dbca5514b242b45294913936e244a6a0c93714422abca63913115351aa63548d40aae30ee44fd4285810a020c20888cf126e0a126a0c0830822233c43d889b11ae235449b8d40aaaf279c4cf9193147544168828a1a9a7b16146be95431a7944164d68a93152e44144fb554594aa294c33d8a58aa87111c9b054bfa97e289aaa0d6551525417e2f2861720be18129b0ca5526c2281aa94c44714a952562818a82a7271bbc9c94d8b9b0a52546c554ef942e2a444f989ab29de29322a0c82f29d242fc3fe85409eaf3d5c2c69186aa4f17ec30ec61d211d547e5c080d3286d4ef605f80c10d5543a63518b130cbe03148744dcd957e1fd4712884b1af52cbe2fd946286570cac1af400980124ef46e68b2eaa3b146476b951b80d606daa88c2cb164d268637989a0aa1f093c16580b0a9fb1984176528780d608fc0da4f178e0a3c5a003c639000e0b3a521c0ff06bd2816253843c93d3291c52b85011455251e5028947149e290c3d489e8a3ef06ec0f44b6f96de362c2408d84862b284418a462f8c8a18ba802d4fd2a122932557c937155d34ee41692871a7535ee50b8a8f1522523c5444a4b8de628a641694131c4a1fec2238a2893c752844f149a18dea2b4c4d08a4a9a77295451d900514c92abe50b89f315160dbc8fb4a039876580201fcabf194600fc41683150ff6449452c89eb148a281c3d48948933b41948448a9292831c143858aaf1282280c045899c9077116c28b8dbf1af634ec41d94fd2a122682694c66b1a521992a84c443088e28d2a7ec445088e28aaa78c87b05a6226aa77d105151547de50b8f971355322664486c28947475ca2e9601094647da0b0cbc502c15386165806b299d537649289212c4a247aa6cca6714ae0b544b154cd94d6296416a8966a98f51bc86854c1924623fc49288ed1a82249a563c245158d52d61129458a9630ee44fe4ac9975a5162563c6f3122a2b1a473c2450e0a239c56454a98dd62d4c6464d3f9a7e356c1798beea9431794a3a45c9980e1722a4ac47d1afd4eee1dc89e6a32f033ca2d86451771413e5d688e499271ff48274b6da912250a592cc93031e2db2574c411126e465c148c9b705224eec59245c9818e030c2e44a1d91da23fc47c892315d22872a44ca0113ce24cc51754818012248c47688e5124a249c48c867304560b62a3cd479032e0634592547998e6063c59b54758de64a7a23ac4751f8e41340698fa6a8d71904a33d5830bea1a0cabe5463a9ba1992a2ec02d2859516e06780bd06bd51661dc893a9b072db423f8d82a8af189c333466d88f255043365451a1d64194549544f92462394486891111fe247c48187e511d928de3039065089628daa22c90d120e247c4908eb312054d3e9a78a4ca87f1c243858a0e94171c243858a0aa87b2a64a098a8ea8773d8c0e38030a86f0b9c002542d894e58023afca57124a258c53b875f1445509650894e9148225245228cab140d3a9637c8ea4a74f2d4c64a50e98bf6345c71386aaa11f127c3354f55a0ca247a797d3a7124903264af892114a603245384db59472057c4af4d8194e243a45294d798a02412a50cc70b14310c5618a8a909abf258c52b8a771446249439c8a849abb26c454c8a2313fa295c8828a9c863b0c746af4c318afa3ad478c8f2e985f15f475a842b1e5d2e9e379874a96873e8c58c431592b629bc50b831513e500fe01f89fa856f2d0c15b4b29965227ea3a3d09715090e7625d839d230d0ad63a382b5174d30766df8a3d09fa2a1226ec46f09b92ffe7878c8e96b72d6c5ff4c15a3b64fb25b2cdb516ca354a1cec54f2aad06465d3839d1759062e8478191031630525b4c6cb0d8a144c28583371eaa5ab406a4b27964e2da423f84831b012c9e6bd8b67090235e20c2c185164d2c662fa8c0c830f09b42f68c0c830b061c59c81851631303e598874708fe585c0008c0f03c23072606d2430a6a00c20c3c187181a303a58ec4830902357258ccb191639303e617847f186130360c8818b181a11fc607541f8bea449aa0cc33901a9503e266904d0975502604b851e96ff367c6db848316fd500ead88b2ea7f737bc9bf86c2a4e309b43079270a7db3084472528f8d0605425aecd9f1f062d745bf4b6b8bbe12ea5b4cb6908fa2daa8cbc911096e247a68dc51b0975327e4f9893b13e227f494789e496b712045fa466d9c3a19b25acce1d2122406a594ca0d15362a2c4b08a1f27da29ca593cb27193e465c594485990b20ac468d8b5b16be11f45ac53ed8de6) (q (ReplayFast.packedGroup 6 0x17248df85530b16239c0c482910ae23cb458b819503262cda473c411126e239c712891e93c307a413a891389b23ddcafb83891ac10a46489818883d309d40f442859d82381480441e9850a0e340b9800907c210441f481e9126e0a444f0850f2c5a413495a49e1926e1044abe429187c20fa41f3800902e60e3414281e9052227842878a1d89aa3b24a0749e1926e1044482d0051afd0a461f083e702e60a141f48009071a07a4165893708220a4447ec50f2c5a41345934291926e104480288f70bb60a4247bc23123be029c3648b27003a3f1a148cbe9189e33ac0c9959283d31044122858d126e31546be8cf103262454472844703be079448288fd03d223da142c38d07c210441f48f2f0ab2020403f80b9018624dc4338db91759007e417801f2a8105ce004864107c20f9c1f4946b02e60a1414887b384ea09cc22d8461085a1e32148c3e107d20f9c004946b02e60a1449b864108220e3414882c720123b02148c27507ce0f84a3582910a1e1ecc2664291a00a55d45b38195189d0a1649b84110b1a091450e94b519e105ce1f08009126e19042088173050a0e3452890ef07ce0f84a35864107d209d41c48e8f052241047a89195164a513a148c68d0cde43bc320854b1f2a5b0400395ff0522247c49188f911da31e447f428582e60f841f3800928d624dc32084111d6a0e34797802901720a149bf8ec1238905ce004864113c205cc528c0451be64c2c037417393c20e341f483e108220f9c004946b126e05848df85530b1610fc320826704ea09cc1c48d61181a05cc49c86c50c5a0b3a49cc641057611c46c34173926e1044563824502e62c4449c892293c30f8449b841107d20e340b08f2e831b356429a951e831306240c9818d18150626616818918e525565d582410bc118be2ab826704e652a229ac5fd1ab9128e07e8f3a886f083cb0941c38bc651d2004c1c307c209d429a8009071209cc13a82670386128c1f083e7086e3e6c31746a99b0635f2317c411126e191433685d91b19002613a81c307c2002429ac6a318a50026251838d21de070c1f083e704ce09cc317947b071209d41f492592952154c99685351aba00247648ec112aa37cc05e811d171e1342004c6450822465c0bf85d900122dba317cca12b021aa229ac4db286e126c25089e08673535c8f0431599d610846ab429b88b229420e1c1c307ce0fa41f0827504e618bc6518315053610fc2308f6312722ca214dc3e107d20f9c0e182750c5e0c54139829b00710c566519005193e2aba14dc275094618bc65183e103860f9c49b841107d2122c3d9831505363d6401d85a31c3a18e43378d408537099c1f083e70946070c354827307d209d4317848b062a30ec20889370f661394a9d8389071a14d42d18f471c3a3d8c2888cdb0536001c16490e50672413c66f431599462ca418a8caf2a86466229ac3e10822128c0e189370f6618bc1f3838904e609d41c686a90a6a168c7a38e1d0a223f5a29ac4e51c6a4fcc2588511005a14d47eb47b38cda38d42d18e1c8c5f09cc133838d07c20f9c25181c30d521d5c8df8ca10aa618bc1658ec1007608cc73a462f87c20fa425181c307ce1aa41c6826704e61d5c8df8553194243bc49b84110f6613e479685df0c5e2c64489d54b15911ece1f083e90946070c1f386a9071a099c13a827307121d5c8df90a10aa63284a9d893708222ba4b0087b32bee244c1b0823329812ba61f083e90946070c1f386a9071a099c13a827307121d5c8df90a1194243bc57495f71a4351b41b04ae9871a09cc1338ca1087e09d41f08cdb02fa348457450a19942154c21695f30f663b847014caf926e327c5458a8f195e2a42354c0c5018e1aa2797d1bf0aad2c6659285df28f118be79789228387128c1f0841107ce3e8c2fa82750c5e0e3413382730712268458c8e1d126e3d1c30e849b19b6118433685111fae070c14dc29b00760354827c1672205070e1f08411094609d4317838904ce3e8c1398b1907ce268470e83e9126e17d41c68f470c3a118433680330c9e184c157904f05960b1c31a81c31a7e4282827c3e10822128c13a862f0712099c7d1827316320f9c4d08e1d126e17d41c68f470c3a118433685111fae336c24d904f022e132c0d691030d32343a827c5f50de13f5e2c48fd71d82360a7a3c9371c3a104422d866d09ca146c7a380f9209e17640db504f88b610448028fd69fdb2c448274fd78b1235f2317cfa30bea18ba4f0c0cf0b9926862fa808d16c619aa41dc9f30772247a251c3e704ea20ec1f0826705da2884208893709462684a77882f193e1ff4875952889470f9c13a883b07c2099c25190cb04e60e341f48ca1087e27821e5c961127e24c41e5896693c324dc4f08c9f151e2a4453e946f1b17140c76f4c9f944238924f0cfed290225661dc8c9e928f285c16989aa927328848c28aae9077128c1c4827304ea099c1c683e707d20f8441d89e11f3624dc21b84110cda5d1c01995d3224202fc07e80f91422075ca1b8c0f0bc651d44a3895712ba24e44ac86f5108535963ff86df0fa64ca24f0c3e107ce099c251883b219609cc13a838d07d2475c66d89372952154c86584110c8a315c4f0857f1687170c4f1c4a122f655b47eb49e1848a53740c98cf290770e24139826707c20f9c5a185f51a5212842e1462f8712) (ReplayFast.packedGroup 6 0x33ac4f0850f0b0933ae2d38584998f17fc8934cb181860c7c5a9817b2b5532be5068e22993f102c7774c7984ce30eca168cda98e72c4c01891430cca19ac34e82e698af1bc42ab84310bfd1d263a494b898ab52a41f48371028656040c681691e72075c06782172b5650da4f1cc070a5a51740188ec5161e278cafb4c5397de17fc01886f10a9a0712627cf8f22863eba497c22d125d2fe68df8ca117f21bc2616c52d1f02302c963964e9817301c7c0903d17f3393c6b04bef889a450c01c4bed86e209cc13383e9161e432c5c74be987d2301c29685b70b4e1284b278b191cd12e3e6468ca11ac205a45b7cf39075610340eb4b6796261bc4b2b829719192d6e36b9474967f3a843334b178942099c69486eb20523f8458b4b3989ee2e0259bc67527cd2ca62fa9680964b00cc2664b2189f230f258cc4a104ce34a41398371116a30ec0b48b17ab5658245ba4b0f8eae050c04180852d464cb2578c5a7000d2ba634a85f50e362b242d685b30c76103c70e832f17a92b266f196669283427c4a08dc8958f14b40a3964e955f14b4a2e8c070bea3e04528c37519b5054670e815094971a142db8bf893c31a145fc492f844a24ba4dbc3b911d9250616881b9102524e69a19650922708941168952920b2a2c51a8a8915223a6453748fda9a22c1a47bc961269a2a0a473c7050e1229ea29fcca323b62bc429f890690c72cfc67f847f19f11ede122891501772ce467a848301751ece6c386c68e634eb452a47258e1251d2336d4cd124d197648f8a4d14be0b544ad45c994aa268c503919313d515c609289a28ad7022c8f5453f8a82247a1a7c4f70b990c561758d208623247c5268a6f142e553c4ad41959246249433989268317146c4aa41738aa640aca2f412d8316500c59040d9a7d640146cd403fabe64042004cb5b161d001e13a800902e600fc00383e108220f9c1f4893701b23b24034806b0326116c09689048327143c26a95d506c104b616580d9801200fc09680d907c20fa41f38007126e10440c981950f6647120cad0912c361b0a0c9c009007e04b41f083e907ce001c49b84110326143c0ca88fd05921b24a68857106c106561f383e108ea2c9c13983891f35064e09683e107d20f9c0048007126e328c208845b11ee25040c98a4b155d064e1f0841107ce0024003803f126e04b422d84750d522c9c2ef86c1200a0c5206cc3e107d20f9c0048173000e00fc49b84110b5e064c22d890507d20f8420883e7001205cc01f85af0326001c49b8183025a1604165845b01b247145bf918f09e614541a783fe8327160462290ed0a1e17840b5c23f0b56059e1cd926a81b31abc157845b11ee1aa423a84f323f24014017802917d22d9c1768d8700a6036469c8d570e620c441798724825b0f841f483e7001205cc003803f126e328c208864128d6288409681671d921ecca9d8e05240a1b14802866f1a72531ca71416787c210440048173000e00fc1f483e7126e04b432083890f6647147e893fa825b0f9c1f0946b0c820fa4622900508b635fa01fc00707ce0f8413a8ca3126e059c51094ef105a1fec01f89b7220a111c7d9403f87c20f9c0b3800707d200241c68275082224dc0b094ef025a1904139953b007e3d8c2308d3d0b7224e436286cb0d1e40320b3c3e107d20f9c0048007071a09d449b812d02e61044a35847504ce09cc1c48f9b038a19b401984d3093e00c40b382cb1c0a1b1432e8d8d0b0a14dc6b341678d5216140b5853729a604746ea8d0a825b00240b9819307c20fa41f38009071a09d4003893708b605cc2088167025a06540db81b30d52402c6ea90952e5211d4a7d419587d20f9c1f084110012001c1c6827508b605cc096893711ee059c2c2819508ea2c9c84a81ad29a609cc1c48b130ad504b622d84110c8204b223ad04d08ea0a460178b2e832b10444a08ca3155e42344db412d926e2412003c173001206540038103a1da1d5a003c1730286002487380070596381436286cb09d6040c0618c070b89040e0b98143000e0f841f4819505960f9c76491d7096614fc0c18411237e336c2a98103035624dc096400787c205cc0a18275032a07a422a91d721ce0f9c1f4800702ce46fc8d786f104ce336c5a185fe82cf2b045e281ac800f05cc0a1819503d2475c873800907c210441f383e90c8251ac9fd893702c246fc8d78cdb1d1e1a34b6082cf000e361c76881672256073408e41e9838a3cba0cac00902e609d41f483e11226050c79785590172030c56085831b7206b40c9ce0529c105ce0ca800904ea27840f483e707d2064c28781731d920114b0a417380120e3413a89e10326143c1f083e702e606540f483e9052238242688571885a09cc23042918a1e43b449b8411204e16242b785ab0b5e168c6c381d70d923fb4025809f08c25344218861c83270f840ca838d04ea24dc4f081e908220fa4122858d18aa33c40c988e5196207940ef8bed198e012c3db8f9a825b315c5f7812d19e506560f48009071a09d44f0845523ae05cc1f0841107ce0fa40ca90ef21da143ca3d95ff237e33a437882590bfe3224344865d0d4a1e3426882cb186624dc58888f9124224342348862832b0f84004838d04ea07a421f817308220fa4122819514a2463c76889370522239a0cac2cb07c20e3413a81e9087e24dc1f482450822))) (q (q (ReplayFast.packedGroup 6 0xf9c13a85710f133894a3a84450bca28e22b8ca35142e256c4f98a7d14de26ac04591f689730f9c1338273232a2f84231c6eb0bf643da0c4c66b0cca1a745b1417d835637547008bb8819b0624066817d0b4e09141b8826704ea09cc6168f470576161c8bb8ce518b61034aef8e4f03a50e761228e9a82fb0e341f38189019a2ecc1ce82451cd2161c13a883b105615c476480a7003205f21cec5a70313118c1ce80cd06e206243c4814d1c261bc413a85fe831303341ce83e70eba118cb24837103120914506813702922e1c14b90ad1dca32348a18f19087a17c425c944e90fb5bec1d544b99226162c67c8acb1a0633fc5e48c37097211f49088a328ebb233c433889b10f6228443e88b088c70e741b88c9f07ce062412280cd04ea3d1c01d944f16220e9c38d8e330d2245aa1cec189019a0f9c12289b704ea513ca2c89132776022c976953b17760ee44fd82d313c9062613a819104ea033423183e7289e062449983711e8e16cc3958873057e00ec1ce851504821d72499c189023e09d406683e7289e46044998b6d088a26743ff876328b2089498b418984ea03341f3944f03120dc47a385b304ce09cc5fc872b057e00ec01284d916d605ec3ae418987ce033413a944f25da34843778fa90aa657fc2ed8b11058e3b0405f80bd081e062403b8c0512753486139826704ea033423183e7289e0a1469085591942176c5608b109a43099cafb84d91ac10a161658284928b1bcc00f446387ce0e3413a80cd128a0dc42d9826704e654ec5fc808508c5251613a80cd141a47ac41d474d88d236ba231c0b90482467a131c0bd2749090eb4b8838819b0e241c680cd048609d423183e725da25142d38ceb0d0a43341318d211f76091412e871b1912327c48d8c210e9a43044314945848609d44a2446384e63cfc231802918f125163228944848703341f38c071bda047cb24813702922d9c2d38245136e3a6ca2c8243277537b613a80cd18e314b4a2e903d04e6117a5d3c86710b6226c46188b1044a2e9a066c38d01992fce68b915f0cd5033613a80cd032350fc651882d0ff60c4483280c8819b064428383e713c2327c976827304ea099c0668bf3048a31c405c886710f623541af8dec98e30f9c133827504e63cbcafb8c7297e716cc5f980b910ce21ec46a835f048237b25f9ce7d18e506461f3934d26162fcc97682670a0e0ab4aff811d0172030c062969510ce22541af8241032231c2985d2ed04ea50fc651882d0ff63d54a2c930b28814d3613a83e726990476139826707ce46fc08e8c729b3f20ec6cf9475087e17944658f2ea69b27843224f559eaa24825cecac11739467e05c80c506be467a5ced69510ce226c5ce8894984f585c6138000905720ac47c534393ca27cc4cc89ef21c627ea415c8ff06de20aa374d43f13d629145208a53149a281c2e4946506de1e7c37452ab8de634ea6cfce25107520ae47c89031242243448387010bca149441549458b12367a156c2ad128a4aaa6cfc45b200a367a61bc9132102254a4dbc9b71331090e48982428ae34eeca2c8913179230dc0458570a61704940009181011652225b5cb6b0ab14ad64b0941312b53a6e476890311ca3a6c48c415d82ba297a499c95b13e629bc4998a16959b2a6451e89fd14ce26c44b18a770b32288a48ac2450de62454566473b818a5a5471941f583ea1cec2f051ff8b66103a8f5c6f30e1a20bc3cf87fd2aae448c41485e715252ece3858707143d0b064d782c1176626a28f0ca992caa2a3a8e2c9af2caa26aa144cde505121c6a882c58d23b505f60be9104a33f0314063886710b621ec46788d50d4e01f28ccd4b1124946561738e4b019e034c34e8bd2a31f219c42d889b112a24cc4585181933623b44cc89311266269a8bdc01d00361a7434d82e7095219aa882c58723b5439633386690bf612a2850cf19233d413e1ab8360a09b43b43ab83710b6616c47a38d8720230afc8185009852e548a629c149026e314a7f6c14304ce475c13983e906e2323466d81691e723fb428991ff035a00ec16382cb16d20eba7f6cc8929a20d848ff84f1035a0b2c78948fd87d2169c07741939fae064c1ab88fc9faf027c07888fc9f1f143c2d88f9b099a450c740c5a70961363614c82bb1d023632501c37107523b7418f8a029ea306b484a86ca9e8f2e1c7278eb69e770e9c0da4eef9cea0afc15d9031053209cc1b88267274e1b2c23a858d1afa403410e91809d8732c46ab4eafa9da027a74cc50f1c8a3b0a747d1e3023a383670683ae9ceb09cc1338371274e0eb41d485fb02ea0c7c66d4e359afa3b746ab4e238736199a683d0310d9635f42c2900d02da06ca597c45f2bee341c5974d4186e240d418c816f1a820a640988537023a0f8493f4a05987628126f9c3e904e621fca8a94bd18f1363615d82bf0d89360ea8a96fb2b5535fe35e86669afb00a423081c49aaf2c4c30e80309a8309cc1b8903506320c7c14b8b13192934f6a3685cd194e3d9269cc031094e1efa694cd1701062c4c757803084c70e341314d218d0a32248ba8b6284c7001c64285a70b6e311c3428c8904e643341f48c792bfe223c2cf8fbb22ea098a678c0070d0a32246788cf31a17278467ac50f0a16598c2124cf384ce321467984a7165d33ce2d386851912433466d81310b765472678c6851912) (ReplayFast.packedGroup 6 0x43a23dbd0cd0bfa31ca00fc3e9003d01be01d953900dd1db619b95148903251c2408be08bbf13fc518448195b22a7c2408ad6803f0f8400f4463800e0dc41d683ab05325452142cfe102e24eda082c3ad02e2315a066cc0f12b9007e0668105003e053600383712ac614cc1338275007e3fac9639600807f001c864827306e239d445a829902ea54541d5401f819a041400383e7007e09cc053814d04ea116c8028ca3050a04c42ef82672a76007cb0085391876118c71380c5119e0afc35688828bbf00fc1428131019a0f9c082814d04ea09cc55f826718ba34a4337868916c634e445688cb1186476429fc46920bd0a16066800707ce041401f814d04ea328c8028273014e2afc1338c5d050a54ec657801f1405118e61d831f2955007e55f891b003e177a142c00704ce09cc1b8887f18f230ec79c8169050a56ac9c28edc850b001c43f827318f20dc41338c3b1e7207340b483e728c612946c38285053200ec15f80d50d9614547a84285800e37cc1d786892346199a0a6c105019a050c231827515e100fe0668abf007e162413a845b200a0a1408f814d08ee3644a74839d948211a45294285807e03341f382751946401422d8589157e041462e883f0f8e0e74142953b1a76251c6a2428584e6099c2c4887f08ea30ec63c950f09f212f424585a11fc20734ab685dd050a14fa1cecca3146a1504515403f820a03340038371007e04dc0a4839d189d177e51a895b1356297c5448947011611a45eb439d980e31e201fc1050a5a0334231855704ea00fa082c38d019a001c1f3827304ce1db4283839d04ea116c5088371200a31746588d411cea11d49d3803b057e043c58984bb1f06219c2c685df02090e763db80cd000e1db47628a1107ce0dc43ae8ba7023e592413a89050de630c41ce891317f217945e44bf99436257c3a58a70974f0dc4133827504e62fe23dbc0cd000e1db47628a1106e209d42318c31224e047c09b81490bc617ec2fe8b1308be456471380b90a3201bc5e487b68edb1db40668275174d33e633790d0974f2e9c4828a110de633cc3fa872d100a111451c8a3b261228b2679ca3f1c162a5a678c7eb14c932c68028ba6995f0afc6c64ba794222514482ca2912092c163228b051b991aae27b86aa8edb033413a8ba70eda328c08f900528491db6066800706e209cc5d38275194632bc658876d0dd62c4c0b48edd280e3ce2657c8d711363ff4456476d995e0334003826706e20f9ca31914309521db43438c889963284418890051c4932be5d380cd04ea284462ecca30fea20bc6e6884b0ffa5af48328d7a98af3c1c0074ba7819a001c1b88463165f04dc0a1814919622d9a514d231152118be2b89437017e5574a3b4571852e0a64a1b446387ce09d413382730c5e2cbc92c40cd87ce03342db80cd08c6292c2b8827518ba2ecc6518a288ae315c41b880cd224e178c2d68ba708c6292c08f827518ba2ecc5e4c6f3107e20bc3b187fd224628cc4a18a01298628ba5d3c0cd0a56118c52582750ae227a61b8874784ce315a2b8c0cd08c6292c2b8446388c627a225ccdbf2915118e23180cd0b6e2ecc25c874706e2449c2f1827518ba1bcc65787f52246206c51e8a331472487451d4747819a16dc2318571976609d48f58c5c88c709d425c80cd08c63b143a344638ae212e413a80cd06e2321c3a391270b6e17f4231811f174e3b92231c27308c515c62b889e984ea12e43a3c45b0a2e19148028af31b3a36fc4f489630e8e28f22b8c4b9019a3b142db82750c8a245441d943f10723b6c6028e0b147a28cca118902897316b4066c3e7019a12e40a18571027e09d4678837112022f22678cca317c22ecc8f5457187ce15c25ddcfab084915c606684b9028615c42d38bbb04ea050c06c4cc9943628245008a171d66281a638ca5f20c62932602ca1b12be29c436989f6975f29dc4b18a3d1362288c04581bb175d15c606684b9028609d4086964908b640144f0857097e3285c1f889f28ae319145f889331992078467d81a7034a349225cc3e7097215c41b8890104e609d46028af11793328c5d9872b1f36401469d8bc898bb28d45458a1712b629bc4a381bb091a47d2602c4b90ae20dc41398267180a0f9c13a89010e563e6c506900525562f2261bc5b30b62361c06a8515163d301613a83e70eba2fe25f0ca8b142e27cc5ec89aa8ae312e42b8827515e2328c5d983e708b640145f085852a7635149b08541128f251c5454be18b4e15c2565c5c927b2299456589ec97932a2c50b89ab14be2a2416984691a852bc6296803f20792b2e4d29193141120ae51a8a8b142e256c4f98a6f1356166452f457189720f9c2b88275141a328c37492b510723b6c4059557268620ac225925b14361b4c538482b9516285c8c989aa8ae312e450683e7019a1d743ab827523d615c225cc3e7019a20ac13a84b915962bc45ddcceb19e52bc64158acb0b4e09d425c80d895970f9c41589e10a0e09d425c8273014e116c32290051266317466481e317e112e613983710972118c7c044b986e212e2502ca05006120ae5658275105603345b680d988b6161428b80d895972bc4066882b16da09d41f38aca96db0f9c6784acba00a116c32292ed18ba2fc449981e503c633ec664823703ad24ce4af894b1292017c4ad482b84ea31c40668b0f287e)) (q (ReplayFast.packedGroup 6 0x31aa082c007003e0dc41f38b530ae2187466d81691d1d01be030827304ce007ca54806f20523f84231406f80c2001c133801f04e60f9c0f4818d04ea1914a54837118aa18bc03781050532378c0bc86ab0cd2126c2e6417982e25aba030c3e700c1047634290cd201a49aa030c38d023a0dc464f801f00c209d4133827302fe05e42e082ad1fd628740148cc71af90ab634290cd201a32220bfcc851ec6302c2ff8d7d18b505e608e827300c209d41b8801f0a0e1cd40bc817f0b0a3e6c395950f00664a448a184d282ff0dc47c7801e82f30dc43958179174e01fc456886711962f144e7417984ea007c287904d0d0a322208ec1790b6e0e340308275023a05e4283817f055a328c5f08773088e1cea156c8b5219a311c64395cd19b61bac743417f84ea0474188943f02fe1dcc223894482ff018445a81c32b9904761c6806102f216dc283801f0b5a3b1412282750a5640ac08e874706e60ab48d7411da19a311c2b7811c82f305fc2408061003e05e464282750ee6328c5f08f630b0a111c139953b08c21ba23b9cca31766281c4f5936104851ba65d98d450a824d820bcc48102f2018413a8b6d0dd21cfe9988bf1287e4c9a240c179003e018451281430902321460391af04ce302a240c01f00c205e40a181e9087e28940bf8773090213e4a1f8945142e256c5378a5f0e7e29f2240c179003e289403081430ee650fc0f4843f23ae11dca9d8c890d2244ac764894509011dce00f87358d0a33d4644417f82f2007c03085a721da09d43ab850f02fe0e2c2d985b11b0e1b24342941d0ee505fe876875716da05fcb1692051d92386c016801d262a54120bfd0ed04ea1d5c287817f005a10b42688ec91c1254120bfce1b14f105e600f817f00c232140bc8275107651042238bb3128905fe0bc8275287e20eca209331264d05e6030827502fe20ec00f858b02f232148298bb3087e25120bcc7352bde05fc00f858b04ea20ec3798245287e0434386873b0f3e10fc424817911ca23e436989108e7750fc379882f0e1a1ff43cf8fb318091cd60bf858b048a154c13391bf055b0ab45ce417f80c2007c0bf85a70b121cd20bfc0610b4e007c1c6817e8e6b143c07789550d0a0d5c583417fa1da143c0f48267191205fc34280bd05d60d82030c3e700c1085e50b895b14de29f439d8fff2985048ea1f94a7048606ec49d410d93ca0ee447f4061803e1cd40308ec5042e0dc42db831904e60a5c086811f026209d46518a1d114e226c09188b0943b32540188d57258e10c401c410da06a10340b7827306320dc400f8ec504ea00ec15f8f9b038a06b4a07810d1ce5085e39a80611d8a09d465185b702fb50fc417870d0ffa1e7c54f410d8eae16cc1398371193e007c13a8cdf0c8a3e6c50e40618e6a05f41398371003e01847b185a7021a047c098814304ea328c10b870b105a1f3c6218c708fab22b41cc88a6842f226c49f899b1446284c618803104561f5414b87ab07520fbc8a8410d8e6a05f4030801f1ec609d408682172a7e229c44d81c50a461c2c9f2421784ce0dc413a8273003e316c66d8b191c9d04361338371003e2fa4605406182fa0dc439a943f00c204340a18275042d0186a1f817d06e209d42838061042f328c417882d0ffa1f3c567821720ca298c9168a52842f256c5448a6f14be06ec322872b14610186133873506e209d4139801f03d22fb45c7843f119e21ec465889b11862354338806082fb0e3400f821704ea313c0be8c570e1624fc50b8a13183606f262bcca3105e1ff4567870d0f3e315c62e906515293176832895f13ee26b454083f1068a462262bc9f312822f82567ca1b20ca285a0becc4f003e085c7b182750e6a410481e864508ee05f421f8afb0e162b3c49f822b14252bee712895b15122a3c52f8a7d08d22bec2194c4f8b4e085a621c6450b0a11dc846839d1b5530c650390631411085e10b8275161d23ee4b18a23182627f447d8a76953f301454f906512b52fc65f8934e961f24cc651943f105e1c343fe879f153f3014832873b942e27cc3698a6e842f09d439a81430e76191400f91d708ee50fc0f4843f1c4a256c5478a9f14fa2fc40eb821715d610ca39dc757161e1cea616d3310a8d2bc64b18a671446304c52b89fd15e229da5fcc999133624c44d189a5134e0fc4578ce430376310a39acaf10b6e1cd413a81909793357c4418310922b149c44848838b1a43a239ac27515e2220c1b885ad0b6e449c322943f0bc62454a3a8a1712b6247c547873514f92bc64418371003e099c13a827315e2064458b8f630b4e17fc2c3917718b52bc613a826711060dc400f8af117d230b2578c27511060dc400f85070c8a1cac54f8ad9087e0e340f44ad9a87e389254fca1712b62a245378a5f037628c62348ccc8ebf258c49282250ebd256666f8496922f16dc0c84883910609d42d685b70c8a50fc48a882d0ff625647aa488384ea28c48cc883b122e161c4414917946209d400f8267122e3d8c6038ee51cd1245e41d86f3287e51d46cf85e5023e245c5fc4a3184ea28c432285891606169c188908d288128c62d38267003e09d43228a31153e0e340bfd1bf235e05fa54fc0b9018a3b048cd4a31817a3b048cb417fa3ae05fc0eb8e02940719c49f7490592c2287c5398a552a9e248a45ac28919062eea441c6451606) (ReplayFast.packedGroup 6 0x432ca878ee3006200cc21c84d28247018403b827307d20dc41f3807d003e050c7908267171e3e8c865875c80ef0fa41f38077021a09d439f877280ef0fa4030814307ce007c03e8df50246020403f80b9018a5a544338bc500ed048e030807d0286057413a83e7003e37d4a1f8123235e2b344158dbf0de6412c1a284210581048e0308143237e01f413a83e7003e1bc41398d7504c6141c79789f92bee1714274900e821b390400f406180fa170ca1f807d003e04340308371053a2e1c13a802507d20c442e388831abd043600f807d00c20dc414e8b87004a04dc2c58e1480c30fa40ae827507ce50fc1b9883b0de620e43ef870d0f3e26dc08682d300c2464c0918f0113d9057600f83e71c8101f600f815d06e20a741d4819300fa09cc76e85a7063e099c61d92d480fb064c03e801f02ba0dc414e83a9075a086c1f783e71d6e548c7cc88730dd6178c2fa95df004a00641f485a70b422ecca768efd0916027c12081950c822da20cac66d05d6420c0ca867329b1064e00f815d06e20a741d483ad043607a41398edd03260c7c20a8cdb1aea0cdc7e8863a8327057400f8f2102ba0f9c00f8371053a0eb41d4807d03d23b7417789010b62327c13983e903b609d418a81930172219c43d889b119e22c446a8fd303760b4c1a28cbe8327086c7e18cdf047e064c2f04315a87e328c14e875d014e4b546ba853d085e10d431d90050cde2ebc9f783cb13550bbe2fa86951f2618ec21a853c83d301f400f815d06e20a7413a8eb707d20c442f1943f19464a7a03ec15d06e2007c14e83ad0752086c13a83e707d23f8403e8f810a5a3aa460385e30bea577c17785a70b4221cc797960b2a2a3bf424584c904521dec0f482eb062a18143fb880b0cb6538c169846513610c564ad8a8f1356251c48f8225068a3362175c9af1532248c4b083452d2507a650b8a23144e119450f407d84ea50fc03e87570b06050c71688c280fb50fc0ae83e9003e0dc414e83a9075a086c13a83e71d6e548c43986eb0bf217d417780250032155c73e843f05d607a4a768efd082a0c5412083370a1e01f20f4c29d07520eb410d8c9f0b62171c7e1816101e24c54764969b0c3e50fc03ece25238a47844ad8a8b00fa247a0aec3e9003e001c1f3827502ba169c6518e4117661c343cf882d0ff62f842e481e9224a27ec4b086d314e507a65d9883f0fa648b4504415d803e001c1f38e4104ea3b3c0ae875710f6226c46188d5284e233a03bc35f00ed057600f80072bfe0ee413a83e71c82169c144815d0de6120421f81e9023e04dc0a4918f230214d41b28bb30e1a1e7c1b9810d05a6048c1e64535803e099c8dc415d928e247c0ae8abd17c10b6e34a91e50e360b6c8ff43b987ce0ee2240d65506e50ee600385a707d2007c0038ae917661d741dc875704ea328c386883f0f3e1f4c56595568773007c003827515d2513c08683b900c251644cc89e713e627ec3f289ec88c71c6c3be863487971bcc86f965509fe28ea1b9d57112450ab65648f4a850b140c8e541938bb23e6c0c991430999064e70d85d91871064637f853e831b02ec210817f96be05e658e8b4a82e3237c48e89cf1215007e1f0801e82c3337c26841038ce2400200fc3e9003d01be416943d0ff6514403740c987ea3aaa037ca17151226ac5458345001901864f783b9122100fe51189b118263e5c54c401f803e018400383e706e201bc064803f04ea099c1398feb1afa287201fc061000e0324037803f07ce007c6a082751ddd03261c6810300de007c01f8061000e0f9c1b88abf04ea099c1398ca31afa064c0648161287630ec142888f0b0a42920b0c8391ba2416477484f91912534404f836109e244aa064cabf1946064c41c8edb1ba235f465782450b0e19b4064943b18760a1444783af037207347668b69079608a416584f92422484a064c72d120a032433d871082070e34037801f007e0184003837107ce09d413382731f3635f46ab81031c6a0a6415d82bf0076341a081c5891d322d0a037c06100de040c0a48137003e001c13a83e706e2314c5f7802719b5040e0378149026e040c7628061000e09d41b88b6711ae232c44d88c30df20fd40a6c6f31ccd01be081852b1d8a01840038371029a43bc59d806f04ce39d43a48507048a358415d807f063e219c487816082070e340b8803f003e07a421f81790206018400383e7003e09d401f8abf1fda2514461417980c2001c0b8803f195e007c133827523ae17fc1b88eb682e301840038371165e007c13a803f00c2001c1b883e703d2099c13994a902e2278c7349029020a3f841d6417180c2001c13382732952007c0f4843f04ea0f9c1b88abf02e205fc6ab8e25118505c6030800704ce09cca548553003e0f9c01f83711d86162c2878c890d0e041474781710b99041615d901080df09d44f4403f871a00fc030827500de328c55f882d10721fec6e894511af501be01f806104ea1e8c351801f03d210fc582403f80c201bc1c6800706e200fc1338273274e1bac6ae810f02f2075a037c01f00c20f9c037810504ea0634098813f0a6a2d4c30e8cda831b328c08f8abf170a1d7c41688390cda1f3c6e892531b01041600f800707ce050c09b814904ce3b0a037c061000e0f9c00f8b1700de0184003827504e6099c1b88191020a1bac6ae817f82f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328c003806f02fa315c3858977076e2792037cca31e364bb4664870b105e1ff4037838b14ae28dc547406f92fa25ec4c7898b1d66260201fc00709ae00fc037864900ee14b481e9601098a1b2c7858f051c0a395cacb40778c9215c45d98c250c3a504c29f406f800e3c6c09b89e1095a2fec21c84650add00fe0038fc109ae191c0378477007e14b481e9601087e12845d98afa807f3f0423b864706b63c6c01f8b511f3a02fc1ad8647007e2d447648c51087e50fc57d406f800e04dc03b8bb302ba1bcc0374137800e0b0203bc64706b63f0426b8f1b007e2d4402191c90506009c10b403f84ce262a006c061003e001c13e800d007e01dc2c2907915823f840de8137056718bc5b8860f09a906f67918f61036d01de030800d007e01dc0038f1b003e06f45fd92ed0b0a41e47f0867d184210dc33641bd848612b40de40778d0a17bc03b8b0b094900fe006827d04da001c78d801f144a56149768477007e54ec336861f099206f621c846517f500fe86685ef2b9a3284173860f1de10036030801f000e0c5451282b3037a09d40068a2313fa295c1b786f5007d00361a383b7133227dc4f2800d13f506f65fd943f06e60edcb0c81bd13e10ace21a827505650e2e1ad834717f60edc1c589e513d6279c115870b16990c561e58061003e001c32586d30b0a27d483c8fe10cfa577c18a46d3879613268208481a13240f21e5c00700c20d6c3258481086a0f2c5664481a0a227d4ac295da80c3007c03085a7000e445c58742678de605f2030c01f000e09f4264826709021b4c2d380611c351b4e016842d240a3c8c7b09504890358b4307878c84cf169c3698007222e3c6c4f084ad087212044a486f504cd1b4e00391170da6169c0038061176626444c7898112de25a44bb897d0bd61bfc1b791930dea4cc47b940618bde0182369c5a70da5187e30f892c8da7001c4f085358ade25a2264c0071e36007c1ad853509921b4c325907f16a23b247ce80b9017e02f40608e8102c11b4e26480070b4e2b3421c8347076e14fc4fb800d13c9132600385a720a20d6c88b8f1b0da6192c7df8b51087e13242cb8f9d15e22fe405e834303ae32b45fd46d3a22e41442f783148a6b001c29a8435886a264a29ac5a720a2122c003801f222e192c7df843f0a691aae07f85188cfb3f842d085bd2c0d18be5b88b2a894b1a142f788d120362d8c252862e8cdb562c255465d876e27c2121c975048625a2317c0bf0a3256421c5c9a913e22a041c58a328c3f26444b4897712f64ebc169808b17ad18764c3898b125a1816379935a8b3319242b8c8bf2a9a3c142e244658682119429f958f05a61dfc3ef8edb2aae3724a5390f913d915be4c18991125a26044b789770b3225ea29fc3b713f50ace4c1897d125a25bc15989768a6b260c4be892d248225da133d43f129a250c4a5893f12be24ec4b09465091a1bfc133448188720d041b98465076e279c4f789fb0886462a232ca1b13ca283c5008a1f051a12340458d1504622f4221cd57b12d1090e4c8897d12de25dc16986f504850f2e28b8dbf079510d64c8898f12d225dc5db800c87970d1c6b743b9991a4cb21c5c28d01162f321b9c9eb076e25f218ac64b20850bbe9258a8285d7135c9eb42c1a8a640f213ac4a120a109ce498958f127d099e2f58e5a842f2c4c5f941e9800e1a1403b84d713c233d40c9c6c91da2346426a80511a2d01de2f78076826f30845fd40e384da09f407140d9ab0a3f0203ec0070c9501de4f0806199ea5734ac88b62803f5294003c3e1003e01840038371053a0ea403e80770b6e0c7a03ec3e9000e0dc400f829d075a076c030817707520c641f380770106021405c831f10ce21ec44d885b11622f541208225037643544674077a36a007a003c00700c216dc1f483e7026e01f403b80d90286047ca1f82750246085a06cc131027e001c030801f0bea1a5456491570c7646dc2b98d7080ef50fc0038061003e0f9c13a813700ee03640c9812302b9064e1f3800700c2007c2fa86951592455c31d846f14a2490c66d40d980fa439c030407d800e01842db83e9026e064c06c838b00f903661f480d9026e064e13a801f00c2001c03b943f179104de00385ad00c1036613a83e7000e018400f85ad00ee03641f4815d06e6595421f8b3a821b070c37840d980c20f9c003801f0d2a2b24a0f915704e646da03ec11f00c2007c29581370292051c9b1918f237101de3208e7f0b82105c2074061803e01f40308077000e0dc414e83ad0752086c18f841501a60cdc06c84cb1dc503661b883ad0752086c0bd8f990a764eda03bc01f00ee3c8403b810d00fa01840c9801f053a3b7413a80d8832b1a546944193803e14b46038ee2821b01dc1b8801f053a0eb41d4821b04ea018403e886510e60fa42f185f5176639a4a3a865c80ef0f9c03b810d176609d46518be1024742343b9407787d201840918143207a10fc1f38c0704ea01f400f80771766171c712815d92b62a3c4d5894714fa285c4f9822b068a19f2091c3e900c201f47348061180e09d403e813702922b1c29a8ce91ec6272203bc061155e007a030c01f00c201dc0038371053a0eb41d4816d063e105477180d3066e132a03bc01f00ee3c8403b801f053a018476e812304ea01f406cc0d904ce09cc1f4837107ce007c2c28f9b1692) (q (ReplayFast.packedGroup 6 0x341b880070b4e16c4a0a81710efe1b4c324874700ea34923a3c45b0c9202c239ac7190d9105c6006828f02e20dc489f80070a621daa0b8c5a7051e001c3bf8171030b3f047a94171801a0a3c37585b310ca1c8c1b880070a62332c3358171229104b62c583e7025a0a3c39a81850b12001c7e085b1001a209c2d986eb0e460dc4296854b2cca4bbc24a87950c9a4e0425d8f37002e337a0c2c0070e6a135c7e0828f030a169c29e4185a5da00342d980070e6a135c0e9828f0dd6219409685b10e460dc4296854b2cca12543ca85db0e86303c0c288d911ba236c47192a111bd1cd609687230b321cd4147812d0b623dac3a38589000e14bc2a5853117fe11cc24a80b91a351d1e006812d000e3dac1ad85b10b660dc471b860f0b121e5493880b91b72146c0c645998d2a2342096c58b07ce169c09641719d1a548a096c12d0efe001c26b8fc1051e1d1c29e412d8b3200342d9877f000e135c0e98fc10e920a3c375886506e24bb42d3853d0a961cac24a8b6b181e04b446c88e111ba05c446d8c3511c5166614780070efe3f0426b86eb0e4616643a380a90a7916662d3877f000e0a3c375872309ae3f042cc4749851e1d242c4477f851e1df600686eb0b66219413687738dd60dc40038eb7024e0a9a3a4c00d06e2001c29886490c9609b489f82a72a451d1e2a5864920da1764a0746d39e7e42822ccc66722f62fca147c3e7001a0a3c3a4859906e24d8c003828300a21dca2ccc7490e8e0a3c00683710de2001c70f83e71f820a0c2ff83930086012402886d30b3215c2369d2050da5166627685988e8f0f9c147800d06e21d1c3a4855320ee5ad43b9477b8c9a2d723b9c37126c6001c141804309ae2e1c3b9876f10f91dce1b886f1075a40843118f828ebf098c2e28359018e35323a3c28f0ebe1d1c1f3800d06e2001c7e084d72d6a15c489f876ba2de548a3afc749051e00341b886f10b4e154c70f83e7000e3f0414196b50bfe010c4f086d28eaf192436247498b121d1e1478557000e387c02891648e7f09144748d0c851f0a3c00683710de2434c00683710c16183439f872b1f051cfe00384948e771dd48ef85e08e6b01bc2c4428f801a0dc4378860d051d1c8e1f383e1001a0dc46f182890e461bac75b4723ac1222ac13047038afe40ca374d25b15251b4e32586a19f063f345bf467d8a2e12ea32ec92d12f6022c4b4400d87c2003230ec685165101864c8870700c1172651a8a6f091a2a2a2b8c647094915be72b81fc8a7f25ec4be89931306261c37a85358e1243fa264c131027e00c225cc3910cd1119648d8464894b11dc2c284a5095b1c8c05844a58b0a3492232d72b0cd110e68058e10886f0b8c06a43cb9c3e3f521a3c35b132225a44bb8bb7068d0e4634e869b01a90d8e16982679f2e43c4800424380920d8a0a8c3b713ed00361f4800c8247010c5a8401f8dea412a006c00d0b6e007c0a8800d0796283412181f71d8a2fc41f3812284870f2c003800d003e3b142d683e706e61bd41338a0d048614fcabd8bfb0db61bd450d89e5141e08ac1a085eb0a4e0e421e5c151177610941e5832f2b050f2e0a88007177610943428329065e23441c5c649117d057621989f082a30f9c003815102ba00342db943f294a2fec1db8ec506e627944f786f50a4e38e20aec35b130e25bc4bb892d176e0fc41158ecb158a1dac56d41518b5a00361f3815d001a054473f88b52d2a560c693877319462f8414dcbb3211905460ae800705360544121838b076e27f21c5c007048655ec1a18c7b294a2ecc1ad858515c235cc386883f209619343cf87d309f236fc2e48e43073210fc26a811f04fa3b2498a81b6868f0b4c69a429b800e00342d3829b05120d6c2838463055a2fecabd8343076e27ec4f2843913dd0ab64d88a2312c62a6453b82d303760d0465f429b8bea1a5456482ad07964f2c31d415d82ba003473f96951a4e087c003840f01a60a6c5d885c4853700340ae8e7f043e103c069877d0d16007c0a184cb26590576006800702ba52940f4c143207a2ec460385ed05363e020aec1e9086e2ecc00394a507160d1c0ae86f310723b6c47d8bb32af61bcc41787fd0686412c8759494868f001ca52838b06b62ecc5128acd068e145c25c438b9766001c29a8a250c3907a60068437051216c400385a70a0e118c0f494a50b06050c2d98e930aa6156437581af047e0e2c33786a101aa235446791cf118507a600685b1000e17b4232871b0efa18ec23981e92b09119600685a70b6210dc00386a1003e160c51281430b66156474981af047e1d7406a446386b625a44c88977125a2edc4c1843985a606ec65f4437801a054445a958282a3003434a82ad02a210d6003864c87971a542fa838b8c9a118a0a8c15120350bbe52a8a3b15062a641778b4c862b192c926400d87ce0032160c5291745099e32e8986842f085c4f686ff13ed085e380870314c507a60a194a4826f0ad4472406fa0764ba2006c38900de04dc006417d990a129209bc007023e31ec0be83b713d604dc4f2417d92ee25f409bc70b073101be0068143003d01864be897b176e25a49e6892c807f29f4115895a801b001c00f8061001a00fc651806f026e090c5f083b7133227dc4f28c3513f504de00384d70d0a07a417585bd008606040d68dd500ef2dc472b86c880df) (ReplayFast.packedGroup 6 0x906006808f06e201d476e83e704da09f408785a7014e0ea42058b6322c6074c1d680070c16183c62d807f018e225c0e28bc50d4e09040d18c2110cd0906042835b05de0adc43b408f801a0dc403a8edd04da09f485680a7000e061c120864b04fa09b4003808f1a62071412cc0c7017201c48e14241801a0dc403a8edd014e061c1f3800706b60eb47b881a30c9609f4136860107ce001c5a8808f1a6221a443541878c1a4282087d68318e5029e00683e706e2001c0538f811762183481e40a7801a01d41b8800707ce0d6c8b18edd03a6029c323810f008601240288b510ab23dc43958c0f1259043e00380a70c8e003403a837107ce03641ad83a908162d8c8b18edd03a60eb41c1812d021e052423b82630b8a027c12384e901ba068c2a584ba8293459c0138cfd0b06514c0de8958821f0034053800707ce0dc41d4871905d5029e003800d00ea0dc41f380d91dba442c136827d144a02e406390ad0a36192c0389187213212ea03ac3e107ce003403a80a7021e061c0068075014e043c0a485b70a0e39fc3b785ad048a0dc400383e7007605c4311863d224e1634b778049182905261f3800d00ea029c0878149030f061c0039434830f0dc42f6922704fa45520a4c3e700ea16dc147810f000e061c79b804909ae378c0a481d9048a001c1ad83830c9a163406e418782920034053807506e2001c86985330a6e076468285ad018602e4120807f05e50526053807507ce0522087c3e700ea00341b880a7030e16b434582590dd617b4096804d00a20c242c6868b04b217b4375812d00a2001c24a85ad227e0dc40b891d3021e0d7412743099e5240ca0c3c28f00ea029c0a48187000e0d6c24a864d0b1a2d4439f418780ea029c0a4800d06e2001c13e85ed030e4554040807f0172030c120828f05e7163461082f2851f16b403a4149801a0dc400392270a5604b40a4828e84b354842b9863a814f001c053818b84a63a34a64871a814f0e34053410f848a2d3c4748862814f0f9c0c5807504b216dc0878309014e0c42184c00d00ea001c26b85c1227e292c8668685201a064a087c075001a16dc0c5810f0b5a216c44d88a710ce22c439c88b685e721541e0885c84b3062c03a8917001a01d42db810f04b216b48654259801a01d4087968304b1043e1b8810e84b300341b8875d021f41ec087887083170f9c0c5410f821e05d40eb840d0761062e03a852b001a0dc4893800704b2062c141828f872651520c5c0750a5600341b891270c1a155a03ac38d00e905c63458c4d1cd904b60038f7480eb0f841f3807481970c2404c8d4c814f504c482407580ea04b414786eb0e4600341b88007014e44fcae688fd019639fc3a3965b081a0a843af933f1f023d8c5d4863d050648fc02484d28197003414786eb014e44fc1b880070da5029e03a812d051e1c8c0068371000e0e0c1ad80a702e2032c7b1853b03160c5421a80811fc2074c20683b102b20bca21ac24501b90c56003800d051e1bac0b8837100923c7a0c5c1710869032e003828f025a01d40658171030a1bac297855908aa193479b938082e30a3c03a80a702e2032c0538723051e1bac03a966500de001c006827d092a09140968371031600b408d8117220a2394610809f0066030425887951eae183c266418b8e460a3c375807501965994037800d04fa0dc429e90a1173e2c9426980748197029c122800706b604b406586471a1a35cc65488e88197029c03a828f019605c6865871e81970a3c375807504fa029c0b8812d0e46062c08d80cb04c6027a065c00706b6032c12283830c1e03720c5c273000e0c520b8c00d014e0914003835b00ea04b4147872306e20e0c29685310ab20764229915b0c921cac06e8f1d230d029e03a812d051e1bac391800d0b4e16cc2d880a72cca209cb2d8171051e04b403a800d0b4e16cc2d887230dd6029cb3288272cb6118c4328507000e0dc42ac915b0c9a1e548c38f2d0bba062c66f446380de05c60b88273804a00a429e417199be058465a85e0814f169c1478007014e1df40c240a7801a16cc09680750b620dc4a0a828f0dd621942d38507000e1c8c2ac877d08aa192403991871e5a37c42ee866b2292102c0c5816080eb0f9c391828f00ea599c09686eb001a0dc405384631cfe3f7c206886502e209cc122874700764bb48ed8c2111be504c47147478d16123c31d4463814e04b400381711f825ad4179c4950ef509ce14780070b4e06120b8c00d051e029c09686eb06e2001c75b8f3700a21562053c075000e029c3458d270c7a3132053c28f00ea05c40538007001a09f409686eb06e2145c24a8fcf06e23adc3088629049d029e147827d014e14b429881d90a5e05c4122812d0dd6001c64780b901863ab4432818b9842476c42a417180ea3dac0b892ed0e4601d4b33800706b604b42d38a0d0a0e118c4828ca918922b845f18cc30e1a078c3c3827282e301d47b585b1025a0a3c2978531191e02e40c5407587ce04b414786eb001a0dc4003807502e20bcc3a382450c8e589ca2242f3801a0a3c3758371000e0bcc3a3d13f0da50bce147852d0a6207640b88075048a04b4391800707060d6c32392ed01bb35cc6348d5319a6343460180dd05e624ba369d16f1d6d05c614786eb001a0dc4003826d1d6e1dcc746811710f901d6096828f0dd6))) (q (ReplayFast.packedGroup 6 0x13dc2e2852d25163e049c6828f0be2116429bd053207a36542c544f583a24b7218ac57f06291296295857f18dd120685782d8886b54dc89c408f8dda0ea421a8169011d11960b785810365118e1718e228873259453444358dd6451a1d8c5eb26d50d7629584511e920d1e22c845125e10c86b28904120a610b47d743158a563cf4a95831188a215420f4c52d03d23e02184d49923390bce0db96b703590bbe2b385e085bb14ac2bf816f28190ab605f82ac85b343bc10a852b0afa0b347a4814a808b05bc0d99639008a541a156c0d32a9109ce64f8e3284bf05bc2c0901884b34f1c1d542418d0a2342107c70b12f107a6b5393b683af128459c8b0a837f128405482dd006230ec2d081190de106be11b823f073506060db81b3041e06020cad6ab01ea06c20c5ccd707d9061e2508b0b17024ef4275836082c30a4c0b04171891619bc80d40a5814a534464041499d460f1a06dd55901b5043e515808b134503f61db89fe81b3387494740a79bfa13d203ac3411a5d018611b821d035d00fe6548bb6801b0fa41f0800d00ea018401f80a707ce0c640fb816f000e036479b86230642159ca9040a780ea003401f807d800e578201fc3e700c200fc345807503ee003489f837122c6001c7e0807d0b76169c053923f08e616141d18283002e04fc02180d5036e03f412740d9800e05c203ec00700c201d4006913f06e2458c3af8061007e001c03a81f71f82003489f8b632b060dc48b184d703a616c403e853d025a005c09f80430092014406a920502e208fc7148c0f129a25244ad9411128501f689f837122c6001c0a4403f87ce01f4003810f01b2169c5d88ca3007d043e0c3800d00ea018406c807d000e135c1b8913f021e0e2c1c680431cae06da0c3c0d900fa001c2d38bb10b0900fe5d9882f0ffa514453e803f1df6285a087c6850f6e19942cd86f081b301d4030807d01b200341b8810e81b3001c7e084d7001a44fc1b8916301b24b8c4f083cb0a7a05268b48143002e052206cc00d06e216c4a0a8007227e45bc1d68fc109ae160c0d1853d0c9248fc1e58d0b097501f6006807500c244fc1b8800722de0ea476e807d030e062c1c6800d00ea0dc413e826d051e2f14003956700c2458c0e9913f16c603640e281b70e3220ca06cc26d001a0dc400383830c1e03646b0418b801a0dc41d6819d090216120c3c07d001a0dc40308075021f001c89f91630ebd03767c186bb049d0366ab380dc80fb0e34006837100c209b413e8075000e44fc8b78edd215a458c03e80d9037e169c05c8273030e1bc43058f9d1f0503662d38075001a0dc40038061227e45bc1d681a31ee201f42d8826d04fa3b748b181d3021e42b45b1818701b23b4498c84d30c3e0ad44af894b1292250c23486ff030b110c72a40d986e216c41d491630e861cd203ec00d00ea0dc413e800700c244fc8b78edd04da043c8b48ea9144a1d72030c3e700ea01f4030800d063205bc2d682a106e2001c06c803b050604fc0288321035a402c931864d097615a485340d9801a0dc403e807500c20c646f1966702de16b476290d30a4614cc01d8d05141a2f140d6811f1d2e229a030c3e700ea001c0c280610076036479b813f00a206540d98f830ede566438d4061830a003403a807d000e0d6c1b883a9075a3d2c71f8061033a066c5a8834680c3001c0c58fc1001a0dc403a91631dba074c03e81851e960ea471f806106b6169c1c1819501ba0d1c5a88ee71e29065603e807500c2029c675418b801a0dc403e818500c23b9c8694185800e193406cc00d00ea01f403080a70b4e0dc400390d304da09f438f853b032a161405c8897178a01c40db811f0fa9029e00381e880c30f9c1c680d900c200ec03e800d00ea0dc400380a72d8218b43188695283a09040c2806100fa00341b880750076029cb6080d90c5a18c434a941d048209cc50685230d3e19bc1518de3000e458c0eb8611031610fc0b48c67035a0fbc1108d0f18663be489590bf06b614fc15682d91345090601d80070a6214bc12096ef0092014426985590b0619f2120c007191e184413e8a252132096206cc061007601f403a8627071a029e38d876f036606b42ed843880c30e3400680751dba01f41b88007014e03640c58fc10a7a018400b812c80c300341b8807d00ea3b7406c8007014e062c7e0853d26c63d2c1ad8d711e2a35840248b51252201820c5c5ed030e184206cc0a700fa001c06c8027002e459c2f6916081b3001c006807506e2036403e80a71dba4e0437585f91ac2155a053c07d001a0dc400380a70316009c00b827321a6459a0c5c0070c9a01f4006837100ea0ea476e8c8f1fa21c6493640a7801a01d41b8800706b6029c01380170172031c8b3860f144a1e5403885590a363dc40c640a7800e003403a80d92216193203ec00d00ea001caf08007031601f2047c25f1a620314153407d801a0dc403a83ad011e06640ce800707ce0d6c03e8d7308423432047c00707ce029c04786471f8209042d382ef00a215c2177c461094909060038075001a0f9c0478fc10c8e029c1b883a908162d8c8b18edd03a614f409683cb0086012402884650d423dc46078932811f029c006807506e2001c1f3835b0752102c5b191631dba074c1c1826d04fa023c2d382410b0a0374147cd3118b5037603f8bc501b9) (q (ReplayFast.packedGroup 6 0xfb25b5c601000e236c381903d0b852d6e379903d11ce20b43ed87030aae148c5ad8b6a8873239c21c896708662a1a5c2c52f17011a4e2bf86928f83277c4e587eb1371157e379882f0ffa0fbc21f86030bc61b5c7c98e670a962d744ef41ab87d606aa0f7ca71147213f48e541ab87ca07bc300813d03560e4c3778c9f22c6148c0038ebf23ae3984a1f87c1171e2e1414b91e302ae504c4ed86f3105a4c1ca3a87db14ca1b5c2af4b8f8c02001c75f943f1c2d1f065b186eb027a0624333849b072208e404b87c087270e4c0964b87942656e44e844bb941e56e44e641ef897607ba5c2d1fb25212e0637786eb053a376c3d28a192b492da654d8cf1143d12ee09e83e5157e385c81e41ab96d22dfc0d583e5287e2784a098b811c4906ae09e81ab0ab210fc71283e5287d06ae09e8e61000e180446d85170ede1bbc8b18c9f170a191439584bb0356028c3e04b85a826594ca1f8b631c4a599c5c0c44514752dfe0038b6f8c023afa5b6cbb31c492da673080070de618045b688e7183651d471287d90dae1b8c2f2843f0ede2dac5b44b6d827a236c81e4b6b8dde376c3d2815707de157c7338a6a96d3111451c4b678e0a2d325afc04d050d2d7671293ab1699069e0d381a123ae0ebc8228299052e0e4c2438e2701a92d5e24d8fa6969b1bcc98d4b4b880a31fa5a3c5152ad52d0e33793ee82d716040b58c44967322d42c0823b2bda01a414348b586f222d214fc3e10a1e0fa400385831d52135c81380ef035e064a149c58322d2143c7a79027175608fc1b084ef0526173488683ed03320a7a58bc5831e9e0a5c1bc85b3193e0eb466f8b3893f3160c7a7829706f200ac00d875d162e27e42fb89e9075a28640b68cdf04aa0b2c59c81b7047e4c5459f84969673160c0cc85e093d314b44f48b39256e32446ca4b398a5a27a41c9837725a9036606c962a965f05b450c8fb8964b19049894b21a906178258fccdd07520eac1508eb888db3c8c7ce80f909a90ffe0b791e32c7254ac23683fe963b0a74af18cdd26aa019a05ac0b52a2906560ca81b2963308546b682a10c412c5e2c184f38eba17dc9c082a11e9d0d2e14c834b059d0d46288809906a22c7a16ec551222a1562109cf3d09e615fc16e90dd042652b401d95ec961f00c46468af0960b3b7401849c9939226dc14c8edc95f716ec96b8c9f22c60352578c37b02d204cc5b74ae186e20094061831f28352b3ea6490b30d912b365cf962a95973a341d64ac98c021932100c3ad075218ec0b6820081cf0a742c094ad183216bc2d680e70d252b1e0b7857f036a2f143104ac1a1ea17823f2c5150fca43d255ed0bb27fe35324ddd13f12ca1a1476e8d4d137634a41314aaf96521a6434b8a78953f0a744b285b1104e29e666f80d51bae026458f4a69819e03443564a5182da440a51bc58505e6425480584792a1d287614e8edd00cd28660698337245127e614e87a529560de488349e98a5a3d8c6488d951bf5278e1a9913f12ea259476e8d4d201a0994137830d00620304b42912a939f11348d9849f168d272664689b706f605a4099949f090d26de6468031167a11348d9849f21224e4a4bcc76b089a127c181c30309a525d685d8425043e40324b2c40d1ec9256620a9044847b10148f4423580560de48044167846a08f40b34571810200a406280c70ae207120b3c1f909a2021424d81668137026c91145718ae211824aac75d19d92516339905527462c8442544eb81a6126c7d3849b09d613324a0d1b30cce0b940184933a5ba414a21bc727086d24beac88292923b0e44b3e491787de570a0b5c50f204e2eac0b5490f8b061782485c1bb27892416094838691fb0ac483048fb9fc206ca30acd850c2a348a471c6f31bbd23664a08b0b0f3e19bc46c44378942391489081c509f203cc359866f0b7a19a42dd84368f7f143c94c92f2860b143c34192372b050736876850f09423914268804b01320c2c18286c910261efc0e6839a840f433434284ed16161bac1038424815b14b40568e4491c319bc61e48df8cde3f9a46ec4a10c921e3246dcf772bcd23664299274919b1c1450c48b5852e39ea053c5a30b021bbc37685af014e58e2455c01107d9223e1158709210122162d983910e3616c47ae4349a06a0d241998318910730bc79e486b880a39fc2e08feb03a921a634a829d165121562d98685219a2152431c66f23c921762fa8d3290b70fd47514855a27e300216dc8cd05b52126ac195550c3920ee382882c90571fec83247e5819e0cbc71147e3811612345fe47d58bca1c2ca3a47c98bc615a23dbc66f16511e5629491cc8eff17948c8477d81f2146a1a4c00d06911dee296945c8ee700b48a2476f9cc2397a2adc55b1f411dae2fd908e8ebb14bc442410989de04223a4c6f522f11d1637787448e8f1c1c7fc47438e1251c239fc6f316ad1ce637d8e90825b04b47b447358e121f221eec70b0ecd081e1ee8b7c80f3081c03c472381a62e92152ce2f05491b4e37d8ede8d4f1a5438d469fad12450a33ec23123be1b2a318c3772722434a316cf3d0c5239ea311c377080a0f947c08e8a8c3f301c296905319224422265cc070a5a34ca119c0c10466132a2fcc40b053252b22b9c45108b2301c66e91f11a623e022b8c01704721f8a2b4d101281619bcae0453f86ee5a44202871b1d3a) (ReplayFast.packedGroup 6 0x19142c185a50e0637fc3d18dba87b7160c7a788b513f1056e03381ef028200dc2c180070c02056c2d685b10496191483783db09960a5c14344cb800e0b3c46d877d2a1d0f6e322906f000e236c1638f828497001cb2983ec82b7019c0ad81ef006e1804125830391ce1e22125c1410b0624e482983771e32117a0adc1ef028204cc6ba811f006e18042c1824b11ce056c300858303de05040998d75006e092c473811f06060fbc1ed444d885a136a1edc0070de620e46e88601050e0954a3a8b4d106a277a181c29d295604b2125c52d09964adc49c41ef8b064cb437781e90b66327c2d880d5047e546a0f4d10d11ce06ae2c18e2c8337160c2ac800711b5056e0038b6e821339445994067833604240f4815b00ce050408f81ab000e18040f786a104672bec5b580992d0907be0cd810903d2056c8578133028206ac1f185c328764b5c5c74067a15e0f6c033852f139d056e0f490af033606ac0ad810903d207bc1f186f3173a07bc1f18bb3026614b4b008faf22860d94003811f0de620b441f8e510fe60e1c5db41ef86a604cc0a08067005e14bc0f784250d0a2cf41d08833158e26ea0f7d0af0465056e30081ab033604240f481ef0a2e1bcc3228c1d11a62c04b2a882f088a1c9c51c815b147907be03390af0de60f8c3bd81ef16fe50fc705423387c61dec3d240678266019a0f4c1ab021204cc0f489e9033605046ba8439023e1bcc1199413287e4a6c47b4233889a287424f83030ed507a60cd8109028204cc6ba843917da0a740f483531e4219045c280ed0c6e568412541e98356066c0848141026635d421c8bed053a1bcc1198bb3105e1ff40f485ff179a2dfa2ffc1330a5a0c84b00819d1c3a0ebc38c863a88730ddc1328f8c83d31bcc9ef882f0ffa0a740f4867f26922dfa0f4c32103d206740679515075d08ce5f68141026635d414e86f3165221a434b82330bfe0f8c5f68869053a08cc47388390fbe3744594866f170a15440ce843928620eba2ffc007229e0f8c77a866a8213066c0d586010c46042489f83530d260f8c56c91d704de25d44f18cdd052e17fc7c08b0e95b3066c0848693008a06ac31183e306a61bcc56c8b75207a2e765bf844516d92dfe516894314021e545174b75887e2db256cd13f117e2af4131903d0ef63f6a084c1ab0c46066c300810923ae09bc56c8a1d07c62dac1328b0e96d709bc66e852d07952b66137869587c6001c66e826500622c3c0b484a107563bd45ba410983561804379851702121a5432288d32caa10fc222903d1791234e51d8a8312c22a6427e8b0108651a56084862303561bcc14e965312ca3b745d981d3105e2e9c3fe8bcd17910426311819b0de604241f18695207a07bca1f8e0b17911a5621f819b0356180456c95f70ef6019a084c007053a21a434a8fe7295a234c2bf81088cff2a0c4b08a6514e619fc50f49c984ca272233fc22b0a5206ec33f47a58de607bc47386f310721f7c7058b7e8d270d4c14e86411dba5a6c033806b23ae533a311c19b0c461a4c8eb85570a62019a349c19b07c62afc70b46238336188c3798693087e40f45b546938de60f8c55f883f24b61fcc9e88a808c47066c379829d1dba188c473882f0ffa1a4c2ab86998a5e019a349c43f0c0d188e0d5829d0d26066c379903d087e08cc9ef883f0fe6595451d9357150508ce2fa8b2907c607a434c95151ec9066e0d586010f4a08cc0cd8285800e171c1f68377080a10948f483ab0c460a5c7a785ff033a475a0cdc60104661e940038285023e2e745f0864503361a869cd8ba4833742bc099814107b626dc0178379052e0eb4378819d033615343504be18c022e7408f80072ca62fb4720943f16df504c5a689da889b0504226854d19ba2f82142c1ab04662dbc3008b9d0de650f4a098a83050a29ca5b7c601173a439c5b78405073e1c6c131839097c3364c6ec4ba3800e2e92119c7a5035608cc5d1499d905e1ff421f899c97a305a47068486971f0a5c73183a881532c2c05490291f1208644464b5b91ce2e92381c3db030d157eac38a968467001c34982330c82106438191d70aae3d0c0764233853a3b744f4869311ce001c2af811f02822d6c1bb932125aa14bc2a68b8f04664dc49484b8f87de35d437988391ba2001c4a0866f169a1c5c4ef4b5b8de6239c41c8dd1169a1f022afc29d1dba27a4473800716de4c84980855f16b52dbe00383ec8f4b06ac5b787a496ff28b450089432b7628ba5b7cb6f17c22dfc5f4939b0f112dbe5b78133028235d45f68f212ca6001c5c78bd097db22d479e846f1b292f463798bc9088a21a45b64b8f82822e3a5b7c00717a22dba5f4c20b13c12dbe5f0878916de50fc105939a97c728b42348a3897c3180428b86450f1230745804bd18b8e0a74b298edd12ca074c5d386f31792594c14e8edd12ca074c5d3943f0de620bc3fe8bcd888a181a5e4ca3d146628bc6df91ca976f27444df8c2912692ebe003860111b52e9e469903d25ba16ec7ca878a974b1bcc41787fd20ca2d344ec47038266050400386010d2619046ba80ed005e0a1a022c8b50a5615fc381877300892dae47394a103df07bc54047a583562dac3d28ba396fe42bc2e14b9d800e3afa3d2c1330282047c30080070de635d45c788e7050e0de43d283ef28ea2d3436b8e6713bd2e3e29684cb256e)))) (q (q (ReplayFast.packedGroup 6 0x29e42d680f3196a01ac583845b212206320ffc06703320a6c03d80a1115e2afc379860114b2294c50383f50df2382c5158cf90f7d028603d829b00ce02840ff88f685f3111c533881f152907fe223806703321bcc96c81ff06a222145d986e883ff1804322845b15e610e2050c07b115e019c469407b8536066403380070c02039c14e8edd00f60d4c32088db1e421b14349826f08b64014346868f00d603540b68237075e49fc1f580a102a6309c01a407b8332039c14d80670de6180403d8a9f200a181c3ff87fb0fa607fc379882d245a1c2c70741ff8042169c522407b80ce066414d88af157e0a7407386f30c02296452b8a07148253cc37d807b200a251441a90d080f7290437d807b14aa1dc482a407b94821bec00389c706d2228c178864f165219bc596871309fe141427d884b109e28ac3fc87970e4e2abc301947f0d6a07fc2f4833f00f50a6e0cc80670f6e0be42d9913f0b6230dc6c380d5010e03cc85d829b13464d84a148a54958f42344e342f980ce06643db82f9115e2b1a0b5c007167205aa563cabf2942294a17ccabf000e180407388db200a0be44e389e9a766272a46dc641053a4bcc818868d1b0e05b410f83ae85f351ac32082f9088e51ac5b642f994b2268c503936114aa0fd41b485e70eaa3e1433782f925e628aa3dbc7b711b6019c0cc85ad11ee42343858a1b00be282247bca530faa281a46dc19901ce1edc03388db11ee278e385908c91ef111c99185a7141d236e52b89a3140e509c7208a548f6f2afc03387b7211a234e52c8a5314ae281c1fa95c28f6f019c0cc80e7053a1edc457cabf21191ede52c8a571482268c50394f30df6509c52a87b710df43f49f348478a4a3fca41ac7b714a920863828ee88c6b3de48f344cb888e132a0ccc1990a83111c2a0448582de0a743208f2a833312140cc8067000e271c31a913f171a16fc2e08a071b0e0354385806b0d26294c7058a2b023a4c1c52a46938c825a6a31ac0670332121452c80110d2605bc31a8a5320ca1be476a469387de21bca794635853a19043bf93011bb2568c31a8a55140e53cc9b083650cde46c2242c485088e019c0cc8485087e18048028a410b0a1a4c89f8f2114a611a437f905f0cde1c6c206906f201a543a349c693148d207e23486ff1ca912162a084848eff0a74592477da7be10e2242c067033229043be8f2114a611a437f906520be1ffc33787bb090a13e4644477d948e2904349c6f30a722962162c77f1012201c427881d058913ae3f7884b0bf50ee61dc921c87bb448427594091c8906661ee819900ce1a4a019c04900651c0e292931f07311a4e349870300221df23d2c6f90cea20bc40f90d08f431c1433a90de8efb111c52389a314a6140c3d08dca8e071a4c3008645087e111c2c28a471482294c23485031a4a36ac6fc8db687bb0a740cc806707ba30640088693088e1bcc52389a325a2281a350c82112cd1a66292883f10723fcc3f98dd10bf6259a1eec19900ce1a4c22386f3148e290434c89a307d625241ee84330e16281a34cca470a0622bc6e54693888e295a2fdcfc90e290b1633a82c481cb17ec072467f8942136a29cc6fb0e0a10c69f8908087bb594c9908a5907de4a4a0d2c5e50de6180c92d87ff0dbe49720ccc067086206941ee867f03310f765238a530a064ddc4d183e307ba281a0d2c431034a019c29c85418de6150433fc6dd0dbe317a29cca470a064ddc4d18011148e1bcc8e58a452caa29542fa83e310d202a429c8b808863019c52b843109962a52311c5ff07de0fd48128377144517fe1c08a94899710e46b28fb28863019c52b843108731bcc2a044318e0a1c2c54e965314450f6e3828675108d0ee69f0883c8657140c6cd42c5a572485a0d2c60100ce401422d8517183a2bbc712419b85ea4d842258a3b2b1e28020ccc6f3105e20b43fe87cf1f6640fc529415ba77a0caa033c0670b06001c0ad803703323d3c45a826505250666033815b006e45a42c18601110606641f1835312720c0c0cd829d0b9a07a416286c50cde2afc3798cf30e5a3c5a0cdc3530c02066c13282cf00d206941dc43038a1a13dc364419b8c820f8c8b48abf04ca09bc1dc811f17450666033815b03320a7414b8601006e45a40cd81411b2a323421c830283d305b479a419ba21a0c0a0ccc601110645a40cd81e90b0614b48f1816d03322c820f4c583175e15420d2c88322d200dc2c1800700d6069471885e1075e087c28683db0b99066e300819a82b7019c0ad81e905bb160c1328f4e83d307a403385830b6216cc0ad81ef02820b7414b82991b2a323406a8551250e10c41d291c085bb019c2c181e90b6218040ad81ef06be16cc6eb82dd0c8a0b3a1afc1a50efa178216ec06702b607a40f781410b06169cb29943f04ca323416e41efa65a14c40f741e980ce056c1af85830de618041f581e9028209946ca8c8d0aa210fc218843911ce20fc3fa925b2caa1f1c40d8a39152a15a454944398b06154449c83771e310f6e49c85a508010d7e2c180e7053a17dc76e81ef028210e455f8b8505bb385c2a841ef8d324cb20adc06703de056c58b8601006e0f6c2c18f4f052e07bc08f80070c8a0d7c167806b1c620b741d7843f16b61694381840116d90d7e2c18f4f006e0f6c45a81ef28b6132ca36835f0a5f034c2e644cb8c02) (q (ReplayFast.packedGroup 6 0x41e033805f000e08bc08381150b660be489f85b11b0e035428a90bb0b4e0cac8958099012e0fb2195d6c30cf2051217cc05f020e001c0b98145045e1c2c3798ac305f20644ade883c85f3001c02f817300ce041c08a85a726d216cc0a2822f0e16221405f82f90f12337c73b8e2485f30304003860120ea141c0dd864508f228c208ac00702e6051437f86f324f210c40038173028a08bc08a9369296e16543ec4115800e0514117870b0a5a0454705832b2d8504560a282f91585041e003805f02e6019c08388690b4e001c02f93690a52019c117811508aa41d437991cc88ab16cc4138cdf0b62115406a4115800e4da42948191045e1bccb6181151efe41d208ad369091a08bc1f58c770581041e02f800702e6041c0c8811524f21bec3798ac308cf19cc78b4107800e017c0b992790df60a74117870b00ce1bcc2fa810726d220b429492930fb63c5c1f7866f075e119c31d446199be115604b912a867f001c02f814524f205cc1628ac28657143c25081cd1d620fb217cc2c524f10456320829d022a54541949170822b49ccb7d83ae820f16a42fa829d10ca0ebca76841520263a840838a1880cf017c0338115000e051400384cb0331045602f8601022a0be41bb832b080a08f41f2842526a22d2c2db886a8657017c033800724f21c14195814485f30454003805f00ce051417c833f0b8244fc003822f0e1616fc06a8e0b2d86047480688ab16ea39e2218c19106a319ec78b433f80be001c0338145157e49e4195c2230df21bcc21841fb83f6328217cc00700be019c11a8173028a088c04a96c3045b11146e18828812b05cc0a284690b16088c04a875d048a41d423b917c82e7272c1de890c822b019c0b98114828b05144904173800e017c56182230de6140c0b9927918da1c242db936882e7140c38287a1260624820a2c3bd13b10456003805f1586019c11186f30c0219142c58503160636dc28b8235012a10cc83a40958eba33b422a81450ab1019e379829d00ce045404a86410efe0cac23895e327be20b43e7817326424c0420181750aee361c78a869282e7001c02f877f03220cac93c86f302e60be4379822f077a0fd44e389970dce4ca204ac05f000e2b0c04a965324f21c1411186f301d50456033829d0a5604543208471045a0ddc9909301080605d46c392d500861a4a116c067022a0cac02f80070c821dfc0b9822c86570a7432084710b821a2c89f8d871b421b1c07c8692845b06442f3870704461bcc93c82f9077a08bc4cb83f5045a4c0ca738ecb09f24bac80042f991fe23c4a8088ec82e719041378b1c822b019c003805f04461bcc5618503012a0ddcb29941f24f24f7c08a8190812b001c02f8ac30446017c00386f30a060254117870b2605025628186f311fe1c2c636406780be001c37980950efe064403387072ca64c8493c83ef05f1019e04a80670efe2ecc003805f1e4205ca0c8d27713b505ce379882d10721fec3e78dd10f820ef441b890680cf017c04a858b0c82106411a829d02e6019c2a881912a4600c421580aa85f320e46e882f9077a55fa17cc71512190b0647683bd132d0256003805f053a162c04a83772ca64c04a919279022e042c3828553211a0666a398906812b001c02f8095045e06643858ac683330ef411789e3120d0256003805f1586162c11a829d0de6019c64685510aa6064404a814a83230dec0858dd8812b25546c78ced0a2e30742158aff1de6437a033c0191e621bbca91405f80be019c04a88cb0bca06440cc85a30e4a22c20ccd0ed1142232c06380290de6180423d88ad09b211a42228aed24b50646033805f012a232c0038889018a030c0148025002e009c46a819111360da40cc829b8b0205bc8ac85ad12b258e20ccc8cb115a1bfc01480c708f623542f2808501021bcc3008645058a11a446b8ccd1b46169c2c888b0812b0254876877f1142233c050c4452ca9025607388ad000e222446a80a1012a226a050d6912642235c1f78fa30df659a446740958de618043858095114e14947f9932b10ce15c44504095980e00dc458879510cd019e02f80671196028446a809520ca1ffc3e98029004a005c013915903323cf436f9329114d025602f88cb000e22b44448017004e180404a83e3050d025637f85e50de6227404a889a8143017c03388cb000e22240c8889b0e1602840ccc029004a005c01391591e7a42344534191810602041bb969107be245c46b40a1915a1bfc2f286f30e1602561b4807b1162301c38188a680f71bfc1604067853a031406180670c8201ec73d8c19295a1954345841480f7031c0618f210b95019e14e80c5018602140418067183252b420a8bd52826233a033c8d5116e031c05c8029002e1bcc300851f0a06472c4588c07114e11842c284470655017e0cc806700f60ddc0508b8d080a594c11e8c9f075605a402f85b30b4e0ddc20289090b62035414b8425186e0ba49a8809503a9017e202871b0cde0f8c0c8844705f20a6c7d9805f0ff22d144d2429ba622298a0c8ca5303222902050c0a100ce07fe2a08a5914a61c14a5040a180f60f8c0cc80670c0202843bf88db200a1df49ef86f3230a2952050c07b26420fbc14e819901ce019c2a08a5914ae268c52086fb10de59a441a407b8332019c300829b00f602841a981ff0b6644fc2d88c371a9a) (ReplayFast.packedGroup 6 0xf84a8a41d981220f9c0f18091071a017c1ad803f0c020914048800d06e21bcc1c783e1157e135c12e8613021a389460d870d0a661e1c0ec8ac919ce312c66288e91fba10c40ef82b884bb0d6c01f864704b9078e04883e901220f9c0f1438b982e51f2162c6a305890976122825d19ce244ca6e434392460f044c841e381220e34300805f007e0d6c1a1838b1f820244006837107c2078c1e28043074e0eb410d841501a60cdc32693b0874f0a8c1d39512878b135c7e08f371aea0eb410d8a190829078e048837107c2180402f803f06b6319c1d48fe11e6e378c0248ac917ca312c69b8d5b198a0f140f1893e8717017c30084d701220dc400682452a4600ec79b82a3009201341f0838b074e49fc588891911ca08ac615438b81220dc443e43438c02017c1ad803f0de6191c573882f28ea1c9c2f28a81152a4e7c4d642c58f4635da12ec245083a339a048c05f183e02420ffd649036d024604881ff0ae2097416285ad139600dc98889c6858b07fc2b8825d012216b402f94f7006e4c44a51425d80be02440ff825d126a198c37985ad0b4e272c4e68529239a1b9a12ec05f2546195402f809103fe1bcc2d685a729ee4c7429483bb239a0f8c4bb41ff83fe277c3828ac70caa0b1402f8571012207fc4ef86f30c020f8c4dc84ed07ea220c12e42c580be15c404881ff13be25ac38286f30c0219344ee948509b22764a4689bf071615bc4e341ff86860fac02f83430ae2024401b94a329761c140ff8439245507fe2b8809106860b1401b926f07ca017c98381ff01b248f22b7c705211913b62c1850f204e3d3c5d58b2b06f208a48968648858b017ca5d87050c0249f432682c5211a528a162c3bb0e0a02442b8805f0de60b1491584ff088a20fc4178b831d061f1c39387c924790b1602f838b215e263c16294f68717160c58c84f28687017c95194bb0e0a0d0c02f94bb0e0a02442b8858316b90d0e38994a282730b4c3858ddf08363e5a05bc39b0d85024604883eb00be181404881390ae2180405b413981220f8c09c42c387ea242c0dd82c28273017c09c94bb06860044048434393720fd4379825da526272a09cc09107d6017c30085710c0a024412e80b7827244fc212840d016e16fc2db8cbd12ea2f6a05bc425081a1a141f180b709da16ec65e88bf21760e2c4198ed70c3a0d0c2c28f3a816f109420680b70b8a13a43248e5c868714b43bd8473272a1e2a12ec09107c615ba09cd4132479024602f92af0c0a15c412e896b132e0d041a1857707ca25ac4cb83410aee44fc3798601137202444ed86850e6e04e47d389c70b6e122c48a89cc8aef24d4a098c1b0456276c3d38c5908450d0e4b58997297615dc1f28342841f1c1437994751bbe083c78b43438e0a0d0437989b907ea02444ed8c1b28ea377c4258ea284bb0d0c1f286050d2644fc2b8805f06861a0c37986010e5248f43428fa709161cdc09c85b7287e389441f94750fce1b8c2c98447148904e689f86851f4e1094206825d0ebe04e409784a70b36337459e47379cc204f412e472980be43ac3fb8edb077625dc1b4809105a6106c1e3425da27e0972349c34307ca15be02f856f260e48f22b7c05f29761c1402f86f318362d9c386947510960e143cf83bb0d2509763428c3f1f4e0e2c12e8f090add0d0e02f86830c0a504c91e83ed0686082ca5d43439836212ca09923d0de61c145b38e25107e51d41a1811f087e1f9c2f186d70dc640f4388866f0cca199c24582d10b26238c1a089828d070eec4b445778e0a265c3798935282620fca3a89db0fce178c37185e513b258acac1868309160b442c9815f0aed1c9655f86f3125a25dc4c08cab13051c4e0948b4c8dd325840948a548d8f294c094895e8c0b181432a86c70dcf0f8c4dc46c78c0a274402f948513ba1bcc964469392ee216ca3f46058caa0fac02f92af0caa0f8c02f92a30c0a1c2c7ec468d925a25f442389808cc7180414046558c02017c1404343969a528c1dd812912590ae640d877706864efc35c82fb01be120c39b8663057118ee38286e114d61a8452c45e9934604a449845cb92c6473453b4591891622422bbc9bf161627322b8c05f22710efe4e883bf1231150639487ca8a0f415c20e8e6a89c30dc45658c668873112c21c44d98cea20ac40e88fd0d69132e37c86fb12fd126e1b884d702f7548c746916f0756033c0bd420f85a2178ca9240678e0a083a02fc00700be4a5c03344718b5a2d2a237ce2528ea17948e84431935223b4113893085f34b5c62d42d98182126c2848360820f1c143d2406780be001c0338541033102b637d8f1680cf001c02f806728260642033c067015a0854877857d00be001c083877f00220b643b983e509c24574148410780ce02b475a843f00be001c2d692791586041c0a281159f661fdc6e89252820f001c02f8ac3015a019c2d692790e0a0854295857d0de60a7442e85f50eba11bc31d96c30cde0b5a056c06700be041c1bb80ad0b6610141f1871b07563e644328e4d07bd02b6083800700be05cc03386f324f21bec08a814505f202b4218432b8cf61bec388884d100e4c22056c007028a49e438281730de61804195850f015a4da419fd417296d0cae00392790e0a1e2217cc107067e0456003805f06ee180414e9321260208d4b2b840310e61bac2ab83e32bcd))) (q (q (ReplayFast.packedGroup 6 0x140c6e5881d0fb6276427689cb0da239c2074c6f70a06067c0748145135a0d1482587af0e121c2c5498a71143617bc1f28377171a257c7c08a632356294a074c6f70a06067c27680e906ee101411e8b8d0516164c33881910bde0962074c6f70a0603a45d9904b21be19c49ce40e98dee140c074853d21be16dca1f453d8cde14f437b943f276903a6160899b116a17e438582e701d2437a276c6af09da15c4139c377080a09ca2b8c5030ae22ecc338939d209513b6281819f0bde13b41bb8405047a0eac378828b0b2619bc80d859b0aed164e86f86b30dba1b549f14577a03613bc8b544ed8ae219bc29e84ec8ae3140c86f86b30dba1c2c36a881d1412201c91a453d8bde23447a28de31dfe44ca276d43f01d5067e002928313560d140cf96532576285a0cfc6af0c8a412c580819f15cd112600284ed0892136631f85ed053a427431b44498a06112436686cf0dee277c4ec89971b963a9433a881d07de0fd440389b90c320ddcae544498a0611244d684d9152d13ce1688dc08893140c22489b31b960d14411904b0fe62afc1f2918d12cd13b6281928313562a4426cc3452415120e55f88e727be11be1bb85ef2ac5112628187a08883174477487f10e0a1b7c3ed8a971ce229aa218c75d2276591a1e2c4831ca90e2e2f78b0a86870d0c72a4349a1864fda1a1c7db064f10fc3f087f11d790b5638282d505d71bd43d242d593860ae637b810684a33b64a3d8610849b17ac3814121a0fe17bc054853b2265037e7e48e6680271c142928ff30df60d1485f882f0e060e6422484410f0a04846e082fb04a2004c39980df209508969238b1b041f21443ed87f10bf5074e12990b4835700640168175016b02d46aa419b86ee05de3088051192904962fa8de328ad048e14395e725c90436607892a81930a9c5ee832c8123113c22b8cdc80bf11642a584511a65003e37a86f713890016300805f01220014013801722c90016048810d02460d2404883e7000a048c086809100be003c30080c9001a4f7c379838d024a514cb1b90051a7504961c683e1053e143c7e0923f09aa11b40248a5104522c7a007c0c9007e0d6c00693df07c20e3400781250de620bc3c28e252826066c4d74125801a4f7c0d5400f8c02003ca9d86011f82193491f8d372a86358a064c0c907c20362064c6011f82135c1b885f50de20f844d08ccb094214f4007c5830c9a13ca002c09107ce02441c6809107d2003402f8601000a136400787571da205da007c60100be024400683e1000a13640078125017e03247db86491f3a2d420bbc60100be0244006810d0246135c1f0800509b2003c09280d3019e2afc1f48fc10de61d5c77e94ab265a05dcb0084ab133a48120bbc60109b211bc287912a824b04948038756801f094c193400581220f84091800d00be18040bb800503a6033c34487571dfa003caae41d3801a0f840bb81c386e2569c270400580be024400683e907c205dc327860109ae191c01f835b041e312c5a88ec900862f948b391c916260bac12680051a6e0cdc0678d5b03a61d646624177957e094c0e190b4819303244b44125aa9a4b7c3248f12824702441f4809107ce05dc091810d01220dc402f86f30c0208941f094470572049416a804900a2168c1a142d586e25bbc0968575075904962d181248573017c04881d9001a0f8455f86f30bea54842ba91e31bc6560c3338b43057108961b891ba82ef02441f4809107ce0244006817727be048c086837100be180411283e1050613b426584d71f82548c0ac82a31e6e01246c182d509aa48146f7838a8687132c276929105ab4b6c0f1428391d60b54496422580be05dc048800d0c020f845d883430e4905de04883e700be02441b881230bea3adc00686f307c2036455f8de3057200fc333866f21b5048e02f809105060dc4300812307ce3f041e5857523c63a341d5412591d624b44c1897712fa0894092874a824702441b8810d0506180402f800d07ce048c1f084d7078a006c19383ad075205dca76955307361d5a1e2d6ef16260eb41d487e50789048e02f80910c02191c0068431007e0d6c57381c3024510c602f8091001a2654382843089970f044834327a9920a9c1938756819326544c784cb132225dc33d80c889b3191c24dc03f06b60b121e2c3a91dd6033c1144343a82613b216ac98105aa25f2141c05f01220f9c300849a8247191c1ad8343050642d409143438036094c1758b51277a3ab2107cabf0861043604883e70219078e1e0890283b3078c4b4410d8122003402f8601021a3f040ec9035063201f4129803b09920f841d341d981220764a09820f07c202440068abf2ade212c06c8b68841f02441f4805f001a0f84a098abf08620d0cab7947510961b5c2f28b69152e0d041074343926226a44d989a5245e266a12ec9a91366269428389a2821b02441f4825d012200341b8805f0de613641a183e1157e0f1441c9475021a3b6c37285330782249c47288ff254e24421a1d41f28260d0a276c3c112451366048800d00be0f8455f843128ea17941e08920886352844c743c5957e42344be425d81220fa4048800d00be09741e28c1b10960f04493890d0fd623fa1e2c3e10121097647486f3130e3c444ca41e3878223b20ecc09103c609741f481d88573264c1e0892484bb40d418c8333001a) (ReplayFast.packedGroup 6 0x400202ad247107d011602e804512d6277402a800513aa44fc6938643139a02544e380df0b8216fc6c39305117e40344ed93d3137d037e4ec89cb0b0a09449fe4095800a275469389d90c8609a44e682771e1e32340188cdd0de20a142f789cb13b61bfc2348f8b137e0c6c04a4055939a00144ea813b126a08ac32185d30fde1f3402a9219138e4f548d689db087e3efa02ac00513aa04ec49a822b13be174c3f68dd10c8609a413b8f0f191a00c466e805521c205d44ed8dd9264a276202ac9df000a27544e5820f21a62762022c04501be01744c98969130600144c58d27227244fc37b805512fa03b45c685c10b7e25dc06a812f125a08e412c923d03cf292c4ba81e701ee57b212cc3690dee04e20f3c2410ace0982097c1290ea103b689f80c912ca1d7a02ac98f00aa0c544c040558e120cfa022c0df00ba079c076864304d244fc69386f700aa269c9b48a71008a04bc5c685c10b7e0b9c5078d8704821b14539866f076104be5228a710dee296c2c282510dfe11a457c8de6808b190c1348d2704ee3c3c18d8c8d0062365466e8be902d2011424383ab273614fc41c81b907de3b6c25d405581be01740f380ed04d244fc37b870904b2015429e83430b8216fc06a823904ee01ac179811f025e00c469893f506ca1e3a1a1c6431a4e1bdca8c858504a215dc2c98e65068628b22c9ce6527fa0d0c51c45778e12294c52086ff08d25a8229ec6430a7a2e34455453d8e12349ca8c858504a214f42bb8ff3129515de38493fd0aed14f65298949148208ac234862f19fd01563218269227e349c2c6824509da17042df87731b0e421413b9133260a1b1483f90471a1e0152276c145058244fc0b9825107ca11a411782e70482353c1698190848b06641229075029e480a12cc64304d2349c13b8f0f191a00c466e86f10bc617bc14284ed0a7e096457844ed8dee05140b98b4b0e6a0da411742858b8216fc0ba8d870756477436240ed80ba079c53b8ac30e121bdc1428a570a4e03b45c685f9116a0b9c27693e9147913b651189b106d21bdc09c8a9921c21dac89943438a4e1c2462040ed94ce399451e832701da2a52193c5270dfe39c423483430fb10a16142813d1cc256145338529064e39c454a83818c7e4dd2193c709282d0a16384935b12c5079e0028a6f151e0014946913f0e12079c5268527050a256c19385c10b7e035411c806b253a0bca193c5271e42297c54486ff163611a473287d90fb639541938a34850b149c3848ff283cf001494687090dee079c1f28e61142e3c8452f8369151214a473887350fb2178c2f587e1151623d46e241e7800a256c142822b2af228d206fc05d000a239c06f89931316260c4ca813b125a44e411586f726de55e43f7897b0f9a0e040f3897c8703114c80e934b1302083c4c740df8dee017427680df11ce1bdc29e813b0c8609a41c08a7b12ce08acabc8a3f063629642938ff28af31be482d43818dee239c3fa884b0fde190c134813b26ae15c413b907f19ba00c40b48dd90636170c8708d5507de399c38b83810db255142bbcff312bd0c6e83f8d95063515c69ad89428a7b239c37b8a9d0fea420429c884b083a299c23785fe85ab17bc16a863f2579037e47380051522017406f8a8e841f52dc3ee820e81bf00143fa85390fde297c06f8485254913b602e8ac3000a4a3409d907511ce424a16ad01d05a90d1e829861f06b9017602e82af255e0d1c02e84ed0a7a140c90c82af0d5e0d6c01f904b15c616dc2c2453d8a06486415786af007e482ca5d44ed8a060d1c90c805d055e1abc01f904b0e12551a1a3c05d055e4abc02e82af0d5e140c1a3913906b600fca5984c70c9613cc28b84ed059314b416444eda03a1ae440d878109da170a279cadf291513b615784531d124efc17d82d1010e166494844c795ce2b948254347855e0a02074c72f215d0176074805d255d0b562f7845304d209dc6468ca1139e365202ec0e9000a29f44e88223068e22d4310846f15020b5402e8a870e162e34509446f8c7e0a7413b8d6c80bb26a44e886f70fea206c1118347116a001453e82d500ba4fbc5438a830cde2e342fc85ef05ce199a1a3c9a90dee001453e834708de161452384c72ca64e242bc859914262a0c1b48138898f0d1452e84c70a4a2a0423484f327d213b451944f38e0e2be45ac8a8289db0d1437b90bf20964fbc21f84f90ce2391454144c78a4a1bdc536870926461c349f4843f0f0e28cc17d808723521352237ca5d000a29f423787090e161c1c5368a13150614b41bb84c688df1bdc0028a7d0d5e11bc540863f271245fc3378c1d219d11be37b870d0f0e1fd440d8805107a4f9c541866f089317bc2798666868f1bdc0028a7d150e1c143fa884b14ba2a1c37d871124a619bc9c48a8085934cf49be40e981d21abc1ad803f12d61bdc28186af0592145c56f8ee88593140c4b586f7104252ec8e5931d0d5e03ac3d78ae7247a31d43254259827a3234ac28ca10aa6337484c40ed8c7e17b483f80ec833f127401c40e98a0611240cf84d90a06067c07489d9132e0d146e5881b103a2034403825908de1fd436686cf24320b2411e8b8d26a60a2c2f786190ce20642164d2190a56265c35789b90eb6276c8708e1f068e09dc7df8d570592145c56e446f8e121c2c8f989cd08de26e212cc0e9132e)) (q (ReplayFast.packedGroup 6 0x2a6022805d150a02a4957817702be27440028a7d044603a40d54177800a29f49a5863d00a205d44c3892904fe56541df4175853a578c66e94932265057e9578a81000a29f409d8a8713a21bdc32182690446084c0af8377204a05dc1f785ef29e9057e4a989d1148e04a45368a8714260fd40dd8b8707e61e72054c04500ba2a142e180a9255d03de645865681532a1c52e86fb0e0a274437b800514fa190c11180a91bce291a054c64304d22a1c38286f70a5a09dc7878d950062121c94581b914263ef441c4055a69618f40af817c808b015405485b70089037e2f59000808b01140cf80a900ba037c4ee8d2713b201542dd913f132e0abc4e5847908d21bfc1a08175138e16146b4835901ee4b7c5bb83c51b4d05d615782c88153015402282af00ba00140cf89d513ba02a4299817500aa01140cf805d13ba02a42998997000a275409d893513be1c14157913902de03a411589c1243255e41b28377137e26e40f683f51f2e48f2054c00513aa04ec49a89df055e272c37d817d13b20cac115936f247a416c3f885ef07de1f6c74f8e7101521b44076922a82fb4d2c31e914d00a257920bac63d1252434a02ac045055e017402a80df033e265c4ee89cd227e349c4ec913902fa272c2e085bf171a0c5406a89b92432271c36d8935047205d491e94e70bd64f4c81789bf0916144c888417d8a5239c43ec87db0fc21fc46e285d126ae122c27c89bf064e391ca514175a27e16fc2e080d5171a079a06fc00520e1015602282af11ce015406f813b033e24d40be817513be273409d893513961bec115820f20ce2764337934b0c7a21e4884419f877601120bac2132271037e00290710089015602e8045055e41f2022c05d000a011406f89d512d6277402a85b70c8609a414c8d2713b2272c128812f0b0a4ff2097c64304d209dc787812f04b9015632189df02761c1449a805502ea05f690c935a82eb190c13482771e1e18849788cef19ba23c40ba85ed044e0eac4ec83ef0af101564ef8705139605f490c8055138d05f613489971e1e04bc29b89bf087e13f49ab90372d31037e02280df0b6e011406f819f059225f402e8993000a262c693898f0b7625a44c0858508f211a42928af9048a0f944bb825902fa48f2122cff31259067e2db819f052244fc2dd8f210b0a09343218269053209141f284ed04720bb4aaf902d293a168406a913700d60bca176c64304d209dc83f8ed2848b067c89f8291049a09a42dd8f21048a0fb41bb8405073e0eac6c380d502d24c14035919d1ac2144c51b4299884a09042028e4a849b16ec79084790b0a1bdc0028a5f1512293423486ff15f20a641268a8a853344fc212840d023a542472a42918b6e3afc3218277025e0484787826904bb491429b80310ae60af20cfc5b700ba1bdc4d8819f14ae299c12e8a990e0e09641cc8a2307ca486a12eca670b0a295c0028a8f0bde21a454a8b5908d209741f28291183a145c6d3429196b211a457c852527ca0f7212ed21b061231820cfc5b70a5a01740028a8f025e2b0c60e812115321c1c2ea8fdd0ae61dba090c52d0bde21a470f8f8117422d641bd837719ba113450240df8dee011402e800501be264c4c5899502761c14496812112fa067c299909712f609741bb938d21a610d212ec9690dee25dc0f6899105a620e47f98ffb10161b8c0dc8e590cb507b62f7867e833f2654382868c824300144c5805d1326011409083470afe44e2090c52d000a262c09d899501da25ec2299647269640f42c5898f0282019401c8317247903b627e882081bf011406f80ed0242067c09d8245090a06ae0f6864304d214cc0d5837718320e7c0bb9025053217c412e93db0b420744899425d8b6a4034a9787b2835707b424186f7107220b46e88e51035509162c68244835706ac134813b04ee0a3c12e836512ce241452c425d84d20a3c1b283870d8e4c9437441ed8c8609a42f790e11f7e09dcab18cef1ab20ddc148419f81be048424186f700ba2a74561846f10723744311412181be01740cf864302424d2c0afc29d2299048606f805d033e04ec12e8585048a1bdc176812127be057c41f830f0ec629044a58a2d045607b2187c6f70fea1a642758a5882bf190c134827720fe30ec018816903a24edc2018a692b5a1b12090c64304a204ec2c286f70bde04847df904301c218ec7c882d11b6a0c3c4a5815f14590c3e37b846918c20c3c3fa84ea85db190c12882690b0a0cfc1768441068605b41d8882109f23e2464e444194d6298c50494eb14c90d0e2c283430763538ca968a968687161441084f9230e398c01d83ae867f190c090951684bb17a412e42859bca197ca7e9502833f1bdc54e853914cd03b602280df0a5a03b41a3857f033e0a1432182771e1e09a466e803119de434c0ba85b92b5616d4a978d870d890a1602e8ac2833f14b42f790e126a6136c253913281db011406f812f0dee0174076864302763c3c1348537087e067c321826904ee3c3c018928b157e14b466e90d3027615c427e8440833f0b0493c96c3223241d2076c6f701da2a72097c52d0862114c2c58269207a1dbc29b8141033d03b660e882081bf001402e8a8f15221bdc94680df14be00145488485254a03b41bb902507de399a076c005152212149528a291ccd037e37b8538812b251c54585eb0cf6) (ReplayFast.packedGroup 6 0xf9411d85b30cde19c438d8a55081622142f788d119be025c73c927b025605de04890a082e3281c38589a323da4fbc408866f02fa169c80d95190b2229120b5c0e5014e0084022812100a5056e2348223261e1c242d38a2e82430fb41bb84050b4e08f413983ab0bde05a485082bf1f7d03960538021008a014c009d2190026299c54a846923b22a743828a6714ae1494b504013a43203944d68a6314a623244628013152d039607282b914d503960728469057229649878a3e816713fc05940e5824248640b5823b00ba0d148ec846902b605c407283e503cd05c652c88e714f64c8c386904b087e1e1c27c92fb09a9056e1a2867510de1074680815b19c105ae0b5818727be1e8c9f7416baa32239c08389671fe62962090c2b9136503962f781d6814f011401080e5014d0006b6182c120ea053c0e0800081cb05cc0cc81452432169c9b487090445029e010927902e60b045618199028a19d438285250b1211a405393e92d85029e02e8dad02b60d146b4405d9236586c02e402180a6011401080550c8609dc6c4826904a23c3c897817305820514b618469014e04ec93c90750cfa1c140458ab1105a1f6c5fa920726d216a42d285d925f1029e160864304d20a642388289032208bc1698d50804301140298021132e27741a280a7053a18fc9c485ed229a4af420c93810cde3efc4df8551256e276c27f8583045e1adc824958e814f0114010899713ba0d144e5805313b2029c2c18431137e00dc27f89351b96022c40d881d0f021f0c40382f7097e20f4168848b1f22276a053c0450042272c4ec86ff00a611a44ee899711e2029c4ef80e5137e13fc6e5881d0f721f6c244818f0ac5039611a81ed01c9029e37f867510de4f9c1f783f5103a08bc40383772b96096a010c04500a6008414e863f0bda453420c938104ee434c7df8cfd0aa24adc1b2811f0b0608bc1c38ac3058206443c882d300f31e146e040218dee0114029838f014e04840c18583006e169c218873b20de01e45338a9514ee1bfc23485290042172c3ed8a230aca0ddc2028157075501e603c8a710e1205aa03cc07902e2269452d83450e1252320b8c46909fe05c41a2904b0e122acc045894c82e313fc4d387090a522dec86f889102e226ba03cca2d133e2f8c51786ff068a1c24294904b27de20e43a184fb0a0a19dc3eb80790ac9048605386f715860514160834500a608d40bb85ef024209dc9b48c8d0e121bc49f78ddf06f619bc1688d1683db10c422985d909aa4d740fd41638ce217ac0b1419f847a0fb2072c43108a617641f684d5047a3b2415f940e814f011402980a70b0610c401b819f0dee039454e89671366157c51f834509fe022ca468ab72c362aca072c6f70e0a05ac07282b914cd05ae4d68a9514720d14a4640e58dee1c140f6819f0dee1c144178809057226c451e808b08d21cb49848a9916b22fd2053d27915860ae40a24053808a0014029928313aa001494685a314de22d43108a4d0a4e1c242c0816f250e039c544820f02d616b451a9005152220fc3a387d31516151c072811f014e11940348c94841f001494680e715122a3c08385ad1521014e002804500a6083c00789d5000a297c5268525251a084c11c8a8911b63c843bf9005151a42fa11cca4d0dfe11a411c8a910b6644fc2d88c3701aa025c122d0051ca908e638282231499089e29292071caa1f6421f90050fc25134b164213800a297c4d58a8f0426089cb298869142e09645454227800a22f44608013152105d60028174842700145478a890dfe084c11181ff8e1207fa111c8390fae2c6a109c005152219d443783e51451083e0228053000a275401b928c80a7001402989d514be256c1078a4d0252084c5448f210efe2a341cc4213825214942a287cb0fae39c2107c00513aa4a344ad8a5f13564a0c022916905262a4451a87051716106c9494053800a0114029800f13aa230445e89ab14be256c5478a4d02520e640098709152207fe2d38a6e80a70014022928313aa26ac5478345251a014c4fc824b146a2a4427f920a80a7011400289d5251a160c54789ab068a0ef44ad8a5f25062a24322846900a628d40cf808b15765232029c2af071e1d747a78477052e35ac69582c71da209545bc8bf71aa23d9c02941ed92be258c4b389430cea0b5a0c3c5ef030d000604592ed0001079e3d19219157e277c5358a9714b2289c54d855f23b214941b485eb1049065e5e18197161906ae3eb8560831317bc2508188833f3b243ba81fe83371bdc1b482d31f2e43c432b417da6c21cc20bbc191169619c42f5936b045d037e54d94e301be2a5a0bac3ef264228a2084c64304d217bc0cd810882bf1a14212824120361034202960909de166c2e2412f8c8609a413b90868213190c13490e129be35647df40e984ee05d2054c4a12c010176a3d84cc808b01740028045150a29f44d480a9227e349c54092af0c8609a40748223053217042df816f171a2a0c06a8d87142617ac03593050d8a0b4c687866f0cae06b4407811f021103a6022805d150a001453e80a91a4e2a0452e86ff227e27444d486f704d2088c14c82e915061c1c2f580e9025e057a074c00514fa349c5408a830bd61c1c321826914ba11a437f86f701d2057e3818a4681d329b45418d2704a23c3c18d853f146612bc509848d1a95))))) (q (q (q (ReplayFast.packedGroup 6 0x41f58005250629f452f8a8f0a0603a42c281050242056c09541218a061c3c0ba86d2820b19140908db708d2586c6d540e9800a29f49418503020a2a44074815baca621a450a921112b503a600281051522000402280e904de099434a802d136d0416002928300020114382815b143a0f8c7b1810482b71c3c0028045000203a41f1826f139104ae53f895d14c2275c52785032355048652489572356274a082ca5f12b6285c6558a6e81d329f452f8a8907722a2a022c04504e20002064d1530de1025e9528a35151214049c34045800a3eb2010d13f186d002e2c1912f191a0c42004c58308610006022800b0b4e000402280c92a8e1c24004800b006e528c01085ad29f248ac02ec52527d1008600080450012002c06485ad29f200dca5185250b6600841f285a7012e50fc9e0845500ba44fc5a383591a99017632590bf087e18447f88d3080170004022805d001644e202ec0090002011406494bb29f21c1402e8037245648646ee94a280bb000402280c90042002409d805d007e41f4a5d870501d248648d4405d808a032400094f90042002407494a3027601742f69219242a0414aa3923319ba34cc62d82a123c62cbc1d441058a4a4c8c801889081d304f4229963680bb41f4a5d8705007e192c02e90232432528c8d4864b007e0d6c074843f2646551c16284a129b5032600091388013011400485ad008a00240108001020a3dac89f913922d2169c064819e821348f4915937b091a0eec4e64105808a002401081050b4e0fb41bb8405047a18c43538e3a820b00040228021001244e408292cd296648ac045907d007e0d6c32584ff1ade477c5f241058c960fb481184050b4e08f438d83350211002600080452272002c004802100aa0004a5d8705259a52cc1ad803f20fa0414915808b09fe13cc8ef8aa9291904160008045004244e4a59907d007e0d6ca7c80090bda52ec38281211d1211b409584f90a12144435c881b0f02586417d82f52946021c16885830c3e134c0f48104825738ac0bf4121887e114c9d994a281d311b40bf4009808a000489c800900171604422400980020114010913929f24b34a59800901d2048427c850f2456002ca51844327b24f3cb4c400b8a1a145428784f90b0601040b68cb30b9a4434829811f07da10fc2288761001606e49224121a9f20484487922b0256528a0a2cf052a9a1732095c52502d652ea090d4f929761cb438292cd204e160c90c94a30a4a0484388866f0d923c14aa685cd071648f41a88ff313b10486292884b109a1f343ed8545163659ca074c0e909f241f401f835b0c96131a074d4f929761cb438285e10c96160c90c94a31bce04aa004c0450bba0022005c5ef08c500260108045000244e4074823f046e4b34a59800b0eea48ac04581212a9a554479383af0342386423c800882434b34045822129f252ec3649091035e051491e94a30242110c0ad8525221d056e0948341139627642348bde828b1b2c3648583054a183c06e41218e5a26044b5898f2612483c402400b847e08dc1b0800b2a9a55447938cd502420eba005c23f06c208dc364923b00160a540d783af1e6604860b483ed234a4cda074c35b007e41f432580e909f2131a074d4b3007e0d6c11f94bb0e0a4b3432580e90eea48ac0458be481d34b3481180e92432528c26a843f107e1f4c72195b313950426064864b04ae0ea2082cb3f096103a6024809e81cb24b4045897a80a723ac496898f12f611a404581968043000400290728003014c01080010c7e03a2000c021008a16b400040698e164fba000c05301ca190c13480210212011409d84811fee00042c0825f0ee601a2072c04500a6008407288b50b0205bc12f8773020a01a411d95ed036216ac1af40698c4205bc2c0919d08ca01a4018857b08560b2c3084105916a18842c081052c6257b411d919c820b01a401882cb20fd039602280530042120c561814524f20394b6184ff020a48643d041058afa0d7475a40e59586051493c82c1014e486433a93ee814f15f40b2402180a6011405380e500aa0082072c5b30b6244fc06a8d870a2a4c12010c053014e190c01080452432094409d80e5020a04840ad89cb137e277c292816b8e0a4fa20add219024204ec321902d02b626945358a2d12961c14221808b025220fc26090150fa6122c0dc85a11859056e90c81210276190c90c815b0e0a1b84350415ba3b2379a090c13b0c8619f412889a3073a2524515810f156618bc5e184211715041632192550f1a4bcc34384a1020a34f2072c173028a16249fe40a780a61364010804500a6486405380e51396271c4ec815b02420f944dc870b0445056e0728021138e04ae4ef870513ba0bac4ec40e5814e0084022805324320394095812107ca288c3858a9514ce088c52b412b81ca029c010804500a648640b5812b02e20f940ad8a631472286c29284431fe9056e0ad89a5145a0d1427f904b0e12169c52d417194a60f940b8412b87ca05dc04b812b152626b412c8a1a8257025c1f285a7287e04ac4d28a0314c904aea1f8222812f08ec2d383e5110a17bca9380970a22485473c8cdd21421bc408d812a82fb10fc72a41778b4e0f941ce8a53140e0da41f28a070e16290437f89a32a3205f49f38825103a178c2f5880714aa096c442828b0a2239e476e817682fb) (q (ReplayFast.packedGroup 6 0x41e2047c08f00d60084a7c80cb294654f437f8469000202cc23486ff29460c340be920481670614915408f804205c406594a32a7a53e4234800520e6000483e864b011e09ac21f8177016648aa065c00500d605c401090730002160c7a680cb22d203a41f180d7121e143435d80410e3a087465985cd223624ca06bc0cb2a7a41bc06b40e9811e09ac22c800a81af160c11b8f4d29f211a406b8583046e471c11f90532ca24b742ee8609125d035ea5d85cd06061af417f88d109de48f4084867b1b49032e325827b04d64942058c69711a1023e13581650c2254cc13d808e80d700041f580010022008403580b129f244e406b94a3019607dc9a5863d0bda52ec21f86fb0c6a468472a40cb80d6000413580b1004201aca7c80d72a7a03a437f84692946161489c92af0002055c065922b09fa4bf2065d13f054e259406541578a4a10fc0bb8e4302d61f2c0ab81aa81d3528c95782252975035e03580b10002035c9a585ed04d609ec07440d780d6000413580210162000406b913f00d654f4a7c9139255e0a9c4b2818d245613f40ca816504f6182c0ba923d0e0e4d5c77487f10da24db20cac45108b204aa0c6c4530195035e035800104d6008403592af29f252eca9e86ff08d244e400080d71e9a48ac27e93571dbe1fc43f683ef0fb637442b1932502ae48f485b83ae82eb573417e89ba8197032c82e40d7800201ac06b8021227205d47878d9504f600c40b483e302e706340b9417580020f8c0358021255e54f4a5d8001032a183c305827b245613f406b9139031a065c0ba8031255e2d64502843d2a8e122c9c594f8832f00b409981690a6e06b401d8bd0832b52ec89c8453250236544bc8175a47a0caca7c40b1800201ac13580b082d703840ca40b18002004403580b10bda05c40108001032e0664957819f02ea48ac28b816b037e521ca5141bf8226007428b922b255e41f42818fcf085a06545c48db102da48f42468b992a8d05d62f6827b038218440ba89651dba054c23682f31baa402c65a9263099e38741274175854618a401d824f037e054c83c817505e50706227803102d252640ca41bf82d225420ccc585032f0084035800101ae4abc05885ed04f6065c3088f7d21a64adc0df8517038241f4281934703321c2c56882b112ed070683e862900760e84593841b268d06fe000806b01ae02c42f6827b00423df495b92af20fa25e47b18a0d0333140c9a381991dd1067e01092af297641f42818821268e066637b9484832f17b40744175a016128a0b2c6110be20592058c00100220004010806b02e205d4957864b0b0a0944058907d0a06065c8ea84ad2d563a1407a8752832f461c7c181770a2d02c605f80d30a3e02c4b5591868323309c598847d040632e41018bb51845063e234963e831b37540d082a72155061e18684d2825733740954177889e024422b812a82eb035c325827b1e1e00c466e8169138105ce0d68fa5007653b41d74171804244e2093c6eb0be2049a0b5c06b06120004010827b006205a483c416584f62c120adc26b04f600c2095c03102d254d476e412799ba431c01840d784f63232035c00520e6008600080110041011609389588043000413880450002035c00283531f5a04ac2d9913f0b6245a401085c71a9a11e453c8cb50a2a01ac22d818c8257011400289d51f5a000406b8a5f15221c140b28a8b02b62934292812b0a4a1bec00283eb11b6256c54481292612200c2a2415b800a09940ad4165800a011452f86fb1f5a000406b82650efe2a24234815b149a089c53781cd0489056e2c1803707c63d3c4ad9231142e24e465d8a6e81af0004138800514fa4a0c0008165146a035c5458707107e1fcc61483eb12b5035e0b28005008a297c0008a7d02b62a442e38a890dfe44fc4ea8353084a0f8c55e90bb07de285c06b84f908d20da42e880630fde1fc43cb87b90fb6201c1e395b90912158c858831d0c350596002804514be000453e815b1522171c54486ff227e3eb44ea928306a60fac4ba895b151611a42f58165149a46ac09484f920c61b243e8866f2619059600285c7151244fc1a98975151617ac13783e3142e0da439a823314dd056e002800114be1bec387800514fa0fac4ad822b20b60f8c51441218bde09ec0df4045800209c4022405f8c12017a074c4511ef9011600280e9024201140ad8a91000a297c526852503fe04aa0adc04501d21c140028a5f149a1494095d3e914690116002804502420004547928301d2160c0958a910b66169c0f783eb028204cc2d881f506be375c0ad88270bee594c06a8a0b04ca4a1c5848c8d1f2613e4b26871a82b716cc2d88dd70c8a41bc167834b1f0603540ac83a5250d04ae09080450b06001452f812b0df61c3c94181751ccd04ae52f8a8f0c8a2a2423486751b5642446dd412180020fac0904097951e025c53e4121800a03a49418517151e297c53e85df02422a440ad8a5f0c8a2a24234906f1b5104860028121012d03a60958005008a00040748a5f03060abc0b2816b153e2a4438289d512b6211c526416b82d6001452f89d512b629340ff884682d700145488a8f1512297c00083e3000a0e3c4ea8a4d142e0416292810482cb000402282dd01d104ae1f58000820b11a433a86fb291e0fd4425884d0f2e1f6c4038fb51f0a15847ad825a81d3) (ReplayFast.packedGroup 6 0xdc43bc806a80db01840028001000e007c048800d06e20f841f3806d075a0ea40b694ed0452554c86c406d80020dc4010801f07ce01841f094671202001c7e080051356135c0068a2101220fa415196ef02b200ec02483a718ce05b47f0905d0cda01b44ad898b152229341a080e480c3007c0108001000a001c048800d06e201dc08f813f0262050c0308d750ef201ac01782a1075a0ea40ce914114322b02035c0050002001c010801f012204c409f874f1aea050c00683e9023e01841b884c918b61d145668b9f2c5a0dc400283e107ce24040354077803e00840008005000e02441f4800d06e20f841f384d71f8201dc1d683a902da3f8411484151bde1aec7ac8a19074635d46b0804916e2043415a895a80ef001400080070042007c1f389ab06e23f0426b83e101b224040068a2101220fa415196ef0076189c314815900920e9c633816d1fc24174336806d011e01dc0db408f9fc202440d0810d019a032c1a080e512b501b65d8806a803f00041c68001001a0264000837100da09f413683e1004217b400f8eff1692080200fc099004201b400083710bda1bc438f83e104fa09b464683e707d200ec1d38c67019235845a48611011e4bb400f800706b600fc7f28b60803f001c93383e114220d6c0d0803f181e05e4003803f0196007c4b1409980da008400083710bda3adc15186f104fa09b464683e107d20f9c059808f249a5454064408f84fa0f841f485ed07ce183c092808f173e00e2047c3710de21c7c13e83e107d20f9c64792911d5e0322036c00107ce00140008007012a023c4c5835b06e2193404c806d0759026609f80071e6d023e000800d00020dc404a83e10042023c1d683a902da10540698337000e19346318638811f000404a800707ce0f8401096ef0076378c02483a7000e0f9c1f0800513560d6c326808e812b001400080070121008600083e9004101b60368b50804300841c6800080cf3c5c06f40538df23f12010c0010042003404a805300ce0264136827d000e0f9c1f092ed00162afc05a80d7157e038c0748a6b00ba28fa074c6f5157e20fc3e9834101ca252c9ec894281cb1bd4417878505f61c343d58b8b145a28041cc83f503ca108a071c9a500ba267a06bca59157e252451594f31346043c1a08b8b155a554c55440cb981e252205ac97b12fa01744c0409984fa09b41f083e7000e143c56781770a1e48147eb8ed104ea0b6469e86c880cf02540298021000209b413e800b07ce0f8400680070c9602644fa8066813300840008053000e192c136827d20fe04aa033c64b0935014e04a8001004209f413683e700a6381c03380990167000400383e1001a076455f82830996078c37a83c111ca0d045c54099a04e4c54159406787ce001c325835b007e35ca029c589012a0004010827d04da0f8400683e7000e3284306860f08a651ec03390b900a63e641d7955324fe025e19b86c480a7001c85c92ed092a07642ed8053078204da029c0531301019e976849506b6019c5a890b5007e0b12033c06703b200fc4bd892d01ca2ae45c54095812e008404a800106e2001c83c8169191e09f4698816d07ce06f4006826d07c235848a1861109a6192c04c83a9038653b47d8822881333a348b790b31baa339204bc0010042003404a858504fa09b41f08007191a56142a9817302d2323a04ac0010042038c2c3800706e2125439580950c1a182c7c14095800e0dc40bd8eb71d1a0322010c00107ce0082030c0051522297c526850714f900860028001000e26ac04b8021001a0f84030898b09ae2334651895b15122a4452f8a1706822e2c04a8a350a1e23740c98a6f0cde2c8a04bc0210002003404b800707c2050c1f38061053e514cb1b4061800a26ac030895b1522297c5148a7d06821c54115917280c32614495898d12e6262411583f50af1008600083e7000201840028020811f28a469f402199460034010406180020dc404b8143000e135c1f0800d011e3aa42c1963702b2018429781c2811f000404b800d000a023c000814307c2001c1ad800d06e202647a7801b04a60ea40e194ed1baa01c40db409982860e4c375800709c22ec432380050a96068c04c8b51131502667e08f3703a601249484097800e0014048c98b0782247a047c097152101ae4ad8a1714de17244a381bb198100865448a9114be0f6c547400180020fac03580910b5a02440478001000a01ac0b8802120e6026405a863d004205c4035809100020014839808f013202d491594bb016641f205ac16f0b0217b458c816b0c2102ce27f806b02e200842d195470e12001483985ed01664864a51883f21be1fd422187c70ce6206c2b4923c816718841bc862c813305bc2c085ed014e09ec1359079022634b405a4091804201aca7c808f000202cca518525012216cc41385a70b62551c06a870901ae337c04c84d109aa122c21f8be681230084a7c808f0166528c29294bb0e0a032c06b800502e2008483985ed0002184421f827b04d61bec83f809102b6316c0b49547075646b41f7854081af4fa491540cb804253e400290730c1e00140109073011e17b400080b329461494a5d870527d248ac13d921904d6061c24580cb05f2551a065c525112102ce002806b02e20084839800104f609ac005408f80d605c4010808f0b0205bc2408773233a))) (q (q (ReplayFast.packedGroup 6 0x1f4421b89e4811b27cc03b89f1094207743828099014e324c814808d087e03247d982d113ee17d41ec9029037222544f28f6301523fec00c8d67136903267c8866b13e617d408a89f6809707744fe808d087e40a42508895171227dc064866f019a3e4433589f30ece081438584f913ca13440e8804b1625033681482190cbe2f04b5386f0819300344da84a1205206e433482d11ff627945be871a811b40a410c81b9094222549dc8e45224213e407980d5011a27dc29089ff001a1a744da866905a20b8c7fd89e4814f14b429989eb13da479c31a8851087e1fcc4454077814e1284b15807713f9029e0ee85a713ee023c0eb85ef13e607744fb808f13fa1bcc2d389ff0132168ca378f16811f168c4f685a713fe128428781cd09a20d840788b070cde11a467187ad13d61fdc723906513e501de03b80a7011e27cc37982db13fe0f8c340870d13ca1e7c06489b51f6a3e140dc81bb05a2204c4f740c987ce029e4cc834500ee17d405389f30de6377c1688b430ccd029e04780a707c200344ff86af000e0d6c4cc83450bea2254a9386810822323c56d929306ea490c4f640a7936a01dc954894f0c7e27ac7df8129087e53a2047c271019901de382870913fe169c4f7406f8dca052201ac68113fe279403b809907d226d41b481dd29361c5c168884b0f2e3ed40dc881300de00d44cc407793ca0fa44da86f70e16279c03b90ff13e101de2d185a713da27fc2ad8681287227acac48077294901be4fd82d30ce61c1404789e701ce01bc4f586f50a921962037c0e913f6039c33982d321ae27cc064808f13ce0f0c1788075014e01bca9d804d0072122c70e865915ae1b3c23e925681cf19cc16990d713e6023c4f3843f08a6039c4f540e993f6039c4f582d30ce61abc1e182f10e1e1c1486b89f3011e279ca9d845315aa35246a383490d4618fc4b740e78ce61c143a440c985a619cc4f885030d6619cc40d8819101a374483440c59f221c8c5b1408f811e27c433982d3018a0b4c245848d13de168ca3780c913d61bd478b40c98a5a168406481b910961e5c40688990799031680f880d1036497a047c0c5133214043838345011e001c4da86f72095023e062808f127608ac4cc834501161404357870709660d6c82580e5958a1dd455440c5818a0f9c4da408f811e140437b8707276a2662071c3e713310366337867b071627ea066c3e72551032e28788e10d9103262d1946f0e21031637b8707105a1fec06290eb13e503161dd827112dd02ce1f58998813319bc339867513f61da44fb409586d20b4c84487f710023b6c3c38091a5120f1a047c3e9136901d601b807480ef001c9d0407587d24e82035c13d2c6d0186312909080770f9404e83dc802725b44b8400584c6532a000c0010026001c1f0800d063e0014461968307ce0096ab3808310ee235c44d887b00ee0fd403a401f810a020c43b82b7119d004e00f801300c216040008c1f01ce031406180b90052009400b8027053645641ff83e51e7a054c01d846480c3000460f8005118605bc06280c300d6018414e81f7260232da030c06b0002018490c8001000a230cb418c1f04e2190c44488cf119621ec38385eb105e204404796910336226a047c8b711965a0c46780c7018a1ab409d88d7178a219c33d822b1a2101ae000800511865a0c60f816f011e0a74138930100d652b2047c001000a230cb41808f2d22225c030921911aa03ac45b408f8002018490c88d51196041c46b4061805254ac79e4013800200144618c1f002609c402a8001000a230c60f801304e2190cb4180612d2201b6063802908f6020c46588ad00ee460a030c001183e031c00288c30c865a0c06286ad0043031c014847b010a020c46788cb0e9a22b2009c001183e0014461802907020004002801f0042230cb41806100265a4444b9219119622b411188a6802701840008c1f055e00144618183071e222403683e3002501b646a8889119622b446b889b020a229a030c001000a230cb418c072d4a00dc030969111aa233c46588ad1162228443381631135018600080c701861732010c0010042307c0008005118609c402a8001000a230cb4182710c8601840369691010616146a98077a9e2233a036c00100c2001446196830c86031c06286ad2d06021403f80830102161409d8b6519a6300c5e2886103c23432035c3ef11362224467887b008b1bdca7f40218002307c0008029008a0a740358020808b00040369683008901b600080c7005211ec03080b9000a22a445988bb1172003c28f84690a062bdc075406b8bda18fc9c040618002301c06380c30b89011646588cf115a23541dc88b68043000400288c2803f0004061801f00420184006837115c2434c1f08575008901861b880070002031c06280c3017244a41d4800d063d008694b8000803f00040028857077a0f04440800710d90006010801f00020c4c00f800106e20084a238095206a0c6415084c907c2003401d83a680430004010801f06e2001c136827d024e3252010c01f000201f404a401f804201842f6800106e2007c9a5805104da316c31e90a907ce00348698d6122122e4408b8eff0192046c1f483e1007653b4a4b83a7013e2c442c493ec80c300140008007004202440368131027e35d4030806b005e4e0a035c001000a001c048806d0286) (ReplayFast.packedGroup 6 0x135427c8172801f0604b2d83e307c2008475f812d001e0124028804302e905de200933682eb12640be8175240a135427c817302ee16e470e85851f0506061f1802107c2007475f8097987248fc01984d280430f8c134864302d241fc13b80970dde14ec299859d2cb630ec713847307be1e340e38ba90e32008204bc64320fe09dca9f8cd7025e07442d083df0932087c6c380971fdd04f6250887f1026139c334813d039e1a241cd900d177905f600b8c071af905ee82786ca82f306b404641778c823fbc6c3966e82eb16f420b8fee82e74f7c41c8dd11dd241620b8c5e102df160c046416d87c203620b4c2e9272e482206ec58501b9038e543822b12cd00d60b4800111f226d44b7800d13fe1c1407189f307ce26641f08937082227941a0803513f60b4c6ef8adb2aca2b4a01ac00112de0f9c4cc834107c2003420889370bde09b401a86f515b627ac1ad8a2528c6036c04d4035800225bc1f38999068200344ff83e113ca0fa449d89990e0a2e2c4f38a25006a27ac16189ee82d70dd464740e3800226d40b480e300021bcc00689ff0e0a25bc47c83e9127605ac4f5814307c2279449b83411d963894115843f2c6e27c20b5c001001a15bc4ff41698306023208dc03513dd023608d808c820f319408341658e8e276a0b1c001172d057620283771211056e379889082b311a44a54025801a001cb41831f00490076017801d050d03a62f5867b01d1055e2ba960681d30b4c1b780e882a73d042e140a39fc60fac05141519c0a1b2a0a4c001126d051e668888d17a5040e2f58102827f0004781412b8002493c0958007131d04f60e88d38826f14a440a41358dfa3a42095c00102a1049e0008c24824b1bdc95941218e021be44ff411b800e015a08bc627066a45ba08ac0012561043e49d812913d5043600090c4821300044e583b313d9041e2cf95da801f1bcc00741058b1e170a079c02909ba3032078c6f50a7103ae000841081d30ff43aa40d186662862062c5b10b66209c06a40c18d7a0bf4468409b810a026c93480c5095e12a406080d1016d031604d80c50d95039e13c80d980024aa2062c59f1996026c78586c3226a0c1c5b980850c2210b40288d67018a02f40668b2b04860d641f6913303fa04d482140cd99ae0f7a062c30709de02640428d8702760312064c09b010a1b2c36184f1226a18448a7842d00a2090c47983070b3e332c2d48b2b1b0e17846b380c503fa153c82140c587da24a41ef40a98e3e359a053cd190d89026e04d92bf271e4de204dc4e5010a17bc04d80a90a3203e47df805109ca453c042842d0bde026c04c80a92ada33bc8ba95eb1a3e332c05394e51a5a15b46b380c5019209c495440c98c6e45d45dc82c8818b452c6e3827128d502a67788cb2814f13947df914f0bde57ac820842d010a005204dc4e51f7e453c2d493fe813310949ed842d08761844047c6430107000403ac00d255101961f483e725fd015e00094a4809b051c09e808c809726444c7937b2669006600c83310095006600c808f04aa0f941738d1905590066047807500ca095404c803b00320144021804d0092026c1f48281057e468c269848b0a2613e4890808307ca0b9c067841303fa092402b8b3b295a4ac4a1583970a4e405a02bc41303fa092427c809d0b0a069c02b85232856405c1cb409d8002060204cc0750276468c212408f80ca023c287809b0076190c1f48f0c811f019412a808f0276190c1f4860b07ca3a24a8185a72bb5023e12a803b0032010c0268049011e07f41f483d905ce033c209933d013202742c0808c813b162400093a8813306dc046408f84760fa4046c001274101de7e38fcd0d8501d61f2953a80cb0f9412a82e71a323024a9d405380a6001c12a863307c20b9ca9d86890d91014e05f83e116c5012e1f28b62807709541438007239100d644a84a1006a27f4b1589f7040e27fc382803b168227cc2f280751d0627ac21f852d067900ee029803b13e200d44fe804b040e27fc250962b13ee01944f5807513e60e2c7c8828501b200ac05380a880eb00d44fe820713fe1c14250962b13ee17942238e8280cb012c01a89fd040e27fc38284a12c5627dc3d8843f08a61d9c4f94053806a27f4025820713fe24ec01d89f1094258ac4fb83e30d02014a025c03513fa0f9402583eb1909012e01d89f107ca2794250803513fa58ac4fb813b13e6179438585951d061fbc21f888a8077128401a89fd2c5627dc2d181cd2c5a023c4f6821707d210fc03a83e5136a27ac4f28c850a4a04ec4f98fb30bca48343fb40358076012c357808d006900ee357804b011a24ec1f289e50e1600ec21f89f30de612845c4925b13ed00ee357804b011a24ec03284a10075019602589f309421abc046893b1c8a13e42d1807513da27ac22386070ffe1fe43dd881b1b7a1acc46f89f680971abc250804b00ee019404e83e5018901de0258077006b24ec1f2803480ef114c4f586f5009627fc382807702b9012e357804b127602641f284a1013a062204cc6af009624ec1f289e50e1600344da86f7071619bc44a844f02424fbc4cc404b8b6e27b42508b8913ee00344da838b0d36077403b804b00ca14b429d8f6f13d646742c29224811b27f425089f3011a27fc0068b890b6e012c4da89f713da148c29689eb02520694831932f087e)) (q (ReplayFast.packedGroup 6 0x5a402493050d8a145402580d50d1e002c3b981d502ee22aa005c02500924c1400e85ab0a2a190c362804b0b5e0354347866f007616b4134800702560484046800b2432015ca2480a2801708540054057a4323c5a025c01d0b5a04ec01d802504e2012498291df0c864fe406e4049804a190c01d801d0b5a04ec13885ab0b5e4fe46c3823101b901060128643003a00ec9fc85d90d861b2c27b8353008216bc2d68d87027601fc06e4041804a190c2ec86cb06a61b0c27b801d007601047b585b31b0e090c03680250c861b2c36184f70b66361c1a9801d00764fe41f280dc8083190c13486cb06a605a436184f7000e0d3c09d8f130432087c9a582bb1ef60fb405583de804b03040248025003e015c06c800d028a012c03a86cb043a1764020404b81b200340009399003a00ec31e804a80eb51b47928c9c8093007401d8025002201242d6807501b101269a585ed0c7a007402490ef1e1e0052024c0510bda117481693c91d1254840794025818200ec00e93f900fa16b409d8a750102027401288cb11ae228446788890dee0122012c3e10049027603f863d01b901f606380c30106173203ac3830097012c01a4065a5be1b0a00ec01d011e143c00e85a70b6643b401d8c98803b04ec00e4061821e26d200ec01f0a1e43b401d801d09a2481424b842d2cb63b84277860d0c1e01442d4800f206232746c3830729da34cc1f68937071a2eb45fd401d8a1e00ec1868ed1003a1b2a00fc0db0c1e007c6199204803f036c32185970c7a00ec030850d0a2a1b0435d800100ae4aa403a8f1b046e09e41f0801f2a761044a0c406181b6190c04180db0c86036403280db0c7a1b2401d8a6907c208a432181170b2e183c1c48061164e2164009c00100250186030908b2379019606d8643010601942ed80db0c86165c31e83072a9a3c14305813b0b9a4bfc04e83ed07120e3403e81b302ae1bc204ec6bd07c202f2032c5db00ca036c3218597060e559c2d3813b25fe05b41f6871f071a23ec2d0406581b6190c01d859704860c1caa684ab2abe4c64016838d00ca168c2ed809c81b7177459586cb060e036cab340dd90f6219c46788a10fc622c206dc0070219012e1db804b1329035e2f580f70c2d02fe37c86ff14d502f6b2280d8816f025c4ef40a9800227fa051c9bf13be05944e6409780025122039c00113f501c60009442809319ec2f586f90e8e434480083ef07ea4d941689337141d00eeb41803b0a1e012405e8073009203ec01d85ef0a1e5644b418e57000e4d6432182772c8a059c22780b702f60fb4108820d012d01262f7803b0a1e5a0c0248071000e0d4c9ac864304ee59141ab844f1cba02dc653813b043205ec1f680978cc20332038c0490bde00ec28795911dee012401d850f0bde5644038835900e700ec2f790fb05fe35fa038c03b0a1e1344250920500e2020ca36407180920d5401d844f08ae17bc28796830b5a02fc09d816b0315012601d90310a1e42ec09d93050bc217bcb41860f1c8a4814b16830d0092027c24f946d017e53940b5827e807700ec13b827d01b1014e4a4894b1286056497e403b812e190c06080970c8603641f080530152025c321807300e203d46fb890f04da183c85d813b0bde028c879803b2b9e11e4b4194df157e02d406b80db129601744a140db81ea036c09881070321036e502946c81770edc01a40a98152025c32185d90bb6039c02990f3007617bcae784790c1e05fc05d90bb02761b24b4192ed0202329c20f8b268193190c060c3e701b102a605480532d06177405ec6c9035e0232054c09700a6178435d80a9043e02f2054c053012e190c2f086bb11a2406c28a803b0bde573cb4180990182129c2d480d5223617bcb4180a91e19030635d901b11a212a42e680cf060238f41f092d2817b17bcae788d1160e334204bc5ef017a19ac828825507aa1bc4a54902c80a7025c0578053017b03248d188d100023d7a057c64301b1025e1f080970d7a34644684097800e09e402980c924d217bcaae954d25be12a42d386c307c21db2029c5ef2d0619ac80d86870d7a1afc17e80971b0e014ca6d40978bde19ac17e955d017a0d64b15901b0bde1af43358007007617bc3088051087e095434296830002023400592b12896493c084872d08d2395201dc5ef2d0600ec04b80db0182406c05786870d7a536c2d78d868183168c06d8097007617bc060850d166a1a1cb22954c818312a496980c124d1036e04b803b0bde573c06d85a3267212a206dd6832036036c2d7839a81b700ec28a930501b102fe17786f0814f5534ae740978b5a04ec455803b87c209e4a6f80070bde5a0c43885ad0822032404b803b1eb2165c2f0403b8b5a001c1f0803b04f217bcb41887108ea537c20880c90c1e025c05380130d51029e2d6800707c209e42f7968310e200ec0e994df0822032413680db169e025e2c0808c8087029c468403baab643ca010c0bf017a024c82e400f87c20f9400780d8803b143c307863d09aa01247eb400f87c20f8c00784a1027a2d0401d801d267a025a007c3e107c6008400e81810932596c0078641059647e402185b70b4e0f2c1be83cf1d7e1c6caf380dc80870f8c1f08021001e19040b9837d008647ecaf3920482e70f8c1f08021003a060400786412cb60f2a021c3e307c24a0c1be91fb2bce) (ReplayFast.packedGroup 6 0x228428c83b5091a13f443b86431b650056002852b001a387c00a8ff11d123474252808c802b349c0008643082e36841ab86cb01f22ee2002c02500860064005800d011e3c3ca6792c30172001429685a1009e162c00a903d08b2008470f8030809f14b400690531e62154c01081f1002a052a002c00b004a023c36580430009009602180190016003401286430d7a5634ab3954d1e0a1c6c2e283290a5a16841e983ed226e103c9b3805f0aa5009602180191e1e0124255800b001a013c03f8025180e14b42d080150b16039a00acf0f1b2a17cc00a8610809f01340278043048607f400580190086012478784ab0d563c2c027800d00fa01fc04c83e503b605440bc40998a5a16842de903d208207ccb8285732752162a03fc00d0032010c78780490956013c03e80250a5a168481e802107da0f5c22c938d051d0096021800b00921aac361868b003204ac0068001004901f6040807f180e07f403e885e809f002c02480e10186301c5e28d9907ca04fa024c6911fd1010e0218453003200342df8b3b0b6e558426684d30a263db2021c4530016010c26684d30a2601242ab936726e10126285800b0dd614b495e86bb2cc61c6a021c00d08a60064005810707da596c9b3402582120094080809c804313d406b401980860034ace92d30016006422995dd02be0904ace8099065e04c47d5401980860034ace92d3048217bcb419359014e0064786933d09520124171802106b225d2021c5ef001a010c9ac80d880870034ace92d3048217bcb418043084a00042e095dd065e103c22b82e51a59010eb418685001a567496982410bde05dc021804f0032183c78691330222053c90088bf02ea042c81484ef1b0e0b1c0da82110135010e006959d25a6020c342959d0bde5a0c32193592c8a05d402188bf2266131427288ef1b0e086c04d4177801616120bad3591be25912028ce1f00a22d7c2aa4173801a045205dc0bb0e4105c605d873c82db28ec4cf82d3140105ae324800b0c95051e2d88146814b029400586430146162a0b4c501219e20bc33787850891059e8f2812a82cb140c4de4159876e0eec157803482af0da41b141458d0a010a09ec96312c219cc4b34131848256741e88098822f1bd43864113937e24d40458996821b00dc0464107a5a6007a080cdc50a521bfc2349372817704041d98887000e02ec43a41018002224a069c0d316ad03f6006806c815302a44ea40f784e2036207ac92d0456261a079d46f0ab629aa073cfdf1e624a142a940e1999e1fa206ec23f0a22243a06dcd0901aa1c6c19486c880a3014409640d7a3e20fb2066c3fd27850306006813a817b000449d40bb877602ea00fc01f27b50026b528008816b003c64240af80022fea055c001259d02a60009220814b5a9421840a3ad4a408a001c69700050276000942a80fb0004960406f87ea01ba03ad06b21f101ce6e0889f27cd01b6000839680bb1bdc41f405382c60e0c00380bb1325012600683ec80830b342c1811280772a8c016c00113c9008e01189dc803f003c70d401d89fa130c88e88288017002c2d3802d0c7a190c00e801f0081007600585a3005a18f4321806d003a0e7437a80d9007600b431e812b07c211a4220401d805a007403a803b0c7a04ac029906f27be190c03983e707c2029405a807d013a012452a805d14c902764d994e301162f5c1a0956517bd01262f580bf27be19ec024861726c25864402407d947628ac51f950b140101ce057802c80db002c016863d0256190c0368469275e01cc75483c1121901ce1dd89ca80db00b4321806d00e60f9ca5d4073807600b4036801d147e190c4ca80750c7a04ac029906f014a26cc0458bcf051a02a2036c03b003a01d4016863d0256014c837864300da28ec4c8807d014a26bc0458bcf051a01ca03ec0750016007401d83e707c6276c190858324ed01b6016863d025602fc2f5867b0f6a185a029c96112ce0cac4a5401f805a18f4095800b0a6602fc005852d00ea0074029801f061a4bb2029c38d0221007e00e800b00ea00b430786ef003e14cc247852d0c7a04ac0298fdf0bb206444a18159129206144a54053805a183c377801f001614cc247852d0c7a04ac03a801d0bc23f7c27c8f59181e014a016c00b0b4e002c00e807d00da1684a9f8075013a00bc01685f12c0218441eb8d60813b002c00e807d00da1684a9f80750146001c13882bd04d2027402880308147007c00585a30002028c2ec85151f3a0ce404640a3801600742d2801f00763c4c9a5805102e21172036d26900d9027630885f1226501d603a813a80fb14b481640758b4e002a036c01d00764f6a02bd13301b1012e4ca800101f9012637c867b01ad010600082a8804b50aca21848d243d002e0128643007600749fc80410016012402582710b66105c9768057260a03746594057804a007401d93f90082002c024804b04e2190c97685b10b6603746c3404b8b66190c20b8f6b003e00ec1f283eb0bc201b465940498276002c012864300ae0104025804880af01d406385cc8093190c134803b003a09c40b48007003e086410f821d07da0f7c37680490c21012e012864304d200ec138816900160104003801f04ee3c3c2f08f250186086410f80cd07d9012607081b10119002e02080250c8609a4003803b0b5e16ac2d6813b04e2)))) (q (q (ReplayFast.packedGroup 6 0x7c04780a9001a00a4095809d0e12382c038801f0052192401280050e32000400c84070812008480686c91b0e0d5c80740258002026a002c425004a00840008019003e1c6c35d866f013a003401586ef06fa00bc0028122805f1c2400f808f02ce02a47129131087e122c26690048057000400c871b0cde0f7c16881670056435c054402b811e007a012c01f00520864212808f0169008600083e30031007e00f80010031007e1f1804301061b2c163807f00860f9402486cb003e2f14070401f8106010c36583570056007c1bf837d07ca00340108179043a43140124021801a2d7c002919c803f020c0218e5d003e0c94015800d00921b2c8628d870812008200fc08304d2010c3658083004e51a403f8029001a0d5c6d0801f025602a403680a70211007e00d80431cba0f9404f802f003e1342015c0431cba00a489f9691080a0ddc0278e9d0d96361c04c802b047a39249a8832d0b3a057204cc405009e010c72e8e9d2d221b2c6c3913f00520a9c11e40438002010ca3480290d49010e1f180990186031c35f8042818f01fc45f83e5013200340b380c7001e027406780a925064c1c036888f1269033e06780c3010609a409782e90395031e04c807f27fd0266a348098816b07546e781191ca5026606380b501fe026205ac0b5201a01fca6540c780fe02d48068830816b5a4404dc00d218902661678082803300a4006812b010602640b38019219a02a404d80c70b6e02d407786eb0bfa10942dd85bd1c96361c7dd90bb091613e488f8123145a4c4451540ef816a01fcae680ef2ab20b9c8ba90ba81df573417086850cca02d46658260818f02640b3943f003202a401494a10255026e04c809b02cd029e1168070813701fc1f5809a814305444cb40998142003406380a7250602641b480ef02722662077c3b3013300340539283018e028404c89b4814f031c0508029025617ac327800d000a486405389b5132e53540ab40a7800a0544014812b001a486405340c7801a24f2050c029010609c405080a881730da41b389e4814304ac38394a081332f644cb409182b225aa014c029001a171c06c402981221a2c03f80170052021405c80c7219a146404c809d0d8618f445b8167114202a422f84fd1b2d026604880c700fe02e428c868b0d860244063807f0172146434580290b6e11cc9738081219a491400b87410b0a2d52048ce7f08d602441948083013216dc0078f21081d026634580830c821b0c27c85c7001a01fc04e8709111222dc37b8ee881231a2c3628641010501fe2d3807f012203bc2d68167001602a4006808d0b06546499981148123026400580a900fe059c05085a7013a00344df899f0b5a28b40bf816d000228041b485290bce1c244f388150f061e64048417f814205fc2d6800d137e228403f83b313ce45a45a5417f814228ac00580a900fe059c00689bf02fe4b2c4a1417f814200344df80db8016053a04cc0a1001a3044038407f80fe304400580a900fe215416d812b0bca0fac00685ad0142169c04e8709137e28b416f894313ce14a45008367102a06ec1f88799079101fe34285a700fe16c421289e107a2439203fc099219a16c403f4099801a082c04c83ec8143028406d81668143002c05080a881b71a142d684b30b4e0034452812d01b62c1a077d02725c230440fc80ee82fb1dbc046417b82b225f20bbd0f9021105d60e4809c82cf00040b389fa82e3212c710416782b20ecc4c8800713b50076222801c8217277c085816282cb14b404e4099a1da0262018c0310275057e81e809c819343b42878305019103162d888270b66169c23080c482af0dbc133414f811a0f9401b814f0152000449b8383016e2afc08a844728721b5c741415180024d120a7c383011a00dc08a80a90b4e508404e4127824e275204cc50f0b5a16cc89f85b101320352093c007024d052e37b8838828f16dc04e414589fa3ba2054c127000e02a209fc007009504c62a68d12825b169c2d981468243169c04e411d85aa023208dd33b02590446228845919b9042e33989da820f1ef40b8410195d216b443440fb8cde19d40b3409d813a001c0ac898280cb160c7a785fd0056006c2d980dd123a0e4403280d481f3112c74140e9944e288c3398a1e81cf0e54a0240df81f6091a06dc35701b1035e0b2806c8193243c0d787be81830f9c07b40a78bd6055a04dc00d084a2eec194832f21763eec8ba84a1115645b204cd13f0b66169c5a3820b023a397461f816a80ff16b434292f30a1e3bb42d980db06ae21240b5407d801a058a03bc11b13f5006600c80c9028901961708d1680bf192c95e404f89ee1c6a00ac0d9001604ac003800d132a25bc1fb80150276032407a8969009e260c1f0841112ee03a44c885ef11b2543432e92ed17d642545df404f800e24b400689950f520f844bb401587ce001c02785ef1de20054337800d00960304005800102b225bc4c380f507ee49d442988510f561fcc211833b0d9613e42eb404f809e1bd4000812b001a012c0ac8991213625ba027c00105560dcc000800d0256048478783e100ee104449b861515d6575c06f40438d8a329438d403187d60012012c04901aa342436283290e35008610c83de802b01943624005800a16dc00c800b000a0004021800d0b7e557c00a80b91162225446788b71112) (q (ReplayFast.packedGroup 6 0x1f40c580510186272c06381651112001428b85010e16027405381b923de43fc3f787f10d9a1b449418afd0f2e1f6c2c5909f0aba05544da846902be044409593632211031e28085351f3e14a49c586cd02ce47bc24587f117121f6c737812a8187011403e818b005e1c2c37b8d79005e0114385818b0dee01f4210943280f300bc0069219008a01f4038870b21fd0116002800d02c6011403c80fd02ce030c0069283005e062c090800d0e1620e43ef85ad02ed030e00680f6808b01e4006806d001a02840638167024200bc169800d23da011440883ef0186378403840c7824200bc1e1800d02ce26fca6a848d23ea06ec49a808d0242003401b921902ba37aa061c66f0e3501e600680fd00f2030c06c802f00f702a4090870b07860034080812b00ce0da42d6807b0211019e002800d00cd030e0068079250602a407e8121000200bc38583eb016a0da416d80110256085c5e5810880f3003403c80d9001a09c4050407981fa0484006808d000200bc1e182f100f2030c0958071022a16b4221810909fe063a03cc02f0786003401b83ec805f003406b812100da01f4063818d03120f94017882f0f0a01e40c58151003a022c097402f831a0f940c4800d0dee00bc49a40d781ae003407f80e5126903fe06b801d01cb0f940c640d7800203fa03cc005001a058c03c89be805f173c0ee8005001a1bdc4cb81630226035c1a2822b005e039207fc00d031207740c68103018e00140c8899702c626fc4e58113068a14a40c9812301fe08c48ef8adc81ff00140068aa9005603fc274851a832700340028163068a20bc2b5872705a222446f5848b02ce3e445ea80a902561cfc25a8dca8323062406380050dee0ecc4f3899913fa0d145c5418d801a061a097c34505f5031e00681870e1204841f28189000a0034097899702c6044c03680d7068a031a097c3e5003a06240a8807d031604bc054808b0dba0d14249412f8e0e059c384812107ca0624002800d025d01f6002807c831700340384189801a0f8c0c3c9b9030b0004a5741838de6575c36c92f4830302dc3b292f682070f94081417f938e05ee003817a82e71b94741416d815e1332081c001020603bc1c180b700a203bc1d989eb0706018437b883b0f9e3944932410381de00740288173028e1c240ae8ff281df0f840288935243203bc2d68147111e01b2077c051138e03164ef87052c32212c0244051802203bc062852b020601420a1c06d0a06058a062c0c5020715fc04640c5a05602347e584510266050c00080c5218a44ca062c14301b102664ef816d1ccd01a6291889102c9019e03389bf00d219e4095406980ce26fc3858163132e55bc40d86f31072202c06c834500d218ac03640698786048408090e302cd019e1e18067132e017c09085ad139614a403440678de6019c4ef4069932e0f0c02f81210de61c2c386879f1122122c034866f013247348898934813316c42d98889013203546e989b5232612e40b340698de601a40b14015802a04ac062894f012103164cb83c300be005409581210e16222490c815d02fe122c5c4816707da031438689b50f3e464a00ac9970786017c0b18015243206040b394d502050606090815d2432265c385817f09162d0c80d417f9122048200ac613132e0f0c00a805e82f32104054407980f224d2097d2ed0dee00040b1806d003a0ecc0a8822b02ae04bc1a28aa71d762aaa007c007001d03e636b8709015203e408a4119823227b2042c085013905b61fb89b482d726a428189b082d31c2492493dd2922122c46f4157933227f40ab89f082bb149c0b9415782d2279a09bc9e7026e28b209dc5250a8d04e680d8166826305644ca8007016d04be4cc808b13cd04b64ef89cb0106271a093c4470151048e0b184ff137d04766e28a6682334d7c53540ef9d8a0232070c6f7126a044c1158aa481bf05942a940cf89d2469a065c7050e1204844ef40c7805e2b7c8ef8aaa809347f402440c38b622e2402dc69f00b502d602180b507c626e40028163126a4acc036822b0fde3a9a05ac04307c626e43858935024206ec386879f213e012204ec5a1013902be250809c815b127404e40a78b7a0272051c5a30139027e299809c81375a0c16a40998b5a04b2047c42f0261020e37a80ac80ff2d4c4a04079845650ca033c06707ea399a033c07913bd010e4ef80f72506010c949806680f31bf40244075891a01d2033c0111395017e03c806700fe222494192190bde047402f407f82c626e4385806d0fea206c9cf407980ce599c168816300da4e7c40d87811b81019e0b182f129aa26e40338dc90091019e03c879a80ab001451383830dee0154a5f872d00cd013e002813a809300044da404387ea1b9a017c00528b6003449a8113045608c406f851d178d00ae37b8113156900a61c18114804b160c7a74021800e02ba00fc935003b0ecc05e401982ce04ac005850f0f7e02a4789866f0d7a325c0658804802b0234051800902d5003e0ac8976800b000400283e5003100160ac80010032001400780150042007400f800d12d6190c0934021801a26fa00ec00d00fe005403680010032001400780250042044c00e40158002007c014802b0c860052015c07f00020064002800f004a008400680a9258a20a43ff87c700da0ecc0a886b101790096014812a800b) (ReplayFast.packedGroup 6 0x399c417815b1e2e082420d83f90f0a10a426f88e317160bec32984910112041a016c00100360f0c49b800f002602dc02880f302e2006c00980b70e0a55bc0544013801e014400080f3011a056400383e1132a25dc009802d02ca531407a905b130d00ee00d80b6805b003c0288981197624b200dc0a9005a006c3ea812a8037006c0c6402d805a0fac00d800f015201447208015260e059a016c01b001e01440168e4102ce006c00a9307015100b6054800d0036023401d86f3016a000405583b313ca1c2c016403b805e003c06e85830eba00ec0b3803f2472071201fc5b10b0616cc0288ec70bee0354068871a80773e8c0324015805e001400680151371006e04683e3003500b600289fd086624ea00dc0a9001e00ec00d85830a9600b4b2d800f005e13340b2800500a25d1c067402d8dd600bc002802d007e122c2698665099a024c34d851e807f003c0b286f30a462242016c02f07ca003c3798039091601a200dc00f0076059438485310dd6001401780a90de6014401f8b5300ca3d3c00d82e5107201fc33587df0cde122c08e93ef005900fe00780a902ce00fc91c8558807f003c01d802f07ca0504047965b007100ee08d800e806b0594028964302a5000e00180208053003c0288029139500ce51f8821146500b60b590de8053277c4da8739137100860288165015e054a008c4692d3d003e0088053001e008437b8029006600b41f18abf0e1a0ecc3c980a7007500b60198029001e008437b8383005a00041d980b70142043c382883b068a39446ef803b05a2040c07d8083021100ce016864f000200bc01083b300ee003c08780290e123a52014c029004305fc00780210066003400386f5005a00fc55f870d0f3e056401a899512ee59ac42180491b9100fe1f080338dea00b40078011016a00fc062802f002a26e407789cb0a4a011402587cd217a150c21f8033183602a2025c00f0dea02d4008802f002a26e407789cb0a4a265c3d387d922a200040738060807f031437a800f016a00440178015137203bc4e5803f118e01b201fc0cb073100b6007801102ce1c1c016800d005e486401f89c7016a00544dc80ef13960e640168167001e003401f8935138e486405a8011005e00544dc80ef139614944cb93d50fb21e9c0008061008a039c8a84045801a08ac03681df0e86048201fc02d001a0454016800d007e14942938147021100fe00780a72a62059a010c021126900b6008800f009e00fc02581670dea00b4339813f021500b6016813f13bd00b69ea884b24ea00b49ea884b0089012e37a816727aa212c02580970ce61bd438393d51096052409483830dea20fc3e995d7242e1b640958547087e036494a81830151012e4b3893f027a011201fc00f007e001c00f803f000e013c0b3804b0dea4f5442581030e0e016c93a812d02061c1c0948399000227b202dca6b108e277a025c00702ce19cc05b403f82ce00fc339804a807f004402786f502ce0f8c9ea881b007e1ad2027c17b022901161fa8716801f00040074015801a019c00a80a8801f0f940078383008a0452024c2d110c604aa022c011001e0e0c0b1800f01720114024893707d61c2c37b83b313fe26647cb81670fea20e442587df009e05a403b404f808a004400783830172012449b83eb076627fc37b870b13323e5c41c8edb2ae606e4a3f82d10fea212ca47812b105e1f140b389e7009e03cc02f80f91f2202c402d405f93ce027c04e80a3091627c40ab8127102d013e38586f7022e575c3cf866f1f0a0b444688439015101260078011172a003c37b80450e1620bc3c2804907d60ecc4cc82d31b81012600786f70e1620bc3c28167076601241688dc10165012638586f7105e1e143fa881b2cce04aca5080a907d601cc4cc4045a95e003e02283e5001e26e2022c3e907d626d4008816324321c2c41c8edb1b920b443fa815912d6212c1e1899729aa0114024813101f60332024c02f002a01ea022c3c30022011405b805f005d011690c81348023001403c92190022277c38287f5109601244ef40118002004403c9219008a1c2c386879307660184551401180f24864022870b10723b6c8f687fd024a212c008807d000a02dc050806f009d01160228079000a061408180b7022a02ac078810880230fac00880c2808b01e408a807d00f248640228095000a277c4dc83f50196002c0bc40958196040c4f4406f812a180c0378166808b01e400280b7008a1c2c03e807924320fd406d883f0fa6029c2a386d91ccd01160058079000a02dc0a7870500fa01e490c883f07661f4c00080bd13ca011408189ec80fb01e408a807d088e013e02780a880fb01e406c80c300fa10fc06380792432039400284470152190c7df816727be500441687d31ca2029c93240e5800a035e4ef89350e0a4d6a03ec07d0185031e03c806c818701e408a401180f2486400283e3157e20b43e780c320c6004408440c380f2486405a80a78252007203ec00b024d01e60038159000a26544be86f5070600d41fb942e808b04a409d4033815e406c2f7866b066205b42698b6307ca00ca017c04500fa062c03c80510b9e0034017870b000a145c06189cb018e029c2458e1d01ae1fbc8f740d78a0201442e787c30fea205c57e8af5087e11fc2c5815f03522a82053c079008a003401783c30b9e))) (q (q (ReplayFast.packedGroup 5 0x1bdc78b88911cce19bc2458937203601540744007801e014408483f50006003c37d8cbb1ffa1bdc49a8031000e362c0b14007801e023401b806c8007003c028801b000e1c2400180a90de60004079882d02321f6cb4f4007802e02a40078165000e0f941f08071088a389400e801b0152003c38286dd0dc2277c54380e3268213f43f885d6800f001c010801901b100861f480d9000f006c0038abf002e02a40128021005a04ac7058070805b000c00d800f00a21dfcb158641126e104470e8d84804b007400b801b01521bcc0078c1d107e00cc3e384451c16595425e812b02ce122c01a4021802e02a40b39655088a01c200ec00f003a0f8c1f2802102de000400b801b01521bcc0078045258a4ab4012816501be154408f913d030202740dc81eb004f022c05040258152005c9628445096d00861f0801d80360074009c3e9002500760008045029e009a00bc025003602dc00b80a90de601b47888021002e00b4036822b003900b600b8021003602a437980d700d9009601080198036004a00bc01b002e0f8c0758021002e0f8c0078051004a3e1c00c80270006006c00381490c9a3612013c02d030d0096007875d23ae0f9c0204019802e003c287808d0b0603744878bab004a143c007808d0b062eac06e8017019243b4001801b00a20c0c77680d50d1e04ac05f8018804b43b41a6830b02c1005e010801b002600940138017050d0096054800f011a008400d8051004a000405b810901e6011401d85fd005a061c172866b091602bc294815a80771c1400786f30092059c007846702c6143c06e965b06c10086010810d001d008600d83e5007600fc01083e90006006c007805113be272c4dc94d50fd6212c42687970fb62c54a3f4021803600ec01f83e5001e00f4010403f87ce010a01ec00f00a2006c082403b87ca00f401d4021804213dc069403d8706006c00780510002042449b803c80770e0c01d403d81521bec0a640299bd6059a001c00307ca006c05486f3000200f41f48028807b003c00183e50036000449b8051157e02a41c180b702121c54ab7884a8007003c000801b002602a4022803f02ca02dc382808d0de60124036803d28c217942f3812b02ce000c0a28070807b02a4379801b002602dc382800f005a061c1f180a10fea212c0288109011a0004022803f02ca0124036871523ce0c8c271870d0eca007402c86e506da0dac1c28e8324c2109c01e83fb011202ea024c6f3105a39442c1932d0aa2047c21f8173070d011600d800f00a203cc05486f3013100fe00780510036004c08480b70a5200b40c383e30142000407980a9003a1c1402c86f30e86) (ReplayFast.packedGroup 4 0x4cc0a09133015a00e2002c02f016d0006002802f00121c24001800f00a2000409580bf000e004437b814b105e1f7c393801514ce2a746e28f17091619bc80d8b92802b04ac0178b371b9613fc51f401193be2e6c0b14007800a003c028802f002100060028009005e001c3848003001e014400089cb137e277c00a8163068a01d40b383e50246044c976904b155200aca2d8d1e802b003c02880118006002c0824001800a00240078051021214a438486f7105e1c9c0a587df1ba220b40178891091600049f391e7153a28fcb1580288003122c3848003001e0144337901b02ce43e43288001026d00260178003001e01444d28997133e26cc29486f70df63c5c4488deb0cde122c09c4005800e001400480a0800b0f94001800f0e120144002800b19ee029409580bf01221bdc0a587f50fae1fbc0088a5d26de252a004c009002a014a004c709105e1bdc00780511396000c0ac896b011a253c04d8009025601b40a184690046018a00ac3450006003c3c2872705f6372c04384f92ad1001e05080070006003c0288187002a001453589df006214a437b91cd12cd005600380b7030e00bc00a8019091647b4393801702c5006600a800f00a20424384805d0fce371200bc003001e31f472340078006003c028870f000e28244dc86fb0a52)) (q (ReplayFast.packedGroup 3 0x1427f8052800b001c0384001800e01c4002802700010016004801e800302840018011001600041a280528003001400380030022002c007800102ca00240238015156a2aa46f48a42802b1c145c54011800e00bc05b8001000e00240078165008e00444df806d022613f407680e1212a2ad2008c6f7000e01c4076806c800b001c0024009801e00040b28003001211440be4009801e00040b28007005e014400480df002205d404e84ef214607f464d810d1f11004600780030002059402b808101090026026800e800f003c000816500060144229800726ce01ac04640078006003c000816520725a94229808d01b2) (ReplayFast.packedGroup 0 0x30182000400680128003000c008800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45038 : (runProg 6 (evenMask 217) (s45038,get4 s45038 0) p45038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 33] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h82 h94 h96 h100 h111 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s45038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R (R Z5540 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R Z7029 u52 52),Z1590,Z1590⟩,Z2560⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z912 82),(R (R Z5845 u60 60) u124 124),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u36 Z1825 36),Z7237,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2851⟩,⟨⟨Z386,Z4825,Z386,Z386⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z6683 u52 52),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z2044,Z7473,Z2044,Z2044⟩,(R u57 Z3033 57)⟩,⟨⟨Z545,(R (R Z5163 u60 60) u124 124),Z545,Z545⟩,⟨Z1282,Z6884,Z1282,Z1282⟩,⟨Z2275,Z7777,Z2275,Z2275⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,Z5583,Z758,Z758⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7062,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2642⟩,⟨⟨Z295,(R (R Z4548 u60 60) u124 124),Z295,Z295⟩,⟨Z958,Z6009,Z958,Z958⟩,⟨Z1905,Z7278,Z1905,Z1905⟩,Z2869⟩,⟨⟨Z450,(R (R Z4896 u60 60) u124 124),Z450,Z450⟩,⟨(R u7 Z1148 7),(R Z6746 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),Z7600,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3319⟩,⟨⟨Z579,Z5271,Z579,Z579⟩,⟨Z1378,Z6911,Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7817 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z805 u96 96),(R (R Z5759 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1714 36),Z7117,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2699⟩,⟨⟨(R u71 Z322 71),(R (R Z4687 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1002,Z6257,Z1002,Z1002⟩,⟨(R (R Z1949 u46 46) u54 54),Z7337,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2923⟩,⟨⟨Z481,Z4978,Z481,Z481⟩,⟨(R u32 Z1193 32),(R Z6791 u52 52),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2145,Z7659,Z2145,Z2145⟩,Z3386⟩,⟨⟨Z621,Z5374,Z621,Z621⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6938,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u111 Z2446 111),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),Z5806,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R Z7154 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2761⟩,⟨⟨(R u7 Z339 7),Z4746,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1062,(R Z6517 u44 44),Z1062,Z1062⟩,⟨(R u7 Z1993 7),Z7437,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z515,(R (R Z5052 u60 60) u124 124),Z515,Z515⟩,⟨(R Z1233 u96 96),(R Z6835 u44 44),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2213 u44 44),(R Z7708 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3455⟩,⟨⟨Z654,Z5425,Z654,Z654⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6987,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2506 u110 110) u128 128),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R (R Z5557 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1595,Z7038,Z1595,Z1595⟩,Z2589⟩,⟨⟨Z261,(R (R Z4308 u60 60) u124 124),Z261,Z261⟩,⟨(R u82 Z916 82),(R (R Z5855 u60 60) u124 124),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7246 u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2855⟩,⟨⟨(R u1 Z398 1),Z4867,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u82 Z1114 82),Z6715,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2058,(R Z7481 u52 52),Z2058,Z2058⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z549 28),Z5178,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z6889,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7787 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z772 32),Z5713,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u1 Z1672 1),Z7070,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2649⟩,⟨⟨(R u7 Z304 7),Z4600,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z967,Z6057,Z967,Z967⟩,⟨Z1919,(R (R Z7288 u44 44) u52 52),Z1919,Z1919⟩,Z2875⟩,⟨⟨Z459,Z4914,Z459,Z459⟩,⟨(R u71 Z1163 71),Z6757,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z7613,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341⟩,⟨⟨Z587,(R (R Z5296 u60 60) u124 124),Z587,Z587⟩,⟨(R (R Z1389 u92 92) u123 123),Z6920,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u111 Z2431 111),(R Z7825 u52 52),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3617⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3881,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z809 u96 96),Z5774,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1727 36),(R Z7124 u44 44),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u71 Z327 71),(R (R Z4703 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u82 Z1009 82),Z6315,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1957,(R Z7375 u52 52),Z1957,Z1957⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z486,(R (R Z5019 u60 60) u124 124),Z486,Z486⟩,⟨Z1205,Z6811,Z1205,Z1205⟩,⟨(R (R Z2162 u44 44) u46 46),Z7666,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3422⟩,⟨⟨Z632,Z5381,Z632,Z632⟩,⟨(R Z1470 u30 30),(R Z6942 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u111 Z2451 111),Z3696⟩⟩,⟨⟨⟨Z181,Z4124,Z181,Z181⟩,⟨(R u82 Z894 82),Z5815,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u36 Z1773 36),(R (R Z7168 u44 44) u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4761,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1072,(R Z6585 u44 44),Z1072,Z1072⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7443,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u57 Z2948 57)⟩,⟨⟨Z522,(R (R Z5071 u60 60) u124 124),Z522,Z522⟩,⟨(R u57 Z1242 57),Z6849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R Z7714 u44 44),Z2217,Z2217⟩,Z3471⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5467,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7001,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u57 Z2516 57),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z5565,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u96 96),Z7048,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R Z2607 u118 118) u122 122)⟩,⟨⟨Z270,(R (R Z4362 u60 60) u124 124),Z270,Z270⟩,⟨Z940,(R (R Z5862 u60 60) u124 124),Z940,Z940⟩,⟨Z1894,Z7260,Z1894,Z1894⟩,Z2859⟩,⟨⟨(R u65 Z422 65),(R (R Z4881 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z6731,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z7488 u52 52),Z2071,Z2071⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z557,(R (R Z5188 u60 60) u124 124),Z557,Z557⟩,⟨(R u28 Z1342 28),Z6894,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2313,(R Z7799 u44 44),Z2313,Z2313⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z780,Z5732,Z780,Z780⟩,⟨(R u65 Z1695 65),Z7075,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658⟩,⟨⟨(R u7 Z314 7),(R (R Z4644 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z975 28),Z6073,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1923,Z7298,Z1923,Z1923⟩,Z2888⟩,⟨⟨Z469,(R (R Z4935 u60 60) u124 124),Z469,Z469⟩,⟨(R u71 Z1171 71),Z6764,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7635,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R Z595 u92 92),(R (R Z5310 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1393 u123 123),Z6925,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u111 Z2435 111),(R Z7833 u44 44),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3645⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3885,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u1 Z830 1),Z5779,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1746,Z7138,Z1746,Z1746⟩,Z2731⟩,⟨⟨(R u71 Z331 71),(R (R Z4722 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,Z6431,Z1023,Z1023⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7388 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2936 57)⟩,⟨⟨Z490,Z5037,Z490,Z490⟩,⟨Z1220,(R Z6816 u52 52),Z1220,Z1220⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7671 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z644,(R (R Z5401 u60 60) u124 124),Z644,Z644⟩,⟨(R u94 Z1475 94),Z6965,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z3712⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4176,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u82 Z903 82),(R (R Z5830 u60 60) u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1808,(R Z7184 u44 44),Z1808,Z1808⟩,Z2826⟩,⟨⟨(R u71 Z363 71),(R (R Z4797 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,(R Z6615 u44 44),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z7457 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z531,Z5101,Z531,Z531⟩,⟨(R u121 Z1265 121),Z6855,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z7726,Z2224,Z2224⟩,Z3503⟩,⟨⟨(R u94 Z684 94),(R (R Z5492 u60 60) u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 Z1554 32),(R Z7014 u52 52),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2541 121),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u111 (R u71 Z746 71) 111),Z5576,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1605,Z7056,Z1605,Z1605⟩,(R Z2635 u52 52)⟩,⟨⟨Z289,(R (R Z4414 u60 60) u124 124),Z289,Z289⟩,⟨Z948,(R (R Z5869 u60 60) u124 124),Z948,Z948⟩,⟨Z1899,Z7266,Z1899,Z1899⟩,Z2864⟩,⟨⟨(R u65 Z430 65),(R (R Z4887 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),Z6740,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z7586 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u111 Z3257 111)⟩,⟨⟨Z573,(R (R Z5220 u60 60) u124 124),Z573,Z573⟩,⟨(R u28 Z1349 28),(R Z6899 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2320 u46 46),(R Z7806 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,(R (R Z5745 u60 60) u124 124),Z795,Z795⟩,⟨(R u65 Z1703 65),(R Z7080 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u123 123)⟩,⟨⟨(R u71 Z318 71),Z4676,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z993 u18 18) u52 52),(R Z6093 u52 52),(R (R Z993 u18 18) u52 52),(R (R Z993 u18 18) u52 52)⟩,⟨Z1931,Z7302,Z1931,Z1931⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z477,Z4960,Z477,Z477⟩,⟨Z1177,Z6785,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z7652,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨Z599,(R (R Z5338 u60 60) u124 124),Z599,Z599⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6933,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u111 Z2440 111),(R Z7845 u44 44),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4042 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5788 u60 60) u124 124),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1758,Z7145,Z1758,Z1758⟩,(R Z2743 u54 54)⟩,⟨⟨(R u7 Z335 7),Z4733,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,Z6473,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z7423,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z499,Z5044,Z499,Z499⟩,⟨(R Z1229 u96 96),Z6831,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7701 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z650,(R (R Z5410 u60 60) u124 124),Z650,Z650⟩,⟨(R u94 Z1481 94),Z6976,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u111 Z2485 111),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4246 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z908 82),Z5836,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1816 u100 100),Z7197,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2834⟩,⟨⟨(R u71 Z367 71),(R (R Z4811 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z6639 u44 44),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2030,(R Z7464 u44 44),Z2030,Z2030⟩,(R u57 Z3029 57)⟩,⟨⟨Z540,Z5114,Z540,Z540⟩,⟨(R u121 Z1276 121),(R Z6867 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2233 111),Z7769,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3519⟩,⟨⟨(R u94 Z692 94),Z5502,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 Z1562 32),Z7021,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 Z2548 121),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5541,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,(R (R Z7032 u44 44) u52 52),Z1591,Z1591⟩,(R (R Z2581 u52 52) u54 54)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4300,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z913 82),(R (R Z5848 u60 60) u124 124),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u36 Z1831 36),Z7240,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2852⟩,⟨⟨Z387,(R (R Z4857 u60 60) u124 124),Z387,Z387⟩,⟨(R u82 Z1108 82),(R (R Z6695 u44 44) u52 52),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u36 Z2047 36),(R Z7475 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3034 57)⟩,⟨⟨Z546,(R (R Z5170 u60 60) u124 124),Z546,Z546⟩,⟨Z1288,Z6885,Z1288,Z1288⟩,⟨Z2281,(R Z7778 u44 44),Z2281,Z2281⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z768 32),(R (R Z5584 u60 60) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7063,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2643⟩,⟨⟨Z296,(R (R Z4581 u60 60) u124 124),Z296,Z296⟩,⟨Z961,Z6029,Z961,Z961⟩,⟨Z1908,(R Z7283 u44 44),Z1908,Z1908⟩,Z2872⟩,⟨⟨Z452,(R (R Z4899 u60 60) u124 124),Z452,Z452⟩,⟨(R u7 Z1149 7),Z6749,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z7603 u52 52),Z2083,Z2083⟩,Z3322⟩,⟨⟨Z581,(R (R Z5275 u60 60) u124 124),Z581,Z581⟩,⟨Z1379,Z6912,Z1379,Z1379⟩,⟨(R u111 Z2428 111),(R Z7821 u52 52),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3878,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z806,Z5762,Z806,Z806⟩,⟨(R u36 Z1723 36),Z7120,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2705⟩,⟨⟨(R u71 Z324 71),(R (R Z4688 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1003,(R Z6277 u44 44),Z1003,Z1003⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7349 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨Z482,(R (R Z5010 u60 60) u124 124),Z482,Z482⟩,⟨Z1195,Z6806,Z1195,Z1195⟩,⟨(R (R Z2157 u44 44) u46 46),Z7660,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3388⟩,⟨⟨Z625,Z5375,Z625,Z625⟩,⟨Z1447,Z6939,Z1447,Z1447⟩,(R u111 Z2448 111),Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z4113 u60 60) u124 124),Z141,Z141⟩,⟨(R u65 Z856 65),(R (R Z5809 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z7157,Z1763,Z1763⟩,Z2764⟩,⟨⟨(R u7 Z340 7),Z4747,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1064,(R Z6519 u44 44),Z1064,Z1064⟩,⟨(R u7 Z1996 7),Z7438,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z518,(R (R Z5054 u60 60) u124 124),Z518,Z518⟩,⟨(R Z1234 u96 96),(R Z6837 u52 52),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z7710 u52 52),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3456⟩,⟨⟨Z657,Z5426,Z657,Z657⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6988 u44 44),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2507,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z722 7),Z5560,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,Z7044,Z1597,Z1597⟩,(R u82 Z2590 82)⟩,⟨⟨Z267,Z4310,Z267,Z267⟩,⟨Z917,(R (R Z5858 u60 60) u124 124),Z917,Z917⟩,⟨Z1871,Z7247,Z1871,Z1871⟩,Z2856⟩,⟨⟨(R u65 Z415 65),Z4870,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1116 94),Z6716,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2059,Z7482,Z2059,Z2059⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z551,(R (R Z5181 u60 60) u124 124),Z551,Z551⟩,⟨(R u94 Z1320 94),Z6890,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7789 u52 52),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z774 32),(R (R Z5715 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1689 65),Z7071,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2651⟩,⟨⟨(R u7 Z305 7),(R (R Z4614 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z968,Z6059,Z968,Z968⟩,⟨Z1920,Z7294,Z1920,Z1920⟩,Z2876⟩,⟨⟨Z461,Z4915,Z461,Z461⟩,⟨(R u71 Z1165 71),Z6759,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z7616 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351⟩,⟨⟨Z590,(R (R Z5301 u60 60) u124 124),Z590,Z590⟩,⟨(R (R Z1390 u92 92) u123 123),Z6921,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u111 Z2432 111),(R (R Z7828 u44 44) u52 52),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z810 u96 96),Z5775,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1729,(R Z7126 u52 52),Z1729,Z1729⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u71 Z328 71),(R (R Z4704 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u82 Z1012 82),(R Z6333 u44 44),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1963,(R Z7379 u44 44),Z1963,Z1963⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z487,(R (R Z5027 u60 60) u124 124),Z487,Z487⟩,⟨Z1209,Z6812,Z1209,Z1209⟩,⟨Z2164,Z7667,Z2164,Z2164⟩,Z3424⟩,⟨⟨Z637,(R (R Z5388 u60 60) u124 124),Z637,Z637⟩,⟨(R Z1471 u30 30),(R Z6944 u52 52),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u111 Z2452 111),Z3707⟩⟩,⟨⟨⟨Z184,Z4136,Z184,Z184⟩,⟨(R u82 Z897 82),(R (R Z5816 u60 60) u124 124),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1791,(R Z7169 u44 44),Z1791,Z1791⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z344 7),(R (R Z4766 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1073,(R Z6593 u52 52),Z1073,Z1073⟩,⟨(R u71 Z2013 71),Z7453,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z523,(R (R Z5086 u60 60) u124 124),Z523,Z523⟩,⟨(R u57 Z1244 57),Z6851,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2219,(R Z7716 u52 52),Z2219,Z2219⟩,Z3498⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5471 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7004,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u57 Z2518 57),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u111 (R u71 Z740 71) 111),(R (R Z5570 u60 60) u124 124),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1602 u96 96),(R Z7049 u44 44),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2613⟩,⟨⟨Z286,(R (R Z4363 u60 60) u124 124),Z286,Z286⟩,⟨Z942,(R (R Z5864 u60 60) u124 124),Z942,Z942⟩,⟨Z1895,(R Z7261 u44 44),Z1895,Z1895⟩,Z2860⟩,⟨⟨(R u65 Z424 65),Z4882,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z6732,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z7567,Z2072,Z2072⟩,(R Z3233 u64 64)⟩,⟨⟨(R u28 Z558 28),(R (R Z5190 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1346 28),Z6895,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7801 u52 52),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z785,(R (R Z5736 u60 60) u124 124),Z785,Z785⟩,⟨(R u65 Z1698 65),Z7076,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2660 u123 123)⟩,⟨⟨(R u7 Z315 7),Z4652,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z976,Z6075,Z976,Z976⟩,⟨Z1924,Z7299,Z1924,Z1924⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z470,Z4944,Z470,Z470⟩,⟨(R u71 Z1172 71),Z6768,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z7638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨(R Z596 u92 92),(R (R Z5312 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6926,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u111 Z2437 111),(R Z7835 u52 52),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5781 u60 60) u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1755,Z7140,Z1755,Z1755⟩,Z2735⟩,⟨⟨(R u71 Z332 71),(R (R Z4723 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z6457,Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7393 u44 44) u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2937 57)⟩,⟨⟨Z491,(R (R Z5040 u60 60) u124 124),Z491,Z491⟩,⟨Z1221,Z6817,Z1221,Z1221⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7683 u44 44) u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3441⟩,⟨⟨Z646,Z5403,Z646,Z646⟩,⟨(R u94 Z1476 94),(R Z6967 u44 44),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z3713⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4182 u60 60) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u82 Z904 82),(R (R Z5833 u60 60) u124 124),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1813 u100 100),Z7193,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2827⟩,⟨⟨(R u71 Z364 71),Z4798,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,(R Z6623 u52 52),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7459 u52 52),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z532,Z5109,Z532,Z532⟩,⟨(R u121 Z1270 121),(R Z6859 u44 44),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2226 111),(R (R Z7728 u44 44) u52 52),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3505⟩,⟨⟨(R u94 Z686 94),(R (R Z5497 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u32 Z1556 32),Z7017,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u121 Z2542 121),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R (R Z5579 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7059,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2637 u52 52)⟩,⟨⟨Z291,(R (R Z4416 u60 60) u124 124),Z291,Z291⟩,⟨Z950,(R (R Z5871 u60 60) u124 124),Z950,Z950⟩,⟨Z1900,Z7267,Z1900,Z1900⟩,Z2865⟩,⟨⟨(R u65 Z431 65),Z4888,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z6741,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z7587,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z574,(R (R Z5233 u60 60) u124 124),Z574,Z574⟩,⟨Z1352,Z6900,Z1352,Z1352⟩,⟨(R u111 Z2332 111),(R Z7808 u44 44),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z797,(R (R Z5748 u60 60) u124 124),Z797,Z797⟩,⟨(R u65 Z1704 65),(R Z7103 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2665 u123 123)⟩,⟨⟨(R u71 Z319 71),Z4684,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u82 Z997 82),(R Z6095 u52 52),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1937,(R Z7303 u44 44),Z1937,Z1937⟩,Z2910⟩,⟨⟨Z478,(R (R Z4964 u60 60) u124 124),Z478,Z478⟩,⟨Z1182,Z6786,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7655,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z609,Z5339,Z609,Z609⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6934,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u111 Z2441 111),(R (R Z7851 u44 44) u52 52),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4044 u60 60) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5794 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R Z7148 u44 44),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2744 u54 54)⟩,⟨⟨(R u7 Z336 7),Z4734,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1053,Z6497,Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R Z7430 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z500,(R (R Z5045 u60 60) u124 124),Z500,Z500⟩,⟨(R Z1230 u96 96),Z6832,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,(R Z7703 u52 52),Z2189,Z2189⟩,Z3447⟩,⟨⟨Z651,(R (R Z5413 u60 60) u124 124),Z651,Z651⟩,⟨Z1484,Z6981,Z1484,Z1484⟩,(R u111 Z2487 111),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4248 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z909 82),(R (R Z5837 u60 60) u124 124),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1817,(R Z7198 u44 44),Z1817,Z1817⟩,Z2836⟩,⟨⟨(R u71 Z368 71),Z4812,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z6645 u52 52),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u36 Z2036 36),(R Z7466 u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3030 57)⟩,⟨⟨Z541,(R (R Z5146 u60 60) u124 124),Z541,Z541⟩,⟨(R u121 Z1277 121),(R Z6874 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2239 u123 123),Z7771,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3522⟩,⟨⟨(R u94 Z695 94),(R (R Z5504 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u32 Z1563 32),(R Z7023 u44 44),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u121 Z2550 121),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z5545,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,(R Z7033 u44 44),Z1592,Z1592⟩,(R (R (R Z2582 u18 18) u52 52) u54 54)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4306 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z914 82),(R (R Z5850 u60 60) u124 124),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7241,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2853⟩,⟨⟨(R u1 Z389 1),Z4861,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1110 94),(R Z6709 u52 52),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u36 Z2049 36),(R Z7477 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z547,Z5172,Z547,Z547⟩,⟨(R u28 Z1291 28),Z6886,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7780 u52 52),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z770 32),Z5585,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1659,(R Z7064 u44 44),Z1659,Z1659⟩,Z2645⟩,⟨⟨Z297,(R (R Z4582 u60 60) u124 124),Z297,Z297⟩,⟨Z964,Z6041,Z964,Z964⟩,⟨Z1911,(R Z7285 u52 52),Z1911,Z1911⟩,Z2873⟩,⟨⟨Z453,(R (R Z4901 u60 60) u124 124),Z453,Z453⟩,⟨(R u71 Z1158 71),Z6755,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z7605,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨Z583,(R (R Z5283 u60 60) u124 124),Z583,Z583⟩,⟨Z1381,(R Z6913 u44 44),Z1381,Z1381⟩,⟨(R u111 Z2429 111),Z7822,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z807 u96 96),(R (R Z5766 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1724 36),Z7121,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u71 Z325 71),(R (R Z4701 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1006,Z6305,Z1006,Z1006⟩,⟨Z1951,(R Z7351 u52 52),Z1951,Z1951⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z484,Z5013,Z484,Z484⟩,⟨(R u32 Z1197 32),Z6809,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7663 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3390⟩,⟨⟨Z626,Z5376,Z626,Z626⟩,⟨Z1461,Z6940,Z1461,Z1461⟩,(R u111 Z2449 111),Z3675⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4114 u60 60) u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 Z891 82),(R (R Z5812 u60 60) u124 124),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1764 u100 100),(R Z7159 u44 44),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4749 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1067,(R Z6525 u52 52),Z1067,Z1067⟩,⟨(R u71 Z2007 71),(R Z7440 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z519,Z5055,Z519,Z519⟩,⟨Z1235,Z6838,Z1235,Z1235⟩,⟨(R Z2215 u47 47),Z7711,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3458⟩,⟨⟨Z663,(R (R Z5429 u60 60) u124 124),Z663,Z663⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6990 u52 52),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u57 Z2509 57),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z5562,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,Z7045,Z1598,Z1598⟩,(R u82 Z2596 82)⟩,⟨⟨Z268,Z4311,Z268,Z268⟩,⟨Z926,Z5859,Z926,Z926⟩,⟨Z1879,Z7257,Z1879,Z1879⟩,Z2857⟩,⟨⟨(R u65 Z418 65),(R (R Z4874 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z6724,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z2064,(R (R Z7484 u44 44) u52 52),Z2064,Z2064⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u28 Z552 28),Z5182,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z6892,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7792 u44 44) u52 52),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z777 32),(R (R Z5723 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1692 65),Z7073,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2652⟩,⟨⟨(R u7 Z306 7),(R (R Z4616 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,Z6065,Z969,Z969⟩,⟨Z1921,Z7295,Z1921,Z1921⟩,Z2877⟩,⟨⟨Z462,(R (R Z4919 u60 60) u124 124),Z462,Z462⟩,⟨(R u71 Z1167 71),(R Z6760 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R (R Z7628 u44 44) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R Z593 u92 92),(R (R Z5305 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6923,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u111 Z2433 111),(R Z7829 u44 44),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3883,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z811,(R (R Z5777 u60 60) u124 124),Z811,Z811⟩,⟨Z1743,Z7127,Z1743,Z1743⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z4714 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1015,(R Z6341 u52 52),Z1015,Z1015⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7381 u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z2933 57)⟩,⟨⟨Z488,(R (R Z5034 u60 60) u124 124),Z488,Z488⟩,⟨Z1212,Z6813,Z1212,Z1212⟩,⟨Z2171,Z7668,Z2171,Z2171⟩,Z3425⟩,⟨⟨Z638,(R (R Z5395 u60 60) u124 124),Z638,Z638⟩,⟨(R Z1472 u30 30),Z6960,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u111 Z2453 111),Z3708⟩⟩,⟨⟨⟨Z188,Z4168,Z188,Z188⟩,⟨(R u82 Z899 82),(R (R Z5821 u60 60) u124 124),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1802,Z7173,Z1802,Z1802⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z4782 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1074,Z6603,Z1074,Z1074⟩,⟨(R u71 Z2016 71),Z7454,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z525,Z5088,Z525,Z525⟩,⟨(R u57 Z1245 57),(R Z6852 u44 44),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2220 111),(R Z7723 u44 44),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3500⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5479 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7005 u44 44),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R u121 Z2535 121),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),Z5573,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u96 96),(R Z7051 u52 52),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2632⟩,⟨⟨Z287,(R (R Z4364 u60 60) u124 124),Z287,Z287⟩,⟨Z943,(R (R Z5866 u60 60) u124 124),Z943,Z943⟩,⟨Z1897,(R Z7263 u52 52),Z1897,Z1897⟩,Z2862⟩,⟨⟨(R u65 Z427 65),Z4883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z6733,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z7582,Z2076,Z2076⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R Z5192 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1347 28),Z6896,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7802,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,(R (R Z5741 u60 60) u124 124),Z788,Z788⟩,⟨(R u65 Z1700 65),Z7077,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2661 u123 123)⟩,⟨⟨(R u7 Z316 7),(R (R Z4666 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z978 28),Z6081,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,Z7300,Z1925,Z1925⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z473,(R (R Z4950 u60 60) u124 124),Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z6775 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z7639 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R Z597 u92 92),(R (R Z5325 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1396 28),Z6927,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u111 Z2438 111),(R (R Z7838 u44 44) u52 52),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5784 u60 60) u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1756,(R Z7141 u44 44),Z1756,Z1756⟩,(R Z2740 u54 54)⟩,⟨⟨(R u71 Z333 71),(R (R Z4724 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1044,Z6461,Z1044,Z1044⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7394 u44 44),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2938 57)⟩,⟨⟨Z492,Z5041,Z492,Z492⟩,⟨Z1224,Z6818,Z1224,Z1224⟩,⟨(R Z2186 u122 122),(R Z7684 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3443⟩,⟨⟨Z647,(R (R Z5406 u60 60) u124 124),Z647,Z647⟩,⟨(R u94 Z1478 94),Z6971,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3715⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4183 u60 60) u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u82 Z905 82),Z5834,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z1814 u100 100),Z7194,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2830⟩,⟨⟨(R u71 Z365 71),Z4799,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z6633,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z7461,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z535,Z5111,Z535,Z535⟩,⟨(R u121 Z1271 121),(R Z6861 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2228 111),(R Z7729 u44 44),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3506⟩,⟨⟨Z689,Z5498,Z689,Z689⟩,⟨(R u32 Z1557 32),(R Z7018 u44 44),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2544 121),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u111 (R u71 Z749 71) 111),Z5580,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7060,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2638 u52 52)⟩,⟨⟨Z293,Z4420,Z293,Z293⟩,⟨Z952,(R (R Z5872 u60 60) u124 124),Z952,Z952⟩,⟨Z1902,Z7271,Z1902,Z1902⟩,Z2866⟩,⟨⟨Z436,Z4889,Z436,Z436⟩,⟨(R u7 Z1145 7),Z6743,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,Z7597,Z2080,Z2080⟩,Z3317⟩,⟨⟨Z576,Z5234,Z576,Z576⟩,⟨Z1358,Z6901,Z1358,Z1358⟩,⟨(R u111 Z2334 111),(R Z7810 u52 52),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z799,(R (R Z5750 u60 60) u124 124),Z799,Z799⟩,⟨Z1706,Z7107,Z1706,Z1706⟩,Z2693⟩,⟨⟨(R u71 Z320 71),(R (R Z4685 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u82 Z999 82),Z6185,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7328 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2911⟩,⟨⟨Z479,Z4969,Z479,Z479⟩,⟨(R u32 Z1184 32),Z6788,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2131,(R Z7656 u44 44),Z2131,Z2131⟩,Z3384⟩,⟨⟨Z615,Z5370,Z615,Z615⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6935,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u111 Z2443 111),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z5800 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z7150 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2757⟩,⟨⟨(R u7 Z337 7),Z4737,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,Z6513,Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z7433,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z503,Z5046,Z503,Z503⟩,⟨Z1231,Z6833,Z1231,Z1231⟩,⟨(R (R Z2210 u44 44) u47 47),Z7705,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3451⟩,⟨⟨Z652,(R (R Z5415 u60 60) u124 124),Z652,Z652⟩,⟨Z1487,Z6984,Z1487,Z1487⟩,(R u111 Z2489 111),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4272,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z910 82),(R (R Z5841 u60 60) u124 124),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u36 Z1819 36),(R Z7200 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2848⟩,⟨⟨(R u71 Z369 71),Z4816,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u82 Z1103 82),(R Z6673 u44 44),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u36 Z2041 36),Z7469,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3031 57)⟩,⟨⟨Z543,(R (R Z5155 u60 60) u124 124),Z543,Z543⟩,⟨(R u121 Z1279 121),(R Z6876 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,(R Z7772 u44 44),Z2269,Z2269⟩,Z3524⟩,⟨⟨(R Z700 u110 110),(R (R Z5506 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1566,(R Z7025 u52 52),Z1566,Z1566⟩,(R u121 Z2551 121),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R (R Z5549 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,Z7037,Z1594,Z1594⟩,(R (R (R Z2586 u18 18) u52 52) u54 54)⟩,⟨⟨Z247,(R (R Z4307 u60 60) u124 124),Z247,Z247⟩,⟨(R u82 Z915 82),(R (R Z5852 u60 60) u124 124),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z7243,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2854⟩,⟨⟨(R u1 Z392 1),(R (R Z4866 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z6713,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z2054,(R Z7479 u44 44),Z2054,Z2054⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z548,(R (R Z5176 u60 60) u124 124),Z548,Z548⟩,⟨(R (R Z1313 u18 18) u30 30),Z6888,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨(R Z2291 u124 124),(R Z7785 u52 52),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z771,(R (R Z5586 u60 60) u124 124),Z771,Z771⟩,⟨(R u1 Z1663 1),Z7069,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2646⟩,⟨⟨Z298,(R (R Z4584 u60 60) u124 124),Z298,Z298⟩,⟨Z966,Z6043,Z966,Z966⟩,⟨Z1914,Z7286,Z1914,Z1914⟩,Z2874⟩,⟨⟨Z456,(R (R Z4903 u60 60) u124 124),Z456,Z456⟩,⟨(R u71 Z1161 71),Z6756,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7607,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨Z585,(R (R Z5290 u60 60) u124 124),Z585,Z585⟩,⟨Z1384,Z6919,Z1384,Z1384⟩,⟨(R u111 Z2430 111),(R Z7823 u44 44),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z808 u96 96),(R (R Z5772 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1726 36),Z7123,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2714 u124 124)⟩,⟨⟨(R u71 Z326 71),(R (R Z4702 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u82 Z1008 82),Z6313,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1954,(R Z7366 u44 44),Z1954,Z1954⟩,(R Z2927 u118 118)⟩,⟨⟨Z485,Z5015,Z485,Z485⟩,⟨(R u32 Z1200 32),Z6810,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2161 u46 46),(R Z7665 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3415⟩,⟨⟨Z629,(R (R Z5380 u60 60) u124 124),Z629,Z629⟩,⟨(R Z1469 u30 30),Z6941,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u111 Z2450 111),Z3677⟩⟩,⟨⟨⟨Z162,(R (R Z4116 u60 60) u124 124),Z162,Z162⟩,⟨(R u82 Z892 82),(R (R Z5814 u60 60) u124 124),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1765,(R Z7163 u44 44),Z1765,Z1765⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4750,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1070,(R Z6527 u52 52),Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R Z7442 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z520,(R (R Z5056 u60 60) u124 124),Z520,Z520⟩,⟨(R u57 Z1239 57),Z6848,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2216 111),Z7713,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3470⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5462 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6991,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u57 Z2512 57),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R (R Z5564 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u96 96),Z7046,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u82 Z2602 82)⟩,⟨⟨Z269,Z4312,Z269,Z269⟩,⟨Z938,(R (R Z5860 u60 60) u124 124),Z938,Z938⟩,⟨Z1893,Z7258,Z1893,Z1893⟩,Z2858⟩,⟨⟨(R u65 Z421 65),Z4879,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z6727 u44 44),Z1129,Z1129⟩,⟨Z2070,(R Z7485 u44 44),Z2070,Z2070⟩,Z3211⟩,⟨⟨(R u28 Z554 28),(R (R Z5185 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1341,Z6893,Z1341,Z1341⟩,⟨Z2295,(R Z7796 u52 52),Z2295,Z2295⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z778 32),(R (R Z5730 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1694 65),Z7074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2655⟩,⟨⟨(R u7 Z308 7),(R (R Z4642 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z970,Z6067,Z970,Z970⟩,⟨Z1922,Z7296,Z1922,Z1922⟩,Z2878⟩,⟨⟨Z467,Z4930,Z467,Z467⟩,⟨(R u71 Z1169 71),(R Z6762 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨Z594,(R (R Z5308 u60 60) u124 124),Z594,Z594⟩,⟨(R (R Z1392 u92 92) u123 123),Z6924,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u111 Z2434 111),(R Z7832 u52 52),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z5778,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z7137,Z1744,Z1744⟩,Z2719⟩,⟨⟨(R u71 Z330 71),(R (R Z4716 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1021 u92 92),(R Z6343 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1973 u118 118),(R Z7384 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2935 57)⟩,⟨⟨Z489,Z5036,Z489,Z489⟩,⟨Z1215,(R Z6814 u44 44),Z1215,Z1215⟩,⟨Z2177,(R Z7669 u44 44),Z2177,Z2177⟩,Z3427⟩,⟨⟨Z641,Z5396,Z641,Z641⟩,⟨(R u94 Z1474 94),Z6964,(R u94 Z1474 94),(R u94 Z1474 94)⟩,Z2454,Z3710⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4172,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u82 Z902 82),(R (R Z5826 u60 60) u124 124),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1805,Z7177,Z1805,Z1805⟩,Z2825⟩,⟨⟨(R u71 Z362 71),Z4785,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1075,Z6611,Z1075,Z1075⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7456,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z2963 121)⟩,⟨⟨Z529,(R (R Z5100 u60 60) u124 124),Z529,Z529⟩,⟨(R u57 Z1248 57),(R Z6854 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2222 111),(R Z7725 u52 52),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3501⟩,⟨⟨(R u94 Z681 94),(R (R Z5486 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1553,(R Z7007 u52 52),Z1553,Z1553⟩,(R u121 Z2538 121),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),(R (R Z5575 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u96 96),Z7055,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2634 u52 52)⟩,⟨⟨Z288,Z4408,Z288,Z288⟩,⟨Z945,(R (R Z5868 u60 60) u124 124),Z945,Z945⟩,⟨Z1898,Z7265,Z1898,Z1898⟩,Z2863⟩,⟨⟨(R u65 Z428 65),Z4884,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z6739,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R Z7584 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u28 Z563 28),(R (R Z5206 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1348 28),(R Z6897 u44 44),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7803,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,Z5744,Z791,Z791⟩,⟨(R u65 Z1701 65),(R Z7078 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2663 u123 123)⟩,⟨⟨(R u7 Z317 7),(R (R Z4668 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z987 28),Z6083,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1928,Z7301,Z1928,Z1928⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z476,Z4951,Z476,Z476⟩,⟨(R u71 Z1175 71),Z6784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z7641 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨(R Z598 u92 92),Z5330,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6928 u44 44),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u111 Z2439 111),(R (R Z7844 u44 44) u52 52),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z5786 u60 60) u124 124),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1757,(R Z7143 u52 52),Z1757,Z1757⟩,(R Z2741 u54 54)⟩,⟨⟨Z334,(R (R Z4732 u60 60) u124 124),Z334,Z334⟩,⟨Z1046,Z6465,Z1046,Z1046⟩,⟨Z1977,(R Z7419 u44 44),Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨Z493,Z5042,Z493,Z493⟩,⟨Z1227,Z6830,Z1227,Z1227⟩,⟨(R (R Z2187 u110 110) u122 122),Z7697,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z649,Z5407,Z649,Z649⟩,⟨(R u94 Z1479 94),Z6975,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4184 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z906 82),(R (R Z5835 u60 60) u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1815 u100 100),Z7195,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2832⟩,⟨⟨(R u71 Z366 71),Z4803,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6635,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7463,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z538,(R (R Z5113 u60 60) u124 124),Z538,Z538⟩,⟨(R u121 Z1274 121),(R Z6865 u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,(R Z7732 u52 52),Z2230,Z2230⟩,Z3509⟩,⟨⟨(R u94 Z690 94),(R (R Z5501 u60 60) u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u32 Z1560 32),(R Z7020 u52 52),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u121 Z2547 121),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R Z5582 u60 60) u124 124),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u32 Z1614 32),Z7061,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2640⟩,⟨⟨Z294,(R (R Z4546 u60 60) u124 124),Z294,Z294⟩,⟨Z954,Z5981,Z954,Z954⟩,⟨Z1903,Z7273,Z1903,Z1903⟩,Z2868⟩,⟨⟨Z440,(R (R Z4892 u60 60) u124 124),Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z6744 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),Z7598,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3318⟩,⟨⟨Z577,(R (R Z5266 u60 60) u124 124),Z577,Z577⟩,⟨Z1359,Z6909,Z1359,Z1359⟩,⟨(R u111 Z2336 111),(R (R Z7813 u44 44) u52 52),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z802,(R (R Z5752 u60 60) u124 124),Z802,Z802⟩,⟨Z1712,Z7111,Z1712,Z1712⟩,Z2696⟩,⟨⟨(R u71 Z321 71),(R (R Z4686 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u82 Z1000 82),Z6233,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7332,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2914⟩,⟨⟨Z480,(R (R Z4977 u60 60) u124 124),Z480,Z480⟩,⟨(R u32 Z1191 32),(R Z6789 u44 44),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2136,(R Z7658 u52 52),Z2136,Z2136⟩,Z3385⟩,⟨⟨Z620,(R (R Z5371 u60 60) u124 124),Z620,Z620⟩,⟨(R u28 Z1408 28),Z6937,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u111 Z2444 111),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z5805 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z7153,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2758⟩,⟨⟨(R u7 Z338 7),Z4745,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1058,Z6515,Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z7436,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2943 57)⟩,⟨⟨Z514,(R (R Z5049 u60 60) u124 124),Z514,Z514⟩,⟨(R Z1232 u96 96),Z6834,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2212 u44 44) u47 47),Z7707,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3454⟩,⟨⟨Z653,(R (R Z5417 u60 60) u124 124),Z653,Z653⟩,⟨(R Z1499 u125 125),Z6985,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2498,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z911 82),Z5842,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u36 Z1822 36),Z7227,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2850⟩,⟨⟨(R u71 Z370 71),(R (R Z4824 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1104 94),(R Z6675 u44 44),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u36 Z2042 36),(R Z7470 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3032 57)⟩,⟨⟨Z544,Z5160,Z544,Z544⟩,⟨(R u121 Z1280 121),(R (R Z6879 u44 44) u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z7774 u52 52),Z2272,Z2272⟩,Z3527⟩,⟨⟨Z705,(R (R Z5508 u60 60) u124 124),Z705,Z705⟩,⟨Z1579,(R Z7027 u44 44),Z1579,Z1579⟩,Z2556,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45038 ok45038)
