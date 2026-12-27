import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201653350) (lf 57349) (lf 57349)) (node (lf 4228112407) (lf 819740900799725596) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 1008922872280514644) (lf 14295867589) (lf 14295867589)) (node (lf 7181492271) (lf 6124985642184786214924) (lf 7181492271) (lf 7181492271))) (node (node (lf 1122437) (lf 954863182198259719) (lf 1122437) (lf 1122437)) (node (lf 1450149) (lf 7896125292435443646508) (lf 1450149) (lf 1450149)) (node (lf 8707800064226900869260) (lf 137998776573974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 778303) (lf 7305604289999667413014) (lf 778303) (lf 778303))) (node (node (lf 5435957257) (lf 123154631426144) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660497424) (lf 8265096207105371308084) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9002984002601856041108) (lf 1130507970409906202) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522861) (lf 999917870841004064) (lf 3522861) (lf 3522861))) (node (node (lf 100615985504407) (lf 112160387399756) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 1008906380142968886) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 1130517868967493702) (lf 6376087639) (lf 6376087639)) (lf 3490145))) (node (node (node (lf 1335429) (lf 954848891969896476) (lf 1335429) (lf 1335429)) (node (lf 1297089471455658000) (lf 7896161312436369653788) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14564335815) (lf 117655797973078) (lf 14564335815) (lf 14564335815)) (node (lf 2007219) (lf 7453160222693544607756) (lf 2007219) (lf 2007219))) (node (node (lf 24740957888517) (lf 1008908580441292858) (lf 24740957888517) (lf 24740957888517)) (node (lf 129205167055019) (lf 8634040091381441675308) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 1130514566271811592) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 7453367393773962166294) (lf 3227913) (lf 3227913))) (node (node (lf 5570256915) (lf 918820096091717660) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 1053941275965472820) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 134703462531104) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473723) (lf 7969903258232626429990) (lf 3473723) (lf 3473723))) (node (node (lf 118757524684936) (lf 117657945702486) (lf 118757524684936) (lf 118757524684936)) (node (lf 4094074925) (lf 8634031091878768312378) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401054597152) (lf 675614713043927048) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 837764098019508268) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 85769423994908) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 123152148201562) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007253) (lf 7231871351402665394188) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980775231620) (lf 1008922874092453972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068316684945203691532) (lf 1053936877919060012) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027448525) (lf 1130517865075179532) (lf 14027448525) (lf 14027448525)) (node (lf 3195157) (lf 7453340374375221149722) (lf 3195157) (lf 3195157))) (node (node (lf 10182981046450943836164) (lf 94568201355308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134152566751396) (lf 1053941276905127988) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769429) (lf 1130496976098770982) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293511) (lf 8191327243009885143088) (lf 3293511) (lf 3293511))) (node (node (lf 102815008792731) (lf 128653061865574) (lf 102815008792731) (lf 102815008792731)) (node (lf 17181425840) (lf 102262098411578) (lf 17181425840) (lf 17181425840)) (node (lf 15772442819) (lf 8191047997842755108872) (lf 15772442819) (lf 15772442819)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 954862086377865268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 819749696221659180) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 123152819322976) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693419988264583256) (lf 909808493555613716) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 117656804851798) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 7822257255745224917044) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130493676490096662) (lf 14295916739) (lf 14295916739)) (node (lf 3293473) (lf 909818389160312864) (lf 3293473) (lf 3293473))) (node (node (lf 117110136348821) (lf 98966248030260) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 8634031089679745056822) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1130517867088445482) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424597)) (node (node (lf 10478020867438799912972) (lf 774704905868115996) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15235326147) (lf 1053954470105104460) (lf 15235326147) (lf 15235326147)) (node (lf 1126029664987136202) (lf 7453277314084833198088) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 98966248185908)))) (node (node (node (node (lf 548869) (lf 10201653368) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 7527109337371195686940) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 116555749556308) (lf 1630279) (lf 1630279)) (node (lf 7583965233) (lf 7231790286609372577804) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253513) (lf 963870385144250422) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 918828890037256236) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 138001460928574) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 855766396733489174) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 9329115236) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 954862084565925940) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 1103492969715548186) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309873) (lf 7453340379872779288612) (lf 3309873) (lf 3309873))) (node (node (lf 6715326495144419672198) (lf 1008922874964869204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834534455803985946) (lf 100063612010550) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008928926440472734) (lf 1130522267282505802) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424613))) (node (node (node (lf 1335431) (lf 85771235835932) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 954848890426392604) (lf 3422855203) (lf 3422855203)) (node (lf 14564253833) (lf 1008923971792142422) (lf 14564253833) (lf 14564253833)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 102263910432826) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 94564845830188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 1130484879725854732) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 8191327228716233981974) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 85772108349468) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1008905279423381556) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 138002265882656) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244351) (lf 7453367404769078444074) (lf 3244351) (lf 3244351))) (node (node (lf 50029859676187) (lf 128653061865562) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 963872581684478010) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976714764496) (lf 7231799291609604079624) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 94567328858156) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 85769960947740) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 6845923418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 116557293076564) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1053936878858616876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 1130488178797658132) (lf 14027432081) (lf 14027432081)) (node (lf 3277079) (lf 7453376403172240179226) (lf 3277079) (lf 3277079))) (node (node (lf 117108257235091) (lf 94568201519148) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309043) (lf 7896044233139708969014) (lf 4228309043) (lf 4228309043)) (node (lf 119311441764505) (lf 1130512369261789222) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244363) (lf 8191264200311683235902) (lf 3244363) (lf 3244363))) (node (node (lf 837755303000948874) (lf 10201530480) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1597507) (lf 102262635364410) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105732) (lf 891787497707929608) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3359103))) (node (node (node (lf 581639) (lf 98965106933812) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 8633895976193365557292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 123153356210272) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2105595) (lf 7453340371076686266388) (lf 2105595) (lf 2105595))) (node (node (lf 1695879) (lf 9328967770) (lf 1695879) (lf 1695879)) (node (lf 385067) (lf 837768493448773684) (lf 385067) (lf 385067)) (node (lf 1744981) (lf 1130507970141470742) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 909823886718533664) (lf 3162407) (lf 3162407))) (node (node (lf 7822230220957885309074) (lf 963870386016665654) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161174) (lf 963870382527004726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (lf 3424599)) (node (node (lf 120956816408724) (lf 7822230220953321111580) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161633475) (lf 963886874530332756) (lf 14161633475) (lf 14161633475)) (node (lf 1126029114627145898) (lf 7453376393276635529224) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 112160387719244)))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 837755299443458076) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 116556286443604) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 811091) (lf 7969660049559096819724) (lf 811091) (lf 811091))) (node (node (lf 352267) (lf 100064887078966) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 954857685714108460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 663631) (lf 1130488177992351752) (lf 663631) (lf 663631)) (node (lf 3252619) (lf 7969741119849947774998) (lf 3252619) (lf 3252619))) (node (node (lf 14026940553) (lf 9329115238) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 963869283015376948) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 1130525562596212762) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178809) (lf 7453277330577507614758) (lf 3178809) (lf 3178809))) (node (node (lf 7896026205551422750854) (lf 116558434009172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911211163) (lf 1053942376416755766) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 5534653800828964536328) (lf 122609909481630) (lf 122609909481630)) (lf 3457383))) (node (node (node (lf 1597579) (lf 85770967498780) (lf 1597579) (lf 1597579)) (node (lf 3422904355) (lf 85768752807964) (lf 3422904355) (lf 3422904355)) (node (lf 14564237449) (lf 117655261184086) (lf 14564237449) (lf 14564237449)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 112159514902604) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 1008900881376870444) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 1130493675819008012) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293453) (lf 909811792090497050) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 810742501127651372) (lf 14161240211) (lf 14161240211)) (node (lf 3557187621) (lf 98962892423220) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 1103473179177041956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 7969903260431649685546) (lf 3547567) (lf 3547567))) (node (node (lf 32437673615379) (lf 123155503693920) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819325111) (lf 1053944574500356154) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430691536) (lf 8191029983444245594120) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 94567329038380) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 7822230229749414133804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509461699) (lf 128649974825050) (lf 129206509461699) (lf 129206509461699)) (node (lf 974935) (lf 7674728317161321299980) (lf 974935) (lf 974935))) (node (node (lf 647215) (lf 116557561659476) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1130496974890811412) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 7969903251635556663322) (lf 3244315) (lf 3244315))) (node (node (lf 86321931657349) (lf 954862087250280500) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 7822338321638029361206) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 1130517866820010022) (lf 123709622493337) (lf 123709622493337)) (node (lf 3457357) (lf 8191291228506517274698) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 954875279242330188) (lf 5570617411) (lf 5570617411)) (node (lf 7986798663) (lf 6493992579054663139336) (lf 7986798663) (lf 7986798663)) (lf 3506559))) (node (node (node (lf 1630343) (lf 1053941275965161479) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 7896044227642150830124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 8053899364) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 8191264177221939052564) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 9060679770) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 7822338320538517733428) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623764) (lf 1130514567211335702) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3309863) (lf 972881979022753824) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 100065759510582) (lf 1237015) (lf 1237015)) (node (lf 8120623157) (lf 963870383869182006) (lf 8120623157) (lf 8120623157)) (node (lf 14832803997) (lf 1130512370872401982) (lf 14832803997) (lf 14832803997)) (lf 3391835)) (node (node (lf 1302559) (lf 810733701544968220) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 8634040113371674230868) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584178279) (lf 7674755336560062316552) (lf 7584178279) (lf 7584178279)) (lf 117657945858134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490422279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836638056464) (lf 918820092736274460) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 963883583311200390) (lf 117654455795798) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023669) (lf 6124994649384040972300) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 100064887177270) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 954857687056285740) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 7453340372176197894166) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 774704908015599644) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 963869284357554228) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 138000118136864) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309881) (lf 7453367402570055188518) (lf 3309881) (lf 3309881))) (node (node (lf 84122707067016) (lf 117657945538646) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126002723126591642) (lf 8633995063081749282874) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 7453115184498247565320) (lf 53332689952801) (lf 53332689952801)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 85771236081692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 1053928081826021404) (lf 12013838499) (lf 12013838499)) (node (lf 1777801) (lf 117655798071382) (lf 1777801) (lf 1777801)) (node (lf 991349) (lf 891789696731185164) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 963886877550231636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 94564845912108) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396644407632502292496) (lf 1130507969470382092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 46731190509587) (lf 954857689203769388) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557072917) (lf 1053941275965571124) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 1103490771363348516) (lf 1777753) (lf 1777753)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439))) (node (node (lf 85232590831888008332066826) (lf 10201383012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 1053944574500438074) (lf 12819292319) (lf 12819292319)) (node (lf 6778806339) (lf 7010456377123196321800) (lf 6778806339) (lf 6778806339)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 837768495797583924) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 810742497772208172) (lf 11611185285) (lf 11611185285)) (node (lf 1053954476615417994) (lf 128650914381914) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986667575) (lf 8191029990041315360788) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1008923973604081750) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 819754095073476660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1130514567077117972) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 909817289648668704) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235077) (lf 98966247866420) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 954863182601158710) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 1130507971483648042) (lf 52232909905947) (lf 52232909905947)) (lf 3244369)) (node (node (lf 33537319477269) (lf 774704904525938716) (lf 33537319477269) (lf 33537319477269)) (node (lf 97322144410151951708749891) (lf 1008918473562914892) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459531) (lf 7453232278088559411208) (lf 7181459531) (lf 7181459531)) (lf 94568200896519))) (node (node (node (lf 1188959098322862084) (lf 98965107179572) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637129) (lf 8633913990591875072044) (lf 11879637129) (lf 11879637129)) (node (lf 121509793800333) (lf 128650914381926) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941725) (lf 6125012669280108625942) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 1053965467436007520) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 918833286875807796) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1130493676758532122) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244331) (lf 936857579513495584) (lf 3244331) (lf 3244331))) (node (node (lf 10256777044239291965446) (lf 102264782749754) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1531963) (lf 1008906378800791606) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1130512371275055172) (lf 53332690034767) (lf 53332690034767)) (lf 3318163)) (node (node (lf 6375612447) (lf 810733702887145500) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 116555078385748) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584145487) (lf 5534689831825006821388) (lf 7584145487) (lf 7584145487)) (lf 10201366535))))) (node (node (node (node (node (lf 90117) (lf 128653062103146) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 819740900933943324) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 1008922872817385556) (lf 14295801989) (lf 14295801989)) (node (lf 876623) (lf 6272559594774731063308) (lf 876623) (lf 876623))) (node (node (lf 10268844169) (lf 954863185621057590) (lf 10268844169) (lf 10268844169)) (node (lf 1351817) (lf 8265060173910305767468) (lf 1351817) (lf 1351817)) (node (lf 8707854109071898132620) (lf 137999045009434) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 210014640521278) (lf 7453178242589612261398) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3288604689) (lf 9328967780) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 954862083760619572) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1130511268944838682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178801) (lf 7453232293481722200100) (lf 3178801) (lf 3178801))) (node (node (lf 118208171548823) (lf 112160387416140) (lf 118208171548823) (lf 118208171548823)) (node (lf 32439015923739) (lf 100062404050998) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087631) (lf 1103503967784779846) (lf 6376087631) (lf 6376087631)) (lf 3514795))) (node (node (node (lf 1597573) (lf 954848888546885643) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 1712327) (lf 1008923970986836054) (lf 1712327) (lf 1712327)) (node (lf 2056439) (lf 7674521151578461880332) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 102263641899066) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 963864885774172204) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 1103500665089097736) (lf 14966989007) (lf 14966989007)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 954848893110747164) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 98963563429940) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 138001997414432) (lf 122609976631495) (lf 122609976631495)) (node (lf 3506491) (lf 8191327237512327004198) (lf 3506491) (lf 3506491))) (node (node (lf 118757524668552) (lf 123155503644762) (lf 118757524668552) (lf 118757524668552)) (node (lf 4094074909) (lf 954865383100809274) (lf 4094074909) (lf 4094074909)) (node (lf 123710025212113) (lf 6051207670890045292552) (lf 123710025212113) (lf 123710025212113)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 954857688331354156) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 85769960865820) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1053965465221333082) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 7453232280287582666764) (lf 2007221) (lf 2007221))) (node (node (lf 139275) (lf 116557293060180) (lf 139275) (lf 139275)) (node (lf 11068316686594672459788) (lf 94565517017132) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 123709085573325) (lf 1103503963892465676) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227925) (lf 7969849208440028119066) (lf 3227925) (lf 3227925))) (node (node (lf 10182981059645083369476) (lf 94568201371692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134152566751380) (lf 98964100481076) (lf 134152566751380) (lf 134152566751380)) (node (lf 1549304248956297302) (lf 1130500274633703462) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3342663) (lf 7674737351848366751806) (lf 3342663) (lf 3342663))) (node (node (lf 102814874558611) (lf 10201464934) (lf 102814874558611) (lf 102814874558611)) (node (lf 2097342) (lf 102262635282490) (lf 2097342) (lf 2097342)) (node (lf 15772442787) (lf 738665108095631368) (lf 15772442787) (lf 15772442787)) (lf 3473789))) (node (node (node (lf 73735) (lf 963869282075574279) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 8264961094718503436332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 123153356193888) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056427) (lf 7453223277486374420500) (lf 2056427) (lf 2056427))) (node (node (lf 1695883) (lf 117657073287254) (lf 1695883) (lf 1695883)) (node (lf 401455) (lf 7896044232040197341236) (lf 401455) (lf 401455)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 936839987327189024) (lf 3195173) (lf 3195173))) (node (node (lf 117110136283269) (lf 837769596450062390) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 954863184077553718) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 1130525563669954602) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490133)) (node (node (lf 86322065875085) (lf 6715425576528734748700) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 112158239932492) (lf 13624729795) (lf 13624729795)) (node (lf 1126029664987136170) (lf 7453340364479616499720) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 100065759780918)))) (node (node (node (node (lf 548871) (lf 10201686136) (lf 548871) (lf 548871)) (node (lf 14966579355) (lf 7822257242551085383708) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 116556286427220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 202317723467824) (lf 7305577262904345001996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1138699) (lf 100064886997046) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 7896161321232462676012) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 138002266234954) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 891795194289324054) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 128652189450342) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 954862085102796852) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1130514567479771162) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391797) (lf 7674728330355460833316) (lf 3391797) (lf 3391797))) (node (node (lf 7895918115861830975622) (lf 116558433910868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584825526706189451290) (lf 1053942375477198902) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123160269340830) (lf 1130525565817438282) (lf 123160269340830) (lf 123160269340830)) (lf 3457381))) (node (node (node (lf 1597575) (lf 1008892087766876188) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8265105201110486532124) (lf 2886000675) (lf 2886000675)) (node (lf 1630345) (lf 1008923972329013334) (lf 1630345) (lf 1630345)) (node (lf 2056403) (lf 7010456379322219577356) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 102263642062906) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 1053936877918961708) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 999913480378728646) (lf 1130485979237498892) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3195149) (lf 747682203089240090) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 1053928084913078300) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 138002668584992) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277119) (lf 7674728333653995716650) (lf 3277119) (lf 3277119))) (node (node (lf 32437539397651) (lf 10201464922) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341807) (lf 8634040099078023069754) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942040) (lf 7305586267904576503816) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 1008900883859898412) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 6715425585324827770924) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385788735498) (lf 128649974808666) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7453340366678639755276) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1053958870366240852) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 94566053969964) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 137998641659924) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293463) (lf 7674737332057157451802) (lf 3293463) (lf 3293463))) (node (node (lf 99516339626131) (lf 819754098428919860) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405351) (lf 8264979114614571089974) (lf 3691405351) (lf 3691405351)) (node (lf 15101272279) (lf 1103492970520854566) (lf 15101272279) (lf 15101272279)) (node (lf 3342667) (lf 7674755370644922777670) (lf 3342667) (lf 3342667))) (node (node (lf 837756402512576650) (lf 6641602571436743295004) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 954875277900152908) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105700) (lf 909801896485847048) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3383707))) (node (node (node (lf 1122439) (lf 98965375369268) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 819749697698054188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1053965465624068192) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 7453367392674450538516) (lf 2056429) (lf 2056429))) (node (node (lf 1433759) (lf 128651921014874) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 837768493582991412) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 1130511268676403222) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211559) (lf 891817184522125344) (lf 3211559) (lf 3211559))) (node (node (lf 7822230218758660702340) (lf 100065759412278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 963870382661222454) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 1130517867491098672) (lf 15101305037) (lf 15101305037)) (lf 3490135)) (node (node (lf 120956816408716) (lf 7896017197248293535772) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 8265105231896812109908) (lf 15235375299) (lf 15235375299)) (node (lf 15906726093) (lf 7674737322161552801800) (lf 15906726093) (lf 15906726093)) (lf 116558434197588)))) (node (node (node (node (lf 286739) (lf 810733703893778460) (lf 286739) (lf 286739)) (node (lf 999903581552459926) (lf 8633913981795782049820) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1053958868554301524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 8191020978444014092300) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 100064618659894) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 954857685848326188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 8191102048734865047574) (lf 3260675) (lf 3260675))) (node (node (lf 14027202705) (lf 128652189565034) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 963869283149594676) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 137999715434528) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211577) (lf 7453340380972290916390) (lf 3211577) (lf 3211577))) (node (node (lf 84122774184073) (lf 116558434074708) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 100063612108854) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (lf 3391851))) (node (node (node (lf 1335443) (lf 1053928081825431559) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 85769423896604) (lf 6644129827) (lf 6644129827)) (node (lf 1613961) (lf 117655798054998) (lf 1613961) (lf 1613961)) (node (lf 1728691) (lf 8191048000041778364428) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 1008918476045942860) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350187) (lf 8634085127377715462188) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192781) (lf 1130494775330652172) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162383) (lf 936833390257373210) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 819749700382408748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 1053941275965554740) (lf 3557187605) (lf 3557187605)) (node (lf 9076770979996205891734) (lf 1130494776941264932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457347) (lf 8191264189316566958122) (lf 3457347) (lf 3457347))) (node (node (lf 50031738740763) (lf 1053965468308422752) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 102262098313274) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 693629111553441800) (lf 1859683) (lf 1859683)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 94567329103916) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 810742496966901804) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576194228418) (lf 7517028442) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 974903) (lf 7969885229540465754124) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 117656804606038) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 7896026217641687826484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 1130500273425743892) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 8191264180520473935898) (lf 3277083) (lf 3277083))) (node (node (lf 99516339658901) (lf 963869286505037876) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 918834386387435574) (lf 3691307031) (lf 3691307031)) (node (lf 14564368537) (lf 1103503965637296166) (lf 14564368537) (lf 14564368537)) (node (lf 3490125) (lf 8191327257303536304202) (lf 3490125) (lf 3490125))) (node (node (lf 33537319477275) (lf 7822194192156302082076) (lf 33537319477275) (lf 33537319477275)) (node (lf 6644359235) (lf 963882477289128012) (lf 6644359235) (lf 6644359235)) (node (lf 6912794663) (lf 7010501413119470108680) (lf 6912794663) (lf 6912794663)) (lf 3539327))) (node (node (node (lf 1122313) (lf 1053941275965161483) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 8264979109117012951084) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 128650377511012) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105565) (lf 8191327227616722354196) (lf 2105565) (lf 2105565))) (node (node (lf 1187857) (lf 9329115226) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 7896125296833490157620) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 1130517865746268182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326247) (lf 909834881834975264) (lf 3326247) (lf 3326247))) (node (node (lf 10256632915856606773254) (lf 1053942378564239414) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 20938407988) (lf 100062269751350) (lf 20938407988) (lf 20938407988)) (node (lf 14832738461) (lf 1130514569895690302) (lf 14832738461) (lf 14832738461)) (lf 3440987)) (node (node (lf 2214846491) (lf 810733701679185948) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 963886876006727764) (lf 55531042021443) (lf 55531042021443)) (node (lf 925803) (lf 7969903241739952013320) (lf 925803) (lf 925803)) (lf 10201653338)))) (node (node (node (node (lf 1106053) (lf 837755301926486044) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 8633995046589074866204) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564253893) (lf 117654590013526) (lf 14564253893) (lf 14564253893)) (node (lf 2056437) (lf 7010438364923710062604) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 100064618807350) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 963864884297777196) (lf 102815948431523) (lf 102815948431523)) (node (lf 647239) (lf 1103490769484300296) (lf 647239) (lf 647239)) (node (lf 3482023) (lf 7674701301061115166742) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 810733705034629148) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1008905279020679220) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 138000520839200) (lf 135804653084887) (lf 135804653084887)) (node (lf 3359035) (lf 7674728331454972461094) (lf 3359035) (lf 3359035))) (node (node (lf 972861642219094152) (lf 117657945555030) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124085) (lf 918836586618650682) (lf 4094124085) (lf 4094124085)) (node (lf 53332287299617) (lf 8190984947447971807240) (lf 53332287299617) (lf 53332287299617)) (lf 3457393))) (node (node (node (lf 1089541) (lf 810742500255236140) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 85769423978524) (lf 15235063971) (lf 15235063971)) (node (lf 972891882010476680) (lf 1053959968602800214) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 958565) (lf 909804095509102604) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 963886877818667092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 1053936877919043628) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 1130512367516958732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3293455) (lf 7010528444612839030810) (lf 3293455) (lf 3293455))) (node (node (lf 46731190509573) (lf 963864888458526764) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538661720085) (lf 98963563528244) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 1130512369127571492) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211591) (lf 7453376415266868084784) (lf 3211591) (lf 3211591))) (node (node (lf 85232590957989897477251082) (lf 128653061865572) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 860289795624386718) (lf 102262098395194) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806307) (lf 7453178234893030866952) (lf 6778806307) (lf 6778806307)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 837768496066019380) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 810742498443296812) (lf 12148056197) (lf 12148056197)) (node (lf 1053955576127045770) (lf 8053981274) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577650871) (lf 7010456383720266088468) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433745) (lf 117656804687958) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 819754095744565300) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1130525562193559572) (lf 6107586627) (lf 6107586627)) (node (lf 3211553) (lf 936838887815544864) (lf 3211553) (lf 3211553))) (node (node (lf 117110136316053) (lf 98966247882804) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1130512369530224682) (lf 52232909840411) (lf 52232909840411)) (lf 3342673)) (node (node (lf 10478020867438799962132) (lf 774704904660156444) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13356277955) (lf 1008918474234003532) (lf 13356277955) (lf 13356277955)) (node (lf 7181262891) (lf 7674593206973476683784) (lf 7181262891) (lf 7181262891)) (lf 94568200896523))) (node (node (node (lf 145136138895364) (lf 98965375615028) (lf 145136138895364) (lf 145136138895364)) (node (lf 1450151) (lf 837764096207568940) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 8053981286) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058959936815324) (lf 6272586621870053474326) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 5435957261) (lf 123154362925152) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 918833287546896436) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1130494776270176282) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260715) (lf 936859778536783904) (lf 3260715) (lf 3260715))) (node (node (lf 84023517546408279781031942) (lf 102264782766138) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 1008906378935009334) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338139) (lf 1130514570298343492) (lf 6510338139) (lf 6510338139)) (lf 3375457)) (node (node (lf 2080595991) (lf 6863008536317934354460) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 1008922871475208276) (lf 13758931139) (lf 13758931139)) (node (lf 925775) (lf 5682263784414951669772) (lf 925775) (lf 925775)) (lf 10201653348))))) (node (node (node (node (node (lf 155653) (lf 128653062135914) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 8633895967397272535068) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 116555078467668) (lf 117111747289221) (lf 117111747289221)) (node (lf 876591) (lf 6493920523659648335884) (lf 876591) (lf 876591))) (node (node (lf 10268844169) (lf 954863185889493046) (lf 10268844169) (lf 10268844169)) (node (lf 1450121) (lf 918828888829296684) (lf 1450121) (lf 1450121)) (node (lf 8707854107422429315212) (lf 137999716098084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105569) (lf 7969687076654419230742) (lf 2105569) (lf 2105569))) (node (node (lf 5436088337) (lf 7517011979) (lf 5436088337) (lf 5436088337)) (node (lf 1450159) (lf 954862083894837300) (lf 1450159) (lf 1450159)) (node (lf 9003002018649834291348) (lf 1130512368456482842) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211569) (lf 7453250307880231714852) (lf 3211569) (lf 3211569))) (node (node (lf 118209782161559) (lf 112160387563596) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455804051498) (lf 1053942375477182518) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025162911) (lf 1130525565549002822) (lf 123710025162911) (lf 123710025162911)) (lf 3375461))) (node (node (node (lf 1138823) (lf 954848892238331932) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 954848889755303964) (lf 2617548835) (lf 2617548835)) (node (lf 14027382921) (lf 1008923971121053782) (lf 14027382921) (lf 14027382921)) (node (lf 2023651) (lf 7969669056758351577100) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 102263641915450) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 963864886311043116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 1103503963624030216) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 1008892088639291420) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 98964100300852) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 111058526748704) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522875) (lf 7453277332776530870314) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 10201366618) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 954865383637680186) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 6124994647185017716744) (lf 123710025179345) (lf 123710025179345)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 963864887317676076) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 1053928082228723740) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 123152819290202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 7969741114352389636108) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 116557561495636) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 94566053888044) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 1130525561656688652) (lf 15101206735) (lf 15101206735)) (node (lf 3162391) (lf 8191210137324945391642) (lf 3162391) (lf 3162391))) (node (node (lf 86321931657363) (lf 1053936881006100524) (lf 86321931657363) (lf 86321931657363)) (node (lf 134152566636692) (lf 7527109351664846848054) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509781) (lf 1130507971215212582) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162443) (lf 7674755366246876266558) (lf 3162443) (lf 3162443))) (node (node (lf 711654513434574986) (lf 10201530470) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17181425840) (lf 1053944574903140410) (lf 17181425840) (lf 17181425840)) (node (lf 128658095751330) (lf 747672307484590088) (lf 128658095751330) (lf 128658095751330)) (lf 3506557))) (node (node (node (lf 188423) (lf 963869285364187188) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 819749696892747820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1053965465221382240) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056379) (lf 7453232284685629177876) (lf 2056379) (lf 2056379))) (node (node (lf 1302663) (lf 123154631229530) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 837768492777685044) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1130496975025029142) (lf 14430134467) (lf 14430134467)) (node (lf 3227941) (lf 909820588183601184) (lf 3227941) (lf 3227941))) (node (node (lf 6641530511650192507012) (lf 918834389742878774) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855784546461073558) (lf 963870381855916086) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558295504352788506) (lf 1130507971886301232) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359063)) (node (node (lf 121506572181645) (lf 6862999529118679597084) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 1053954470507790412) (lf 14161600707) (lf 14161600707)) (node (lf 1126029664986939562) (lf 7674701293364533772296) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 100065759813686)))) (node (node (node (node (lf 155659) (lf 774704900767711239) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 8264979100320919928860) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 1053958868151615572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 1008906381418037302) (lf 106507) (lf 106507)) (node (lf 32438613270563) (lf 954857685043019820) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 138003608412254) (lf 5436465223) (lf 5436465223)) (node (lf 3219847) (lf 909809593067241494) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 9329049702) (lf 14026940557) (lf 14026940557)) (node (lf 1450129) (lf 963869282344288308) (lf 1450129) (lf 1450129)) (node (lf 52232775720983) (lf 1130517866014703642) (lf 52232775720983) (lf 52232775720983)) (node (lf 3424565) (lf 8191327236412815376420) (lf 3424565) (lf 3424565))) (node (node (lf 7896026202252887867526) (lf 116558433927252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276715) (lf 100063075156022) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 1130525566220091472) (lf 123160269275294) (lf 123160269275294)) (lf 3506533))) (node (node (node (lf 1204363) (lf 85770967482396) (lf 1204363) (lf 1204363)) (node (lf 3422871587) (lf 963856089010061340) (lf 3422871587) (lf 3422871587)) (node (lf 1712325) (lf 117654590095446) (lf 1712325) (lf 1712325)) (node (lf 2056371) (lf 7231817308207136849932) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 102263910498362) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 94565516918828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1130488178260787212) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 855768595756744730) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 85772108431388) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1008905280094470196) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 134705073340448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309887) (lf 7453376411968333201450) (lf 3309887) (lf 3309887))) (node (node (lf 50029725442067) (lf 10201530458) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 963872582892437562) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564942032) (lf 7453160220494521352200) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 94567060504620) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 6862999537914772619308) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 7517012058) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147447) (lf 7969849200743446724620) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 116557293158484) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 6863008549512073887796) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206673) (lf 1130493676355878932) (lf 15101206673) (lf 15101206673)) (node (lf 3162395) (lf 7969885237237047148570) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670547) (lf 837768496938434612) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405335) (lf 837769592960401462) (lf 3691405335) (lf 3691405335)) (node (lf 14564384921) (lf 1130514568285077542) (lf 14564384921) (lf 14564384921)) (node (lf 3391821) (lf 7969903275824812474438) (lf 3391821) (lf 3391821))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 954875278034370636) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 6125057697579801018376) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408255))) (node (node (node (lf 1237127) (lf 1008905281906409524) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 819749698234925100) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323595) (lf 1053965466160939104) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056413) (lf 8191246162823429537812) (lf 2056413) (lf 2056413))) (node (node (lf 1695903) (lf 128652189450330) (lf 1695903) (lf 1695903)) (node (lf 385063) (lf 837768494254080052) (lf 385063) (lf 385063)) (node (lf 48933972254741) (lf 1130512368188047382) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227943) (lf 909831583300042784) (lf 3227943) (lf 3227943))) (node (node (lf 7822230220957683957892) (lf 1008906382290452534) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220062870) (lf 8634040096878999814198) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101304989) (lf 1130525564072607792) (lf 15101304989) (lf 15101304989)) (lf 3227993)) (node (node (lf 990878240020267148) (lf 810733700873879580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 963886875201421396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726061) (lf 7969885227341442498568) (lf 15906726061) (lf 15906726061)) (lf 116558434230356)))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 548883) (lf 548883)) (node (lf 53328528793629) (lf 837755300114546716) (lf 53328528793629) (lf 53328528793629)) (node (lf 14430036163) (lf 1053958869091172436) (lf 14430036163) (lf 14430036163)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 100064887095350) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 8634031084182186917932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 7453250300183650320406) (lf 3293443) (lf 3293443))) (node (node (lf 936845489248239752) (lf 9060679792) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959873587) (lf 8634040095779488186420) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 134701314785312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227961) (lf 7969849215037097885734) (lf 3227961) (lf 3227961))) (node (node (lf 119307280507029) (lf 117657945456726) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004372998078618) (lf 7896125300132025040954) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385)) (lf 3457387))) (node (node (node (lf 1597587) (lf 1053928084040663068) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1008892085283848220) (lf 11208532131) (lf 11208532131)) (node (lf 1777873) (lf 1053959967663243350) (lf 1777873) (lf 1777873)) (node (lf 9224480056518695862450) (lf 747674506507845644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 1053954472319729740) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 1008900882047959084) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 1130496974353940492) (lf 53331750395921) (lf 53331750395921)) (node (lf 3211535) (lf 999883785980084250) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 837764098891923500) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 98963563511860) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061472918) (lf 1130496975964553252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178821) (lf 8191327239711350259754) (lf 3178821) (lf 3178821))) (node (node (lf 50031738707987) (lf 123155503775840) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325087) (lf 1008908577958264890) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 6051225685288554807304) (lf 6913040483) (lf 6913040483)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 819754097288069172) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 8264952087519248678956) (lf 12148056227) (lf 12148056227)) (node (lf 927853687049044106) (lf 8053899354) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 8191327223218675843084) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 117657073041494) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 8264961099116549947444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1130507970007253012) (lf 6107603027) (lf 6107603027)) (node (lf 3490077) (lf 8191327230915257237530) (lf 3490077) (lf 3490077))) (node (node (lf 117108525703317) (lf 98966247784500) (lf 117108525703317) (lf 117108525703317)) (node (lf 7986405415) (lf 918834387058524214) (lf 7986405415) (lf 7986405415)) (node (lf 15101272217) (lf 1130525563401519142) (lf 15101272217) (lf 15101272217)) (node (lf 3178833) (lf 8191327260602071187536) (lf 3178833) (lf 3178833))) (node (node (lf 15944730714125) (lf 7895981168451274506268) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 963882478497087564) (lf 5570650179) (lf 5570650179)) (node (lf 13208400238163494748198) (lf 7453223270889304653832) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 100064886702087))) (node (node (node (lf 1188959098322862084) (lf 1053941278180196404) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 837764095402262572) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301325) (lf 128650914381924) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007277) (lf 693636808134836246) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 123154631262304) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 918833286070501428) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486509076) (lf 1130525562327777302) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162411) (lf 936856480001851424) (lf 3162411) (lf 3162411))) (node (node (lf 10256777031044682629126) (lf 100065759592502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20938948662) (lf 1053942375477100598) (lf 20938948662) (lf 20938948662)) (node (lf 1826911) (lf 1130517868430622782) (lf 1826911) (lf 1826911)) (lf 3473755)) (node (node (lf 2214846487) (lf 8633886960198017777692) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 963886876543598676) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584178223) (lf 8191264170624869285896) (lf 7584178223) (lf 7584178223)) (lf 10201686106)))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 1138821) (lf 1138821)) (node (lf 1297089471455674396) (lf 918820093407363100) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1630405) (lf 1053959967663145046) (lf 1630405) (lf 1630405)) (node (lf 2007267) (lf 7231799293808627335180) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 100064887242806) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 8265105209906579554348) (lf 129204227498147) (lf 129204227498147)) (node (lf 778319) (lf 909801899371872264) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 819740904289386524) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 98962758123572) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 138001460477984) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391803) (lf 8191246172719034187814) (lf 3391803) (lf 3391803))) (node (node (lf 118757524684948) (lf 1053959970750283862) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094124077) (lf 7896161328929044070458) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457315920) (lf 7453151213295266594824) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3482023))) (node (node (node (lf 872488965) (lf 819749699241558060) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 85769960849436) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 117655798153302) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 936825693675978764) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 116557561413716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316686594672508964) (lf 94565517000748) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 101553901350691461298487312) (lf 909804098395127820) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326223) (lf 7453250302382673575962) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 94568201273388) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 98964100399156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 1130514568150859812) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227975) (lf 7674755358550294872112) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897410068490) (lf 10201464932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542897) (lf 102262635266106) (lf 17248542897) (lf 17248542897)) (node (lf 7181492323) (lf 7674539163777948139528) (lf 7181492323) (lf 7181492323)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 918833289358835764) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 810742498980167724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 123152148234336) (lf 1679437) (lf 1679437)) (node (lf 16577642678) (lf 7453178241490100633620) (lf 16577642678) (lf 16577642678))) (node (node (lf 1695889) (lf 117656804704342) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 819754096281436212) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 1130488178931875862) (lf 6107586579) (lf 6107586579)) (node (lf 3244321) (lf 855775192826560544) (lf 3244321) (lf 3244321))) (node (node (lf 99516339626117) (lf 1053941279052611636) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 954863183272247350) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 909820591069544490) (lf 50033349713947) (lf 50033349713947)) (lf 3375445)) (node (node (lf 10478020867438799962124) (lf 8633850931400998748188) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624713411) (lf 1008918474770874444) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 6494019600652427411464) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94568201674796))) (node (node (node (lf 145136608681990) (lf 837769595577647158) (lf 145136608681990) (lf 145136608681990)) (node (lf 1368201) (lf 837764096744439852) (lf 1368201) (lf 1368201)) (node (lf 8707854109071898132676) (lf 128650914431082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974943) (lf 6493947550754970746902) (lf 974943) (lf 974943))) (node (node (lf 2214731785) (lf 123154631360608) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 7896161325630509187124) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 765696606900404250) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309867) (lf 972888576092618784) (lf 3309867) (lf 3309867))) (node (node (lf 100615582834835) (lf 1053944577587494970) (lf 100615582834835) (lf 100615582834835)) (node (lf 33539064422427) (lf 8634085132875273601078) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338135) (lf 1130514570432561222) (lf 6510338135) (lf 6510338135)) (lf 3408225)) (node (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 1008922871609426004) (lf 14295802051) (lf 14295802051)) (node (lf 925743) (lf 666609712812425228) (lf 925743) (lf 925743)) (lf 10201366539))))) (node (node (node (node (node (lf 286725) (lf 10201653360) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 819740901605031964) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 1053958868151599188) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843855) (lf 7010429357724455305228) (lf 843855) (lf 843855))) (node (node (lf 1187977) (lf 963870384875814966) (lf 1187977) (lf 1187977)) (node (lf 96768164659336) (lf 918828889500385324) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854109071898083468) (lf 137999850315814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3162371) (lf 8191048005539336503318) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 9329049700) (lf 5436219409) (lf 5436219409)) (node (lf 1450157) (lf 8634031088580233429044) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 909811794976522266) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 7453277329477995986980) (lf 3244337) (lf 3244337))) (node (node (lf 118209782145171) (lf 963886878691082324) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051482) (lf 100063075139638) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123160269340878) (lf 1130517869235929162) (lf 123160269340878) (lf 123160269340878)) (lf 3391845))) (node (node (node (lf 1204359) (lf 963856091224653852) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 8634031075386093895708) (lf 2885984291) (lf 2885984291)) (node (lf 1777863) (lf 8634085150467459645526) (lf 1777863) (lf 1777863)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 1053944576715079738) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1008900880974168108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 85772108333084) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1008905279289163828) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 134703730999328) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162431) (lf 7453340383171314171946) (lf 3162431) (lf 3162431))) (node (node (lf 32437673631771) (lf 10201383002) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 8265105217603160948794) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 7010438362724686807048) (lf 141302345490641) (lf 141302345490641)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 963864887586111532) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1053928082765594652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 123153356161114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 7231889365801174908940) (lf 991351) (lf 991351))) (node (node (lf 385041) (lf 116555078336519) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1053936878321745964) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 1130485979774369812) (lf 15101206733) (lf 15101206733)) (node (lf 3227927) (lf 7453367395972985421850) (lf 3227927) (lf 3227927))) (node (node (lf 99516071190675) (lf 94568201453612) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1130511269750145062) (lf 14564384981) (lf 14564384981)) (node (lf 3195211) (lf 7969903271426765963326) (lf 3195211) (lf 3195211))) (node (node (lf 837756402579759242) (lf 128653061980266) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2097328) (lf 1053944575440011322) (lf 2097328) (lf 2097328)) (node (lf 55531981545509) (lf 855758700152094728) (lf 55531981545509) (lf 55531981545509)) (lf 3539325))) (node (node (node (lf 319495) (lf 963869285632622644) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 819749697026965548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104460) (lf 123152819339360) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 25502318652) (lf 7453250299084138692628) (lf 25502318652) (lf 25502318652))) (node (node (lf 1433735) (lf 9328951386) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8264979113515059462196) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 1130500273559961622) (lf 14430134419) (lf 14430134419)) (node (lf 3260709) (lf 936842186350477344) (lf 3260709) (lf 3260709))) (node (node (lf 7822122132367603810436) (lf 954863186761908278) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161190) (lf 8265105215404137693238) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765570287405265141786) (lf 1130512369932877872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408215)) (node (node (lf 86321998758028) (lf 7527082315773431414812) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 112158240014412) (lf 15235342531) (lf 15235342531)) (node (lf 9224435015574619766954) (lf 7969849198544423469064) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 102264783069242)))) (node (node (node (node (lf 286731) (lf 774704900767711243) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 837755299309240348) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 116555749572692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 100064618643510) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8265096202707324796972) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1130485978969063432) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 936831191234117654) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 9060679782) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8265105214304626065460) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1103503964831989786) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522869) (lf 7453250308979743342630) (lf 3522869) (lf 3522869))) (node (node (lf 7896026205551489900678) (lf 1053958871238656084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911276699) (lf 100063612026934) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926440472734) (lf 5460866824533992112136) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359079))) (node (node (node (lf 1335435) (lf 85771235917852) (lf 1335435) (lf 1335435)) (node (lf 6644097059) (lf 963856089681149980) (lf 6644097059) (lf 6644097059)) (node (lf 1777861) (lf 1053959967663226966) (lf 1777861) (lf 1777861)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 954875280517398604) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 94566053789740) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 137998104789004) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260685) (lf 891797393312579610) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 85772108496924) (lf 12013756563) (lf 12013756563)) (node (lf 4094074931) (lf 1008905280631341108) (lf 4094074931) (lf 4094074931)) (node (lf 8191327264458147414166) (lf 138003608223776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 123155503677536) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 102261427224634) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1153045214564909264) (lf 7674521149379438624776) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 94567328956460) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 7527082324569524437036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206375243971) (lf 8053882970) (lf 129206375243971) (lf 129206375243971)) (node (lf 974951) (lf 7453367388276404027404) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 116557293224020) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 7527091336166825705524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 1130494775867523092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195163) (lf 7674755346455666966554) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283283) (lf 918833290231250996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 8633913996089433210934) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 1103496269055787046) (lf 15101272277) (lf 15101272277)) (node (lf 3440973) (lf 8191327255104513048646) (lf 3440973) (lf 3440973))) (node (node (lf 18143888236565) (lf 6862963500321660567580) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 954875278705459276) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245796859940) (lf 6272631650169745866760) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3441023))) (node (node (node (lf 1368199) (lf 98965375467572) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 7822257251347178405932) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082829) (lf 123153356292192) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105589) (lf 7674755343157132083220) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 9329049690) (lf 1695919) (lf 1695919)) (node (lf 516143) (lf 837768494790950964) (lf 516143) (lf 516143)) (node (lf 12544308436063486623812) (lf 1103492969447112726) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260711) (lf 936853181466918944) (lf 3260711) (lf 3260711))) (node (node (lf 7822230220957885309060) (lf 100065759494198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 963870383332311094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1130511271360757822) (lf 14832804045) (lf 14832804045)) (lf 3359067)) (node (node (lf 120956816359564) (lf 8264952078723155656732) (lf 120956816359564) (lf 120956816359564)) (node (lf 1613893) (lf 963886875335639124) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 8191246156226359771144) (lf 15906480301) (lf 15906480301)) (lf 117657945825366)))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 837755300651417628) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430101703) (lf 116556286525524) (lf 14430101703) (lf 14430101703)) (node (lf 13651122103079349665842) (lf 675616912067182604) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269899) (lf 1053942377691824182) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 954857686519414828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647243) (lf 1130507969201946632) (lf 647243) (lf 647243)) (node (lf 3318163) (lf 7674611229068567592982) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 9329115248) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 963869283820683316) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748119) (lf 137999849668640) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277113) (lf 8191210143922015158310) (lf 3277113) (lf 3277113))) (node (node (lf 119307280507017) (lf 1008923974476496982) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998013082) (lf 918836585410691130) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 6493884492663606050824) (lf 53332690018337) (lf 53332690018337)) (lf 3285391))) (node (node (node (lf 1597603) (lf 85770967646236) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1008892085954936860) (lf 11476967587) (lf 11476967587)) (node (lf 1712265) (lf 117655261200470) (lf 1712265) (lf 1712265)) (node (lf 2007157) (lf 855760899175350284) (lf 2007157) (lf 2007157))) (node (node (lf 112711552966797) (lf 112159515148364) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 1008900882584829996) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 1130500272888872972) (lf 62127843418129) (lf 62127843418129)) (node (lf 3244303) (lf 7453223280784909303834) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465171) (lf 918828892184739884) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074901) (lf 98964100382772) (lf 4094074901) (lf 4094074901)) (node (lf 9076798001593970114710) (lf 1130507971080994852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195205) (lf 7453367408067613327408) (lf 3195205) (lf 3195205))) (node (node (lf 85231410240267290920763402) (lf 123155503841376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 1008908578629353530) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 6125012661583527231496) (lf 7181475939) (lf 7181475939)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 819754097556504628) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 810742497637990444) (lf 12148121765) (lf 12148121765)) (node (lf 1053955576194228362) (lf 128650377511002) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7986798647) (lf 7453160227091591118868) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1008923973335646294) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 819754094939258932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 1130512368053829652) (lf 5704933443) (lf 5704933443)) (node (lf 3522845) (lf 891802890870751264) (lf 3522845) (lf 3522845))) (node (node (lf 99516071190661) (lf 1008905282778824756) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307581975) (lf 7896161326730020814902) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905638552) (lf 1130500274902138922) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211601)) (node (node (lf 18143888187405) (lf 774704903854850076) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 112158239834188) (lf 6644392003) (lf 6644392003)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227)) (lf 85772108652572))) (node (node (node (lf 1188959098322862084) (lf 98963563118599) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368229) (lf 837764095536480300) (lf 1368229) (lf 1368229)) (node (lf 130306155323533) (lf 8053981284) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007261) (lf 6051225692985136201750) (lf 2007261) (lf 2007261))) (node (node (lf 2214731789) (lf 123154362843232) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8265060178308352278580) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785989) (lf 137999044313114) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195179) (lf 909835981346619424) (lf 3195179) (lf 3195179))) (node (node (lf 10256777044238822162438) (lf 100065759658038) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 20938948660) (lf 100063611928630) (lf 20938948660) (lf 20938948660)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 4228128799) (lf 810733702350274588) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 1008922871206723668) (lf 55531042021381) (lf 55531042021381)) (node (lf 925799) (lf 8191327221019652587528) (lf 925799) (lf 925799)) (lf 123155503997024)))) (node (node (node (node (lf 1204357) (lf 954848888546885639) (lf 1204357) (lf 1204357)) (node (lf 1297089471455674384) (lf 918820093944234012) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13356277897) (lf 117655261102166) (lf 13356277897) (lf 13356277897)) (node (lf 2007251) (lf 7305586270103599759372) (lf 2007251) (lf 2007251))) (node (node (lf 24740957921293) (lf 954865384644313146) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 963864885103083564) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 1103492968507588616) (lf 14027448523) (lf 14027448523)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529))) (node (node (lf 5570224147) (lf 837755302798901276) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 98962892341300) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 138001863180320) (lf 119311441649815) (lf 119311441649815)) (node (lf 3440955) (lf 7674755353052736733222) (lf 3440955) (lf 3440955))) (node (node (lf 972861642219094152) (lf 117657945636950) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 8265096210403906191418) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457315872) (lf 5682272789415183171592) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 819749699509993516) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 1053928081826037788) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 123152013983834) (lf 50032947060803) (lf 50032947060803)) (node (lf 958517) (lf 7453223273088327909388) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 1008922873824018516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068316686594672508940) (lf 94566053871660) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12396716473473078771728) (lf 1130514566540247052) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3178773) (lf 7453277323980437848090) (lf 3178773) (lf 3178773))) (node (node (lf 10182836931262867980292) (lf 1008900884732313644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 1053941276368257076) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1130525563267301412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260743) (lf 7969903263730184568880) (lf 3260743) (lf 3260743))) (node (node (lf 87421711769747) (lf 10201530468) (lf 87421711769747) (lf 87421711769747)) (node (lf 1556656) (lf 1053944574500454458) (lf 1556656) (lf 1556656)) (node (lf 6913024067) (lf 7969687068957837836296) (lf 6913024067) (lf 6913024067)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 954862082686615559) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1053965465221365856) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147481) (lf 855765297221861396) (lf 8121147481) (lf 8121147481))) (node (node (lf 1302667) (lf 117656804786262) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 7527109350565335220276) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 137998775877654) (lf 14430150867) (lf 14430150867)) (node (lf 3277089) (lf 891803990382395424) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 98966247964724) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 954863183406465078) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 1130514568553513002) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391829)) (node (node (lf 10478020865789331144716) (lf 774704905331245084) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161584323) (lf 112157703045196) (lf 14161584323) (lf 14161584323)) (node (lf 129207851638955) (lf 7453250292487068925960) (lf 129207851638955) (lf 129207851638955)) (lf 98966248153140))) (node (node (node (lf 10268778629) (lf 918834388870463542) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 7822338316140471222316) (lf 11879620745) (lf 11879620745)) (node (lf 8117504253868195217548) (lf 137998105485324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974911) (lf 7010456384819777716246) (lf 974911) (lf 974911))) (node (node (lf 3288473609) (lf 123154362990688) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842879504) (lf 954862083089530932) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 1130496975293464602) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3457325) (lf 999910174259494944) (lf 3457325) (lf 3457325))) (node (node (lf 118207768879251) (lf 102264782913594) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576115739) (lf 1008906379606097974) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338079) (lf 1103496271203270726) (lf 6510338079) (lf 6510338079)) (lf 3440993)) (node (node (lf 6375596059) (lf 8264961085922410414108) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 8634085149367948017748) (lf 117111747289283) (lf 117111747289283)) (node (lf 876647) (lf 6051198665889813790732) (lf 876647) (lf 876647)) (lf 10201686116))))))
set_option maxRecDepth 524288 in
private def p31772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c0e480d9003e02e285dc0970cca42ea85ec0970cca00f401f8cb919aa42ee09281e303911c6659f80631f6e33dc07e83730e321c5c3bc87970d4a1bbc03a8fcd008233ec1398cf8967f3fbc30d862d0cc60d0c59ccb3f0bee2ce285cc31507520e1a3e4c7cb0f923eba85bccff0bb6342a85ac00700f1425624c8495212942ce08490729fdf04947f74fc381b2037c7e14cc9a166332465481cf195933260eb81d1199142ce6658cf703aa32ba858cd2903ea33c2846d08d19ba07cc66f50af83e234640f981f519fe3f2c672502fa05e019c35c86ef01a6181c13550ad8526400e06990030ded1bd63db86f4a157198c6af8f8f1ab542a63318457201e117401e80a6a14f08ac2e9826aa14b019c7e682690ba6356a851c0d320663f32850c7a90dd9427e0b98ce4a13b1b7484dc7a90d41422e033908aa0a71994331808b011e024467d8d410412414a84cc5db1a99425e3318497093642566a68f8f1a91424e03280d3206a05ea848c7cb0e35423e07683baa01f198c04d8f8f08ae32ec2378d808d130a4c37a8689201d42360fa81fb19ed422e01f8074a11335342e98d7ca07b40f405450878f721aaa842c66319f6342c2e98f8f1a093dae30b86671ed61e7a840d0810d05420e31c8faf2103199c7b587c8a0ff36048278d8c9fc3185c7f08784a0fb016405c507b8122019c115905b05261bac83cc7b90ded40ce81986eca0ef019c82d504f8952413a83ac6b30f6e1aa2839c09500a202e2838c6650cc617cc5df506f8cca314c5e081af148141b601e906900f2099434e80170d121ce42064fdd893e3f72835c497093635f234bd06b20b61bc4834869719421d0482c506b8cca198c67d8d4d0bb60f3c5df8c51081a06cc34cc74301a61a6435e50698dd21bc434486970d3a1d0481446918d22419e35b80d2a0cb034c35986b70d121a4434e873d205340a403c506381a6103435b90618f521cf282fc6f10ef21d0282ec2230559416e1158264a0b30f3c2064fdd812a198c7ee5057879e144c20950558ba61032829cfbd05f2414601982aca09f14a42c8504d8bb60f3c2ad844a9f97025c7e5504b9f1e3612824c117023a3fbc67f5047823a40c2822c06501fe034c821c6b30d6e1a24348869d0d8e410603a800502e540fe05282ff207b1aac81dc7b90e0940e604d849f01e140c681880d2a06f1ea436350358d8e40ce3d486b6a0631ae4817cf8502e540b62898c1c8e131a5c384502ba05634441018cdca05707ec0ff8cf4a053002420650278bb633c2812c08f012233fa811c37302e61c44810c7b70d89407e04a81cd039e02e402b8ccc8d1b0194346501d80ca010407e901b80ea40660698fc59f8a1a7280bc7970da540560e68218a0270abc17f4fe59fca1ba2808c1fb02e5403e38182fea01b1edc374500b8f721b3a804c7b70e71401e246806903fe034c35986b70d121a443aa873d097215dc205500581a61b3c801c7b90d69400604882dd1ff3040c7fc4fbf8cd23efa7ffc06704c608647fec6e90f6e1b627fdc0f109123fe610c8ff781a63fd67e286d89fe719947f8c097038d039e316862300da01bc1b580e68d1b047406986b30d6a1adc344868d0d221b6436786c7043606e42bb81749fdf08247de4fed8d221a8403e4feb8d921e5c3774fe982e601d47f3c6c51fcb1edc34e4fe38f721b027f0c7cb0f3d3f7e0818fc89fa3199433180991fa13f7623784569ce7026c7394fdb80ca05ca7ecc6970de13f5e17d836a8f271efc3c94fd5820a08627e9c6f101a61a5c35d4fcb8cca3f2a7e8c2f905513f3e04b8fca9f9b08ac1314fcb8256072a7e4c2ff01a63f1e3818fc58f6e1aca7e1c0570171039e33280e501ce0eea7e0c0d90f37036c1dd469b8d361e6a7dfc10f078d3ef63328fbb812e072a7dcc2f51f6f19a41e342418c8210042b784fc847f08fc12086349f3f15cc7cf4fb5861a0f1a042c08503413ece0c2836a9f6302b424341db835e076a7d7c6470d051c2e3df870a9f5b054c7d5c64306360d0a7d4c6530d053e9e0aa81e89ef7190426f85490ae2055427f470d8cce3dec38647a38f46185a3b0c7b10ec11c8e3bb87830e451dbe3e5876e9f4b1dbc3e587aa9f47185c3b987b10f451d963e587649f431ec43864f9f815a07aa7cec2f905493e6e17b82a68e6b0fe400c87350f6e1a1a7ccc6611f2f16743d787b10efd3e5611c823707313e4e1ca8399013208dc17c82a69f2314a429181328a6b0f8c29a4f8f813612941f1845a9f1b190c1a043998cca0e627c5c0d901ba16327c4c4a9041e14a42c447278f6e1c9a7c3c73f1f0b1e5c3644f83863a0d027c0c0e301d200e27bfc63b0b9e3df633387891ef71ec43e0423b847208ec31a4e73894e116a736c6250c5e14c272cce731cb2143c7364f798246059a2d3c56b090d168e39c87b70ea914d604d84a508a914be29a86270a5d162e2d385a30cf511ae04d83dd08d5161e2c580ed0b0d3dde251858c88d711ac24f84549eeb18ac30f8f738ae619ea7b8c4411edf157c7b6c6670ede3dae3e587ba9ed308f41524f678f5a1e1e3df87869ecb199c37f879d0f85160e2c184970acd3d8e26284cd01e13d863d58f5f8f961f227aec13103892fce5f98c010a7a30a25f9c53f0a822fca7adc4e109c600e27acc23d05ee09c27abc57709b2157a330c6390cc1) (ReplayFast.packedGroup 6 0x1a046ba85990971439e047849d0cc619943408c891ae6156c1eac5db1762112c1be83830cfa0f521ebc6630cca0f5c68e4fd38592083487790fd01d6198c33280fd01fe03d40808cf71a3a34bc68d8caf1a56436c7ee8d1907af34a41c085db0ab62ec2164d0ef059243f40f880eb01be018c331866519ba338c67a808f2232439c1eb8ce5055a00dc1768fd3190203fc07a90e919cd3f4e07680e50c4618ac2e98ced0832109c2984c819fa609921ebc2c919c60b948778cf521ce43f466e808f190207c403186630cca446c678855b0bb62ec433e837d0706337c07e80d30d6a1ee43a3844b07ab0f541eb8f6aa237446407680df00c6198c7c7845b19da0f242e9840d0e82445e3bc86f104c943061e490c0a1df0b241078ce3223243f466e808f042233a41758cdf01fa07c40318663222e099488d8ce70ba633b47c78cf1092e034c35986b50f6e1ee435486f721de33941c085db052d446e33482fd0789446607580df0cc61994111822b055a339288bc2110cd20f1410782c919be03f487e8cdd011e338c1088ce905d607c403186f10ef21aec06986ed0f521be435890ef19ca08ac1c08603052d43be87e820f19ba023c66f80fd01d6037c33186650552436c1579103195541063318497093643ba667c5db1ab10b261648ccf05da43f467b8353208144061088d1c8f431efc3d08616a083018c0f890410de21de436590cea12b08ac1c09053855e0a42667cd17059343f407e82c90422440467d90531aaa3edc183909503e203ac06f86630cca0aa46a082e90d1a07340e781d1199e3f0c6595109855e3f0a880c35322011abe0319106859303f487e81f100c6442416491050d5e34046b2811d219e431c36281cd03a21edc65c869d00ee41f40208d368d5f07c488482c901fa0bac7f442c9a21205c487e821301fa07c4075806319f6351408e90cf0d5e431c3638cb3039a073c3d48ccf0e523f0c1648d4105ce44561c083aea2130d4c88442c9855e018c86d82c91a8634cc170804105fe01d4889d09b0e0d1abe87e8cfb011e03f40f880eb01be018c331866503a2086488886df07021e5c6a086af05520abc01e80a4a2230474047910f036d406680c807ca21f1b4436787a90f721b1c36d8175221b086c885c5070b26161a884c3511a89441e0208074a20700f4881510581fa0b7c7f4510383a20292880c0fd03e20bb47f450ff80c601da87ec209068143ee2ed8d8aa1f31b6c10c471980c61c6284ac663212943de07680df00c6198c69e8f8f08b634ec1e48513081543d61a88d58a1e7166425f504181d6037c33186651f9a098c82e8d189fd3018c82087790de2098c00980071fd1410603186a50d964102878d03304d143be6948f8f1a451cae3cb872aa1db34641628d12a1d716647fac0d31fea087a874d0db1955439e3318495093233c47c78ceca1cb35941ab8ce6a1c7199417a8c96a1c304740fd809107020d5c0db90cf206e1b42162c2370589437e39e840aa1bb01b4107851d03151d0e3978742a1b702543318665058e0aa286cc6b501a5435e04c90ba858b198c3328099058a0aaa86ad09d0431434e0318d17196603f410c803d21a61b7a669c381036d333601e803f199a32a483e8cd2a1a701dc3cb86a2a1a3426c35650cf823a05ca866c4d90aee1582865c0910521432617882aca177198c33290ba8e3b1efc38e50c780c603f40fa821902e6431681b86dca1871e5c37d50c18f521cf420650bf8dfa1de4358507d812a042c165907ca17708f417b82ac8d2b1bf400c87790d29408e3408cf49f8b199c3d687bf0f793efe7e280768ee31efc3b847af8f621eba664c6bb01a5320e6808fcb19d11dae3b587830fa11d7e3df875e967f116c6b947d380ce198c3328fcd04c6417467f41c79f6e071c3318307158e17dc56041c78cc619940e3871b978a17dc5df461b8f521bb47e641c78c5a188c30d81c71f9633241b5827b1f6d071e0e3871b0f961eec1ce87d293eb19442be86828fa7320c333461b967e186c6808fcb19d2019415789f51ab20a2c7df8d451f9a1bc43bc86cb0cc618b4311836f16ea1f4c7de81f1041635dc2c081788fa7186c59f8d011f9633a403282af13ea35641458fbf1a8a3f3437887790d96071c39287310fa6045c0b98177040619443414fbf8cd209ec1e04b3f9f7e2cfa7e8c4971ae527d604b86630cca27d27dfc347068233263328fb9192f08241dd4b3f868e186c15786651a023f447dc83bb19fe4094106828b19ba0d4c68083471f7219941dd8cf7042234441068cdd03e219a467d83c704e609e467c8c91093a40724fac2ab055200cc0758fbc838f186c0e34719808601e2360c6690781186e1d3834087130a041e043418cd20f0a0e3c39d070e0e2418c831506260a2c36081c7167e32441578fbf0cda186c3168663068207a41a19073199227d21a0c34103e2083466e806520450d067dc861b0c5a188c33486630cca0eec1e3827904fe0dac1a0819312b9071e1578d01192e1c6465c8fcb19d234740fa90bb19aa01940b986c50d921edc3cb86bf0dde071c7e6804b1a8a09d469b4719856e0ad469b827f1ac91b0638c8d011a3a03f43604fcb840e3f2a360d0bd00c60abc03a869d0d3e1edc3dc86e90d823f346a281c719720adc15a8d3704e635920e3c0970cca42ec66a813f039a)) (q (ReplayFast.packedGroup 6 0x34a43468cf0a03f2cfc87e82c921ae40940f88d230d1a33b266dd0fd0592435c8128b3f1ade07c40318ceb05d2034c35a87b90dee198c0e681af19b606bc0e690fd0592435c8128fb7167e35bc0f8806319d634dc17480d30d6e1ea4363873d0d6a1ee437b86630ab644347c78d2919e2073c0e88cd9197e41f47e182af203d44360d681f119da16048a04d3785922cfc6b790d719d643f481281f100c6198c1068d0307020b9c0698d370d6a1ee436786f7036e004c14b86811b0a3e3c87d4d6f8cc612746c28497223934de0e682c921ae2cfc675820d1a060b9c1c090fd204a07c4031866301a61ad43dc86f71a6e336e6c28d2f1f1e073c0e88d8b19b633142ed8fc3055e0a5269bc6811a07198c6b88d771f1e156c6b94ceba156156c6b14b3fa1fa0b2486b902503e2018c24d8b3f19fe340c60ec2e901a52cfe60e86630cca2cfc666cbb10bfe2eba59fcc1d1ade33340f88063167e33ac1089101222233a2675cd6f093643f416490d7204a07c40318ceb01a60ba4886811d19c933ae59f8d37023a33aa59fcd6f093606b459f8211221a44ea60ed13d1ade333424d90fd0592435c81281f100c644fc8a380d32252102431186630c5614dc60e5147a1fa0b2486b902503e2018c35986b50f6e1ee434e86cf037245160028076a27f44f46b78ccd093643f416490d7204a07c403181b51a6e034c88691298422446e1748d58a21b0b2486b81f101da037c031866305d233946b185130ab645046af86c908b61e5c1e4873f08154136880911b221a450269bc6b70f521b1c35987b70db235bc66681f1043234da675cd6f01da037c3318cf50ab633c422d912907ba33aa6b7cccd093643f416490d7204a07c40318171041a446c6ac82e901a61ad43dc87471ade41346b94d6fa1fa0b2486b9025093607c40318ccd1ab20ba406980ed01be198c22d912907ba35ba89ec1af03562cfc1088b3f041a102416490d70c46198c3158537227630761748ce51ac6144c3028c1ca2772cfc1068fb705920734666849b21fa435c81281f100c6034c35986b70f6e1ea434e86c71a6e074487b91410a26331483e901d1a7d43de0318cab20fa33868838ce09a6f07c4031912719be144c0ba4b3f839a333424d8fb721fa0b2486b902503e2018c6ac8d1d05d2073c0e880d319aa32e435a907d1f861ee469b82af0d161bdc59f4ccd893643f416490d7204a07c403182ef01a633346815023a04a43dc0de811d204543de1c0912ca03f43f416490d7204a0a4414a82271a7e176c87b4d03a1fa03b406f8663226a116c89483dd1a05333687e82c921ae409424d81f100c60bbc06986b30f6e1b64666901f225f44bc68c501f999a43f416490d7204a126c0f8806305de034c35a87b90dee1b3c1c0901f036d442622e845699a334640e78cd0999b333487e82c921ae409424d81f100c60bbc06986b50f721bdc3679109070206f480fc01305220abc80f5109839a43f416490d7204a126c0f8806305de034c35987b70d3a3edc68c81d1227632d2666c1cd21fa0b2486b9025093607c403182ef01a61ad43dc86f71f6e0bf40d7913d227e45140038041199a34d465891090521451687e82c921ae409424d81f100c60bbc80d514399ca32ac6708fc320a7089c829514180c605d289fc1d11a32344c11382b7052144f613982c8a27741f48838d34a273034c35987b70d3a42d280fd0fd0592435c812849b03e2018c17780d30d6a1ee436786b30f6e1a747db80d904e601e4002803d008206dc689901f196144ae031912aa26f08cc1188f6aa26b0b2486b90fd226742dc0e351318bb6112a1bdc37b1ed544be0f88218a25b1a046b1512b81a644a635987b70d3a1c62893d1011a5d449684d8758a2470e947b5512185ce0e0400a8017037a110c14b506580c6419288fc2b105fd44767c78d8a967f0b2486b8d5921fa409407680df00c6198c020822700320a4c1e485db167d446e6bb820f19d1446635980d2a2071a843d48707060143be7ee8d72a1d3018c03e50c1845632027e3c0d31f8e0c026a3cf8f1ae10b26164820d1a8e3f4e17682ef1a89351e7e982c9041a43bc87e86631a8e35546bb8d112182358c1c090e9092e126c825d04b1b1543a68608d63045643f4688808f03e203b406f80630cc6034c35a86b70f721ea437b873d052e176c6c58f8f08b636141e49054a18343f4688808f03e203b407580df00c6198c33282ad006e08dc22d8d3f1b16010424b901a9a8f0b241068669078a12747e990fd03e203b406f80630cc6351c0e390e9204a33fc85b80d30bb63e3c22d86b7210a430468250e9a1fa07c4075806321b632b404690e7807a406a6a3c2c9041a351c3408d1c9a8f12747e981f100c6023c0698d470d661edc35482c9041a1a0404780eb01be198c3328d590552436c15791031971351e24e8fd303e2018c04780d30d6e1ea439e86b50f721d1c35987b70d520b2410680ed01be198c8738f8f08ae116c22e83c921d20f742568fdd2232351c88d8cbb03a242a26a3c08f1a8e32cc02181d1014d446e0319054a233018c88c50e981be03b433182c9041a12740f88063011e034c35a87b90e8e439c22d83c91f1e1adc3d4873d21d2446668b90551a4543a6164866301be03b4106849d03e2018c04780d30d6a1ee43a390e708ae117435987b70eaa) (ReplayFast.packedGroup 6 0x117422d849f05520abc7c7849d03fe023c03180d30d661edc3548755200e35bc05b857b167e41bc25e8d510ba6360259fc6630be617dc83881af147d1a4634086630d423e3c24e81ff011e018c6a08d5905da2cfc1eb869120392cfe6a082ed19d61a8404d866301de115c22d845d07922cfc689501d8dda0bb4068866507760d1c8524cb7996e3f746b543d781360344331866501e603fc07a810107ae0ab401480f1093e35ac86d8cc0a00f00f40544d6f996632ec65fc5d320c91a862ad86a10d02401a350c55b0d42357c174849d03fe023c0318cbf01a634fe07e8d28997f156c3508d5f05d207fc06880630cca1adc3d486c70dda1a046b983bb068e34fc6b78d4c8d43156c24e81ff011e1a8407f80f51ad2436c65f50079f7235ca6b7c35d219e334a350c0630cc6199404c90bb055a353411b82ed0d4134fe0318fcc9a6f426c37c4d358916018c82c4d1f80c61032164c0630cc6199485d82ad1aaa08dc17582c91a7d32de07f80f5196d344e2ad81ff011e018c1eb90ab01ea00f424c901a9957198c3328099055a00a433586630cca026415482ad01e208dc6554cd780c642d266ac02b01e132ae08682d8967f023c08090068d4334f4164c0d300823efa068d0fd01a203d408082c9195a34347ee91348d2b33147ee8d8c889335dc6ba8cb90ab643ba1ebcd63196a35842ad8fdd1abd0b26068810101ea03f416490d700e6198c68c8caf1a563f7469485db0892348c1eb83a7041a449c2ad89a9084206821ebc0d101fa03d465781011a563f7469482c921ae34642ed86630cca34741eb8381079a2ec468f843f08e62e62224c0d101fa03d465781011a563f7469482c921ae34642ed86230cc618ac20483cf07ae0e9c1068211224e337c29b855b20590f5e06880fd01ea32bc0808d2b1fba34a416490d71a32176c07f8d1b018e43f48128d1d07ae0e04697820f19be047422482731a2511260318041044e1a5414b40d1a1fa198c59f80d11a0a3e3c89a40d181a243f416490d7204a07c403186630cca1124108820f203e33543508f8f1956335c36787b90d6a34d40694cd7837206ec08e838119d132ae1648b3f0422407c87e90d7204a07c40318fed1956034a66ac4490422034459f80ed0cc6199466a8cd719b63e3c69acfd10702180c5d84cdb9a4641ac24881d1201d335e66a82c9167e1124108901f041e03447db90fd21ae40940f880630cc6034c35986b50f6e1ee434e86cf0dee1d1c66b8f8f19b604740de83811ae601dc8984cdb99d233c4890913099af35c41c08cd699ab0b2459f84490422407c10790d71fda34da224c0d121fa0b2486b902503e2335480f820d05d234646729049089206e436787b921f1112616490d719aa2cfc1748d191f6e42ac6b780d121fa409406c80df00c6073466881d1196a41f402b8d350176010422e80750d3a1edc3a28605089133561648fb7167e35bc06890fd21ae40940f880630cc6034c35a87b90d9e1d1c66a820d19b606e400a811d19da33947c7913119e1336e3318cdb1f1e3edc82090fd0592435c81281f100c6034c35a87b90e8e1acc3db869d01a2407469490f5226140763318f8f039a43f416490d7204a07c403180d30d6a1ee43a386b30f6e1a740688fb703a243dc87a9131197e41f480e8d3ca1eb018c03bc00900ed336e0e68b3f1f6e43f416490d7204a07c46918ced03a2336a820c1cd21fa0b2486b902503e2346467281d1196a41f480e8d3499ab1ad43dc87470dee1b3c81281f10cc633540dd81b9002a41041c08d711f1e44c46b94cd581b2037c33181cd208243d46b88d1d1f1e073c0e88d7319aa32e42ed80570892117405d50f58cc619941c08cd717623e3c826c68121f541068968d588d7b1af406950278702176c2ad855d052a0a5c646867f074a44da669ccf50ab633c2346c6811b09034659f82c903e2198c3468211041e034480f8cd3204e1a847c78fd10702414c8269040a0a7125c678504d80c64442350c20f04222cfc87e82c921ae40940f880631a4633b4350811d221d409e86b8feca03f0ba486b82ef1ab1334e068868d041e084459f90fd0592435c81281f100c6198c06986b50f721b3c37b86a11f1e32ac66981b700260474813829699a71a340688cab0d6e1ea436386b30f6e1b64108857503e206d41c0904c99571acc3db86d90592435c89746a199da356c6b8811d19a5034665590410592435c59f8fed01a206bc0e68fb721fa40940768063039e07442488497201e336465f907d1f8634f41578041044e0a4437c87a90d4201da7f6c4972155331e7f686f899571a3410882c921ae32ac177911a99571a34108820f035e073459f8fb721fa0b2486b902503e2036406f80630cc6034c35986b50d6e1edc3dc87a90db21b3c37b87470d8e34dc66b8f8f1956440469491210bb6111c14a845d01460abc05f8cae995706b40d781cd041e3edc87e82c921ae40940f881cf03a232ac8a085070b0e164c10f4cab998e32ac83e914299af073469181cf03a2335c65d907d1f86414c69d4d37a1fa0b2486b902503e2018c06986b70f521b1c67290f5219d336e65d907d203a34ea346cb3f21fa0b2486b902503e2018c6758d6f05d2034c35987b70db2336c34682191a5d1a3666d82c921ae2cfc67590fd1a6e0ba46b7902503e2198c2ad901f1f1e))) (q (q (ReplayFast.packedGroup 6 0x15742ed8297177e0a54009822b046608c42e881b7190e448a655c0630816442c25c44bd83fa08b404786630cca12f404d8f8f094e115c22d845d006e0f746738d57055a0aac17882af0936359c6bc84910086403c81e8caa9aaf026c33184a701a2163422b843d215612342638d6099cf034425385910a0e026c331845b079200dc7c783a700c6199467390bb055a3f4c17880d30d6e1ea439e8d851a67018c2054ce7894e026c331845b079210f403190ab0d221cf43d486a18d6e0bbc06944bd83fa08b406884bd093641ac24b8fed00e2413c04c90bb20a6425c1ab8d29220a35a41788cb0897b0bbc0fe822d011e034403180d30d661adc3db87a90eaa1cf436384bd21ae357c3508d5b209e12a43818ce48d43435c03183cf0d22128c13d8d611aae182425f910b08151a4606880631a6512f617781fd045a1a4401484bd045a07f4177808f00c6034c35b87a90d8e1a84670c0d100c6352482784a919c61c0e2c8811d0a0e05d2350c09905de018c06986b70f521b1c35987b70e060e9c06886630cca1a8407785910a0e36148278ce719c2404c1554ce18d6e1ea437686b30f6e1a740318223046e098c1ab8ce099cf018c872817919cd361604c86b30f6e1c0c34e86630cca359c65582af055608dc3578d3a99570bbc17f46a18132034433686690cc6199415482af0d4212a42c8858d195635b628c85b08d431acc3db870305de0bfc6b344bd85de023c0fe806301a61adc3d486ed0d661edc34e8409097a353484490b504c912f6047806301a61adc3d4873d01a20f3c25e86a101de34ce2c8850708151a8604c86b30f6e1a7403186630cca0ab411b91071a6512f61e7809900c6034c35b87a90e7a034433186650ba6104c283859101de0ab41118c8080530264047806301a608b406886630cca0bc41628cd305520ab41578029044612f465886a11af932c63368669095216442c680f10a32044c2d846a18d6a1ee434586b30f6e1aa404780631a7632ec02086a0897b023c03180d30d6a1ee434586b30f6e1aa465880411a7a353465983cf097934f60318d6c99631ad43dc868b0d661edc354808f00c634f465883cf007a12f625e80a48d230bbc04781fd00c6034c35b87a90e7a03446af8d411ade356c82784a90d2233926b7c0d100c60f3c2e984131a6a141c6b0869589461642348c591023a0d5c283909288930d5c7f443d7823a0d5c849422d8cc611241168f8f1b0a0f5c34a86911aee3234174849b011e0344031866501a61adc3d486c71ade355417d83bb068e0d748678cf49adf0ba424d808f00c608ac6b6c5d319011a4634a808f03fa0e04348469581ea040434a469185d2198c7c78d850936026c03180d30d661edc3548d6f1ada41947dc8d8d1fba127c3488cc49f73198c33286090bfe2f126b7c6631f1e361424d82e900c6034c35987b70d3a1adc3d4873d04f6361424d80631aaa174c81443d78892198c1168f8f1b0a126c04d808f1ac642ec6aa82ed0ba60f5c35d8d7703fa35ba1ebc4491ac608b407f83d705e235b26b7c6631f1e41946c2422d889208b407e8d2e99d7174c5df4cd385e2436a116c4491b16125c04781a501a2018c332822d1aee1aec6b182e919d6355417d83bb068e0d74815904719a533ae22486bb1ac60ba47db8cb7811e0344031866505ea0eec697834703e6428a35dc08f01a2018c3318665013242ec17c8d55055a0eec1768223068e098c37887790d76034c646c1f31a5d08b62248497011e018c0fe82ef01a61ad43dc86cf0dee08b486b8d630bb60e04813837b852e004c0db422d8892125c04781fd00c60bbc06986b50f721bdc6aa822d1ac6176c1c0822b052d08b62248d55092e023c0fe806305de034c2ae8c8d196e35b467586091b1a08b42118d84845f17647b5422d892e023c0fe82ef01a61adc3d486ed0e7a0f3c2e98c81082609a4838822d045e19641bd4ceb85de3f1a65bc0990d6a1ee434586b30f6e1aa4224808f00c6198c33282f121b60aa41568cc5055e088c01e86a1a00e029421f84bd835a0062224c0d10d4232dc34084bd01fa03d4080844905f635947db44bd897a3eda348c2b519d512f624e808f03fe12f43508cb70d020ba403180d30d6e1ea4363873d0d661edc3aa86d901a219941798bab0d2235d41dd834706ba433c6794d03899203c2675d109200d32de3508ceb0d02340c07f80f50202112417a8cb69a071a8467586810136198c077845b07920b6c24e81ff011e018c06986b70f521cf47dc80631a0641546a24ceb8d42034467580fd01fe040465b8d65975634aa675cfb7093a023c0ff84bd0d020ba403180d30d6e1ea4376873d0d661edc3aa86d90cc61a847c780d1175633ac348c6631f1e15ec348821f1a4533ae6758d809a87086468b4d13868e0eea5d5c09b0cc62eaa675c2e901a2018c3328d511aea08ac2e983bb068e09aa66ac3dd0216121a5d5c49f0226335422d469180c6026c33185810af6102c25c83c908ba116225ec6630d423e3c24e81ff011e034431186650c561a0425e90d719d6356417d83bb07ae0d1c1ae8ce50a6e346408e8513218e424c0d78605175512f6340849d03fe023c34884bd05b60be41788d031a8a35942e980ff20c912f634886a10136198c33283d7055212f417182ed060e350a25ec66301361994156803708b2) (ReplayFast.packedGroup 6 0x6b404780631ae2413c67481fb20311aae263845680ef01dc20541a99f6e102411680d1005216342c881ad011e018c31186650c5606a401582f30b4641ac38182e90eae034c38d8d730d56361a3abc1a50cca07cc8468d1d06ba0eea38dc3cf0a0e018c35b87a921bd1c0e86b858d0b22188c332862b1ac23564355c5a507760d7429945a3805208b406885910b1a12b43368669036b152c2d841a9805206b4116808f01a2018c24d81b50b4608c439e87a90d6e034c0f981a91a5234741ebc2f51ac906a6014849b011e03440da85a300c608b4118873d0f521adc06981a9036607cc39c87b70d52069433686630cca10f41eb83d1013a00f4053844103d6284a118c49b081203442c8850700c608c434bc3c9079e1a5c84484108d2f198c348c09b08b5168e16d82e905da3f4c6a08d510132044c229c0e701e108c624d8690836b00a424d822d01a216342c985910a0e023c03181b508a608c42e9869705d2034c0f98d168463018c014822d01a21644283858d0b2606d4229849b011e10442d18739036606bc3db80d30db208c234bc4090cc6199484485d30136116c6a080372191168e24d90710822168c25f44538936102433186b30d6e1edc3d487550e7a12e4205841108ba0f242299088836b00a424d822d01a216342c985910a0e023c03183cf08161ce439e87b70f521b643aa86b7097e06d40d981af01a608c61768d42836b17dc35540299f6e03440778665035a08b425481b51ae20eec1a38489011e018c69181f30052435c1ae8d5b0d2e33b2014c22d095206d40d68d711a4607cc33280ef01a20eec1a384a70912023c0318d4905da00a40699033214906d67db80d101de19940d6822d094606d46ba83bb068e122404780631a5607cc11890d706ba3584679869785d2411a118c1b5045a128c69581f3094e122404780631aa20bb42e98029190208ac6b041b5835a08b411882e9094e1224077808f034a034403186650d2e06d46b983bb06ba0d1c846904719e106d60da871b046106d634b822d094e03bc0d680d10cca06bc0da87031ae60eec1a3835d1a52431c67847038912023c116823105d2018c0d980d30d6e1ea439e86b30f6e1d541e78d350816141c2c385930bee12fa34bc22d04620ba425384a90912023c0d2806300e61c0c38d90890d2d1c6e33186650bb61c6a381c1ad045a08c417484a7091203bc04780d100c619940d981af01a61acc35b87b70f521b6439e86ed1a8608ac2e98d3504d6344c6b9423184623eda355c6650ead08c611684a70912037407780e3035a034403186650462435c6af8d59079e0eec1a3835d1a3242bc672811d218e05cc0e681d119a21b143648cb500ae1edc3cb80bb0eaa1cfc22e8caa846308b425384a909461224047806304622cfc38186ab19a635041768d6f215e1a62355c6ab03e632ba381c66d0cd6027423084830e052cfe33290890eaf41c45e047038cc619945cc85ff172d08c6116848901ba03bc07480e3011e034403181b3035e1c0c11886ab19a635041768ffb1a311aae11684a7091232d43558cb28e0708b425384891abe3534355c2ed005108c601e83cf08c2029c35686ab0f521ee439e8757195506b611680d10c5a188c3318665074e06b407980fd01fe03d40808d1b07a20e046578095046219fc25e900f1a52348c68b904f06de337c1ab85db169d19fe25184a91b0108c60d680fd01ea0404657809501fe346c1e8838101e6034411884bd07ae3f7469544bd80de0bcc0784231845a129c11843d78cc619946948d170bb633aa1e8cd1919a632ba14accc119a63582118c1ad020203d407f822d0946361c6b58cc119a635841c085db04f6198c3328ceb1aa106b625e8381046206b414a822d0cc6129c7c781a50cda1994248900f013a336c0f58b3f14290a5624d81ad845a034411884a70b1a164c2c885070136198c22d83dd0792115c22e8f8f097a0b9c0fe808f00c6034c35986b70f6e1ea435487550e7a1b1c6998d79008606b4670802b1ace12e480782b5015100ae04d866308b60f7401584570cd60bcc5d580f10216169a0d6c2310136198c11684a708b60f747c780d10b1a115c22e83c90b22141c25e82e7011e07f403180d30d661edc3aa86b70f521cf46998d7900861ad43dc868b0d52164c1158019035a12e4854423183fa08b40688063046212242c8858d0a0e164c14a83d11afa413c678811d02ea1b143db86d9043e34a21e8c49704610a5606884890b1a164c0fe8063092634a4119c07d213a087a118c4bd05ce07f4116808f01a2018c06986b50d6e1ee43d486cf0dee1d1c3638233046235f482784a90e0633c2148c1fd011e0f5a119c4bd05ce023c0fe806301a61adc3d4873d0d6a1ee43a386f70d9e0e04116857501a208c464582330b22141c20586f70d9e023c00a801707a206dc14883a51edd08ce25e82e7011e07f403180d30d6a1ee436786f70e8e08c46458bbf0d6e1ea439e86b30f6e1d5434e8381045a15d42518d8719ae0a5c148827b1ad23ee41598609081a12ec1e88f7084630e0417381fd011e198c332855d2242176c2238297114e0a5422e8013044e08cc11882af0cfe06dc0e683a501463dac63f8c8500b203025dfc409097a0b9c04781fd00c6034c35a87b90dee1b3c5df8d4d211243025dfc38105ce07f404786630cca)) (q (ReplayFast.packedGroup 6 0x1aea1b7c0630d690a4630181a901c6199417a80d10cc60dbc6a88bab1a9a0f3c33f82e905223502301c0e303520bd406880e70c0618140f9822d1962348a302c603095a06a4311862d0cca0bd406883bb06d600a404780630cda19a433187391a92345c82785ad1aaa1664621821f0c0a3fda39cc66505ea03441dd8347011e1aee03182ed01a61acc35b87b70f521a7437686b580ea001c131468d85da023c03180d30d6e1ea437686ab095a19b433485ad0d1a32dc35d8d628d57034417a866507760d1c03182631f9a0894876468d811e018c17680d30d661edc3aa80290cc6166462185f321e5180e0d480d105ea19941dd834700c6180c06681f31a2e174c83482688c0700a41b78d170c06129c6a683cf0cfe0ba46a08cd319660744869467f8352345c17a80d101ba038c0738029011e018c0698ffb0d6a07443dc8cb30e8e334c8988d408c07345c256866d0cd2198c2d683d59aaa166462185ff18810dbe06881a905ea19941dd8347011e018c17685d304610a4618382a8846343c4069422d83fe32320d6c2e51f9906a60148663035a06a47e882311a8d06a60d481ad1aea00a404780d100c608b46bb8d1d094607cc2c88fd30462141c0698d710d6e413c3d48ce90d8e2f02116c1a9035a35d40898c890052023c06880630cc619940ff822d1fa6034c35a87b90e8e08c46b880711f1e35cc14880f105e20f546ac42918cc6026466788ec846335143318738845b06a40d68d751a8a023c031849f094235cc6b88fd3079e174c83141ad835200a4068862d0c46198c0d6822d093608c47c7904f06de414c84b83570c062dd2118c48901a21634331906b1b02026c355422d8cc6127424d8497223a1a320d6c1fd0352023c03181ad045a3f4c06986b70f521cf4363823119c206b40d4822d03fa023c03180d11fa6034c35b87a90e7a08c435987b70db21a742c685930b22141c148867f209e087c66f467f9a46086c35781cd03a234ec83e8cba845b00a433184a30cfe1ce46a841ad845a06a40d680290cc619943ab8f8f169e0e048268bb0969f01c406886811b1a358c08984528eaf00a4331868d0e73174c62885f318a506b60d48fd3035a1a3425086978d0236320d6c1ad045b1a046aa41ad83fa023c03180d30d6e1ea437680ef01c600a433186650ba62ebc1c083a90d02358c82e826a835312441168d45035200a404780d100c61a5c2c8858d0a0e164c7e987570cc606b42e9873918a21edc2f98b988d2f00a404784a9094e35c46b985d3079e34d434b873b05931ee43a3422d892206a425680d10cda19a411685910b1a3f4c6b682c888a7026417880f0859303442c88507011e07f403180d30d6e1ea439e81ad0d6a1ee43a386b30f6e1d5434e858d0b26198c25c845d059235f404d8456859300a404790f508c244c465d8cd31ab506b603181ac845b07f40d48029011e018c25484a71fa6034c35986b50d6e1edc3dc87a90eaa1d1c39e822d1a9235341e782c9195508b604781fd00c6034c35a87b90e8e1bdc35987b70d3a12a4253802908a635f411690f50889114e04781fd197d06a6014808f00c6198c0d4870308a635dc6b881ff1f1e35cc7e980d30d661ad43db87b90d3a1d1c87a86968e07198c247848b2095114e0d48fd30d1a023c0fe806308a6034a2d1c34f04d5114e35a87b90d9e1acc3db869d03fa00a4047806308a6168c1c091450379168e3318f8f0d6a1ee43a38029011e1a042d1407980c6034c35987b70d3a01e40038c808d2f44c42228d5908c2334c65c45a39b16358c2228cd308c23312229c6b30f6e1a7487a422d85d60374071808f08ba117c2308d791976334c02d8d5b212a02f20d4c029011e018c331848d03523f4c1168d771a8a07fc2e980d318a21acc35b85f30f6e1ea43aa873d097e15f40d6422d83523f4c246808f00c607f411680d2859344c42308d4119a632ca116c48d0d6e1ea439e86b50f721d1c35987b70eaa1a74331822d0136115c22d845d079212ec2fb8d1e845b12342048029011e43d468f90890ba6112c6aa8d170be243ca0d6c4090d2e102a0d4c48d0052023c0318663035235dc6a281ff1fa6174c0698c510d661adc2f987b70f521d5439e84bf0afa10420d4c48d011e018c0fe8fd301a61ad43dc86cf035a141c11680e9005203440d4422d811e07f403180d30d6a1ee436780ef01c600a40d286630cca408c16482ad0a26088c69e8ce2835b1adc3d4873d0d661edc34e848d00ef018c03b41a98c5a188c0d48367032106a60fe80ef01c6023c33186650066045c09182ad037a06e41c08cd08053034411681ad005203cc07e80ff01ea040468e8d1b195e0bd404a8d2b0946114a014cfb7169e168c0d4822d01a200a42c68591034a01cc336866505e61c0c1dd835d18fe169408981a1097a02543f381eb035e1f5a63fc66d0cd235b46c0470380522d3c068822d0b1a00ac0d68fd10e052d3e5a78fb6978304748a04b4f969e06a411680d1005216440d2866d0c5a188c3328b3f05ea044c1dd80e706d603c42948185012a348c65d81eb03a21f5a5a7c1a9035a198c6b88b4f1f1e3f42381d01f0e052efe2a5853297331d5425f4b4f9fa61c0a59fc58d0b2219b431686230cd2199417a83bb0b6214741b547579ae2413c674811d03f61c6e069903502e91c0e0d4822d01a2) (ReplayFast.packedGroup 6 0xeec1ae90d7058a1994073809701a2072c08b8ff3039a02a41dd834706130ba41e842c5852219a416283c70353199404b80d10396045c7f981cd01523fbc17d83bb06ba0d1c86b806f00c618141e880dd091202447fd80d3199600fc0d442c58522435c0734291815218b43118291052a3f2c0bb836b21c50a5607e802919ed0a4605480d10c5a188c332829105b60eec14a8fcb06d50a5601482ed19f50a467db80a900520344031862d0c46199417a83bb068e0dac7e58d0b19f6024c14a829101a50a5635986b70f6e1ea434e86ed06dd08b6031901a8353018c7df40a981521b020bbc0fd01fe346a054c029038e034403186630cca02a46808c83012e072c85e803502ee024417485db1ae6116c244849f094e1aac6bb8203203505de054822d05e23562054c0d10cda19ac33180a902ee435c1798605052a039c256809b08ae116c66a84bc82ef02a401480d10cc61994162817701363e3c22d8d05006a072a0bbc2c51fa602a401481c701a2018c3328309012e3f2c7f981cb0c0a073408b812505e206a42c885070d1a176c6a68d7d19e2336428c8357007e36240bb86c50f6e1afc0a084ed083a35ea346cfcb1abe3394100869683530bc401481a90d2e1a0434646978cca025c06881cb022e3f2c01481c700c6024c24b85db1a8233941ab81730d921e5c35c80d301fa3462184c02901a2198c3328d0501ce01c404c82f105520c2407842c59fa602a401480d100c6198c33286970b22141c162843d0136116c01b803507923ef467d90850936104c3a087790de24324014806320b633fa162c0a901a21a5c2c885070b1a10247e986230c560b147e58bbe858b1024835802900c633ec68580e70ba60f3c162841319f21d0411291168d2f02a401480d10cc61a5c04d845b006a3ef439c4697815200a40e380d10e7a1814178904d2259181633686650d31039e0149132815302a407380ef01d2435c14a8fcb0cca038c06886ba87a333948638d18852b00a40e380d11a1a2eac85b40e7805202a41e881a901de038c0e380d10cc619947e980e70d2e3f2c0e58033022e0ab430285db052a3e3c5d58d80852b0a5435584a11af91a5e68684a11a090f4607780e30052071c06886630cca128c2538d0d1b0e072c2ed8033055a3582073c0a901de03440738bab0d2d039e01481a91fa603bc07181c701a2198c33280e71f96072c0198117055a0a5407e912d0bb634a2073c48901de038c01481c70cc6199467d8d0b216e024c66982ad195a088c07a8d3c815303bc07480e30052034433280e707a206a435a82ef0e0602a235ac02901ce0f440d48fd30d690f4607780e901c600a40e380d11962129c1e885db1af91ad6080848901de038c06880630cc619940548fcb039600cc08b82ad052a10f47c790ab1a9233b4048835720610a562448029038e018c14a809101a61adc3d486c70bb635344748cf0852b122407780e300c60a546a08ce501260d5c0699035213d02a6080848901de038c01481c700c6198c3328d051f1e42dc68582c519a60aa40498cf9195a0abc069804108c241d405440e78e923f2c07380e90cca038c06881cb006603bc35a40e78cca03bc33180e301a2072c01982ad022e3f2c01481c711d6129c073820119e2176c67240e785de00a40e380e70eae174c84c48e986ae05ca073c101091203bc071806301ce353414a88e919e123ae7e5866501de198c07180d1039600cc156811702021a0401481a905de018c6b18d5519ea23a6048822b06ae40ba3abc5d31a811d2601481c70eae435c3a4475780520bbc0808489038e33ec2e987470e9342dc25387388e8f00a40318cd320da32b239ec0290e731a0468847039f961aee0e580330d6b18b4311836904e11a6604b8ff30396009c092869901e11aae07e81011a551a6608581ee87ab402434e422d8052034433186651a02356404b822c87a300a406886630cca34141168d5a852b00a406886630cca342c6af822da0a2072a0d4c201040a33d47e58d1081cf018c04986991a6900a67db822d0352040407a80fd0192031406380f30052023c06880630cca0bd41eb83bb1a5634a46578347012a334c07380f11a32128469183d50e921ea436386ed0d56345c1ae90cf19bd08b60d480ff01fa346c13d83d101a200a40d480ff01ea040411680f30cc61ad465c80951fba35cc2ed88eb0d76128414a46bb9a8a198c6b885d318a11ad601483d1070219943318ccc87a306a407f80fd1a3606a407a80fd07a10a5618280f0845b198c3328d6b1aea08b414a468d8cc6412a33fc609060106a60d48fb68057124424482f30812124c24c802b175641aa015cd8d1b0e00ac2c646059ac212846ad4603a18a087a1eac3cf226108b61c08ccc835309ec068862d0c4619940d482f507760dac116829185220bd424e849b092e41fc5d5906b209e362a148c489095a123459f8702845b06a417a80d101ce00a4331829107aa08b46a88113175603c46a6809911da176c6a0422d87aa0a440d4866505ea034407386230c5a0eec1b580290c0607cc1168d2b0b2214a40898d2301e2174c47446038e7206a21eac29103520344014866d0cd2198c2568b3f0b5a180c1ea8d168c0708b434642918c060a440f9822d094634aa148c6030352023c14886051aa212846a4460581a20bd433283bb068e)))) (q (q (q (ReplayFast.packedGroup 6 0x18c08181f305ba02441f08f0300b2320c1578c8b039a02e40868f1f21d2323634e86a30d4a1d1436f8709043e12c41804c8b8206322610c8c878dba321684d90e899070b7404882ff0d121c1c00387c0990307cc0e7803f0e9531fe23980bc983b089c0208bc1852634dc87f4bbf9c86074415a82dd01221ef40038688976317b416a40a5808e089c05290bf05251ba63748ee0975f0abc5d5d0b3173302f42b981e88dd3040c37483e181220ac41f04b4f9fce43fa1f0c2270d110f7e1f083df0c690b3e02c82cf08f602f259fd0ff1fce1d1a475c609092212ea474c22706720a4c12786e50df11f4e3d387810b391f2e16f80f9008e0aec3de436d86da0a4a3e3d0a103591f167ec86a521fd1efe0c5865b06cd1cae39582968d2f040c0f98697055e42cc0e6828305be3c1411287be8d2f0b7c17f870721421a5c131436d8df24284131436586ca18a41b647c3a0be1032395c6fb0e560eba3e0d09b21fd01f6031807c8f7f040c7ff423380c608ca344c2dd0d111ac617386b08f7b023481f47bb80ce3202118c06704611ee603490688c370b9c30d47b7820212e23d8c069214d1ea624a90568f4b19947c9417383ea05ca073c07101cd1e8e0fa91408f3b0234803479785ca41ea03dc06300f5173631d85cc836f023c0db426380ce098a149c091052506e604781b8837b023c0de440f80d2103a206c0690819029604680a4888f024c223440b80d2102a209c0690825104603484108377023c0dd426780ce099a135c06704d50996033826484d3019c134417b80ca05ea0bac06502e905e60328178888b024c22240a7811a029a19ec63f067913d631e84f489e718f427944f18c7a13c214bc091052d112e049844a89df18f427745cf8c76173a2e4c63b0b91172e31d85ca8f2b1ec43d147698f621da23c4c7b10f111e0e3df87a48e9b1efc3a6468f8f521a3a3b6c7a90ed91c563d487148dcb1ea437246c38f521b0a3a2c7b722311a1e3db86868e631edc3a247258e621c92387c7310e1d1c0639887008daf1cc436b47818f061e023bbc7830eed1d8e3c187628ea71e0c3a946d58f061b521ecc79d07b11e463ce87948f1f1e743c847518f3a1d423c5c79d0f151a4e3e586928eb71f2c3c7472f8e5e1d6a38bc7970e2d1b7e3cb86de8d171ee434547378f721cda371c7b90dc5199e3e386668f4f1f1433347a58f7a199a3cfc7bb0ccd1de63e186668eaf1f0433346178f4e185a399c7a50c2d1a4e3cf861687b31ccc1ec40198d260062347c68f00311a2e34580188d0f1a1c00c474b81fa01d603180748e930e040fe82e7075d06b603381ac8e8f047403290108e7b15c47d346cf83e61b3a39cc0991f351cb604c8f9c88ab026c22a40c1812a030205ec0950179116604d84588bc7198c2f1427180de09c2156c09905590a9604c82a4854f026415342a981320aa2394c0991ed10aae04c82aa872b19941ca44ff8c8213fa2f3c6630bcd06260368188831f01b40c7419180da064205dc095017502e604a80b8817f025405f418d80da06320c5c06d0315141632085048a03190428044fd8c8213f2281c6410a05179633185e48bd3198c2f445e18cc617821a1c64306850d163218344872f19941cb43938cca0e4a381c0971eb9071604b81c48393025c0e446ff8c863e0a37ec06f1eb11bde0148ca08de300a464746ed80523242374c2831e051b4e16e80910d111b260f986c88283050426b8f6a80eb435403a46cf811e046c0e781b68467166c11946cd8b8200e2364c0ff039e435484546c78f3a1bfa362c0ff0d83018c66346bb86f6086235cc0ff21151ade08b81230c361ad635a81d1039e383235ace3b03aa3982358c09107020a5c37e87790d62186c00280a48d67040c17f402b869e00aa30dc09103fa0e0430d81b686f7024436f86db0f2e1ee437d86cf06f51aae81d86f68d3307f433590c504311a5e112868d85063c12336c09102121b7437c82190526073415790728cd707f40338357219d01f607f807c883301c420c461b852e181686186d28b471de4396445b81fe3fa2015c2eb00ce07f4015911488af19cc1e043d783f60f461a98fe8861315f454d42c58e5e1d2a14ac7b70d9905ce08c81728523048c29941cba0060a5a0e3c0670b45034e35c80d28353019c87041778aaa16c2073c113094203c2068c1130153128c078402b8c361ca2014c66501a202a401580e705f60eec1a3835d00523edc8468177094e1812014c0a901ce034433282fb07760d7486b802881cf039c7db4029805600a40e390af0bb642c20bbc665012e03440e581171fe607347e5802b02ee431c1018d2e82ef337c0fc8cf481cf00ac06780c5019a02a401480d10c5a188c33282f5052a0eec1b58fcb19f633dc0fc8d11209e341407385d30e8d00ae7db80a9052205dc16280d10cca0bec1dd835d068e435c04d802b1fe6072c0d481cd022e0c22015c0d1052202a40bb82c505f619941dd835d068e435c3318f8f0052018c682902519fe33740158c1d00c6410a0bbc0a901a203f408083d702ed0b161488fb7052b026c054802901a2018c31686230cca0bd41dd834706d63f2c67d807d0d3a1edc37482ed0fa50a460548029038e0344332829121ae0bec1dd834706ba0b1469f8295012e3fcc0e581cd022e176c1e842c581520a44068866505f6) (ReplayFast.packedGroup 6 0x3b82167c055021606ac6ec8eb91a9a3c3c6a58ee101fa1aec3628f130d920104021803f1e063c64732907d03cb0b3c0f284d68d9307cc3a546c78ade19ea362c6b90d3a43fc00280070c351ae61c082e7052a1bd435c8013052d1aee08581cd039e399402b830701711ae61c081fd036d1a5e37c909b00f51a36173838107b11a261da80f08bf30bd410880d08b173c7c2cd8f2089af0ef433d44b182ce05bc0938f8c88e7151c26f8240884b166c25c43d983e61aea180c3cb08150116022830083570a1402ac0551d7e3c9478881ab1bc20f6477443f38d3a43a21ecc0fd03e6023c172806721d21a741ec874487c3048c0c843d98922126c79e84231e7506ae02a8ee91e4a06ac08283d883573afc774828303e63c44115808f05ca019c7838433086e10e42158f371e7a3cfc79d804f0b3612441e590d90e8a41e434586d9052e06ac10d43d9886e3cf2180c2b711d105060258339027d015637480551d7a0efc77281f30282377c1808e49069700f40e8874a8603019c16f808f020607cc1eb8e950d92399c1ec8f2f06020d2a1ecc12304663cc40ca90dd1e66123c875434b820604341a581cd04321d2c37080430e123ca417f847311d50d2e08680b901760abc23982ff1e521c1c02187c082833b9475e814103a21f2c3464143999a0e120a0c1410d2e39220a0c2df07b2335474a81f30206023c6ae8067074e0d1c1a581410326399c08d81cf04321b7436d86e12142402c38486cf05fe0e741c287210d8e0b040258142828308340f9808f0312048c73381cf04321b640a0874487b307cc08186cb20421c2436c82ff04320abc0e681d1216639221aac017081909461b083590c69050e1a583550dc63f8c033822506720944132868b028616d41f985d309ae0f643994301811e019c01d805700b2016c87f8e671e0a3ca434f811b044a0ce47f186e30d16050c1f98250842b0d4c3a38feb04d105062488f2f084a126c79640558dd208ac02a82b501f21b4a02ac6e900aa38bc1158091077e050408183e10d123adc1578059060207c406781f503f23a0c76984b11b7617e42c5810d1d9e1ae40e682150182117487491250971162e6848d0b017202f40e686b91d9e128c2c546b982461ae40ca8ed10b36321c11046b9831243741a38ed1035a166c37786df044117e618081f10456040c0488689055e0f8475b82df1cba1ae434e900d0dea06b414b834706f21e6c02c8b98896301b41f08eb700b2024434482af021202f45d7819319821304263858c8603040c1f08eb700b208ac0488689055e17e46dd83011cba337c0868c8d1d9d0c0608182df00ce00fc35c874b0d3a1a8c35281cd0e8a1b7c38480b9043e0c0408684b11d9d17e6115810301221a2415782df00ce42cc33681cd2142400466b821882833ac402ac6e9077e05043628103012207cc16f806700aa3664874869d0d4a40342fc874480ab32bc106822b020632b40f9805519b2073435a819319b51b160a086e9077e320c65581f3020608ac0488cbb0d120abc66f80db01b21b12646cc8d21d11b1608190e904560b7c3624cdf80ae040c66ec0b9039a322265fc59b21d2427410d4c8d8206024416f8067191932ee65d81f3020608ac04882df00ce1b243448e63055e016465f810d1cde32346654cbf817202f40e690010e9632fc02184731cd532ae08183e11baa016411580910d120abc0f98c8b1b5a083466c81cd039e02e46ce810d1be2336c0ca8df30b36087c3048caa99b7048c0c48165068e0cb4658ccb10359336608182df00ce400410c8cd90db9320e0a086e9190607cc081822b05be019c800866d043233668508cd78dc217e683b87090bf1162e23b858a9907050437481cd21660abc6414cd586a61d1a052c2b70149334e189838499a3119405346e99d721ba47874ccf9f0a006223ac10d03ca11d405d4ccda1221e7a665c0f321d1331e289817a998302e40f280bd012a330423e8cc58ce20f1a660c3fb08023304662816a9983052c12a80389907040c641458b8b16163265fc4911cdd32ae16e86e10e120c025e0c3db083123ae15780bc82831ba411582dd195603fc0a08e3b056a00f45e041b18a5210620a0ccab01fe1ba411582dd077e05046458e8d041a06c406d90e90d8b1a7480686f504c60a5c1a38379077506c66458e8d024603fc65f8cbb1db201646458e8d0d8a0abc05e845d041a03fc115806705ba02440c888eb1df611cc779804321fe1a74352909b201a1bd43849077052e17e483381ff03623bfc343852907963bda2fcc5f9060123ae07f90e90d4e1cbc4754cbf868e32fc0d646058a0e1062159c1b70c0a0a5a0a0ccab19763b6402c8d250dd208ac03382dd01220efc730811b0d7200fc34e869f201a1bd43438fe304c641dc14982970b7e0d1c32b82af05660e0c660814097332e6405c4cc580660972660c379039a3f0405c4cbf9fb21a9487448eb81fe23aa362c22b05ba1b141494cbb81fe0b741588c1c9957372c6558107086e3bea65cc477017932de6458ea6996b17b41694cb3841a048c0c44cb18dde1c5c1b94caf99163882656c09107c21a2415a8e3e99570f841418ed89943322c7464baf80a204240488baf0d1132462f5867a991f3df42e64c8b86a606b47f58746990708ac3694bbf8ede15e42af46e99dc2040c3748dd9177e)) (q (ReplayFast.packedGroup 6 0x15cc7cf80f1012a07aa1f2c05b01750f667f88ec487a7086c206438380ca144c3d48f8702f50b9e17083ae859b03fc87f42b38ada07ba10dc3d521fd072e2f7848483770d447ed41ab8aaa030e2d786730b5101d610083571fb501562e186cc80970f9c1f28634808b02441738381039500ae01580450356377c07e8ee4808f0d5c3358feb04c50116015804501fa3ac4015804501ea03f471d802b008a040407e802901e60154023805700ea349c0258efa80eb00ac02280fd00ea08ac06386bb1dd9011e015804500ea015402382f5012a040407e822b0186031c07980671cc23bec08d803f194208340738ef70ba641dc3cb86eb055e1a2c1e58ef300b631fa090c04100f5011e015804501fa01d411580c71dda39841c0803f0d2e0a5a022c055043600ac03a805503760114090804700a60f4c10681230326062413f83591f1a05940b581e58ae207aa090c0450242327c37b805701e6372c0828df1009711d402584d68243015c11580c701e6048410681230326062c13f8189068e0d640d68f8d0dd605ac83c84df0a8e0a4c12088ea824303cc02b8ca1020a32dc23a804b077a322c6788cef0cf5012e1668cb8808b048402280479b3203dc6e540458456030c06280c700ce1ad40f2811b05660e0c1be827f008a03dc65e8e3f0096011c35f8295201a1a1c0dc81ad20ee136c32b85bf1ed5011671d80451db10f4e65780f71941048617a822b01920314063809507b232746ce811b0242372c159810507060df46f88c8b1b5a01b410685f901ce37d46f485d320ee1bac379900b0e8606e42c085590cfa104c1e98f6a87b303cc1838051175506ee02a8075045600ac06382850375079673080f71c1906ee35d8de2824336740e78dca805700ac02a8075024206ec75e81e51c923b941ebc1f30695079617a8ebd012a042c77290e903e6023c033869d2136408466a8e9505721224176906683770484015807500aa3c9c175834f03520a0478241a9844a1abc7f2826282830c6c7c64121805606ac6ef404782360502015c07500aa011c0158121035238bc01e8d07074e0b9411590ff0d3a403437a81ad052e0a4c1ce8315199a0e1a0d4c10b0242342401481a903761a7435790ff1d6e010c01f907d1d8e079472e41bb8216025417a82e5201a06b483b83531d623a0c0fc82b91da612a42e98ec88353042c04a82f507e60b940488067201a1d140d6848906a60ae47414121837607cc0f882f505ca08ac0908e3b007a06a21b6c4a9083104860dd810b012a07fc0f980cf05ea0b940908eff057212a477b85d30f7241da0ddc1bb06d906a6360829706f243fc34e900d03510db611582e50d820a5c1bc82f521d21a7480681ad068e0db410683ba86f71c3419e436d85ca32bc1a5836c83770bd404a810b05ca019c04890e90d3a1d1424482b904561bd414982af0d461b7c810836d06f632040dd437b8216015c80a80b886db0f5c74642b980da0834078402b808e00ac02a807505723b04717803d21fe1a7480686da85733b0415c81f71d610ae67608eb102160b94115834f035a1bac3778fd920f21b7c3528293043243fc15781cd007602e2015c04700ea0b94048806700aa00ac08581130d920ae47258eed1e8a00f40e88c8b190232fc87f8e991cd23d1c34e8123032a43743a2848f1e910c0e01e846521fe434405342cf8d4e1cbc25f42cb841e0622015c6c900aa01d40158046814b17ac2f3402b814a00ac725834b1dd9029617282b91dda32047348057014a337215cc2e504560e043608296814b0abc1658c1d1e11011e03a8055008e029410dc2851b75029617a80a501b2043c0858d991b9607440f9821a814b0a146e58c8b1b5a083403682f5014a36640e881f3041a086e17283d904320de436e90a10353344c0d640a583e60b94115809100ce02540d480f1014a0c0a0ddccd51cad06a6172809100ce3fea090c1f303f63a32052c2af091242b2023c07505ca08ac048806700aa011c087810b022636ec6f18dcb1b321b246f8838103a20dec15982970d72086c00290790d52436425780a6808f01d402a80a51d8236ec75881f7035238bc0908e83008e0d3c10c87c70db9011e11581cd03ae39740298123032609fc0b28eb7065a0d3c02382b7049e0dcc38b86e682430d5c0d48e2f02420b9411582b706d906a675881f705ca08ac1a787c70cd9048613f8eb6814b01d4172822b0122019c02a81a90d920b3c0528c9d1bc6372c1c0861b0d620dec14b81210572086c37d9079202e43643cf8bbf0375029617280a50d8a0b94052827f0d1a3b62167c09d05ca08ac0e681d10d6a372c776805307020a5c37c90370dca19ac74686b7032609fc0b28ed9065a011c15b824e835301d4172822b0122019c16786c90356378c6e5838103520dec14b8dad04361bec83c8593202e43640dd85791bea3e2424d8de88d8b09fc78442cf80aa01d4172822b0122019c16786c90d8a378c6cc8381012a0a5c37c9079206e436433584891b5a01b4078820f093a37d2362c2e504561b4c36246db869e06b2369c1cd060e42ca167c1cd059e01d2364c1fd03e63bb2181c1cd216602e46e58057039e3672167c05505ca08ac18182cf0d8b392c35dc38103fa0d3c39542cfa16600ac6f140759d7206ac6ec82cf1c863b840f986bb01ea00f403a46bb83a2) (ReplayFast.packedGroup 6 0x18e401288430f3a2214333879f0dae1dbc44581af219a222426f88d50fca137c04a80970a9238c4051824110fd235629c87e5048221fc05181df026a06723cec59310220e7431c86670f061c943d6879d19fe34740d790b88f3b0094408879d0c720e743cf8f5f0cce1c9418a83a9070e06bc46a87f499ff193433048d599fe27d446a4cff8b26038c06f809b013215242c68e6d0bd11e7631c839d0cce1c940e6879d0e3e42e23cec39d062a0a3c0a1879d0715229e0d788bc9097115c05182fd057d21262a984fe90872044453854106f920fe1ce86390f4d204641f864d1092210c67f88111a16212c1cf8d1f8a821a3268dc7ad0cc1342e07080df0d0a342a67fc095012e0dc43ee883b02a6079a424c83f004a1f7467f8095012e2124408815503d921261cf86390cce21240d7839f062a038c06f80970e4a0e1c6888d1b0aa2152442588470b1215dc1a88e869a37025c1a88e849a2314e4683c089034133fe42486390ae2204467ec39f199b06bc3338725217123f6263848291db15a42a286f6914f1934324889490db20740d788b090c30a3c1c5475d8b6e172a1a0c0e101be0eec1a0471f8eba20d20eac39d0c7221b44308d0710d506ce26a84f0832713c426a888a804b038406f88a7004a06cc47683bb005a037c0c480950132025c41c889d073e0c5447e8ebb1c560e1c38f8fa103aa04d40c983bf1d5a36e407b803d21fe0c1c35188530e2e0adc19e837691fb06bc47948ed914e06cc43a438b8132025c1c58cfd199922a6183845690eb0ea444e485d8ef21e2c2e4479d835e0ea44454143873a050a0d9c1b301be03841dd83d88ebb06bc47643d98ce60f0a0ebc281068906ce01680df031206cc2a6819083ab02540eb8cff1cbe075471b41d7812a025c0eb8eac86fb0e7434641b38366037c01686fb031106ce06f80e1077606ca1a5c725070d06ce1e186710366026c04c868511fa17942f988f8836700b406f8189032604d401288a706fa056c0d98817110a222c0d784d50a8213c43ae876f03a315ec2b041b38b26025404b81b31a3a0ea44148ec31de2074472641b3875202541ec81b3035e20942a08ef11c9a0d2c6f343d98b26038c06f80971d863ab42cb858d07b10df62c980df004a229c071837d10ae21ac40a81af0b1a0ea42bd83d886fb037c0168191004a00740b684df09fa04d4453837d06e2222a1bec63906e20df21f3c03d21fe43443ce437d86260e6c04a8099102e06bc200887f0f4e1d5c36a8fa103be0cf4051824905ae20fa012cd1b1a2218e401680df031222a40c88f7b114e038c0708025012a025c1f38d1303ce04d40a9837d110a215c446888b09aa0e6c2a086ba86fb18e404d8099062a19341b8886110ba21b443584d50a8213c43ae87630d260df42d985e710e90df604d8099012e11047988ed106fa1e9a68ec8bd0a82239268dc095012e346633c81ea9a2f22142a0888c9a27025404b856d03d53446453802d01be06240c88f7b0136025404c809703ce07ac0a986790ce62274468887b062a18f41cd83c3078e0e9c1838853028617944894d0d812a025c0f348a9812a025c0ca81e6914f343404d80990ce222a42f285f3114d343606f80e11a170eec1e14d09860e0f1a683c54109aa1aee35d87569a0b1f2c277468d8c721a32680c3ef1efd075e72d81d71c5533fe0e781d11c0d33ee02d80bc82870a3c0a142438486091431a4cf98c6a09141cc4cf781b2133a67ac497079e174c20944118ba61042679c2eb040a419a0abc157068933c66788f530b323bf2678c5950b363bfa677c10b058e02f2676c23705491f263e487aa99d7105401c4ce180da3382674c5b70b99339e66b80f1012e0e62672c46108be382210dc21b0815338e2f485eb08a93386038852e99bf00f423080a699bb01740b54cdb83f604740db4cd98f021e9a66bc09905f203c2660c5eb0bc532fe08c811d1bf532f60978fba8e37019438d4cbb861617bc05782d48d570b7417f86ab21950a4e16e822705620a4a65cc2070256064265bc3910e5932be1d38289072532b61d88323072532ae7b08682994315cc05b81ee993f0bd41dd4c9d993a0f1a5ccc569173132762fc85b0992f0d447484c8d8b6a172a645c4d30a7613c2640c4d31901321e3c385ca99071e043e84c818a7627d427887610f9d31fe0a98342983b056c1a14bbf8ad215e20b7c56909f905a60b7801f02d12ebe26385b0975704342674b998b6216ac1e385f9078523ae34d860a91d3043405e47cb8ec61e9a3e3c7ad0d711ea62bd859e8f371a142d84797863a0e623a0c75f0f0e172430884ee8e670c741a1472b8cb60da2390c4df0a011bee04481a28def137c27f46ef8a9e13f2374c65b030a0da2373c29f07311b1636284f08dcb1a141e146e18a9a14c236dc65b030a152429846d38af6158a366c77f0f5e1982364c6470d8b1d8c3da86608d83135435fc7730d771d8427846b98c8e198235bc6d70ccd1ad612b86fe8d63095c0a0467b8c3219ea354c15509fd1a9614f85e28d2f1e7c189909107151a367e286608d0f0c741c9467d86260e2a336c237054d19ae049808d0b5d186e04980910b5116fe18383c08b5f12cc23345a98b6e17722bcc6850cf5156626a856489b70be41c88c96895f019c3a090611fb2419c007826488eb024c24b874487cf))) (q (q (ReplayFast.packedGroup 6 0x16962d2858890fb080c43ac51302e91b46100883e8d871b0c368486d844a098a435c22b0f75218617290768e7f1cfc8308f8520ce00340ba48578c5e1894299484b8b6a172241fc2eb089120e62f780b7090d11161e78444906b09342e743d3802e001c1e9482f89a613ba414c0e901ca1632412c07100da01ac6fb8db10a1e37ba40ec26b1fd605ea40dc07100de01b475283531e392056037806d06360daa03bc6a30e7e01da173c1f705cd1ee63dc826490230894405c2ed04c91ffe0b581650ae213f23e0c7c10eb106f62ad81bc8fd307ec08e817a8fcb13941f5c3eb0c691f56172826a8ea307ac15981251f751c7e4ac8927027a262a345c6490cc117d626f855d8cb618d22acc5b70b9113ae2b685ac896f172c30884f0892b184427585cc87170e941c544438cf210fe0f581e900ae02f21c5c0a30ef21d44234434b8cb614b21a0c57b0abd0c662f780b705a9050e04a8099060e095c168402b804a00ac43e8841115a18e4326837110b61f9c68886610f5a050c686881b074a1a320a1c153103604e61d2878281171d9428a402b8056344c09c808b10a620e40a1856b122e207418bc5f312250a362b5881c8287009407080df012a025c45b80a3051a23ca015c08b02720c54015814311e6214c04a8097062e20e42b881ed02aa202a18bc8b7004a038406f8095012e028c146c1af1c2a0d441dd8e2a8287026c04a856f0286244c2f584010909050e2b788f310a60e7404a8097051e0e2c0a181af0c7e20e443d816103d9050e43a81428057022c429839d02720c54468863d00560a3418b828b12250c5e04d80990bd6179c2d98f6b0cae2442146c4d511e50a2e31e81d5862a1ffa015c0e301aa133c012808b0272214c480828b122e22dc468863d01360254018801d0132025c259828d0056242420383f503a90a3618a828c851722dc4688031003a245c259840705150a36147814306a23a5a145c28b07ea2422145c0950132394479582b5056e3ce41398f0a83ab064c1a98f1a834f16d431d8f6a8327064c711845f1c39064e23084631d4505ce74f83531e2d04ee21984fc8273022c44e40a199b2167a04fc7cb1915022e0128811032607540d38817111a0a2c44588850faa0e7431c80950116026404b81af09aa199c3cf86d70ede15642b0809f10fe028c21f8e291c2a077c0ee828d027604e46678172813f12540d787d5073a02540458099012e15ac44c881d112e0a3c2218e291cf60e2c04f80a104060c6418b868b0bea4362145c88b073a18e433386d70516215c1a0839d0c721d5c3c48891191a22521a0c1af073a09247c68345061e04d41c582b703bd0a2e31c839d0cce1c3c18987e50aa2067409a8891049a0cf20d3c025068220440c981d5034e190425b834b05162efc472428b862a0e7431c8095012e06bc333838b0e4a0a2c1c382b5056e0d3c1a88e791cee09cc73e434b9022064c01281d5034e12dc31c83710aba2394435834b0fe915763388315073a025404b81af0cce0e2c392828b070e0adc1d3834f06a20f0473c82731ced12de012882b06e220543eb834b8aa2056c0ce41a7902220a44088193004a07541a5855d013602640d388f9096e22cc2f585e4896f230447a80e1012a00c400e802f08ba028c1fa84071c3a0d4c1388e40834f20440c9802503aa0d2c2ae839d0c72025404b81a71196207445780a30cce1c94453828a834f20440c9802503aa0d2c2ae839d0c72025404b81a7096e22d405186670e4a1c7c14544b78c9a18e43c187ad0cc21a1429c8bae834f20440c9802503aa0d2c2ae864d073a18e440e87830f5a069c33085391a0e1fa20d3c639073a199c3928031003a20742038025012a025c051828b035e069a145c3151c2a0d441c341a781460e7431c87830f5a1e9c3a9809b0132009404a808b012e23bc47383f519fe391c70e84691c9e38b429e828b023a122c25b81a70e35207604d8095105d157604d8095105620942ae881d105220d4417c5eb11f920a618a86390fff0ea40a1455d873a18e43ab87890f4e1d8c41783f506e220547bf85c9049218441a2813509e50d2e18a80251022064c0ea86390136026441f856b06960a3c2ae8829103a11043ff8e948abb0c5431c828f073a050c333838b074e1c04425886c869720440c9802503aa20fc2b58679062a19341ce86390696026c04c8825105220d426a886086970c541ce8639012a025c2ae88b50e3e028c70a866706a20d2a2aec64d0c72038404d8095013200bc04b85e70b6609c401588b101461d5c7b588890f12157445e88e711ab0fd42e448b1915e3dac26a88b0911338541a98e26907f19e418a864d073a18e404d80991056230447284d5035e20fc47c88618bce16cc7b5483f862a0e7443047ff86a2050a0eacd13111a210c0ea8d130fed1e763b184ee83cb13c43b186168327204404a80970f3a1ffc0f288110f3a00940c987ff107e0dc440a815b111214e4044819e907f1f5c04a80970ae207b40b083710fc11ffe0c988d50b2607543f68541107e1d8c04a80970ffe07b409a8d0a8fff15cc3f487f509aa1ffc1fa84ee9a1713c426a87f491ab064c4128541111319341be41d5812a025c0f3813502a60dc40ea41938b260e7431c8095012e205c4218d17110a1e9c3b181e7026a064a421c095012e07923cec811073a) (ReplayFast.packedGroup 6 0x17cc62d4f39995a0ec439c8e410cb63b2260acc150be6305a588c37116213cde5bf837116593ca63e887ac9e233c447994b778c762ddc2db8ac918b20e8478d4b7796ee0e8473e8f3714d92dde3ab87a71e521ddc8668b769e6f3ca43b94f338cc23d9c3ae4f318a7a265a3cec4410f393cbe26c8e519ca21582796cb1b07422a9a742c0331d093cae059887e9bc313446f04f29862219643ca4f27834a07a2792cb2107422aaa790c30907423aea78fc2491f19307e2bd857d183d3c6e7b690cc861315ec1844f198af615f44ca4cf98cca33e47164f179efa1562789c4011cc9394672885149a0713046814f1184921bfa787c63b1af93c2e02584189abb18ec6ae4f098a6214cc254858c9e0f1394782c41507d93c0e18e8c7e9dff139431a468f8af6135418e85410d1e1dcc3e781d11f5e06941d388b08d1f1d8434784f09dfb3db477846f98ede1582347c135068506de113868f0df2432a00cc1b7202e0062778c4d50ac134f626a85411a7a074626a81d09dd319343248b5e9dcb27d47d48b70872739ec1c94ed986e21f8a769c1e919720672768c06d00d6067a767c37112653b266b483b10382062c1b24ec78af62c82762c5710a7214140aa8ea312c13b0e326864b15a53b06590857716293afe18e8ebd82c20d0a75dc57d0af62c3275cc3a7077d3ade22087909d47255c74fc53f12a53a5e6a38b409d2b32e40cc4397872a0e5c04c8e7a9d23025c04c83969d0b070c7164e7d955e43345524e7b86520cac01c4e79812e02540f64d559aaa121273bc37112e539ae1b8896c9cd318fc22087910be60e8456548b589be15c445a4e6789be22d2732c57102aa154c2824e6382aa07ba45bc3b1116d398626884fc9c3b0dc45ac47918f3e1dbc3bc87910af61b4c1a081a50c22183c2ee908105123872720c3231c81397e1d88d73995a196c6b944678966028c2334e5d849a3dfa72dcc6b0bee319272bc3b1078539463b487729c9f015c05c4e4d8af64202711c6651c45392e1d0824d1bdd30662bd8c189c933e84723c6130679390e1d089e09c8335cc1c94e3f80ae042c05c4e318b0215ec6154e2f8ade02cc20284869c5b0e641ca82f9054d38ae1d183a113b138a67b386609c4f18546f04e23864617d270ec3a7072d308e2c08c229c2b18c41c94def8eae37867d08789067a37842e64de387de140a6f0c3ef026a140a69dcd3b1f5d377e1da83929b633e5c35c479d8a7e36c23c6c79d0f1937562b98fb09b6315dc7ab87730ed21e541a6c34d0a2936761d087a69b330fd46824d8d826a0cf26c5c6651ee50cce3d38f6b0ec60ccc2784d8989aa34126c3c37114c532be1b88a608fa30fd43a0477589aa16dc323863d1a4a15ec3b987750eee1e543c887d1061e16a46578fae9afb0e846be4d8586663daa6a1c63d1a4a350c7b64d818a822de26bec24d1ab9358e6b1878c8caf0c4432b86929af715045944d7986a21452682c63d1a0935de65683b11ae535d61b88b849ae71ce445b405980b203026b8c37116b935be1b88a5e94d30dc453443eb87d20faa6b6c53d0a82308a6b5c311067935a619183b107290b0605182c09acf016405d4d65821a02ea6b1c76309e91f2e3e584f4905f0fd441740a18afa0282515c53d1455358629e8c269abf0e4c10481c49abb16dc6adcf7d0b95356606e86909aaf19442c090809aab1a4424f84868d9b1b342cf4c198afa30626a8c371170d353631c863b166d352e31c863f10f1352627280389a8f17cc5a14d4595ca0e7c4f64d4389aa15046928d3d9a7a1dca6a0c3691a7f081c09581c49a7b1d8419b84f09a770e9c69bc1a5072921762da885c8d831b046924d35982634ce2fb8c0c9a5f17cc2ff8c669a5717cc2ff8c0e9a5315ec2be8be898a715ec6294d278be617fc59d4d2589aa0d02691c4d5068215047d286b89a3b139c31a4d178b0230923bdc76f0ef5063e0c781a08cfb0e6c33e4d11991a2ed2686c30b05b1342e0b8851499ff292409e8c1699e718e431e8b0a941b0e6c1d18a0c99c731b41b88b7c99b31e0c3e34cd193ee0e7c5764ccf860e0b625dfc23d05ee0ab24c3c7631915245e1b88b60922714fc4c3490187360e8c50543c5874e0f1234bc39b0d2d23f6574839f13e11ef62a0853b16311d462b68750808b07f40224233820208ca07cc0f90f7901de08080768cff041c33f48f980ce33ca1c1c2030705011e175804688b70b7c22d41db873e076a444c5ed111106f60ff81bc8beb19042fa44118936104207dc0fb19a106ee10081ba860703ec18147b185d21ec247ac5690ddd2236105888c91df082c0e248398ae620e246bc39b11ad1ca617b872891cf174c3dc48d7811e024433e48bf8966167245ec3a71f5122e62a785b085833d9416048b786460d9a45ac54709f922ce2a6852e87a70f4c13347c599c6178a01fc353023200fc4598fdb019a03143e28268916700fc3658f851fb21a8c13480c721fd22c618e8394831f063c1f081a28f730f4c3dc48af842216323eac22b0fa9229e02e816c913b0e8c1d28a5c913315a427f489798220fd45f144bf8b3612fa44ac22505d6098a39cc23d0e7108c6175834f0461224607e90fe911b129c2c6488b8bd6170422785e091130a7c169405b80b602e2442c885117e14fc45c48858a8214f446b480b8ba6202a43fc57303dd)) (q (ReplayFast.packedGroup 6 0x14e427f84fd02aa057c1fe8803100a39ea08dc13f03ca1d9c28a8323023514563b380190ae2079409f8323061e18cc31d8b9115920e843298c590af642043b9875706a218443b489c70a2a3cfa3b3c01903ca04fc18e85710c6625741fbc155109100660f2813f06460c742ec80190a82245c583411b8f2229a200cc13f03ca176400c832314d2191c1d0868c803304fc2ec81e50c8e0c74187863b039a0de44398871160e2c8476384d50d721eb43d5875f0ee21e843a08f5f09e207442dc85bb07ee3ebc08d81fd0031185e79486b883cb185c0f2434d869a04fa0f2c1e50ece04fc18e8f7b15551d9e3b5813f063a1d9c2a08af08ecf1dac09f831d061e16dc31d86470be62c8c58484d50f421f1a0f2c1e50c2f04fc3b5834d86463c3c2f9837114d5079609f831d1d76185c191876b0b6e18ec3e788e90be615c41a681e512bd185e09f876b06460c741878c151d7616dc31d87cf0be61d9c2b986168ecf3b0c3b38ad1159e11043ba47678b6e18ec3ce84d50eea1e8422087670f9a26a457946179d860d345848b17034a13540f48617026a261a4d4cd791f511dae4d4876b0bb204fc187863313662abc2398e69151126ce2b88960935304fc18e8e9692c316dc3b9c63b1c951dae2ec85710b6e04fc191830f0c761dac5368aa5155e196426c87950ee639f40f289488ed718ec09f830f063a0c8c2db85d90c661dac2b88e4a8ed715c456e8b190cb22c9426c87950ee643344b081e5834a3e9a09fc13f03ca26a43b58f7b13651dae3b5813f135218ec6138ab30742310c2c08332935304fc697433389b21e9c6ab8777074e34dc2b041e5827e396c0f285d90ed604fc4d48f0f066526a62f98bf283cb17643b5813f03c90cce72f8d8683cb191c2db863b1352079454084d506652a066748aa683cb0cb419783371e5a13540f249a98c8e33a4547476b827e1dac5958c7f13651dae3b5813f132b17cc596476b827e31fc2f989b48ac70fbc730445987fe140a15ec76b0a2904fe5a08995027e0af429f854108b215ec2b18aa1128a3dec54a45638c8e18ec12683a121021d5c3d383a70f121ddc1ca81a50ac218442e5445996820af42a0813f132a3c3c22c85631ef6397c6b745639cbe3b3a22cc57b0a7e18ec5bb8587127639940aa8f1307de1cf41fe8a8108b206942208eb70ac60cec73846158c2a158245ec1351a8d0af609f899516820af42bd88bd0f2226a47bd8aa9152926a63c88944917b15ec3c88aa109b21b0c35c47918c760e8466c42bd827e26545a085f30f220af41b88e5f14d51e462bd85f3057a2a8c26c86c30d162b0a15ec57b0c7609341d086670f22420c38083a7077e176c15e413f968222f409f853f0a8226a458a895d1ef62c1a578c5f316112aae2ff895a91d314fc29c8c151d3e3b142c3857102aa3c4c1fe840303de2bcc22c88e9088233c47a8413f932a2d0445e89a9027e15ec4ae8f7b160e2aa635c86cf89aa1b0e3d687ab0ee23d7c69d8560827f07341bc8b151d82257435c813f0f5a2c1c3b8857102aa3c9c866413f89b21ae43d687b50ebe1dc43a0878109e243341fb859f023604fc36186ce935322f4693434d8af6191c56d8b1709b20d344d489f48f3b2bf457884d90f3926a61a88e50932b18ec4ca8aa91ef62aac49e8d7d13512aae45e899515523dec4aa4aa9932a2d0445e8c3b1552150472f8e1c955322f45a0899518762aa41b88e5f16e92aa64ca8e5f1682191c45e8caf187526565a088bd17d215c461d8aa90a7214fc4ca815506e213fc5b286271aed2aa65548aab18a209342da868b1ece172a657cce9195d2fa65a088bd0c762fa461d8de11e4a33626f0cbe91553191c67485ff155133a61268f3298772c843e7c5ff163d0d363e687cf0f421da41a64c158a7e1ef457e4be98a7e15045f44b778a7e1504545408b81161eaa5a0c8bd0bb233a45a0864109be15c431d857b1d2e2ddc0d28c15049a0e843ab87a70eee389c2b04b778c760e5467c83a70c8a2ddc8404b4199d217642b888bd0c762d046568d690e72069445b86270af63a5c61d87771cfa158412683a10c2218546f74c3b8f4e2dde1d08c14968333a42ec8571117a18ec5a081a51d2e2ddc61d8b71154a16dc1888653049a0e843ab8de11ed52d062bd863b072a0e9c77287cd0f9e1e0c74b83a1159229b455285b709b22d025bbc4d916ed389e3088e269a8f0fbc2824ce99e76316245ecebd0bb222f43478c7f1a8e26a24cac53f1329158e67484410f0a1dbc2b14f578a8e1bda79fcf7b18753c4612a825b0071351e2a086471e2122f663f898f18fe17cc4c845d9917a318c55f8c0b18ea18f42ec830f063a0c8c59b8b890742194c62784d5045e1e422ecc8bd181618f463a8abf18c6313c26a8d47166e0e843cf87570f221dbc2ec81d1168206946b48b889a8f31fc4df4c6d8be631da45ecc6d117a305656485ff15892d0618886530f2922f660a8f3f117a0c8c187863b1d2e0e8412687830cce1e7c3e6870f0ede0cf409a8f0f18b22e442bd81d11f520e9c1e186731e4d22f660a8f3f0c76351c5a08c59074215ec3c1879f0f9a1dbc0e881a51ad20e5445e8b909a8f3c3c6a342bd85fa0af27a4c1351e8f153437d4f458cb63eca636cc6f0be631b279cc31d18fe3a1479c4f3f863a31fc4e3831d18fe3cf62f989c89e77) (q (ReplayFast.packedGroup 6 0x3d3c7918ea90ba61444669874b039a071476a87470d963f6410a8267018e001c59f474b8ca223dc29f806f1e4601b475480711e9e1444669882510aa07d486380050e95215647b853f1e01204e17583ae8fbf194447b806f10f221a429f84d91e46334c42a8859102605543ef485990d2039401381cd038a3b540d78d6910b1221e24d822504351f8e21e85e08d531aa43f18ce919561974432c9bb1a391aa6674886511ee32ac31c87e30c8a189c037806d0a7214fc44287ef0d52209c1d18371110e0d941d390808d5315c43544d1d80de01b41b24cf3849a32321fbc1af2199047e2b883f68233047c08c84f099e30c4c1cd838699d31f8c469486591ee1f8c432857d01d203942c78cab0a7e338e037806d0f9233761d38c5f06ca2152669cc5f1f5e0d4c15e4cab995621e2469c8f70afa15ec4694caf8afa1fba655c7e30c7e23dc037806d190632ac44d8365074e0ec4455839b0c8a4202655c3470cb9320e2be88e0903715f4038806f00da206c7528f1d11360d941ba83a707621c444fa88ab204240343e68747035a1c7433e4c5f80de01b447dc351069e3a4a3f1c06d00d623ec3f18c8310111f8e47d865b18be01b403583710fc6320e2a481a098bf03a407287df0a92163467048fb91f6317c62887de98bf23ec62f865b00da01ac0d08ed898bf23ec62f8ed11011317e036806b004e006c0d0816a91f723ec2a6880891f723ec62f4c7f8af61b3a62fc54d0fbd23ee32d83710a9a1f8a47bc8f70bee23ea628c06d00d60682625cb99053e38525ccc5ed0d4923fe2838885119e14ec47f467f85c619fa22dc35308b5072e05b81ca89d71a1427548958c7e35323e1c06520611cfe3428b988903019439f447f890219e423f47a3869e225210dc5d30f86202a03bc0771f0a1e8c00a80050435311e2ce8c830d05310e31d878298770c841a14c2f873e1e0a613c5510b55308604481850a9a067a3e4c7c90d7130562bd8fa8815702ac6864c07812a026c2424a8193522a025fbc17d06d504ce313862902652fd673d8039028a070c2738b6497db042405e4beb9d2a079a5f4c6310c4a0da25d7c26d048d2e160c181a096eb07bc0f5812519b92dce1938fba933b38c44ce8c4696e300e40e1839689cb13941f64b6582fe04ca5a0c0971f76039401c4b338cb63bfa595c09701320e62592c58d111a2c861088394963b0bc41544b1585e20a9207dc2070315012602480fa855708dc1554b11840e04ac0c44b0784123eea579cfbb04120f0a578c3a1073629ca561c39b19a52abe17c82ac87d30fa422a4aab8c660d0a554c36b06ce08340c549618d063ea44b044c381b2130a550c63f19e52a467d6831b0f7d157618d855c8f7f1efc1b24a818cb63472534c14b0071299618f8321007126ee32386b9074e32aa4d4c325135126ce10781a08a43148428b863493530c9c01c49a383c6068a4cec57d18412576694895c932f15c47ad8039029a13fa4cac18506c9263e0a98344930f18cc1b346978c7e1a5a4b7c541168d25863278b8e92bb2fac2c08bf6922f3c644d18581132d23a609381290c69132e32384ca90e70c9c1b341cb8ae6072a344c3b30d1121c62b6857890930e8472e4805931e14f44ce468b805a1a2a336c66d0d0d0b2e29982cb0a59200e65c81e88f9f15b420084c7048213843e7867108fa39cc06147cf8ada16c23e3cac5049a2cf23cec47d01791dce2b685aa8ed31a1472b46f99e223e32347c54b175d1a2e00e816b1cf11766565824d168506d6342856d0369145637c879e899719443298b70898703742c843339fc232320bbc4c702ed0c3e26a84d917e908be26584c301e107961b88b26823715c427f40198032046c62f85ff18b9046e00c811b18ea08bc59981e5064635d20f2c019023607941878c2f1ef626ea187c01902362aec1178b330742312c63a86390aee0cca117cebf03cb006408d822f03ca397c5c241e58032046c63a81e5180d08be00c811b18ea301c31c8abb185e15f4117832318961a3c28a8b32845f006408d8c75180e2e140f2cc4b0d1e0dc4599411b8d1608bc7bd81e506460c7408d80190ed508be0f28323063a0c3c08d80190c8e18e43b385d909aa08ba345c1e506460c7408d80190ed215c431c87670eea1dac0aa868b03d21e740d28f1a8ed300640f2811b06460c743238767061e18e42ec877509a608be3458ad70f3a08bc6a1468b86e21da20f2c68b076235cc3458cad0e72079474288b70c4e15c41fb8ec88d171dcc0f2811b00321a2c7bd876a8d171dcc0f2811b003215c431c87670eea15dc199879d0d1605542a98ed28f3b29941d08ad68eeb2c445b447739d7a07921a6c53f133107960f28e5f023600641a687730a8217623b9c7670af62aa42ec476b92de1a2e1b889588bb335c458141e5823600640f285d91e7230646b481a50c721dac3b487730f060ccc3d6868b18591dce1d08d3d15211dae2ff8c488bb3006408d834d183218e43b385d90ed317cc59a476796e60dc458e45d986e229945b4851587420cca1a6c019023631fc4d2868f131507966b6813f8a7e2fb208dcc6d003304fc18e83230032046c6718b2a823707941a68019027e0c745978633023615c455b830f12c1079600c813f063a265208dc5d9003204fc191831d0be63cda00cc13f0c66079400c85710236) (ReplayFast.packedGroup 6 0x40843a382b11c0d1d1e10682090e8e37e2158c0ff05c2331c1d782af05623bfa780c27910493bfe70183790e513b967c286a321d13b6613b8dfe9da7123c1164ecf84f60efa3a3c7471bf53b263408e129d8f08340c84d878202361a762c27b1c093b0e1e7840c9d8309e41df44298852382a75fc4291c213af6100806506ae207483390932142004c135481d801a003c40e4eb785f619fc7004ea585b60bcc17a8e011c0e08ac1ab87e984d63fac3f44e9f83ea07dc6fc835d1c0d3a5e16e8e958562331a749c2110b211aa61e88e00821f01ac08780f085670acc3544e878226383c6fe80f301ba03647048ce50e321a9c39784b90b2616642c48e129d0b12fc0c288f1092e3832357c8f11c1912fe24d8e0a884b01bc6548ca70d5e43fc6ff803b046a010c01c83df1c11065e08280690916024c1428e051cfa10943ac906703f207d40f98e131bf237ec0958609097e38440cb90dc90db0d7470044259cfa41843a58507214210940fb81f503e6381c6fc8dfb19720d1c1ae8e0110da0a0c6ff44259cfa01a4049848b020a1d143aa8439020a122c7088e85084939f616f8e7c9d0b10cc6724e7f8026098a73ec27d1c0139ce21c8e109ce3040487f486b812221aa737c4371c1d19fe73487070cfd39a62e9849b20c242842068e61802e202a72fc2ed11cd11262248df89cbb07d40f98df91bf621fc35441079c0a0b8c08388e71c02182413b8dff0082440c87f4e5b8ba60f2c2074925924624942a0892e8a4f153468345238a82297a11fc5230a4e08fa72cc5b50ba9394607e821890cb21944a4472b93521caa725c65b0a6138a649c8919027a24c2713c57308f9119613983be88bf117c73784631c1d117e232845f1c191f0608087c1113537760fa850f02f112fe24684be87cf03d41f34dd180ae05b247dc05f02d9226e22f889a808f089402340158e36120400a840a82e723ec0b948c184163fc242dcad514c609345bc46bf89aa1afc2af483b82c2230235bc6b710b60e7441d48d9827a13ca460c5711cf122ee45d853d0a82236245dc8bb0a7e23022d0c4b30b412106269853d09e11ade1cd83a11081076e35b81da9b2f038406f83bb0b7d2ec604a80991761050e3cb81430055364e04d80950132025c6898d1903d619cc1e383070056179400c42bb8f2e00aa15ac2bb056a364c1588d96856b0ad415b8dd0921b0c1c015490b921a17cc4854dcf813232b26cac09b013217a22dfc09501323a4401583070b7e19c416a47978132025c3cb42bb9b2a373c15d8ddc9c3b095c4c74e15829205fc2a4819e9bdf38a42ac4de1853e2224085c2d7021602ea6c3c59903f2087a6bec66f078d26164db84b3130935e622685e09aef0dc44b44d75884e14da6b9c4a70bc135be19b8d6e9ae30a7c6564d6f8b6a0ce46ad43d587aa01ea470c1010e31221644288e09aaf15044d84d4d8a8226d26a5c03304e1351e2a08a289a8723a401c4d3d8e82346a540ca8100712c861058b209a7707ec0f98da0998f331c3574bed89be196c0c285328aef192c2bb8f98857b194415e8682907b15c441e405180a22fb236dc4df0db534de47685690a8a34a602f84fc9a3b15c428149878c4e261a473c49b11cd33c62b785048437126c11283cb043533a624d821a99c704740ba4cdd885a16c2669c2430549331e88982fe995707dc73f4c8385ea0ae262fc3cf09261032602c54f11312eae18a8386967f0dc44af46ab86ba0efa113c22705621aaa51bc1f50c063f6a51ac20f1eed0b1e83e82c7048d03ee09580fa93773174602854118e123c625283e3083123be18d805d0685237e257840d0f77004400b87ba91bb1274248859c91a7048c0c648cf830a0682455c5770b3d226e24584ba9107299401c814706851b26269853d0d9213c243cc63b0d1a18346ad486982b6154c2804865927e150449c4859873a310a42ac56f090d20f67ad84fc906f28d42fb8a36904b0ee41df4723860e2222273c4e70a6511be2378baa86771c8c2b042a18f0e1d7c3c185cf067613ca14cc2a10532006240dc353035902a6088806b042202a23efc09905ee03c23a5c493079e102a122c2a9054a09142f046a9825623ba133c1fb02e903961018cc6813f1a8c87f403f8d52099c01f853901d203942c788f7013e1f7c037806d10360d941d3874b11ed206e036806b03323b623efc57d19c5027e3548267007e03a4072858f11ee027c2be87df0e9714e43a547df80de01b466e474b8afa1f2204fc8f706e204d431c874b1db21f7c1d383bf060e20f41d08553013e220a3efcc810aa6220a3a5c57d0a722192354c8df0bee2372133c8e1007e03a4072858f0d5223dc037806d1012099c09a874b10f21f7c44d836506d60e9c19189f5190222ac3e688cf0e3a05546788837035e23c23efc1350fbe154c46747df98be32023a5cc8311ed099e404806d00d6066201fc0e901ca163c47b806d00d6099c0cf880900da01ac0cf87ef00da01ac0cf807100de14fc65788251e9e3c8c7548e590ba600fa133c0270036099c628816a84cf099c036806b03421fba133c8d31a9603a4072858f0d5223dc03780270fbe099c478880902aa20dc0e283a310361d2c2878f231daa0d4c0d7889b116e22aa3a5c06d1d0e06bc4558d691136317c6ab4267904a194447b80e500e201bc03680270a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ba033c1c700ce04ac6fd808f05ba33247ec81e71c1644e440541e7838e04ac6fd808f05ba08b4021826683631acc03380ff038e06f40958dfb011e0b7401a8cc91fb2079c70381c7025637ec04781bd01de00d40d88e0b0ba608c20f3c0ef05f2380c115880b0362382a0e3c12b0e1237ea0dec12b1bf600d40f381c71c1606f40ff81b11c2506f60e38e0b037a38340958dfb011e04b416e88f10a3e3e4420e8423085638447098e091c1e032c6c741c7805a009c00981e701e203cc1708e01025637ec16e85d309360b120dec497005a009c00981e701e203cc0e38e0705c23804033812b1bf6023c09682dd022e0b9c7058355030e3e441dd8e1306f207fc80281bc86ab0b9c70581e7006a1062173c2e11c02174c01680270026079c07880f305c238040958dfb05ba124c162c70911bd079e1708e0103ce0d54701848900ce04ac6fd808f05ba1c1c70584a9094a384c70681ff0ab611d42ed86bd0d3a0b14173470785c238040f383551c0608ac244812b1bf60b7440585d30de621ac3a181ff0e0e384c1e784a71c19079e170812b1bf60984707849f1c1a128c709855b03ce37f470082611c1e128470585d31462085c2628c4086ab04ac6fd83550e1307cc6fe435589120b847008067025637ec04782dd1992419c7ec906106aa129470585d31cc21c1e244840c86ab04ac6fd808f05ba12241708e0100ce034c80b906720c2045c0198e0d0e0e0ab41bc81bd06a91c1e7068489011e0b7403386bd058a419c84d90610bae0b9c2ad83559c2612a470585d31d850b9e244844b079e0f347058e09083e43a46c741c7804e00b400982e7025637ec0fe82e11c02019c04782dd0d6633248338fd920c20d5428387071c16174c2098017038d1c1e2948ec886ab3b241708e0100ce04ac6fd808f05ba07f4359906720c233247ec803506da382c2e9834f04d70d5413546b3825a04ac24e849b092e384c7058e0d1f2223c22d1ccc90b461d22170cd4b06ba381c013802d00260b84173c0f304c21c1c07842e185c2382c0958dfb1a960d74703834700d207f404782dd004e00b40198013093633242d187090d42383c38380f1022637f470286b305ce0abc3a48379054a380a383ce0f09463b22350c27d1b1e10a613d810685c3352c1ae8e07030e00d420c84a91d910b7601982db0d4209c41a386a1019a031c08b827b1c0a0b84703835d1bf210a416e46d9969e3f6a350c2ed1c01180e2ca848f04c21cbc24584b88b33363c2ca848f04c2107470487190d4e1cbc24587b68a1707e46fe40cb80c6165424782610e8a1d543db80cb0917117429a448185da144c2e987e888930194033886d1bf1039e248849b092e383c7058e0d0136039a214cee51fb5102e24886a08243126c2e9840c819709842568e0d08be122c25c40098de640343a1869d081a002403d407d8ba609ec70040798902102a03bcfd90fa9004e36c8e0f04c2004c2478e1300ee21d46c7407780ee382c75f807d1c021b647078013091e384c1088e07041e37e41ab8dfd041632fc130859b146d004e36c8e0f04c201f470081f1024201e46c780cb0026381c1068209042237e465f8e130852384428682ed0e3510a603c8d8f00ee10a2009c6d91c1e098409080791b1e032c6fe807d1c02019c0f882eb01a61b7c0098df9041e384c2cc821e802701f470080670db2383c13080cb03e20bac83390a106ae09ac00987c281971b64707826100ee382c03e8e01011e032c6fd82070412082c6fc8e071c263af42868ebe80f31b64707826100fa380403c808f000600346fd8207041237e47038b4f00e901e636c8e0f04c2048403e8e0103e201e41758e07041a08246fc8dfb21d21a748108cd484cf10747044261820a37f2090c0771c1604842158d8e8243048403e8e0105d609847038ee50e8d04860908e1104ce000c224412180ee109c70540778db2383c03e8e0103e2123403b8df9041a081c1078e071bf6384c6fe82eb011e04140908d8f0c06142c708842f22563822301c07d1c0201dc6fc820d1c0e0bac0f882071bf6023c36c8e0f1bfa0414033848d20ce418420841218db2383c24680771bf2081c6fd808f03e201f470080671bfa04141068e0705d6419c830820f1c2610e4708850b082101de36c8e0f091a01f470081f11bfa041403b85131c2608441058e071bf632fc1758357011e1f0a03bc6d91c1e37f4246810500ee363c7398dfd0db2383c0f881050b36180c03e8e011bba048438346d98db210dc6c746d98db2381c1088e13041a37e41048cbf1bfa03f421684231c12382c0218b4f10f91b6603e8e0103e20bac47c8df9040e083c6fd8e131bfa023c07e8f190db23bfa78cc07d1c02019c0f8874509323c062118e0a9dff087c2cb84351c2123e603e8e0105d607c46fe80fd07a1099e03e8e0110ea384c874869d2136408447c8e07041a08246fc8dfb0a1a32fc133444980fa380403381f12036023c6fd820704121122663c243055921d603e8e0103e2083c1088df9107e381a224c4491c0d1c1e1ab8e0680fb3b1403e80ff820637f203ec0ff0e0e426c03e82dd84fa363a07fc0ff04ee37fc37e8e0305ba447a090c1f1041a08241088df9197e21d4709407d80fa381413981211bfd03fe07f8273104903fe6ff8ec51e02363c020834703e203fc87f869d0e4e) (ReplayFast.packedGroup 6 0xbf400881071b1d032e03c80ff0022363c13b80e71bfe384c020848f0c120444095407980f2381203ec2811bfd01e603c80111b1e0a0413d8dff1c020104408900d0d3a22446fe407980f201f47054079837a09ec700807905da032a097c4ad08be1f041e68e710be21a74398844680f301c40088d8f050237fc020827b1c020894032801308a6380c04882e51ce21a74806826310360d1c6fc81910a5201e470941118b2a0b3c73840cb895212947098e0d012601e620e8e09084e38440088d8f0a16032a00ac03907b60f8c704889b1c1900460f382851c0a39f40888df9086e383c6fe82611ce612340fa850f00f2004400a4111822239ba08bc0ff043d044608b8dfd00ca004c6548ca7022207e40fb81f31c26381c6fd85290a56382c0cb8e0d094e397422a8fbb071e1f9208bcdfd085610dc7058e0f032e38340888dfd002607e40f98e131bf6129c15985888223079c21c8dfd04c238442cd827d043e380473486dc80f307d4287807881cf09ec25480631952329c70280e70832141c294823f1bf2043c34e86a721364084397811104e20d1c0bc80cf0c1205d4133411184c20bec17b8e071c060804048840a81cf0f6c704804307c6383430487c081cb3a5c70140d381fe321204fce09008618243e08e0d0d4e1cbc478841d1c12180c70985291bf2182422d80cf02e901de02082e301fe239c87f8e010d3a01bc37a801305c60a4c4738e030fbe3802033c6f500ee019c7014077892e3b1411e82fb01260bf407f82770dfa0d742248df90e8a07ec6fd8391196e0ab42f682d880cf176c76282931db1019601a80e71c16034c6fd806509121264249848d1c2638347078455098e2232032c07701ca384c0738e0b013e38042e9812f00ca019c6fc82dd038e08aa03bc065013e38040738e0b00ce37e416e80770ba63af470382f505f238147018eb710c2383c379874319ea396c706846b1c1101de0778065013e38040728e1301ce382c0338df9022e031413080ff1c1e38140ff82f102f6380c36585d300ed01960728e1301ce382c0338df90026141c2878e1100ca09840978e0f01de1692032c0671bf2071c0338df9013e38041a985070222027c70080e71c16019c6fc806505ba174c098906720c24284135413181ca384c013802d0026024c70684a7044d04460728e13002603bc2c8409f81ca384c04f82f71c06024416e82f31c0a03fc0338df905f6381c10080ef022e004c38d85070b21027e04f827d1b1e039c2148e0a813f0394709812f01ce382c0338df9004e00b40098e0f094637f407881f50222363c04f85070a1e1694708412f804e00b400980f304c203c42518e0e81cb00cc0728e0103620bec097834704e104be0728e0103620bec0338df90406039c705851301a637ec098812f05ba045c0198ca9194e0a5c84980910126380c7068391177e09c42ef835f0c6906c63408e0681cb08c41668e0501ce382c2e980e500ce37e4101851305ba045c162881d212503960738e0b00ce37e408b82f105ea380c703835703620392166c0ff00ce37e410180e71c16144c16e85d3045712bc3dd8412844f130c07840d381a638040338df903f6039c70582dd0ba6126c170822b1c0a03fc1668357044e381a115c2e101de039c70580d31c02174c0338df900260bc417a8e031c0e08ac75283570902141c28782cd1c26384413085a51c1d0b860738e0b01a638042e980671bf20b841a982c485c3019c6fc80d31c020d4c166c0e71c16126c0338df903f60b7404780650d7a1d0c6648fd901a638042e9826a858b039c70580671bf2045c013802d002603cc13080f11c1e128c24f8e1307063832069c0d3052f03fc76240d3858a019c6fc80d305ee0bec7018e0706a20a5a069c08f00ce37e40fd82dd00ca0b140698f8501ce382c08b8033002609c41a386a12126039470785070a1e384c70884a30b490b1607384be852f019c6fc808f03f60b7403285a28463019c1a98df8844f0bd417c8e051c0603fc43541ff80ce37e4013802d002617e40898e07097a0d5c70040e7837a019c6fc81c701cd05d602182610f8212ec2458e0c81cf00d4073841900ce10ac6c782610a0e37e408b8ee502e9027e0338df905ba045c0ba809f0e35039e073834700ce37e401980ef04e20d4c70040e780ce37e416e811701ce122425484a50942384c7068e0f0406024c13090930a1a04ae2138e1081cf04ac7c286a30856363c0ff8e0101ce3814087c0ff21d1039e009810f05e6039a0ffc42b1b1e04ac7c286a30d963f6416e81ff044e3814064810e844f0b741b741ff859a001c131412b80ce37e409581c783ea37f2095c0671bf2045c7ed410f80ce37e403282dd022e00d408782f505e2381c7018201012204ac8338261037b108c70741b19fd61f52087c0671bf20b7408b8027005a004c078810f01e6363c6fe81f51fb61f0c04fcf850006027a095d0370c0a05ea033c1b10dd606f40338e0505e6380417a8e0705e2380c0958e0b069e1ec2095c1bd00ce381409582f51c0e04b4077803508323e4476441b1825637ec0de80671c0a0bd470382f11c060e041798e01045603bc16e803520f20a5c2eb85db0d223832033c0671c0204ac6fd81bd05f6381c17b8e03070203fc1138ed880cf03fc0d88e13093a019c6c781c703cf10ac70541c78cfe)) (q (ReplayFast.packedGroup 6 0xbc67d7896085cf18e466c42e58aa21cfa170c6430ab905de2b5817685bf15ac34742dd83f6338a03ad037214239fc03a42db87ea150469e42cf895a182a166c0190bde362a0e9d0cd03a622aa065c4d11a16032a162c307077d0b0e0ac84030a010b0631e86ba85671a142b68c9d0dc90ac61fe84fc8117022c33042ad835e145214bc4d50366158409a8f2685270e943ab428f8ad2309a135c26b18f617fc63e426b8be617dc63c408d811a018c07a90e684d307e40fb87c884cf0e940518f65058509962b784fc84c714cc09182ca84c30c4c1cd833c847f0a1c11ac2fb04e10146028819883b307642cf42338bd6362a118c3b106461ba208bc14104ee045a116c1851a0d089e1138541045717dc56242278bee2a4a112c24d0f0e1c2c72385ca84470a3c33e41879c960d2c0c38cea843f3ebc101c7cd0e3a1dc430a838683ff0e941cf8a7c8227129c08941e78c7a1f2a0edc5350876127c22a41c781da33da0dec1eb00ae07a2094c1291a9106ee7608364836309bc1db8994835b0e7c0ed41a9824a07120cbc0571ac905ee77d84631c7905e602b80ba82eb167c3bd855e826317b414f82d6825f19cc243412b91de050208bc31b1e89044e1ee8690822315a42d8410f95962adc2598a88820f355c4c640ff898e169a079cc1b0afa3102073cc1f188903961d28878819f033c4db89930a762682069c32316e5033e0678f311311033e2a08912819b3b3c1b240cb8c4e18cc1b4409f874a0b02048c40119e101f6147831507520e741c240798a7a20ba03bc63919b20cdc3644067873a2b9a032c803033100ee108858e802b17b414f85e6802717ac2f78018802319cc338847d090a003e08680b8801b18f477e400588e233ea001c00f061a000c1718e048007000c0088005001e045424d8f00800b000c06780151bf2003c07980111b1e044c70786a90936382c0088d8f091e032a001c0151bf2071c001803b1c02004c00a8df9001e03cc0088d8f00c6406c00280410f8637fc1a3800c802701940098091011e380c6fd83911f7500ee00a8df9001e03cc0088d8f1bfa07d41e84003802a37e400780f30022363c7038201000620fc7004003807600446c78003008237fc006c235001e036c1384003802a37e470382010022363c031800f01e6406c70380151bf2000c00680670d3a40840dd4067801e03cc00890ff1b1d00ee703803b1c02019c0068003068e00546fc8201001e03cc00886d91b1d019e00a8df9040200446c7834704f64114702403b802a097c1b2401580f23804033900d00ee0d1c0d68e03002a196c007803b1bfa044c70780db0022363c6548ca7061601f458a8cd30446145c1318e11019a08ca03ec0791c0201dc1a380670e4e37f41bc83b11c0e07dc409407780ee01e47004077802601940c48015002201dc0339009002a141c208407984f600ea03bc1a30a3e382a033c69d00cd00ee0088d8f1c0a034c36e80150076382c2948e130a3e38447028dfd03f2165c08b403b9c0a00ec70082df002a141c033869d201240342e98265002e103a033c0111b1e332c007403b802a003c07980d50022363c03280130076062432d835b00ce1a7421240679c0a00ec393801300ca06241ae80671c0d00ee00a81850022363c702800f01e609dc37e80e51bfd005600780f301aa00446c780650026064401d8e05002a38041ae836306b6381c212869d0e4e019e76c83470022363c1588e9f1bf9005600a8e0b0ba600ec70282df0022363c00a8e0b00ca004c0c8818b1d0a003c07987b8807700547058065002606440c58e85068e003c07980111b1e00ec703835d1c0243a434e900d0ba60f4a01dc00f00ca004c0c8834701e600446c7827b1c020bac0d4807c802b0194009819103163a1400780111b1e005420d803b022a3a1c357403b884200560328013031600440d1400f8076382c00780150952142c70940158076382c00a8e01001e019c6fc82011c0e004c0388cd71c06039c34e900d1035019e04f80771c1e019c01d8e0b00f2005470082df0022363c032801303220d1c073869d201a098c134800711e22f04706812f1c11039e0088d8f021e01e204fc00f00ee383c01d8e0b0022363c03c80151c0203fc0738df90406384c28c8e1121d2107404f40e780ee383c033803b1c1601e407f80111b1e147c2948e111c2616542cc80d31c1a1d6425c841d19c9003e03b8e0f00ce00ec705807100f2005470082df0022363c07f801301ce380c0838e0900862384116869d0126003c8068e0d04c6129466b834f1c0d041e01d841d1c15039e0338079002a380416f80111b1e03fc031809120ce00446c780d300f101de01d8f0080cf00ec7058491037900ee03c80151c020b7c0088d8f01fe239a00ac06700f201dc707860909220bdc701809105f6381c16d80e100de03fc0088d8f1d2a37fc11a81071c16032c0088d8f00c601941028ed30e8a00ec3aa80148197039c709407780ce01e417b8e0301220bec70382db01fe00446c78423085a382c704849b008608b40fb8dfc80cf01bc00980cb1c1e40e4706807700ce382a03bc0cb0379019e0658e0f00de01e40088d8f0026019c70984a30fbe380c2ed80771db1019e249809300f203fc0088d8f05c6019c11680411db1019e0088d8f040a381c03383f28197032c7058079020f) (ReplayFast.packedGroup 6 0xd923d8c1630f611f962b787df8faa13fc27e83ff05991f562b784e109de0b3420285048f9f05440cc47cb9a5213fa3e0c9510a7a254a3ddc5770b611ee619183b11a8235a23dbc9b50a7e267a212c663084908b62a5822c8f63053c01c478d89b21604110477f8a7a262a193c32717ed1dee2aa82b28ee702240aa855303451d6633282ed00311d560a6859e89d718340a042cf8f921ecc2ba869b059e13aa3a4c31d1f1a096c3d287330e8f04940b3474587de04d468e473f8d120e4a395c3a708ad080e1cf83a9182a15ec0d782028e3715a438d43e78a8a0f9a38dc5450b551c260b0870911310d6e18386f28567344c159835a8e330c3418280f08e17083429b470982c22aaa25ec2491919006e00d84bc8b3f006c2cf4599803616622cac01b0b2912be00d84ae884b006c212440f8036103a166c01b0599038600d80e08567006c1594129803604a20c3c01b030d1be600d90388deb006c39546eb803620f21c9c01b07251ba600d88828db3006c5b846cb80362fd2344c01b0d111b1e00d89968d7b006c532422f803608ba35dc01b13511ace00d8d028c1b006c78845f9803639ea1cbc01b072d173600d8cd68b3b006c67342e580360b922c7c01b0bf1034600d80d081e3006c078457780363d8a01cc01b007113be00d8f5a866716d432a8332899b184446a445987ea0b6c306860f0f1a17221fcc7d11a350f2e2f780b705ad0df62ba84ea85db18d402ac01b00a90ab60a3829380361be2074c01b012a374401c8f5b01cb0ffc13240d78036057453440718246062a037c2810dfd006e00d86ea80d70a040a0403f85da1332013c3cb07f1006e37486bb0dea01ac140806f01ae009c00d8070804f1ba435d8539055a163c01f401b8d721eb431c801b02b600fa00dc027003620840b686ff185e227a06bc6e90d76035a037c06b05020c1c37486bb0dea01bc06bc6b3007d01be47b85410d721eb43af87af00de04d4038c345007d01be31c8c8b108a0a4c413406d89a60b02035c6d90de601c407480d711ee01ac21a842d0d96133c239857680d701c437a88f700d601bc1438249095a01b421a837d01ca11642ce857519c20684657445991ee01b4035854103421faa072c77d0efe1e1c3d786610a82230c64688c880e31bcc36c86f500e201bc03580e508760fbc143824906fa11642c786ea88b323dc62887eb0a8219843d687870ebe13bc30885cd0ff50df632288150e11039629c86d90dea01bc03586eb0d66153435e828704920df441388db01ca21121bec2490a9a154c35985390c9619843d687870ebe1164385837d0d8e3eaa385c5390c9619843d6875f0aa61ccc363c13510821b1a22cc82d191a20c21bec6610f5a1e1c124837d114a3234451437d88b20df2384c64d0c92224a383c3bb077d1b6636c86e90dd51b6636c86ea8deb243c2fb89148de71a141e346eb900e17dc400457780e201ac21d88090fde1fcc256853f0aed0ab647f888484430e7c156421d8af60a5a062c221018a0872374c55518a11ace036806b0d651af6037806b060e1af216cc0b70bde0b6236cc07100da00fc41488b28d97154c0ad8ed08d8f23242fb88cc8d7b095c14346bb80da01ac2a681a08d67054c0cc46af82c22aac68e46a985460e62350c63b10b91a5e7158a57074a27c2347c9df0746296a1bec88f109a236c32c837c8d030e741cf89e08cff1cb42f1467d8aa6163e0ad8fab1da2050c60e86330cfa163a1e9c2f907a5014665c80508b1f0b0c44183fd0b1d19f618f8c1c8c2b15c4282460996ee2a7429e8a8e8c0b06bc34b44bf9d7612fc58d460394a20e6c53745df8c7618f460545a58a9e168e2b485048b3f3d6c281459996662a022cbcc770be631d22cac2cd0a01163e7ad88688b1315044fe455f8ce60f1a07fc5ef01fd0db61b6843a8abb0e7c1cd89f88ab717b4667452797e631bc61e853b182d147e630857d1861146669d8db303ea367a28bc5ed0b86145614e85e28a27144c0fd81f504023ab2289c51303e607f47444513995639d2287c257068914366978c6a8a1714f44c844cd81ea239a25fc581161d12f62578e670cf2137c32086630bce090c78382cc895f17042e182cc894b1904363405380d6014c6a144a18736273a24fc37112a108ae1158aca89330e94537448f951e089c54b40438602010c1ea448387ea358c46a405b8906016c23e448d816e17bc6aa448b853a170c5d7408381060a1a240c29d048d11be271816488d7154c048445f8c9e15ec34144598c7630ba229c63b1e2d0f6e1ed87ac889312cc30544458a8206ca21bc1850a4d10a658d854115fd10964d480390b8617d220cc5b30f41104e04a82d0882304d461043f3806a008c0b6433b835e135419d8baa843f06bc10f43e98a6a0fa429940e181c226a41f9440f84a6096401c43f38cb63f5c39543e789be05ba1edc75f03650f4e31486210c5a18cc66343d19aa22cd21c2ccd107360e8c50a438387460e7c571412d825a3b1a1b7ca0d06de27ba1c0cf531eaa39546fb846107cd0dbe506839f15cd0b360a48159007108ce11982cc86d3192472c436383ea39421afc54f0f9d0d7624984448587154c161428f8d0a0a3a1adc6850ee50d5626681aa86a315bc22c431b8a922fb218ac49f08dd0c2e03787de85ef137c69b4207840e3f3a179c4a71649))) (q (q (ReplayFast.packedGroup 6 0x2d1c84149c79e7a271a5b8c2a505fa2a04445867909fa14e44c2cb6703fe27245b889850c152dc63cc8c43137d2d9e3a389af16bb17dc4494a898ce219cc2f184fd0a72101e13583070c721ae43a387ad1512101a5a2cb490e8e09aa298c6ff1f1a0c7c15286310c5218cc1a28141168a058c5ae83c319661a1c1088d750a612d7633885e316b90b2e314843508460b2a5aecb4d169f2d3c1358b598bee041a5a7c84113912d365a482e704d52d264d78b47880e17c44494b459f1a0d140a085df0a8e12c259fc6290c66163429b4b33957a2e1c6048c7305162eea340cd5d18d907fe34081ff142d2c9651e8c4f177a33f45c44b218c8e2b3e567868c9607193468f4a47948e2e4257fc46506cd126631c84990d7126de4db853695fb19243238ace936f065429649a181de0efa378c235077d1bb60f981f50dda3f2c378468782821bfc1dd42a782a6068a121c13507860e9c4c989b7190226820d4c2a70cca190c1218cf90d0e06a2567c4071e662762153c31d1c5a0a9c0d44a939ad20ec43fd43539caa391471283531525291e63a8a47178e2b3c62c4581934216044d64ad1a0fa0f1a567c63b19f92ade2af84fc890b15bc2424aab8136113c3744a9392d216044b54a8f88a21782540c5e30bca026c02a486d95020f0a11fcf8d063e08fa07bc0f71fe90d3e4368353069e3a72436cc971e291d1e436868c89eb26041e1412b9f5604ac3a38d6889331eb43af87af09ea12643ab4a89860e1e0c44985f1135d23163c3875f0eba13c44624a81868604b40cc4a7b86a632c211fc23f078129de3428fb494eb3ed405c40ef81de423a537cf8d068601747bc44cd87ea1332241c5b50905130e26180c294d3192c29f868c8c93192434645238a46298a46ecb4716962d3422c8b448c3736045ae45a995a22b5422c8ace899b1e1c3af85c90c2213ca150c4cd0541137625985a1117e182c46e82e303f23fe216bc099012a0b5a174c54909be09920dbc4dd0c3616a417481b68caf136432b48ef91de2bf429f8b0094cb295c166469391e210ea2b1c5b70b92158c3494a5786520a6c526c3991bbe06a230ac3ef026a185251bc9510a82255a518cbcb09662fea513ca5f03662982510cb5b16be117c5ac486b829a103a1efc3df1471177e31482cb082a1af2156c31d055911662a08458844b0e8411243d3873a21aa088c68502210e3631c85de86b30e341e9412d86b204b21a8c4e106a10a8631f82a0942718fc6b74a0b8bda3782404c8091389195e31f865687273a441c9481b9036150429f8a2093bb054c4d4449993ba0e7c24c49dd94160e744e9418d91a630ec0c64407880e0e941ce8a12880f29e41cf89dc87bf286c1fc8a26815f17bc0578d0c80bf0f7c02f84069457285447a4a23811201924cbc99716c501f655a8c6b16fe01f45db460d8f6218341a2483b8b6618c478f85ca8dd31af437446af90761aba149c63309c613841494a1588060ff43d884ef180928361ce83a115d927961d08935873624d24d4c0650ae626a241ec0191079278650e83a5150d277e51483a5152d27664ec8a0f074a29d24ecc39d073e276241ec83d139f2bb41ce8a5a93971ad400c49af935e28541ce89de935f0e7c1d28a7a869b0d344d749a997d6066405e8cb91f6a19cc0f4499f8a822ad2374c6e900660a4a4cbcc13152e01f45d149918aaa1b9404489808e13153c38449898422327a156c2ad0e6526060c7820d0341055e12d815692c315543cd49538d0a05da285c50b133d21d643a89cb073a27924a0c96d0a82259a44dc94111362d6a4a0c5410a7e2d5a48ac37112272dfc2a08b62921f150463248ff95aa150456848f986e225c247bc9f3074a2962477c5410a7a2c3a474ca250a8220da473c3a3140d2386596853f162d237e59685411611236e325864d16d123360d181230341232620084869187100c02e8504915713bc158816500720ff42cf42b18aa613fc2a982b105991fbe60c87ee914b2c9c2a08b0291471bf4169489f8a8214fc5f8489b8a7a2d9a44cc183164222ca210c42107d91926307864d0c923ba444c8b52827f35b409f48999b322e0a436c64910d903ce079857b1a2d224e44989db073e29da449c3a5073a2842448cd7b1609223e5bd854116bd22365a5853f16911abe0b086af0686221620183fd0d790b2e31983210595220e7c6834502ba1af243ec211041a14ba430c86115d20e7452b42a781d60a9c343c3b50d0d21d61d2839f149921b6325864d16d5205640a82d2908b2cfc4ba40518ae23dec0aa81ef00a207a238dc5850e35088e0d782228d1f1a3c42283a513ed19b607583b50cd921ae1d283a113c921a61d28d8890c30e6c1d08a74909b23a40b34845865a0e8434740e7983e039c2c08c28908335344c8483f95f62ce42208b22907b0e841cd868f003229ea418cc5318cd16c6379858f878616ac2c785b0905b036c07784ce905319e428248278a8e14c41088f088fd30ee43f4482187720f0a40ecb9d0a7e2e7a40dca2b144520566b382d48eff1dfc4cc4813924e260405189409013263429e899a900f0e8c09e82c0857b14fc4cd417189a615f415e8c81026a05c40cc4803935e15044c5480187fa1b1a3fdc0fb06c91fce00f80bc8fdf308c61f4245848a1792088c55102211fae2a9819c827f04fc5fd47e98302) (ReplayFast.packedGroup 6 0x1f4029825704b6053c26f865b067e095457f872d05020f1c33886690ce60b8425880311502171203ec05304ae0aec12a80d901ae021c19f807d094a190c00c85c10cca19741f58019078e19c42f0408780a6095406c84a504ae058403e818d010e033c19683bf046a03aa08ac5c10bc1021e03e80d902c2155a03ec0d900fa199402982570576129419f825501ae00642e0864304b604a431a8645029611b40c4841502c204d412483bf010e14bc7c582f3111617a42f083910885021e00c85c1082a14e421784e5087a113c22882ab0d12021c21a851b022a06a404e827d0b5e1d3c3c4876102cd0aae1d386b90f5a1eac3c3875f1ebe1924145c691191a20c434140db97720e7455d407d80a6095c15d825501b2035c20a84a500fa0efc65980ef115e14ba03ec05304ae0aec12a80d901ae0584252807d077e1cb406d84230515036e2e080da84fb2f5c3608bd08353300c5ee8c63090631a20b3c3c9191a26fa03ec53900a6095c15d825501b2035c20a8161094a04d41248167035218941df83a700fa10f421784e480fb1ae43d58f5f0f5a1d7c38e87870c8e1a34155807c8353014c12b825504b60aec09480d901ae105425283bf196603bc457853682cf014c12d814304aa03640a58055094a095c089c3bf0e5a036e66285e281b3036402984a501b6095c1df83a70df20efc1d380cf069d004600886b315a211fa075c72d0855036e252814300a60954149814f0c1a0ff455b814f0286014c12a860d0526036425280db067e190c32e83c70cd218d42e0826a81b7036432e8539029e050c02982550c1a0a4c252833f04ae096c124864301b6199417681a881b70f1c33486350b822c8206cc4a50286014c19f825504ae096c09480d901b6059c5378749024a22c413e83a7022603ac37cc22b08460e3434040eb871a03ac298cb59108103ae323813504921ae43d687ab0f0e1d7c7af85310bd63c2431285e1087a19240754691981206cc62645318d721eac7af87ad0ebe1e1c3238135049219241784113894a036c029838d0a72036412d8167024a22c41d382570e920cfc537814304aa04a409a8249084e044c2f585310456108c340ca4918f6316c63783a50c9e3932298c6b90f5a1eac3c3875f1ebe14c4324c647055514c635c87ad0c8e1d7c3e485750a6e18942f0843d01d714c4075868c8b3b08ac28d82438bee090a28dcbe718ee31ec2418c1685e31a344ef89e107f22af409c8a3a84872f8c04f8a428227014c12b84a501b60164213843508720e3429c80d904b6059c09288b1074e0cfc1cc82f904fa29bc332814304aa04a409a82490c8604542ce81130aea146c42687c9045625dc32982f121021f341d28787107628f2089c5370c8a044c1158243084717dc4e2424397ce090c63b83f5182d044e089843d0955044e35c87ab1ebe1eb43af878702260aae2fb82ab0d8a06cc30885cb18910aae5108bfd182a2fe2089c6b90f5a1d7c298864901d70e944ef81b31465036e029814304aa157c25840d980a6096c12a8143094a0f1c33984b104ae0cfc53780db078e26840b380350ce619c406c858d0a5e39b420e80eb00220efc33f869081d700d412484550bc20aac34040d9806a092407580d91f8633b43408423083a10b442b852f00b6178c08944239aaa121c2f1842310ad1a0601a838d08aa17943408b490eae1e2437c8a470eba2c9237cc803191a041a06dc4a5078e014c12a81430ce612c419f8a6f04b6095c09489a1078e19c433981670df2163429c8035049210bc21a84270a6e189438380db01720efc243872d0f8a1a0657e81ff0d02291a37cc035049203ac7e18ced0a720e342178435090e11542f28afd0de307fc5238d5d164912c60a7860d07fa399a252c28100a511b60e0827c8857161c48b8ea91e6a29ec79143c998aa06cc60843818ce607aa15bcf33191a270213ec3b51161090e5248c1710d2316a0aec6470d721a343d988eb135d014e1218643068a3e3431686290c620c7c0a0814302ba014c1e480810c6610e413e84330856177c15b86af019e161c48b8f4f1e46221c78642b7878e12c433984fc84e31cb41df4243850a05767c68141063e05740e3c6f1050d05767c68141063e0d1437f8305061a0c1c15284a50d5e05741388885031a155c06781c711e2107421182b71c4e19c412183c306a70e9c1a7c9170f910ade05e82b6838f12943578f8d110a05040c681430dfe0c7c4418643019e155c1828307054a09c418686310c66071c1f683fb085a33ec15bc587122e0e041a98f35056e3c320e3c62d07ba10ec0e3857308da135c1a789750bee25c20e3c6310c6610ec1f681c70df122160a08305068a3e340a183210dfe0c7c18382a5094a1abc441815d061a18c43198135082a177c29c842f07da221421e826b0d721eb43af871d0c8e1a3403e897d073a17cc4a2497d92fa17c44bd428b959631f45e48b930516305a03ec53100fa265c1ce8445176522162f1844f0ce219e405e8af303d514c655a8a970d822ab2252c307068a1bfc7c6831f060a0a940a081430a6212940118163019e2d3431885e30ce20f0c07787c4894b3e340a08143068a12c444286bd060a0c1c29886ff063e0a9419086310c5a18cc5448b71094a19e427e853916891d1e5a48746894b0f0c1d382fd094a245c4c289c70f6e)) (q (ReplayFast.packedGroup 6 0xa1a018c023131e0d1409a867d0a9a14e41e183bf0ce219cc1838e3f086a10bc243874701d5004601886ff00220ec40b34011804601bc00880db006100460188023063a1e5c15684151132190c2e0866302ae1ccc01b81290c6a035c37f8249006a3c0c35a867d038a0e641ca828905f200441d3838d00d619141c681470bee23a40a582271561052e04f83a517b2347c5e641478226045404f899f091d04566a3883682272f6c2a08bce81af035c03780310046036e0448981063a0e5465c81a081af00c4011831d0f2e0ab420a8899006a1bfc78186b502ae07141cc839505f2035c008c3fb1556004206bc031063a008c7818797055a00d420a8899038a0e541d38399051219f41c686ff04921ad4035802300623c0c35a8157063a1e5c1568035082a22640e28395074e190c2e086630e6600dc09486350c8a19f41c681350dfe092433087ad0f561e1c3af82f11ebe1922037c0310e6604d437f82490f2e008c15685c11e061ad418e86630cfa055c32185390a9a0e3403783c7077e19c41d383b5076619742f1842f07d60a2400880d70b3901be037803080d708ac12186808063008c0188fab028e050412a815700d600e404c8281078e19c4540406b8062050412a86b10b82044c03580318046055c04480311c3a054c7a389a8806300c406d802301120454338886c822b045401880230286143c0ab86e9006e09c42e085e2822b00c40eb40db868618a431983450046055c0a186e9082a1534296828101b60f0407788ae81b719c406d40318062120c018814b067e008c0ab81430dd2198c3218671022a19741f5414b8046055c0a186e9082a153406d86710905036e12b802302ae050c37485c1006e022408a8aab07ba036a018c023011200c418385ed0187228c14340319f1a008c0ab81430dd2022401880c300fa13d4011815702861ba47c680310112030c03e853907860e9c011867d071a2d9c043c1ff133a053a03ec6290c6610544db8989078500c67c6802302ae1ba42e08035006e022433885e115560f8c1ee8451039200c42c3808700fa036e21d882d01b30a942f1407d832a01f2043c6710b8200dc33f407d877e084c38c40318c5218cc2a683e9136e28d421d40238046143c018834504b6190c7d58733068618b404382550286036403e80db030e0e9c0a540db81b605820c3c685071105863238249055505761e0827306c9053e2659080825726bc84140db901217dc285402380621bcc140802281b315a450a82930ddd008e01886850c863e340a086ff0c6618b43148631063e365c5158087109a020406183070045030e0a0823e8047190c7c68631006218cc18f86ff0282365c51586290c5a021c42680230d0a0bf41828b1501b2036c37283a701de327c2c782110ad6030c22a84ad0bd2052c0ae8809100a17c428540db828200c437f8d970c863e34319831f145618b4043830501b20e3409a86850a7204ac64f8211086a16b42b58b6701b5052e0ff892f0b0226b44bb8993067625fa095c6e5006103ae1c680db8a3607fc3d387630bee0f2206ccf8d0c5218cc0a08a770a96098c20b80f105961614061408794ee1bcc18386850dca1bcc2b68871193e082410881eb088611dc2d6407d8a96177a029c4cf025500c60188343010e1ccc7d5805304ae0aec12d82550e5a08d403e818d0c660cb425283c70ce603642ab842f0b3d036627f80cf085501f601883430642014c12b8fab0576096c35e8733082a021c077807d0c5218cc108870a810f059c029407d83122cfa018c07d00a6021c0a58031076211b41df8273152100c6029813500fa021c0a581610062155c06781670772062c1d382490b0e2c1c06b899d1d523b541408277050607ec7a08f2308b637da06bc6470cc21eac7af87ad0ebe1e1c14587c90bee03ca018c0d700a6095412d807d010e03641d3816101b603ac31785c50062061c2ba8b4f0f9209aa095c283087503ae06d805304aa096c03e808701d6058419f86430b3204ac2988317139104ae12a825b01d6095c0b0833f026a09240a740db80a6036412a825b00fa021c0a580eb04ae1cb419f86430256036a13ec5410fd9036e6ca859881af014c12a825b00fa021c0a580d904ae196c0b0833f026a092407580db01ad06a67c0858c829f190c170859909a236540a788d110a622b41ce82c0829f1ae43d6875f118a13c446540db8a721cb41d386430a4204ac13586470cc21a343d687ab0f0e1d7c7af883b051617cc06d412b8b8201545408b41012a3462075c2811f6d036603e865b00a60cfc57f408780a6095c03e80d90256095419f8a6f010e03ac39680cf029e0dac312864504f9053e13b805281d706a402940d980fa03643cb83b105260e4403e83b100a6151c2328a9281b30bcc0a7807d010e014c12d825704aa0364313862501d611fc339805309070a041e3447f89fa0fbc1fe80391b2a242c23f81ff0d42242223fc5f70f6d0e460a78053067e0e4427583fd07b213f21c8c0df08ca1efa1a7c44f0149036606c805285e714e4075c14f00a6095c12a80eb0c4a19140b3872d04fb0924140827c855719843d687870d1a2764646889284fb0f1c33885e3159e09aa0d4c27706c9059e14083be81d7014c03e808701b30cfc57f83b90316035a043c07d00a60cfc32d808714de035e13b836a810f) (q (ReplayFast.packedGroup 6 0xb9c1d183a10526185c4e84141817e0504008835587a60b0600881c78bee22420a0c647002202fc1e982e70282071c183888906a9095605f825505820fcc1d1892687e7200c17342c184aa02fc16083a3124a248430b8922858302fc29882e684ab00444ac8011017e0b041e98255146e0fa600881c70c8e05046b8835484ab004412a43558be62ce218fc01108fd0b0616080bf00221dac1b8894106aa185c4b242c1802202fc12a828b060e28dc3b586470282222459c83e9129d095605f8a3705cd050631c86610f5a0b043e8842a817f02fc010c021045a0c7c0a0816d811215540d088cd0346060447d83f302da007437283b70aee095218fc551011206840c0831e817f1a1468480bf091b26f42fb89b885e71e344d240bf80420504179828b017e18e43ab8fa10f12123424185f712851236126883500460fbc3098d8d0b49120e4e18cf3128d0bce0108141051f0bcc4af40bf817e00840a0828b051e12063bf82e6851f00840a080bf051e05041458480851f1f041478482838f071c14944838f820b9a05fc021028203840b484830e3e204c0018a77017d120e0108141051600840a080e10246120631c87570f12120c240893719e6260a241c93919e62632240c3f5046a20d44a141238c72253c4a8823512b503862a785690d0a0f9c38d82f70dee0ff40b2802d024603843dd447f8d1e1c8c1c2447787e223f2147c2930d2e071e30b826280430d6c34280210ad2071c29c828f00221dac422828b0c721d5c3c482f306e224cc679897085e717dc4ad41c7804215a4342854f038e0a3e147808902560bcc1f34021802200841abc8450bee23e44ad4355893e259a0e3c0110355008600880890aaa00820d5c28b05cd00860d188cd034205b447d8021003a06ac095820f0a5210ec2bb8305038d06ae04481a10d0a06ac1aa85ab098a0f6464186f280cf2bc4033407586ae01d2018c64100610d3e2e0834e81cb1384072446d89be209a00dc01b04ad119620e831a81d3015c07443338c760cca22dc83d0d1d087e1cf821e80eb0bac03a427184e220da221c91b073e25321e9c3d315f510ae4f38c2f15bd108e52a8a4f08b22942203c29f1416007c5cc86311abe1b9a150c78705410fc61d1839b141d0fae1d1839b123d0f266358be508b2304a0dbc787167215643ae804f0c720fc41e483790be62cb443b8b390f261dc441f8b23036e0d021f4c5f307a72cb422c8b08879317cc1c28782878328ec2f98a38876b222457443b395f20fd458242a187ea0a821c8caaf05a50e365e9853f17b10e26136848086db2ce41d18a450bee28fa1b5c32105cd09e613c81a0868b15c473143438fe61d4219fc019107a17cc3238b3907420bb219dc56d087d06263328323076239040c486250be9062619183b1195a1ce40c4432190ea0f4c1d184a0863f0a3c34a8110863b137c2a4865b030a3c2218bc0e72105094612881a085e710bc66e42f1860e3eda176ca95156629e41cd8d1e85c3293c1ce8ade854b273c152406780ce295216dca53074a27b2165c38313d50b064f48c2f15c10aee1d1839b13f50ab61d183a113990aae2a9859483f30b8c08181f91f910a9e34285ab1d260efa0d9cb0903662c8a152cb09165a2c0c56d429385260e8c1d089d2852729441d289e884c7098c4f3428b85160e8c1d08918851724c41d2891a84e30e941d18a5484c70e941d18a4e81cf03cc2fb80e684b7198c176408b8c96022a086c179021a10ea0f3c1e71291095e2a4872084ab0db40d542438c721d5c34687610c1e192c32684f116ad08fe5ce8617172908d61fa885c844f13640d342139ac22ffa0f3c93f0a7e24ea0ebc5730919072614f8a4c838b19443278c2c832b18ec64740d984da09bc06c418f9872304429d8c68831b189c602418b8cc21eb43af87871e66323461a8be1105e30320c4c7fb0729061e1718fde8107020c078413b8c4e04ea0b0c089050d003e007847c82af1a4c23e415392de2d2a0a5c81d0a7a15045d34147880221520a1c1e3042500c62b78030825726cc0c7411780aa045604c8a808097012c7c08f0a821734ac69a40eb8ef2079c682878b0929036e1f185e081af042c16940878846272203ec4c70bd6169a037c62f1b2a13ba035c5b5004500d6634857d187100c63318c90804718ec6ad40118046022400885550dca1bcc0d08305041a0a043434011804600c400886b50f2e272c15686ff0cda00d418e81c50f4900c6018801104d500c603580230062050412480110d623eb433e806e80d7008c08b8031804600c433e838d01120a9c008806b0492095c03e8647159e021c5ae838d0ef21e2c06b85f71375035e6ae8d33191a243a043cb33135e244c08a8d5d178a333462b407d871a1bc2037c647159e021c293406b8062008c0ab81430dd200dc04483451f1a01ac11a8287077a01f427a406b858a008c044801102ae050c37480311f1a18a431983450cfa0a9c0358b450a4e021c135406b826a022420a89b70a6615d451a843b07de0fec035826b00de021e2f985f718ca1504606406f8c8e2ccc28689af1226044c09582db08a60ea45d0406b893209aa018c0230cfa0e342a68539002200c4124825700de01ac59083a7010d01be0ab808913b901ae0b380318046153429c815702861ba401b80110112263c0188235080e) (ReplayFast.packedGroup 6 0x14e401185b50c2216cc31c87a70eee2ca44378b1f14d20964129834112b62c4c0378595087a3c120b7c3ef0036092432386391652296458f8a6904ce393458982fd074e115c733405d80ba05bc1ad88f682df01742fb835b074a296a02ec01b049221e47bf80230a720fbc1fa85b5160a15a41f3850502de0174271899102c9092e125826306e228142f98a068497006c1318371102e24741258255055a0aec2f6825904a60c1c14f84ef04af20547da86730561095613183710036092401185b51405092e1b8801b049227f41fa84591efe27fc1ad82ac846b2334453421784da3d120dbc46507cd065e1988022821b0f6c35c40bf959a0e7c4f1409f87d6110a042ce6b12ad006e00d8011010a1a5c183809f166a27c42f9839f076a2ce204fc3f10746101c1e0409d8bee30b2042c647017e006c04280110d1a123404e853f02260dc404f85f712062e0c1258c2c813f004448383d1049630c204ecc5d0bee318200dc01b013e02741cd83a3021a17dc50884070be628fa086c31f148217fc522409d817e006c18381b701120a1c12f809d021a14fc04f86470a7202141b88197042e17cc11a8825063a3ae418b42358dfa32d45c54217971a30dc412831c832f18e43ab87890f3e1d6c42e8369191a0fbc20483310876069c268850109fa065c33c8cce836f006c04e810d013e02fc04281b707460fac49684070be624aa0dbc307036e17cc2fb89c1125222242f6897b05a60a2430289a6836f18e43cf8f5f0f6e270c42e83ef1356399c395845e821b027c05f801b060e0274042810d01120a1c086883707460c1c323863906e206dc2fb8b7b104a310418e8c25062e17cc3c683a718ca312c5da41b78c721d5c3c4879f0eb60dc412f8b7f18ce20941b48c8d06620c740d38509185104364d885f71369027e04e80850036004404f810d0bee27cc1cf81b715d50436008831f167602ee2ff8b38813f08d429f80110a72095404f85f30bee2ce44378b130a2e156c26f82b1058619cc7da80ba813f0c1c0088089050e097c31c879f0eb62c5c59d885d0bfe0da41f78b390812095c021c10d0ab5006e008804300360e8c1d0868f0bee276a00dc043017e027400d809f06e205e41268a870bee2a120bcc6390eae008c7d086130b6a0cf45a984110719027e31c89370eae09343c48c8d1305006e04f80bf0c721d5c7d0809d02f214fc0218539010a0dc404482170036299c54f884f0497137c32d831b030a0b0c20a846d0de9006e42e83ef0bee29ac4288aa30bfe196c18d8ac70a6a006a10bc24d0046184c19e81350345027e0bc80430c721d5c3c487a70ea6120c2f985f7128624a44e0824d08ce027c011843d051216cc2f44179817e085c0bc8bda842f02fc41b8043013a14e40428639042e08f655a85f71561085e3ab87891f4209347878835013e008c64683ef051216cc309833d18ca04d441485e28087027404280110282004402181e195f60044051c5f715f1010e11a853f00220954021804594b617dc52c4043802218e43c187990542199c38087570f121e9c3a9879f0eb6028c02182fd0892099c15f8b1704962cec43b86390eae1e243d386d50c8e212c1f78257164604d472685ff03c2077c30382170089010e1508089050e097c02180990dfa1ca411e8825076235a422b87030561010e0088639008612cc23385f7071610f458983ef1cce19e42f985e51671010e044801116762c5c425836909be126c02182c301820ad2150c01104c727dc2fb89f284ab00441474235802202fc0c3cb2d002217dc594409d85ce021405f809d07360e8c1d08837046a061c50e8a090be6101c50d418787460e8411a830707361ae43d58f5f0c8e09540c38a4504c637bc14483ef05a619c433c8e67145e0f144fa41878d721ed43c087b30d361eb43a685f30cd617ec2d084491066061a131c6b90f5a1e4c52285b70bba11045194255860e1ae43da87810f661a6c3d6874d063e222433585fb0b42112440c818784d2061a11ac6b90f6a1e043d9869b00221a3c406880f09ba274204ec6b90f5a0b9c0088639013a098c57d842b036f17cc2038b38813b1ae43da87810f661a6c3d6874d05ce004405f8235055e0c1c0db85d7063e22242ad836f013a168445f8449096617ec2fe85af08d2040c2bd82ff079a112c1648704846b00440a0c68f0bee23da042c08504aa004405f81410a7204fc452808906e2233c30d4141810a00440a082e707461a5c1f8830711120f020a0c0850022044e59a85f7166102160a080bf054208d41838085074620dc2a089011112042a042c0bf0542050431c87790f4e0dc43b1808502260f242fb8bcc879315040bcc5f717b102163c580bf054208d40a0825507be0fcc29f80850bee2d7c21b8bee810b14e405f8b6317e6303c0c28c210bfe02140bc855b07910fce60085f717f90f7e2a083f511aa20dc30888d8846b0a8400880bf046a0a4c2a08270846b05041b882a1017e095431c87790f1608d41ef8a7f049a32345e643df8a822a0c1268c8d17b108d631c80bf0ef21e2c333870f046a123c1268c8d0b962d7c5fe86130a7e0cf42088bee846b18e42a083f5046a20d455842a1828202fc00883f3060e0b9c1cd83a3106e191c35c82a1143a282444485f307bd0a863da87810f661a6c3d682a11452208c40f84dc87e7))))) (q (q (q (ReplayFast.packedGroup 6 0x23e4061416180ba07242b985eb180e074c0b0820d03d2070c0fc420d82c201740e981c90ae617ac6038205828a07e602a81de82c301742b982a500ba07242b985eb180e04d40b083bf036614e41568089170a08120d9c63b0d721eb43af828f036606b62fb80c395b22c7c58280c31651058602e81d30ae607242f58c07028a03bc7e081610a7202240d0820d0b9a2a020b0c05d028a01540778fc1035a04d42f58a810e520be467682b902c20e9c02e8573077a07e47ba86e10c8e19843d6828f097e1f220e4c24300ba15cc0e482a59e8e288a0e4c1c9048721142f982da839304d412180890a9a2e1402e8019056a0efc1dd82fb0576042e02e8019054a042c2a08d2f03922df2152c91505490aee02e801901120a1c32386b904921eb47998b39044a0bb215ac019005608162a68089060a1c64359820484870ab409a8242855b226c1b888ee8487017419f8242851f1d7c1b88225144d0a360af8f2a84cf041434c425792820dc451b424b885e10d441c421d89b60c62102c417087507e6311867a83bf222c66082a30071074e0a88f2a839f17ac6bc858c838f2b9c570821d15c906b610883bb05f23302081c63b0016237207cc74d0fa222fc33584490b42217c24e81f880170e6c3c14001917e1684224866b0be615ec2bf810305c60bfc7e487050002002c16480f9089616ba0d3c7b50f021ecc34d87ad0e9a19ac26e41978846216462183c108460b8442c861715c1054e15d86d8829f2c042668af680f32c3c580807915ed04e619d83431f75030e2bd86470a82348c26a86b90f9210f43d683490832178205fc197034d017600880bf035a054c02e80c306e22ce409c84730be6238209cc0bf01860dc459c81ad02a6191c02e86b905ce37bc2f987ad0f6a0fbc3b88781108a2cb44fb8b2305d2074c58b40c3817e06b40a9805d0186073c23981390a7e17cc5b64139835a02fc2f98b7c8187092c05fc011035a054c02e80bf06e204e40a7853908e6030c751414f85ce0a3c1458553018504e60d680bf06e2054c02e863b027211cc25f814f059614fc1b7414f829e0ea45738a6915c504e62f5856f05ce110c19084010aa6090460385170fa902fe02e81530c76071c09c8539017e030e2f5856f08d610041208c070c660ad43ea40bf8c7601740a981ad0272071c05f853901ca17ac6cb81df08d6030c12982cc83bf077c31d87a70eee1d5c7d085390bd611ac2398241026a12bc44684d104c2216c126825714c1077e56a8a6908e62b4a0e7cb7f0a7e11cc5b741c7835a054c02e863b12da04e429f847312d104e61738139051e02fa0d6c68502a60a8402e40f78f4e1ddc33387250dae06bc11081ad070e160c0ef8205075603da0a9c01102a6071c0e7831f06e22ce42f988de839f00440a9805d039e0dc459c85f30681073e02e801102a6254c42285f312e5071e0a981c7063e0dc41b441c780220d6c133415380220a341c681c702a507261b882c082a70174146838d0a72054c44d89410112073c183829f11122ec41a78259081e17e40bf81c9033d073e00888ff0c760ab43c187790f4e1df43c587630eee073c1268c8d111d0e36146815300ba17ac00886b90f5a1dc414782e704aa09c414984d504ae18c463f428f8bd60c1c14f888917620d3c65d82590e7e11342f2428d82a60174008856b051a0a3c13385390d0a16c2133c05d05ce254c145415380ba17ac008838d076a054c0e3c371038e237a0a9c153002202fc4a080c30492008c2da888e82a7004431d832102a60dc413383c1199a10a21e0cae70a822b820a9c011064218ec3d387770ec61de43c586670e1e310c3be81cf02a623fc41a824d04c232342768b5e876b0e3402e85eb00221ae41c587ad0f0e1dc41da837105ce0dbc22180c30492172c2d9861104ae35121dac647017e1a321c6c01100ba18ec1ad8321071a0dc44a9894d123633344aa438d80220c8402e863b0cce1c3c4a983211296259c4b18933123a0c4c126813d06790e2e35c87ad0642310a1b4c0111672191c3468f33049217cc008805d108a116c2f780c2863f004412588ff063e0e8c2c489fe84970044323868d049617cc59c83a314090d064a988448273004432386b90d1a1eb415689e30272292a18fc64705ce244c2f98b7d1a3e2d8216dce7716710afe2b785530fbd0aee1518392856b0a8c52642a1898e15ac45c428f8cc617bc2b585790c3a2e62133c32113c627a458189ee8187022418380c284af1f8c1a0425585b60e8c16d83a113ad02fe15d80be8497239c56d41cf939a298c52f8a610a8211140e881cf0f510176008805c83c328646178b9680bb078402e837116aa17dc5a941e183c20176125801b0492017412a83a306e2357401185b51715095602e816f9a4e2ce202ec24b0036092431c805d07460dc443c8f7f00461d5c29c83ef07ea184c2da8fa1067a04d40b78b5f0e422dec5348b6a82df168c5af405d849601740b7839f074a099c47b805d02de0e7c1d2826704aa006c1298259060e2ec427785ed15d60a7c12b895a84cf095413385ed00360924646878b0f661ae412c830717620a8429f828f0bee2c5c0448e1515da015435242a18bee2cb2133c5f714b5095612a82639652116458242558bee0f4a0b7c05d0036092443c8f7f004616d4448816f003609247bf83ef10f2) (ReplayFast.packedGroup 6 0x2ac1b987130e221cdc3719009023e092405782d3050e0c2c12f84890d1a04dc2da884b0baa013c0138301049e134c11487a0826f2ca45898b0513e615f40ec8c8a823f19843d68787191a310c79989f301870e7c59c8d7115d502ae33087ad013e0cd4346409f8ebe1e1c64685cb188618441d1833709e22892030c05312a617bc22e804b10362fcc00888ef07460c1c31d87570f3e3e843c485f32122030c6b8814b11ae013412482d305123ae4561404d8b9e32342e582610b7216ec276804d026e231c39a40538096006c140827700c2196c02988b70de602ac008809e8157006c124853110f101861ad86470036092405580cf031621e46b880608157191c00d824900220d1c03780611ae2062c40d83a311dd0186008838500c20fa44808337020501be008887911de05e40118f7f0b6a0fd45fe8a6917dd01861b7881b0a7e0e0a029c65b0022308419388a68097014c2b8804b0bde092c20080e5180e050c0eb404b80a601841ad80b5060e012c29c8427085e10e42a3806f050e020413683070ae213bc2cf814d007202ac1e383bf0ce20ec41c840ab860e17b402a80ab05a60fb422888250b9a0efa037c35302cd012e1ad8053060e01842b8804b0cb622d426f8f57086610741fe814d0a5a14cc107806f0d560a1a037c2530351012e0298307016a01842b8804b00de047c040c099082501be136815502760a1a025c35b00a6191c18380b500c215c4129811f00962ec41f789171216059c42583a700dd018605882590102100c0af806082ab00cc192826d1551047e40086ea816b15c40448e650aa6047c0aa840307fa18bc31984e31cf21b1c207826d048e0a1c677834480a7014c0cb85ef0ade1004603847306b60c1c0088917035a333c05782d3016a06cc21c8435050e11f4137826d0b3e22ac0928d69177e113441280f0836709042378090835b17bc2b78401180e094c12c84ef02ce09941d385390f91014e00d828304b20c1c1ad801100a606b432d854709be157c27e8f57083a0a440b241ad86b6006c1418053049200443238917035a14e43308f330f5a1ed43d787810f0e18ec646875706da35c40f0836f117e0e120d6c01b0c8e09641298249034e012c1f785cf00de0e9c0b341a7860e157a037c7851ebe1a0a029c01b04b2094c1838553104a0c7406a812d00de05f46e7890b0022014c2fb838482fb13bc158406f80de2ec4158412d860e190433c867308ae13dc27d8fb50762067c40a812d06c205f404c825b155d03562a9825904a60c1c2af804a80a70c1c412831d0aa6006c12c82530492069c680804b8c8213f4313862b0c66138c27084ef00963e0406a8052834f0c1c22b83a7062d065e2f7856f0802301c044855308d613f407281490c5e18cc3ea840f04da0e2414382c71aa905ce2f58e2f02e6054a0c1c5eb089e0fec71341738bd60ffc2278e2682c317ac2f0414f889e00e20a1c0e50ae6100412080910286057c1e5829d09dd050e12982590eaa103a085c0110001030e44f821280bb113c1fd85c11e0d00c62648dd4805702dc2f58ccf005610040e58ca1089e21aa015c0b70bd6333c2b98b74800300ac1ad835700ba00040aa8f7b01861cf2000c03100560abc085864706aa0f4c02e81cd0d7217dc3d687b30f6a17ec3a6869b0f022be41fc80011601042e01883710216244c2fb888e82170dc4085864716c60fe45aa410b86e2042c0a1861716b5050e02e81cd08b2191c44081a70cc1042e1b88b5102060cdc1734031805600c402e41038c8e1ae434686c50f5a0cd43088c86806315cc05b81eb060e0874162402b86ae01743bd805d005601440158031055a3d1c09a83550c760dc429183a1049a02163ab8e49004500c6042802b0c7600c41e186710d720b9c08187ac80630e9c0188085005618ec35c82e70f5a042c17e83c70ce2040e08181ad07a5042e3d687b30f561a6c7af8f49051e16a41e9814f182a112457a4031805600c4042805d1b26042c1df83c3061a19c43398a23028a054402a80bd02a607ac0e08a8f0e31042e1d386470cc21eac7af87ad0d060b9c25f8103866e0a3a018c6b900621eb2042c05d0056006401887ad02161ae2018c19706e2040a015c05d005602143428d1305ca00c412140c399721faa042c02b018602140a1853f08e635dc751414381860584422802b00ba210c146814302e60e9c445815282e702143e485f70af625ac1b8895a828700ac02e88430186191c33087b30d361eb43b881610bd621140c183bf05fa0c1430584ad048a10f4226847308021c6448b8587051a17ac2b98487028607a428181a5162206fc2688a810ace1ca40b9896a8287234c0a14183874e1f24239891682c3090c061c02b1e260172015c05d00560acc29c86f305fa1b941d380c3108a0b3c35c40c392a600ae10685eb02c20fbc31d802b04ae1ae43d687871096030a0a2c1c3028a07a2015c05d1b2615cc152802b041a01740e98204805701740e98161041a00ac2f5857301120a9409a814500aa0ad41df8305036614e415681a103061c6435981cf089a105c25542b583a600ac2b982a5028a01542f581f908e21782106c16107de042c35c820d0c8e1eb46f7878716720ce42e7420d8d72191c3d68def051e2ce20fcc57310fe07ac0e4c145160d05860e48161108a17ac2fb863b0187)) (q (ReplayFast.packedGroup 6 0x38c06f802d0b1a012c26f82e70a720d2c20e87fe809701140088021012e35a400586b701be01c448b804b0a723a8c03381e68097008402280110136026400587c9074e2fa42f4816f0f221f72010c04b0016011400e802f0022097468980208097011403f804b086e22ea025c0450016012a03fc0450016004404b8d690d6e0074017825d012a18ec1a2801b0ade11cc025853900fe219c033884680ff14fc45088e50f1a20aa025c0971ad2004435b82e6808b0044022807f0a720acc054804b00160a2c34280b50f820b7c09140b5808a01fc29c82b30152012c005828b0cbe18ec3d387570ec602bc49e8e291272135404284f30662171c3ca40af8c761de43c5824d1092021464684ed1319028e11780a28153012c022800b00fe14e41598685054201e429c85690036230c12e803302aa05940c640a386fa1f2203fc0450ed21ae43d6804b001618ec3c189e50145011600880450096002c03f8a3710ca0e8412680851426041a03fc07f030e011403f800b009625444aa80a30d7213542bd80ba814724c44a6839d05cd01fe022804b00161e4449c893d05ce0cdc0864067849a212445e8084808b012c005804500ce01fc751863b05161d5c239878900360924646895a80ff019c022804b001618ec145807f03ce1d5c3c48473003612f44a1407f8a720934424808507de04d45098721057a26c2033c0450096002c0d540458096002c2b880450a72019c0f384df0dee13f43e5814d12620fbc025800b03ce0ff421281890145019e022804b0016019c29c85711d46137c37b84fd0f9605341f783fd084a062459c8453073a2532033c53907420934424861501090116025800b00ce01fc022893d127e15ec17387c91b6224d41d384ad02e6006203fc067001601fc1d88cad1ad200640e0817305321aca03fc04b00ce01fc35c87ad10b2253203fc6b90f561d943d687870c8e093423980af191a245c3e483a70196266a033c00b00ce1ae43d687b30f6a1e1c34d8781015229545298a4f0af601fa054c1cd0096002c49f87db0fb224dc26e848280cf15c4320800b00ce0c8c1d88d690032070c35c87ad0f0e02a432d84df1c46096c2d9815f1bc61722054c04b01f60332033c00b0f221ae417387b500ce0e74170878115ca15ec45f8a0c814724d4229894480ff22fc52d404b802201fc02582e50d0a02d429c80a30ad60f1c00d827f019d028e34285ab0f36128c05181850362233c05481ba81a7006c067c235034502d6025800b00fe1a1472b836a81470a9c2c887e9030209e2037c24d0109013675c87c8809701fc005804b014610dc29c804d0112030c6b4404d864218ec1a38609103623bc0a5824d0f3e199c3bc90910e1e1e2c46b804d08ba01ba051c04b00fe002c35c82e706420a4c1388255064608c479086ce809701fc05a853900960ec46b48d3f01860d9413682750fca006a025c00b009601fc05a85870a7218ec1a383210146033c25f837301121e7c3d390830e22030c3b786d501a620dc5878ae70f1a2c6a069c2ef0a7e2c34571886313d606bc36983ad1b82125c23a808d01fa0772051c5870f3e1dbc0518837154e29cc3c68a9c814714e429f830913aa29c454d821f011206bc11086d307560eb40618dc109a2125c0468241014638ca067c63b049a02140118a130c22033c41b8c41176a1e3461240cf8a7e2ea40798c1b044228b2061cd3f034102d6005804b00fe02d40a082e6816b1ae43d68771071635a40d2879105ce0e8c1388255219a2752042c63b010901fe3bd8773001602d429c80c30cb6061405588cf033a01fc0dd812907723c22061c5390c7618244778089074209340d18135010902d621b86b90f5a1dc43af87870ee6002c17380b50186033c25f842314a615cc14b40cf866a0cdc25b40c3951625743018a8d09b202ee19186c2816b161c35c87ad0ee21d7c32383470f2221641b984bf0e221f2439382ef074e0ebc1e181f104d207f433986cd1d6a071c58d8b0101a61b3a03cc2f711da0594019825d00f102be3c382250e8a20d2055c325042d012e2398f7b036e012c00d40a380b2006a03cc4730035018604c809505a9012e36d831b09521524457899504ea233a015cf130169009e1fe840e8017004402580270016196c18386f3086e01842b980b705b20c64345825304b209dc01588b7155e21cc0b581ee80c3004429886b90f5a01841e9809f0e8217dc1d940618f0e0182005c02700960044157800b060e1bcc32380cf0d721eb43c380790ae60b64345824900560ada03cc011019e1ae43da87810f661a6c3d6875f0f0e02ac1e9807901f2028a055c0cf00c30b9c19a8337191a040c4c6400b804e012c18386f3077e0ec400580b703f1002e008800b07a617dc1318af880170ec41d380610c8e19843d58f5f0f5a1e1c31d868d00160cd411f89f51a2101861d88089068e14e40a581a107361aac143824900dd009e0258027086e0d6c0308011146e0b9c0558385167635c405d40ab8bee00444f985f30185027e58485f71609018618380610de614c2029c3b701e1009e025802706b6014a030c6470155014e0088647019e19843da87810f5a1d7c1738053026e17dc4af4053866a027a013c05312a60c1c41280890c8e17bc22e804b00220abc31d834700c219843d687b30f6a1e1c3af878f0f02) (ReplayFast.packedGroup 6 0x2a402381cd0dca1634254802b0a26078c010836303ee386c74c8cdf1d35008601082011d1a3a3c66f8e16804301cc13d8020805702a4372858d0952122487486a30dbe1a74398900900e606640318047039a086401581e300d23bb47758eef1c6e11d41e78c5f08c21804223406980c60bbc04684751c7500ae0e680a90dca1634254804700d209ec01540a980e6011c183830d0422082c10783c303421f3c3388381017a10bc713406980d2031c07e810100ea3acc77c85d3042901a6874869d0d46426c81086df043202a417586d11d1a01a474540a99d12335475640478136129c38c8211041e1b9402380a380e602860d0809d8a9a161a015c02b01fa0404771402b80c643a4351909b0dbe086476e8ee300563aaa03ac0fd02023a3a023c089039a026c253871903e20844105820f0dca0f0c1c0831504f6027405080471b4e36946d087a31ffa3f52023c0471b6636e46db8fd500ea1b72023c0931faa371c0238dc48143376c6f28daf008e36f204ec09b094e1c64107821104161b941e18381062a09ec04e82811bad02760e682811ba637346d18db504ce370a049c6dd206e0b74283858681071c64041409182be13ba033c067113a27e2034c0690126124c833408f8ce204ba045c019055101fe001810a80f3267408587ee80ef1a241ca40158dce18c400a4059849a004456e404d8a9e024201fc4c7119100be1c78cbc8057023c205400b8c7600ba001c0030016240c001800b0bee241a001c0110152000c1ad804d00160d1c015803f18c230c44828bdf18ee149c60486470cc2134c28f87c90f5a36c4366808b05de12443af84b504d204643e1403f8056013401f8003001602740058059164e318c5fd813f00ed016600581c5011201e4183805880f304fc29d8c0a80b315f400583bf074e311c0b88a30805700fc001802b009a00fc001800b00b2006c036c07918ed01662a9808904a6096406a812d02f90136001835b000600fc02c803f0006065c0058307009a30c459a8a3b18ee302409e86c8809b002c026813f00f1013600580790016013202cc573016e0c1c1df8ca103d60ec40e4403f807e0d6c001403f80060c1c00589bf137a0d3435c87ab1ebe01b405540038142000c03f82e50ef6254c2aa808901a5000e0508685007e000c4108fb51cae04e2001c07f007e028400d80590d0a002c05180e102d21c7c4098002814718e40058999015e25e41798926807f00fc03f80a10d0a002c32380a30566395c29c88610d19028e00584e90c72164c34b871f0162266432d89590ff21ff449389a50f7213544bc831301ed00fe03f80a10d0a002c4c5803f05661bcc37288210a720c141d380a2807f002c058803f133102c600586970d0a141c1508480815f35a41d880fb02b90286050800b18c2002c055c5f718b9028605080a9886e002c24640a180fe002c0508113074229a404e8c3081432af42fb8ab880ff002c63b800b00f317dc638406d934a26e475c845e809b1fbc026406b982204f45214067913a390a030c43d1edd00762e081c300aa103c0588130801700740058086809f1134713403f802200fa022c44d02c100fe2a282b301c1008e07286c7080a057c282401d802200740118dcf0d6e0c1c66280608047007404b8d69001622b4488801110f610dc471831311e61954113401d804608b400e802300221dec0b64023803a00440118437007e0ec4162800b009e0e84115403f811200440058035008a0c1c0338045165e00fc58c8eb902e1019e19a839b065e2f0c5d684d30665012e2ae8aef0746285a022cb0b07362e9201ac03514ba0e74577403587420e6c53e4023803a10dc00580110096008c5978c2b18d2134c32a804480470224008800b009e002c1a383750e2a1b7431d80350c761d5c3b085b500460ce464585f7187900d661c818f006a134c0b880a1100e1f4c08281f70431012e005804a80a70934035404f968617dc59e404b982217dc60b40458b6a02fa021c4d31b0a01b201fcb2f0f7a2c2a00ec2e5003900b60c081a08043371c71b8edd007e3baa00ec07100161dcc00e819704d60c1c41284af009617b418e855301120ff406d80d50085007600e800b04d500760388773003a17ac2b7814902b2004423985530112090420088ab02ae189c319826d098213241b387e900a500763b9807102b203040058149068e0dd438b86a30c76154c0448067133a030c2c38d6903fe1e7c3b78045003a154c04480c31ad212bc3318641004219e406c825100f1007609a801109c213e40ed802d003a013c03d8d9b08c637d203cc5530112030c6b4898707b200860ff8553004213f2038c5530df50086008802080cf02ac18d84150071012e0a48159059a103c35d848a801f15bc0078484808b2f545ee8b9b143e0fdc5eb402f88a63dfc42e8b39049a2b02016c63b0ef21e2c6468085167900861f7801d8c76007442e8ac4803b18ec424885d1679002e022801100421f840058045004200443ee80971ad21adc00e80af05cd007600e8045001600440108d13012e35a431d80790fe21fd43f3878d0fad007600580450042004404b8d690d6e0074173827d0fed007600580450042004404b8d690d6e0074017825d005a012c0b2801b05ce14e4048404b808a025404b857103da011404b8021002235a400586b7003a))) (q (q (ReplayFast.packedGroup 6 0x11cc001841d10fa009404080ef014502061fe8547083a21f4012809501020ff47bd8a64812b137c1618f7b08e6000c7ab867905ae035c26d835905f20eec14d8b65007100962a3841d10fa0ff426f82c31ef6000c2198025014e23b42c680e301de385404a40a7804a10b42a3841d10fa0ff426f82c31ef6000c05380ef02221632053c14914ae3e041ad858c804b151c20e84df116614b4314817f07fa137c1618f7b0006029c012840e814f2cac04ac09500710206183808081473f0464f83e50b9a0b42050c09b029d027620f843109cd025611c82371abe3e52049c095012601aa04ac0110006027429f8094813b000c08580110ee902560c38371011d024e0018990811f2e040858b78804715c4011406380c62d0a046c05714e9022e31f8d9c80eb100423984c70a9e0a8404784c31c9d016602c8a6c80e71554095405980b22e22038c5f7001101ae008806980060d5a031c0011669017e6aa80b91ab2003a024c057024a078c0b2404796860e6c5e440018006000200bccff1685002663880471786005c488826b0bda0a7c00485e30c5e16cc31885c30b820e6400e8003171e004459e83110c7e244452183a30cce065438783ef067a2714155806a808f004459e839b18e2315431d801700062e3c01e835b18d100f632983a91c99005e01e801714862b141d28003171e004459e8311138a31c43e38047067a04d40384047958a005c52183a500222cf431f870c807b004463887c7158a000c5c78b3d062218fc00b8a43074a01ac1bd4017802e1dec4e24017802e31c2017c7e31a49005e0178c11158a004459e83a10c7e005c0018b8f0f8e225c07589c5031e1c341d083111e920cf2017c017000601444e240178022005a015c68902a5005e5628017167a0e8431f8c6900062e3c488802b0f3e2f0c7af8c55182a0e9c445815303a62712015c6530752393462a4017958a31e400c8bc3002e004459e40178c7e000c0ea8b8e801309241838cb4800f126c2e980091016005c00383d50819008601083050006364c04480d1041e10d40d0402981fa3222010c047004200a40018d93011200f46e58dc9079e0a0413d8dc3110e3712014c02b000600a401786dd20c21d2c28389910b0d00be031802b0112000c01081cd060e03147ea85930b3607c437681f703ea07cc017854d00d2066428c81e31b220124734827b1b4901263568049085e36a2017cd93011200f43b9812b0342068c21d8ca31b7e379c2958207005e0ef4119805e80c700a401583cf01120084140827b1bae221c6ed402b8006364c044803d004200ac6f5403d808e0c1c18684a90e320844105820f078606843e786710ce60e0420d879c8057041404480031b2600840e68307005603b4254803d043203140fa859b1b5637b428e8068807b12a407680890ee6000c00886dd0eda00f4034851d0a0e06d46f6859b0a8600040f2861a807b06842aa809c8057022438c8211041e1b9405040298042011c0e680290006364c0448df11bd20414254871903e20844105820f04321b946dd80931b5900a60158021008e0734044854d1be237cc2cd8029018900ae1838003011200ac10780688057008402381cd011237c46d6810503ea0864014c6dd1cd209ec6ec4021808e02a401e90e90d461b7c0e68029018a164c10c81f303ee1a7c843869d201200840398307060a000c6c980690a0e14ac2a68f470a4a14a40bf815104f600ac3a580631e863b2c6bf83bb005e1d62031c073039a337c2cd8e5313463b32015c58b1cbe3d2c2cd8f4c8053011c054803d004201cc1838029000601a42948ef704f6397c7704029839a011c054803d21d21a7c843802b19be1a748068021005201cc183830d00ea000c034854d0a5210ec0318d2119f611ec23c828104f6135c76b8edf0f463baa03ad0e90d3a402403983070e96141c001806983220f8400f89a88057011c054803d21d21a7480480031b261c642548ef9079e00aa01ec0fd01ea040477d8e3d012a1c642548ef9079e00ac3a186a700f6001c0208ce91db609cc7714021815201cc02381cd060e0c340cc81510042032407e80f5020201d477d8e3d012a078c05e87191d6611742548ef9079e00ac39d900b0592336c22383790bae176c58e8ee68057048413d8ee2804301cc0d081990152011c0e690e90d3e421c0158021012e078c38c84a9007a3bec71d8303085e3bca01ec063007a337c053817b085e3bd2031ce391cbe09ec71a4021804207ac2b680a2804300ac01090e90d4e1cbc34e8295204201cc0d085390332054405480470aea0734183830d012a02f438c845d091212a40318efb1d623a3477b84b903f6047416e81b90a2205d2031c30700e606640a8830d017a11741de90e90d4e1cbc34e873120424024182806300d23abc66a827b1dbd01a622e83cf18be111c2eb85f10bb612ec77381770115018e7478e8b09760f3c62f85f1088d00ae87486a30dbe1a7c843869d0e62402403981a10a7206640a880a9008e15d40e68307061a08641b181f300c63a0c0018d930e3212a40158e81017a317c3a5845d0ba23cbc1ae4063a1d21a8c36f81cd06c61a7c8438073034206640548047012e078c38c84a900563a9c7108303085e3a82015c02b1c3e397c13d8e18805700f4053842f0325008687486a30dbe1a7c84380730332) (ReplayFast.packedGroup 6 0x640108007000600dc11e808f07e6022c1d08653062213543bb8757001a1e542b28041001e16cc21e81d30bce0a8c02e86ca806f007400c80030386069401380111542008402680610b66003c0e98056804f00440274005803a001406e81bd087e007400c800700ca015402240059ad2007400c8021000e07ac0f481bd026a009c21e8315000a02b4084845507c60f7421d853900ce010435f800f00a23c0c5508043006e027c1d08f6e80cf153400740058156001405e807706560252013c01d003206f4003802700cb0514007402780aa1782003c665000e009c00c40538036014c004401d8046007437386311731007600e802280c315ec01580290ca60c4426a8fa31de1007600e8b9880bf134c279405b92a6003a02cc77b001d007604b801c80af02640ef404f809a018a00dc01b00d9013600d8070808f006c02340178036005a004c01b001100d600d80348097006c0334049803633fa021c01b061d010600d8e30807f006c61e403b80362f9a01cc01b149100de00d8a988067006c5654031803631ba016c01b179100ae00d8b928053006c60b4023803609aa00fc089034606642a689a900ca007c016401b8022006c001807f170e17dc5c1401b80fe0dc4089400f802201a2003c00710e1002e007800b00d5003e043800b8046006c0058021000615bc239855308d6056c09a800f0bde17ac1908029064222543d3879f0eee42440158033010a01bc01880590cb22a92019c18713f22bbc1fb8b1880631d5c3c4879f010a01bc02c8ac90622158a015cc75166e28f45de8223157d00a603f80930141003e0078003004600ac03f801b08d6056c23983710065003e015846b02b6008c00d863908020564014800f087a002c190856f0aa613f4268802108e612fc7b7402b801611ac0ad801b00460084001802b030e27e4577820315b900ae00d840108d60564014800f087a002c0ad83210ade154c27e84d1004218fc7b7802308e62672014c56f0802301c15f855309fa1344235815b0046006c005800308e6039c28b802900fe191c04980a28053225401084cb0096291c04087a70b6e1ddc7b5856121020dfc03c4023805600a4011402b8ce20a82014c4c70ade2582011c04d0ade00fc02b854f003600440d9401b8d5e100473280688017002c00d80230802004c018856f180e0d44795887f016e00a400c40238ade1004005801b0026301c0a6815f0056008c0488039006e02dc00c844f030601542104037801615bc200801b0026301c0158023086a051a015c15f0802004c018856f180e00dc01d8d55005300a4015403b816e078c05580188037002c2008e6506be0134263870900fa053404a80490155002e200803b0a9e013400d88f501ca17bc07f8a5709c6002c074403b88e600ec2f7804100fe024c17380110d2d01060438473133a000c265803b0bde0084200856f0aa611ac0ac815b09fa039444a806709a21e9c3cf87771ebe15840d28397074e1a0a01dc4730076267400888950082021a005c1630ade301c3d8800b14ae017a020c56f0802301c010855308d6056415f84fd14ae13440338061001d00ee239864700fe18e42b78401180e024c33087af002201ac23582bf14ae1a5c3ab403394022de45b4809d15ad00b676383d8804300b4001810b004100b60388c5a80531304027402180221d9a00dc0750099002e01982a30652357c055400180021762003cd7d014a09ec0398083001619bc0468281005a000c27a80290a7210bc21384350036324c69880071a71006e00584cb0036325464c821b1935006e020807b0d3a4034010801b1a2a001c69040219a9e026c408401b81fa010403d86a30e2e1b7c320830d060e002c33b86370cea190c6c380af0042129c01d805b003600241bb810f014e02a41268c330086302a057cd531cbe360a046c089010501ce33782f5078500b633b866f0aaa16ac039802d0f7501e65e485f3178d00ee30e86751ae500a61868307060a002c337871903e20f0c01d82b90412066403c8d2d194a343c01483d7039a023466140a58006188405240838c8601a603480868017190c005806900160c341838305050a09ec14086770c32188433a861f1e8a15345c280af0106105c296802101a2129c02d801a815f18845958d96801709ec31080871e8a002c052cb2b1219002e140827b050a0c1418380870a9a2e1430e86190cea190c30f8083082e14b401080d1094e019c21d85e107de002c2cb409b9a9e174c6bf40998132026c05240ab86521aa2054c5b50b7a31d2053c0350032019a051c4770d19028646d868c813b0e8c53440958ae617ac713848701660282013c09901361792012c011012a100c1f78025000602740858009004e069c7ab8165024e049405186e71096012c44a8f7c804f137c2a3811b029a025420183fd0146145c01386c68147000c04e810b04d502762468025804a02560d38e66804f17b408a4025834e00942f683fd09be0b0c7ab8149022e009c01c80990bc5009e01285ed0a2900962398f7b004a006c1354025804a0ff426f82c3000616fc0138393046e22a40be402780060bc401285bf07fa137c16185470c82009c11d8039059a05fc04e819e804f3dec2a3802702fe052409988c11166107c0cd4027800600942df802681032e246318c4f007a2ef2012cf7b0a8e)) (q (ReplayFast.packedGroup 3 0xac1888653000e0082000c0290c7a00ec3d387630cce1c3c0088063003a004c007802d003600041308135002e000c00f40138026006401c803f027a017a012c003005500761fa801a8033004c00c400789aa001c7b54019809a009c001800b00920cb4025863f0eae3e8400c400b8022002a00cc019003a006a005c0250032225400d800b026a000c3ab8fa1009a007600080631ad600aa00cc0350026012a005c0250a8e137c390811b00360fbc008804b0d420022003c7a70eee001a002c05900160012009c00d004e0e84029400580260012006c01d009a00ca003c5b3005d00162b98005034a009c0088aa1003a) (q (ReplayFast.packedGroup 2 0x1340008011000b018c02383a30742003401c40018002003c0028007006200a431e87a70ec6004c01f8c8b026a1ccc00b4013805218f400380310f3e1dbc0078019004234940e8843d034a0054011400f805a00a431e80070062009401e8020800f016c000c003002200a4031802300020d6c01885ed0c7a) (ReplayFast.packedGroup 1 0x12006c2da8011112a001400080030f3e0134031802b0cae0082002c011009a0012000c0090002002c2fb803e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31772 : (runProg 6 (evenMask 217) (s31772,get4 s31772 0) p31772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h55 h63 h64 h80 h84 h94 h96 h100 h109 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4030 u12 12) u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),(R Z4960 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R Z5771 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u55 Z2838 55),Z6888,(R u55 Z2838 55),(R u55 Z2838 55)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4329,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5259,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1973,Z5886,Z1973,Z1973⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7181,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4668 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5375,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2186,Z6260,Z2186,Z2186⟩,⟨Z3534,(R Z7483 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z525,(R (R Z4853 u12 12) u114 114),Z525,Z525⟩,⟨Z1461,(R Z5492 u124 124),Z1461,Z1461⟩,⟨(R u63 Z2413 63),Z6636,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z784 u12 12) u32 32),Z5012,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u100 Z1849 100),(R (R Z5794 u109 109) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2953 121),Z6911,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z264,Z4396,Z264,Z264⟩,⟨Z1064,Z5281,Z1064,Z1064⟩,⟨(R u71 Z2010 71),Z6008,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z405 1),(R Z4740 u12 12),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R Z5393 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R Z6322 u80 80),Z2225,Z2225⟩,⟨Z3594,Z7619,Z3594,Z3594⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4874 u12 12) u124 124),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u62 Z1518 62),Z5547,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6749 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4200,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5048 u115 115) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R (R Z5818 u109 109) u115 115),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6963,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z298,Z4564,Z298,Z298⟩,⟨(R Z1101 u54 54),(R Z5303 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2057 100),Z6084,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3413,Z7364,Z3413,Z3413⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4778 u12 12) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5413 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2254,Z6404,Z2254,Z2254⟩,⟨Z3649,Z7727,Z3649,Z3649⟩⟩,⟨⟨Z628,(R (R Z4894 u12 12) u115 115),Z628,Z628⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5578 u115 115) u120 120),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u121 Z2550 121),Z6776,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3876⟩⟩,⟨⟨⟨Z87,Z4276,Z87,Z87⟩,⟨Z935,(R Z5214 u109 109),Z935,Z935⟩,⟨Z1928,(R (R Z5840 u114 114) u120 120),Z1928,Z1928⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7076 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4614 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6180,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3473,(R Z7417 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z485,(R (R Z4797 u12 12) u124 124),Z485,Z485⟩,⟨Z1386,Z5469,Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z6476,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R Z678 u46 46),(R Z4935 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1695 65),(R Z5743 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2766 u119 119),Z6833,(R Z2766 u119 119),(R Z2766 u119 119)⟩,(R Z3988 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4042 u12 12) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4968,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5776 u114 114) u120 120),Z1765,Z1765⟩,⟨(R u55 Z2888 55),Z6893,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4336,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,(R Z5266 u124 124),Z1023,Z1023⟩,⟨Z1977,Z5918,Z1977,Z1977⟩,⟨Z3318,(R Z7193 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4688 u114 114) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R Z5379 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨Z3550,Z7533,Z3550,Z3550⟩⟩,⟨⟨Z540,(R Z4861 u12 12),Z540,Z540⟩,⟨(R Z1471 u61 61),(R (R Z5497 u114 114) u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2449 u109 109),Z6660,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4092 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z5018 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1853 100),(R Z5799 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4412 u120 120),Z270,Z270⟩,⟨Z1073,(R (R Z5287 u109 109) u115 115),Z1073,Z1073⟩,⟨(R u71 Z2021 71),Z6032,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,Z7287,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u12 12) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5398 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z6328 u80 80),Z2233,Z2233⟩,⟨Z3609,Z7661,Z3609,Z3609⟩⟩,⟨⟨Z603,(R (R Z4879 u12 12) u109 109),Z603,Z603⟩,⟨(R u63 Z1566 63),(R Z5554 u115 115),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2502 u80 80),Z6756,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4224 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R (R Z5054 u120 120) u124 124),Z864,Z864⟩,⟨Z1895,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1895,Z1895⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4570 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5308 u124 124),Z1108,Z1108⟩,⟨(R u100 Z2069 100),Z6108,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3427,Z7377,Z3427,Z3427⟩⟩,⟨⟨Z470,(R (R Z4782 u12 12) u124 124),Z470,Z470⟩,⟨(R u28 Z1342 28),Z5422,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2272,Z6424,Z2272,Z2272⟩,⟨Z3665,Z7784,Z3665,Z3665⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4901 u12 12) u120 120) u124 124),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1659,(R (R Z5584 u120 120) u124 124),Z1659,Z1659⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6786 u80 80),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4282 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z5218,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5845 u115 115) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3195 126),Z7139,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4632 u109 109) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5334 u114 114),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨Z3498,(R Z7438 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z489,(R Z4804 u12 12),Z489,Z489⟩,⟨(R Z1390 u92 92),(R Z5475 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3719⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4942,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5753 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2771 u119 119),Z6863,(R Z2771 u119 119),(R Z2771 u119 119)⟩,(R Z4008 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z4974 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),(R (R Z5781 u115 115) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2945 57),Z6897,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4348 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5271 u114 114),Z1044,Z1044⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5968,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3322,Z7223,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4704 u115 115) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5384 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z6284,Z2204,Z2204⟩,⟨Z3581,Z7582,Z3581,Z3581⟩⟩,⟨⟨Z545,(R (R Z4865 u12 12) u120 120),Z545,Z545⟩,⟨Z1487,(R Z5504 u124 124),Z1487,Z1487⟩,⟨(R (R Z2453 u109 109) u127 127),Z6714,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4102 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),(R (R Z5031 u109 109) u115 115),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1859 100),(R (R Z5804 u114 114) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2962 121),Z6928,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4524 u109 109),Z290,Z290⟩,⟨Z1077,(R Z5293 u115 115),Z1077,Z1077⟩,⟨Z2038,Z6048,Z2038,Z2038⟩,⟨Z3378,(R Z7301 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R Z4768 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1290 28),(R (R Z5403 u114 114) u115 115),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2238,Z6350,Z2238,Z2238⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩,⟨⟨Z611,(R (R Z4884 u12 12) u115 115),Z611,Z611⟩,⟨(R u96 Z1580 96),(R Z5562 u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2506 u80 80),Z6761,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4244 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z5198,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1909,(R (R Z5828 u109 109) u115 115),Z1909,Z1909⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7011,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4584 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5317,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨Z3445,Z7384,Z3445,Z3445⟩⟩,⟨⟨Z477,(R Z4789 u12 12),Z477,Z477⟩,⟨(R u28 Z1347 28),Z5454,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,Z6432,Z2281,Z2281⟩,⟨Z3675,Z7834,Z3675,Z3675⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5715 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u55 Z2630 55),Z6795,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4297,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u115 115),Z5226,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1957,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1957,Z1957⟩,⟨(R u126 Z3201 126),Z7160,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4642 u109 109) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5363,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u46 46),Z6212,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3505,(R Z7457 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z493,(R (R Z4808 u12 12) u115 115),Z493,Z493⟩,⟨(R u28 Z1398 28),(R Z5479 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2393 126),Z6576,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3735⟩,⟨⟨Z705,(R Z4946 u114 114),Z705,Z705⟩,⟨Z1718,Z5757,Z1718,Z1718⟩,⟨(R u55 Z2826 55),Z6869,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4016 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4065,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z5007 u115 115),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1817 u115 115),(R (R Z5790 u109 109) u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2949 121),Z6904,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4360 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5275 u124 124),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,Z7259,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z4734 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5388 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,(R Z6304 u80 80),Z2220,Z2220⟩,⟨Z3586,Z7606,Z3586,Z3586⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z4870 u12 12) u114 114),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1498 u94 94),Z5538,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2463,Z6725,Z2463,Z2463⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4116 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z5043 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5809 u115 115) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6939 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,Z4554,Z294,Z294⟩,⟨Z1084,(R (R Z5298 u114 114) u115 115),Z1084,Z1084⟩,⟨(R Z2052 u36 36),Z6068,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨Z447,(R Z4774 u12 12),Z447,Z447⟩,⟨(R u28 Z1302 28),(R Z5408 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩,⟨⟨Z621,(R (R (R Z4889 u12 12) u114 114) u115 115),Z621,Z621⟩,⟨(R u96 Z1585 96),(R Z5573 u114 114),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2515 57),Z6770,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z5203 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u109 109),(R (R Z5833 u109 109) u124 124),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3034 57),Z7050,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4596,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R Z5322 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,(R Z7405 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z481,(R (R Z4793 u12 12) u114 114),Z481,Z481⟩,⟨Z1379,(R Z5465 u109 109),Z1379,Z1379⟩,⟨Z2308,Z6460,Z2308,Z2308⟩,Z3691⟩,⟨⟨Z664,(R Z4931 u114 114),Z664,Z664⟩,⟨Z1680,(R Z5733 u115 115),Z1680,Z1680⟩,⟨(R u55 Z2731 55),Z6812,(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R Z3981 u12 12)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4306 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),Z5231,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1968,(R (R Z5864 u115 115) u124 124),Z1968,Z1968⟩,⟨(R u126 Z3207 126),Z7175,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4660,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5368 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6240,Z2171,Z2171⟩,⟨Z3521,(R Z7469 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4820 u12 12) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1447,(R Z5488 u114 114),Z1447,Z1447⟩,⟨Z2403,Z6604,Z2403,Z2403⟩,Z3756⟩,⟨⟨(R u7 Z714 7),(R Z4950 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),(R (R Z5763 u109 109) u115 115),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u55 Z2831 55),Z6884,(R u55 Z2831 55),(R u55 Z2831 55)⟩,(R (R Z4025 u12 12) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4034 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4961 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1753 100),(R Z5772 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6889,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u84 Z184 84),Z4330,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5261,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1974,Z5890,Z1974,Z1974⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7182,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4676 u114 114) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1210 96),(R Z5376 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨Z3545,Z7495,Z3545,Z3545⟩⟩,⟨⟨Z526,(R (R Z4854 u12 12) u115 115),Z526,Z526⟩,⟨Z1464,(R (R Z5494 u114 114) u115 115),Z1464,Z1464⟩,⟨(R u63 Z2415 63),Z6642,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z5014,Z811,Z811⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5796 u114 114),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2954 121),Z6912,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R Z4398 u114 114),Z267,Z267⟩,⟨Z1067,(R Z5282 u120 120),Z1067,Z1067⟩,⟨(R u71 Z2012 71),Z6014,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3355,Z7267,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R Z5394 u109 109) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,(R Z6324 u80 80),Z2226,Z2226⟩,⟨Z3595,Z7627,Z3595,Z3595⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z4876 u12 12) u109 109),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u62 Z1519 62),(R Z5548 u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2482,Z6750,Z2482,Z2482⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z5049 u115 115) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5819 u109 109),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6965,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4566 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u54 54),(R (R Z5304 u115 115) u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2058,Z6090,Z2058,Z2058⟩,⟨Z3415,Z7366,Z3415,Z3415⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4779 u12 12) u115 115),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5415 u120 120) u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6408,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3651,Z7777,Z3651,Z3651⟩⟩,⟨⟨Z631,(R (R (R Z4895 u12 12) u115 115) u120 120),Z631,Z631⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z5579 u115 115) u124 124),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u121 Z2551 121),(R Z6779 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4277,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z5215,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R (R Z5841 u114 114) u124 124),Z1931,Z1931⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7089,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4616 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5331,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u121 Z2119 121),Z6184,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,(R Z7418 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z486,(R Z4799 u12 12),Z486,Z486⟩,⟨Z1387,(R Z5470 u120 120),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),Z6484,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z683,Z4937,Z683,Z683⟩,⟨(R u65 Z1698 65),(R (R Z5745 u115 115) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2767 u119 119),Z6850,(R Z2767 u119 119),(R Z2767 u119 119)⟩,(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4044 u12 12) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z746 71),Z4969,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),(R (R Z5777 u114 114) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z194,(R Z4340 u109 109),Z194,Z194⟩,⟨Z1025,Z5268,Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z5930,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R Z7195 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z4696 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),(R Z5380 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6272,Z2194,Z2194⟩,⟨Z3564,Z7541,Z3564,Z3564⟩⟩,⟨⟨Z541,(R (R Z4862 u12 12) u114 114),Z541,Z541⟩,⟨(R Z1472 u61 61),(R Z5499 u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6664,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5022,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5800 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2959 121),Z6923,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R Z4414 u124 124),Z287,Z287⟩,⟨Z1074,(R Z5288 u109 109),Z1074,Z1074⟩,⟨(R Z2024 u119 119),Z6036,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3373,(R Z7294 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R Z4747 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z6332 u80 80),Z2234,Z2234⟩,⟨Z3610,Z7662,Z3610,Z3610⟩⟩,⟨⟨Z605,(R (R (R Z4880 u12 12) u109 109) u120 120),Z605,Z605⟩,⟨(R u63 Z1568 63),Z5555,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2503 u80 80),Z6757,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4228,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,Z5193,Z871,Z871⟩,⟨Z1897,(R (R Z5824 u109 109) u114 114),Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z7003,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4576,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R Z5310 u120 120) u124 124),Z1114,Z1114⟩,⟨Z2071,(R Z6112 u80 80),Z2071,Z2071⟩,⟨Z3428,Z7378,Z3428,Z3428⟩⟩,⟨⟨Z472,(R Z4784 u12 12),Z472,Z472⟩,⟨(R u28 Z1343 28),Z5424,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2273 100),Z6426,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3670,Z7818,Z3670,Z3670⟩⟩,⟨⟨(R Z651 u109 109),Z4921,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5711 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6787 u80 80),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4284 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5219 u120 120),Z943,Z943⟩,⟨Z1951,(R Z5847 u120 120),Z1951,Z1951⟩,⟨(R u126 Z3197 126),Z7146,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4634 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5335 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6204,Z2145,Z2145⟩,⟨Z3500,(R Z7454 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z490,(R (R Z4805 u12 12) u109 109),Z490,Z490⟩,⟨(R Z1391 u92 92),(R Z5476 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2388 126),Z6516,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3722⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4943,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5754,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2806 126),Z6864,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4058,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z754 u80 80),Z4975,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,(R Z5783 u120 120),Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z6898,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4350 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5272 u115 115),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,Z7224,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z370 71),(R Z4716 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5385 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z6296 u80 80),Z2207,Z2207⟩,⟨Z3582,Z7599,Z3582,Z3582⟩⟩,⟨⟨Z574,(R (R Z4866 u12 12) u124 124),Z574,Z574⟩,⟨(R Z1495 u94 94),(R (R Z5506 u120 120) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R (R Z5033 u109 109) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5805 u114 114) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2963 121),Z6929,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,Z4528,Z291,Z291⟩,⟨Z1078,Z5294,Z1078,Z1078⟩,⟨Z2044,Z6052,Z2044,Z2044⟩,⟨Z3382,(R Z7302 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z436,(R Z4769 u12 12),Z436,Z436⟩,⟨(R u28 Z1291 28),(R Z5404 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2239,Z6352,Z2239,Z2239⟩,⟨Z3627,Z7675,Z3627,Z3627⟩⟩,⟨⟨Z615,(R Z4885 u12 12),Z615,Z615⟩,⟨(R u96 Z1581 96),(R (R Z5563 u109 109) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2507,(R Z6764 u80 80),Z2507,Z2507⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4248 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z5200 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1918 u109 109),(R (R (R Z5829 u109 109) u115 115) u120 120),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7018,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4590 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5318,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z6128,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,Z7385,Z3446,Z3446⟩⟩,⟨⟨Z478,(R Z4790 u12 12),Z478,Z478⟩,⟨(R u28 Z1349 28),(R Z5459 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2283 100),Z6438,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3677,Z7837,Z3677,Z3677⟩⟩,⟨⟨Z655,Z4927,Z655,Z655⟩,⟨(R u1 Z1675 1),(R Z5720 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u55 Z2632 55),Z6797,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3886⟩⟩,⟨⟨⟨Z141,Z4299,Z141,Z141⟩,⟨(R u84 Z997 84),Z5228,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1963,(R (R Z5857 u114 114) u120 120),Z1963,Z1963⟩,⟨(R u126 Z3202 126),Z7167,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z334,(R (R Z4644 u109 109) u124 124),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5364,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),Z6216,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3506,(R Z7462 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z514 u12 12),(R Z4809 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R Z5482 u109 109) u114 114),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨(R u126 Z2394 126),Z6580,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3737⟩,⟨⟨(R u7 Z707 7),(R Z4947 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R Z5758 u120 120),Z1720,Z1720⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6870,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R (R Z4018 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),Z5008,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1846 100),(R (R Z5791 u109 109) u115 115),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2950 121),Z6908,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4362 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5277 u109 109),Z1054,Z1054⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6002,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3335,Z7260,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4735 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5390 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,(R Z6308 u80 80),Z2221,Z2221⟩,⟨Z3589,Z7607,Z3589,Z3589⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4871 u12 12) u115 115),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u62 Z1507 62),(R Z5540 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2472,Z6728,Z2472,Z2472⟩,Z3829⟩⟩,⟨⟨⟨Z35,Z4192,Z35,Z35⟩,⟨(R u65 Z847 65),(R (R Z5044 u114 114) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1866 100),(R Z5812 u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6940 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,Z4556,Z295,Z295⟩,⟨Z1088,(R Z5299 u114 114),Z1088,Z1088⟩,⟨(R Z2053 u36 36),Z6076,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3388,Z7334,Z3388,Z3388⟩⟩,⟨⟨Z458,(R Z4775 u12 12),Z458,Z458⟩,⟨Z1305,(R (R Z5409 u115 115) u120 120),Z1305,Z1305⟩,⟨Z2243,Z6376,Z2243,Z2243⟩,⟨Z3644,Z7712,Z3644,Z3644⟩⟩,⟨⟨Z623,(R (R Z4890 u12 12) u114 114),Z623,Z623⟩,⟨(R Z1605 u127 127),(R (R Z5574 u114 114) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2516 57),Z6773,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4260,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z5205 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1923 u109 109),(R (R (R Z5835 u109 109) u120 120) u124 124),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z3060 121),Z7059,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4598 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5324 u120 120),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6160,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3470,(R Z7406 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z482,(R (R Z4794 u12 12) u115 115),Z482,Z482⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨Z2310,Z6468,Z2310,Z2310⟩,Z3696⟩,⟨⟨(R Z675 u46 46),(R Z4932 u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1689 65),(R Z5735 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u55 Z2735 55),Z6813,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z3983 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4308 u124 124),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5232 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1969,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1969,Z1969⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7176,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4662 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5370 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨Z3522,(R Z7474 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z519,(R (R Z4821 u12 12) u115 115),Z519,Z519⟩,⟨Z1450,(R Z5489 u115 115),Z1450,Z1450⟩,⟨(R u63 Z2404 63),Z6608,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3758⟩,⟨⟨(R u7 Z716 7),Z4952,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1739 100),(R Z5768 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6885,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4026 u12 12) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4962,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R (R Z5774 u114 114) u115 115),Z1756,Z1756⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6890,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R u100 Z185 100),Z4332,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5263 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1975,Z5898,Z1975,Z1975⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7184,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4683 u114 114) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5377 u115 115),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2188,Z6268,Z2188,Z2188⟩,⟨Z3546,Z7506,Z3546,Z3546⟩⟩,⟨⟨Z529,(R (R Z4857 u12 12) u124 124),Z529,Z529⟩,⟨(R Z1469 u61 61),(R Z5495 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2434,Z6644,Z2434,Z2434⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z5016 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1851 100),(R Z5797 u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2955 121),Z6913,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4402 u115 115),Z268,Z268⟩,⟨Z1070,(R Z5283 u124 124),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z6018,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R Z4744 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5395 u109 109) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,(R Z6325 u80 80),Z2228,Z2228⟩,⟨Z3596,Z7637,Z3596,Z3596⟩⟩,⟨⟨Z599,(R (R (R Z4877 u12 12) u109 109) u114 114),Z599,Z599⟩,⟨(R u62 Z1520 62),(R Z5549 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2485,Z6751,Z2485,Z2485⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z5051 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R (R Z5820 u109 109) u120 120),Z1893,Z1893⟩,⟨Z3018,Z6967,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R Z4568 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R (R Z5305 u115 115) u124 124),Z1103,Z1103⟩,⟨(R u100 Z2061 100),Z6092,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3422,Z7367,Z3422,Z3422⟩⟩,⟨⟨Z467,(R Z4780 u12 12),Z467,Z467⟩,⟨(R (R Z1340 u92 92) u94 94),Z5420,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2269,Z6416,Z2269,Z2269⟩,⟨Z3661,Z7782,Z3661,Z3661⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4896 u12 12) u115 115) u124 124),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5581 u120 120),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6780 u80 80),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4278,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R Z5216 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z5843 u115 115),Z1937,Z1937⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7101,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4624 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5332 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6188,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3491,(R Z7428 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z487,(R Z4802 u12 12),Z487,Z487⟩,⟨(R Z1388 u92 92),(R Z5473 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6500,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z696,Z4938,Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z5747 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2769 u119 119),Z6851,(R Z2769 u119 119),(R Z2769 u119 119)⟩,(R Z3992 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4053,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4972,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u36 36),(R Z5779 u115 115),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4344,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1028,(R Z5269 u109 109),Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z5942,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3320,(R Z7196 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4700 u115 115) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5382 u109 109),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2196,Z6276,Z2196,Z2196⟩,⟨Z3566,Z7561,Z3566,Z3566⟩⟩,⟨⟨Z543,(R (R Z4863 u12 12) u115 115),Z543,Z543⟩,⟨Z1484,(R (R Z5500 u115 115) u120 120),Z1484,Z1484⟩,⟨(R (R Z2451 u109 109) u127 127),Z6680,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4098 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z5024 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5802 u114 114) u115 115),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2960 121),Z6924,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,(R Z4416 u124 124),Z288,Z288⟩,⟨Z1075,(R (R Z5289 u109 109) u120 120),Z1075,Z1075⟩,⟨Z2030,Z6040,Z2030,Z2030⟩,⟨Z3375,(R Z7298 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4748 u12 12) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5400 u120 120),Z1288,Z1288⟩,⟨Z2236,(R Z6338 u80 80),Z2236,Z2236⟩,⟨Z3611,Z7667,Z3611,Z3611⟩⟩,⟨⟨Z606,(R (R (R Z4881 u12 12) u109 109) u124 124),Z606,Z606⟩,⟨(R u63 Z1569 63),(R Z5557 u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2504 u80 80),Z6758,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4230 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z5194,Z882,Z882⟩,⟨Z1900,(R (R (R Z5825 u109 109) u114 114) u120 120),Z1900,Z1900⟩,⟨(R u57 Z3022 57),Z7005,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4578 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z5313,Z1118,Z1118⟩,⟨(R u100 Z2074 100),Z6116,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3441,Z7379,Z3441,Z3441⟩⟩,⟨⟨Z473,(R Z4785 u12 12),Z473,Z473⟩,⟨(R u28 Z1344 28),(R Z5425 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2277 100),Z6428,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3672,Z7819,Z3672,Z3672⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5712 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),Z6793,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4288,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z5220 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1953,(R Z5848 u124 124),Z1953,Z1953⟩,⟨(R u126 Z3198 126),Z7155,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4636 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5337 u120 120),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2151,Z6208,Z2151,Z2151⟩,⟨Z3501,(R Z7455 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z491,(R Z4806 u12 12),Z491,Z491⟩,⟨(R Z1392 u92 92),Z5477,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2390 126),Z6524,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3727⟩,⟨⟨(R Z703 u94 94),(R Z4944 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,(R Z5755 u114 114),Z1706,Z1706⟩,⟨(R u126 Z2807 126),Z6865,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4012 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z762,(R Z4976 u120 120),Z762,Z762⟩,⟨(R u100 Z1793 100),(R Z5784 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4352 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5273,Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,Z7232,Z3325,Z3325⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4722 u120 120) u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),Z5386,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z6298 u80 80),Z2212,Z2212⟩,⟨Z3583,Z7601,Z3583,Z3583⟩⟩,⟨⟨Z576,(R (R Z4868 u12 12) u109 109),Z576,Z576⟩,⟨(R Z1496 u94 94),Z5533,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z5037 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5807 u115 115),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2964 121),(R Z6933 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,Z4540,Z292,Z292⟩,⟨Z1079,(R Z5295 u120 120),Z1079,Z1079⟩,⟨Z2045,Z6056,Z2045,Z2045⟩,⟨Z3384,(R Z7304 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z440,(R Z4770 u12 12),Z440,Z440⟩,⟨(R u28 Z1299 28),(R (R Z5405 u114 114) u120 120),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2240,Z6356,Z2240,Z2240⟩,⟨Z3632,Z7682,Z3632,Z3632⟩⟩,⟨⟨Z618,(R (R Z4886 u12 12) u120 120),Z618,Z618⟩,⟨(R u96 Z1582 96),(R Z5567 u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2509 57),Z6765,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4254,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5201,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1919 u109 109),(R (R (R Z5830 u109 109) u115 115) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3032 57),Z7031,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4592 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z5320,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6136,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3456,Z7392,Z3456,Z3456⟩⟩,⟨⟨Z479,(R (R Z4791 u12 12) u109 109),Z479,Z479⟩,⟨(R u28 Z1350 28),(R Z5461 u120 120),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u100 Z2286 100),Z6440,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3689,Z7843,Z3689,Z3689⟩⟩,⟨⟨Z657,Z4928,Z657,Z657⟩,⟨(R u1 Z1677 1),(R Z5723 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2637 u52 52),Z6800,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3914⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4300,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z999 84),(R Z5229 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1965,(R (R Z5858 u114 114) u124 124),Z1965,Z1965⟩,⟨(R u126 Z3204 126),(R Z7173 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4652 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5365 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u46 46),Z6224,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3517,(R Z7463 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4810 u12 12) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R Z5484 u109 109),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,Z3738⟩,⟨⟨(R u7 Z710 7),Z4948,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z5759 u124 124),Z1729,Z1729⟩,⟨(R u55 Z2829 55),Z6871,(R u55 Z2829 55),(R u55 Z2829 55)⟩,(R (R Z4020 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z781 u12 12) u32 32),(R Z5009 u120 120),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5792 u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2951 121),Z6909,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R Z4364 u124 124),Z247,Z247⟩,⟨Z1056,Z5278,Z1056,Z1056⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6005,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R Z4736 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R (R Z5391 u109 109) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z6316 u80 80),Z2222,Z2222⟩,⟨Z3591,Z7615,Z3591,Z3591⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4872 u12 12),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 Z1509 62),Z5542,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6742,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R Z5045 u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z5814 u120 120) u124 124),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6941 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,(R Z4560 u109 109),Z296,Z296⟩,⟨(R Z1098 u54 54),(R (R Z5300 u114 114) u120 120),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2054,Z6077,Z2054,Z2054⟩,⟨Z3390,Z7337,Z3390,Z3390⟩⟩,⟨⟨Z459,(R (R Z4776 u12 12) u109 109),Z459,Z459⟩,⟨Z1313,(R (R Z5410 u115 115) u124 124),Z1313,Z1313⟩,⟨Z2245,Z6380,Z2245,Z2245⟩,⟨Z3645,Z7718,Z3645,Z3645⟩⟩,⟨⟨Z625,(R (R (R Z4891 u12 12) u114 114) u120 120),Z625,Z625⟩,⟨(R u96 Z1641 96),(R (R Z5575 u114 114) u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 Z2518 57),Z6774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4272,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u114 114),(R Z5206 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1924,(R (R Z5838 u114 114) u115 115),Z1924,Z1924⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7062,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4602 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5325 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z6172,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3471,(R Z7414 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z483,(R Z4795 u12 12),Z483,Z483⟩,⟨Z1384,(R Z5467 u114 114),Z1384,Z1384⟩,⟨Z2313,Z6469,Z2313,Z2313⟩,Z3707⟩,⟨⟨(R Z676 u46 46),Z4933,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1692 65),(R Z5736 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6818,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4316,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5233 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1971,(R (R Z5869 u120 120) u124 124),Z1971,Z1971⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7177,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4664 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5373,Z1182,Z1182⟩,⟨Z2183,Z6245,Z2183,Z2183⟩,⟨Z3524,(R Z7475 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z522,(R Z4822 u12 12),Z522,Z522⟩,⟨Z1455,Z5490,Z1455,Z1455⟩,⟨(R u63 Z2407 63),Z6632,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3759⟩,⟨⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),(R Z5769 u115 115),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u63 (R u55 Z2834 55) 63),(R Z6886 u80 80),(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R (R Z4027 u12 12) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4038 u12 12) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z4963 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u114 114),(R Z5775 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6892,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4334,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5265 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1976,Z5902,Z1976,Z1976⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4684 u114 114) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5378,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2189,Z6269,Z2189,Z2189⟩,⟨Z3547,Z7516,Z3547,Z3547⟩⟩,⟨⟨Z535,(R Z4859 u12 12),Z535,Z535⟩,⟨(R Z1470 u61 61),(R (R Z5496 u114 114) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6656,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5017,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5798,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,Z4408,Z269,Z269⟩,⟨Z1072,(R Z5285 u109 109),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4745 u12 12) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5397 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,(R Z6326 u80 80),Z2232,Z2232⟩,⟨Z3606,Z7654,Z3606,Z3606⟩⟩,⟨⟨Z602,(R (R (R Z4878 u12 12) u109 109) u115 115),Z602,Z602⟩,⟨Z1553,Z5552,Z1553,Z1553⟩,⟨Z2488,Z6755,Z2488,Z2488⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4220,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z5052 u124 124),Z859,Z859⟩,⟨Z1894,(R (R Z5821 u109 109) u124 124),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6974,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4569 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5307 u120 120),Z1105,Z1105⟩,⟨(R u100 Z2067 100),Z6104,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3425,Z7371,Z3425,Z3425⟩⟩,⟨⟨Z469,(R (R Z4781 u12 12) u120 120),Z469,Z469⟩,⟨Z1341,Z5421,Z1341,Z1341⟩,⟨(R u100 Z2270 100),Z6420,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4899 u12 12) u124 124),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R Z5582 u124 124),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2570,(R Z6784 u80 80),Z2570,Z2570⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4280,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R Z5217 u115 115),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5844 u115 115) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7112,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4628 u109 109) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5333,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6192,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3493,(R Z7429 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z488,(R Z4803 u12 12),Z488,Z488⟩,⟨(R Z1389 u92 92),Z5474,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2321 u61 61),Z6508,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3718⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4941,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5750 u120 120) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2770,Z6852,Z2770,Z2770⟩,(R Z3996 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4055,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z4973 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u36 36),(R (R Z5780 u115 115) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4346 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5270,Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5964,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,(R Z7197 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4702 u115 115) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5383,Z1235,Z1235⟩,⟨Z2198,Z6282,Z2198,Z2198⟩,⟨Z3570,Z7572,Z3570,Z3570⟩⟩,⟨⟨Z544,(R Z4864 u12 12),Z544,Z544⟩,⟨Z1485,(R (R Z5501 u115 115) u124 124),Z1485,Z1485⟩,⟨(R Z2452 u127 127),Z6713,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4100 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R Z5026 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5803 u114 114),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,Z4516,Z289,Z289⟩,⟨Z1076,(R (R Z5290 u109 109) u124 124),Z1076,Z1076⟩,⟨Z2032,(R Z6044 u80 80),Z2032,Z2032⟩,⟨Z3376,(R Z7300 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4749 u12 12) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1289 28),(R Z5401 u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2237,(R Z6340 u80 80),Z2237,Z2237⟩,⟨Z3613,Z7673,Z3613,Z3613⟩⟩,⟨⟨Z609,(R (R Z4883 u12 12) u114 114),Z609,Z609⟩,⟨(R Z1574 u32 32),(R (R Z5561 u109 109) u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2505 u80 80),Z6759,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4236 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),Z5197,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1903,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1903,Z1903⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7010,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4582 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5316,Z1121,Z1121⟩,⟨(R Z2080 u120 120),Z6120,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3443,Z7383,Z3443,Z3443⟩⟩,⟨⟨Z476,(R Z4788 u12 12),Z476,Z476⟩,⟨(R u28 Z1346 28),Z5427,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2279 100),Z6430,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3674,Z7827,Z3674,Z3674⟩⟩,⟨⟨Z653,Z4923,Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5714 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6794,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4296 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z5225,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1954,(R (R Z5850 u120 120) u124 124),Z1954,Z1954⟩,⟨(R u126 Z3200 126),Z7158,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4640 u109 109) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5338 u124 124),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R Z2157 u46 46),Z6210,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3503,(R Z7456 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z492,(R (R Z4807 u12 12) u114 114),Z492,Z492⟩,⟨Z1393,(R Z5478 u120 120),Z1393,Z1393⟩,⟨(R u126 Z2391 126),Z6572,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3733⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4945,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1712,(R Z5756 u115 115),Z1712,Z1712⟩,⟨(R u126 Z2818 126),Z6866,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,(R Z4977 u124 124),Z773,Z773⟩,⟨(R u100 Z1796 100),(R (R Z5786 u120 120) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6902 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4356,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5274 u120 120),Z1049,Z1049⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5996,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3326,Z7233,Z3326,Z3326⟩⟩,⟨⟨Z387,(R (R Z4724 u120 120) u124 124),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5387 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2219,(R Z6300 u80 80),Z2219,Z2219⟩,⟨Z3585,Z7602,Z3585,Z3585⟩⟩,⟨⟨Z581,(R Z4869 u12 12),Z581,Z581⟩,⟨(R Z1497 u94 94),(R Z5537 u115 115),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,Z6720,Z2461,Z2461⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4114 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5039 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5808 u115 115) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2965,(R Z6937 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z293,(R Z4548 u124 124),Z293,Z293⟩,⟨Z1082,(R Z5296 u124 124),Z1082,Z1082⟩,⟨Z2046,Z6060,Z2046,Z2046⟩,⟨Z3385,Z7314,Z3385,Z3385⟩⟩,⟨⟨Z446,(R Z4773 u12 12),Z446,Z446⟩,⟨(R u28 Z1300 28),(R (R Z5406 u114 114) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2241,Z6368,Z2241,Z2241⟩,⟨Z3633,Z7706,Z3633,Z3633⟩⟩,⟨⟨Z620,(R (R Z4887 u12 12) u124 124),Z620,Z620⟩,⟨(R u96 Z1584 96),(R Z5569 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2512 57),Z6766,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4256,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z5202 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1921 u109 109),(R (R Z5832 u109 109) u120 120),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z3033 57),Z7047,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4594,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),(R Z5321 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),Z6144,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3458,(R Z7404 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z480,(R Z4792 u12 12),Z480,Z480⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R Z2291 u124 124),Z6452,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3690⟩,⟨⟨Z663,(R Z4929 u109 109),Z663,Z663⟩,⟨(R u1 Z1678 1),(R (R Z5730 u109 109) u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2719,Z6801,Z2719,Z2719⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4301 u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5230 u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1966,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1966,Z1966⟩,⟨(R u126 Z3205 126),Z7174,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4654 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5366,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2167,(R Z6236 u80 80),Z2167,Z2167⟩,⟨Z3519,(R Z7468 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4811 u12 12) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R Z5486 u109 109) u124 124),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32)⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,Z3739⟩,⟨⟨(R u7 Z713 7),(R Z4949 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5761 u109 109),Z1732,Z1732⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6878,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R Z4024 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z5010 u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1848 100),(R (R Z5793 u109 109) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2952 121),Z6910,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z261,Z4382,Z261,Z261⟩,⟨Z1058,(R Z5280 u115 115),Z1058,Z1058⟩,⟨(R u71 Z2007 71),Z6006,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3352,Z7262,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z402 1),(R Z4737 u12 12),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R Z5392 u109 109) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z6320 u80 80),Z2224,Z2224⟩,⟨Z3593,Z7618,Z3593,Z3593⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4873 u12 12) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),Z5544,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6748,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5047 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R (R Z5817 u109 109) u114 114),Z1876,Z1876⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6953,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,Z4562,Z297,Z297⟩,⟨(R Z1100 u54 54),(R (R Z5301 u114 114) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2055 u36 36),Z6080,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3412,Z7347,Z3412,Z3412⟩⟩,⟨⟨(R Z461 u12 12),(R Z4777 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,(R Z5412 u120 120),Z1322,Z1322⟩,⟨Z2248,Z6392,Z2248,Z2248⟩,⟨Z3647,Z7719,Z3647,Z3647⟩⟩,⟨⟨Z626,(R (R (R Z4892 u12 12) u114 114) u124 124),Z626,Z626⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R Z5577 u115 115),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R u57 Z2521 57),Z6775,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4273,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5212,Z917,Z917⟩,⟨Z1925,(R Z5839 u114 114),Z1925,Z1925⟩,⟨(R u28 Z3081 28),(R Z7073 u80 80),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4610 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5329,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z6176 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3472,(R Z7416 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z484,(R (R Z4796 u12 12) u120 120),Z484,Z484⟩,⟨Z1385,(R Z5468 u115 115),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z6472,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R Z677 u46 46),(R Z4934 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5740 u114 114) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2764,Z6823,Z2764,Z2764⟩,(R Z3986 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4328,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),Z5258,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1972,Z5878,Z1972,Z1972⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7179,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4666 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5374 u109 109),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2185,Z6248,Z2185,Z2185⟩,⟨Z3531,(R Z7476 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z523,(R (R Z4824 u12 12) u124 124),Z523,Z523⟩,⟨Z1459,(R Z5491 u120 120),Z1459,Z1459⟩,⟨(R u63 Z2411 63),Z6634,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3760⟩,⟨⟨(R u7 Z720 7),Z4959,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z5770,Z1743,Z1743⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6887,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R (R Z4028 u12 12) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31772 ok31772)
