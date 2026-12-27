import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37164 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112160655638556) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 137998641561608) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 1071947978161569800) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 828759099599880230) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 7084324429206577840156) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 1130493676490096662) (lf 12416508055) (lf 12416508055)) (node (lf 136903762026697) (lf 828755799320117260) (lf 136903762026697) (lf 136903762026697)) (node (lf 25502253148) (lf 891817186132803646) (lf 25502253148) (lf 25502253148))) (node (node (lf 88521223397517) (lf 126455380754476) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 138001058676774) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 855785094202769428) (lf 7181492323) (lf 7181492323)) (lf 3326231)) (node (node (lf 15235113123) (lf 126457528238156) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 1130534361910591562) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 7453223284083444187168) (lf 66527500738633) (lf 66527500738633)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 139649520484396) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 138001997414408) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 130854232637448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056439) (lf 8560226090190170095654) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 4228210715) (lf 1130494776270176282) (lf 4228210715) (lf 4228210715)) (node (lf 12765561280206010400794) (lf 6051207677487115059220) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1720444884563640382) (lf 972891875030270032) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (node (lf 14295834819) (lf 1130507971483648042) (lf 14295834819) (lf 14295834819)) (node (lf 1603340847951945764) (lf 8560181044298291658772) (lf 1603340847951945764) (lf 1603340847951945764)) (lf 3260711)) (node (node (lf 125355869642884) (lf 125358553464916) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206509478091) (lf 747678904554258440) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030211084331) (lf 8560226086891635212320) (lf 61030211084331) (lf 61030211084331)) (lf 3408225))) (node (node (node (lf 9887797121271134814221) (lf 139651399532616) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 16040452267) (lf 1130494775330652172) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 127550328913928) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991351) (lf 1071957878195994672) (lf 991351) (lf 991351))) (node (node (lf 116558702747794) (lf 9371927859933582409756) (lf 116558702747794) (lf 116558702747794)) (node (lf 17114341567) (lf 1130507970812559392) (lf 17114341567) (lf 17114341567)) (node (lf 6510338139) (lf 7969687075554907602964) (lf 6510338139) (lf 6510338139)) (lf 3187075)) (node (node (lf 1318945) (lf 9371900862525073948744) (lf 1318945) (lf 1318945)) (node (lf 954875284611940484) (lf 1103496269726875696) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 108203214782563847118798918) (lf 8560027923010472411158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522869)) (node (node (lf 7046733833) (lf 9371972930014716657754) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710733) (lf 1044917583901540360) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224435015574619766954) (lf 7674611236765148987428) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3285391))) (node (node (node (lf 1302673) (lf 128657491050586) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 1130496974890811412) (lf 97318457409680) (lf 97318457409680)) (node (lf 7986733079) (lf 666609716973174796) (lf 7986733079) (lf 7986733079)) (node (lf 141303956299961) (lf 1044943977549987910) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407060603027) (lf 109962706092076) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 1130507971080994852) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 738671709057744916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260685)) (node (node (lf 1008894837821505680) (lf 139651399532616) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126457663258823) (lf 1130512370872401982) (lf 126457663258823) (lf 126457663258823)) (node (lf 135805726941351) (lf 828750302701420570) (lf 135805726941351) (lf 135805726941351)) (lf 3260743)) (node (node (lf 128654404575394) (lf 136354475212896) (lf 128654404575394) (lf 128654404575394)) (node (lf 7449747535) (lf 765702099425329160) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 7674701308757696561188) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 125354795368476) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 134701180551176) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 101166881308680) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1076488969238724782) (lf 8560081975002093977638) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026940557) (lf 8412490002516081475612) (lf 14026940557) (lf 14026940557)) (node (lf 12013854871) (lf 1130500273559961622) (lf 12013854871) (lf 12013854871)) (node (lf 136354476007636) (lf 828759097855049740) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105589) (lf 8560199086184591867974) (lf 2105589) (lf 2105589))) (node (node (lf 103914386186381) (lf 139649520484396) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570650179) (lf 1103492970520854566) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 972878684514615316) (lf 15369789603) (lf 15369789603)) (lf 3277083)) (node (node (lf 368677) (lf 8265123246295321624660) (lf 368677) (lf 368677)) (node (lf 14564335817) (lf 1130534362313244752) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 8560036935707285307424) (lf 136904835916005) (lf 136904835916005)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 134704670638088) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 936857579513495560) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 828759099868315690) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 8265060165114212745244) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1130507970409906202) (lf 12953559213) (lf 12953559213)) (node (lf 137453651968154) (lf 7305586274501646270484) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153061709118619886) (lf 8781695128555888640080) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 4228112411) (lf 126456722931776) (lf 4228112411) (lf 4228112411)) (node (lf 15369674947) (lf 1130522265135022122) (lf 15369674947) (lf 15369674947)) (node (lf 15906709733) (lf 7969930269934786052116) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314800843) (lf 855765297221763080) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 6494001601647080685604) (lf 61030076604459) (lf 61030076604459)) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 1671244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 134702523580428) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 5682263784414951669772) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800375) (lf 7969930285327948841008) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 9371972895929856196636) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 137999447474208) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 6493974571253223391252) (lf 8523604059) (lf 8523604059)) (lf 3318163)) (node (node (lf 10625756950164884652048) (lf 9371927884122838220872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276964864132) (lf 1130531061630828592) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108608643271) (lf 7969786155846221561878) (lf 128108608643271) (lf 128108608643271)) (lf 3522875)) (node (node (lf 1333122667527831560) (lf 128657491050586) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114912724082829) (lf 936833390257324040) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 7010555471708161441828) (lf 7315742797) (lf 7315742797)) (lf 3391859))) (node (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 138001058529300) (lf 1466531) (lf 1466531)) (node (lf 6510288981) (lf 7010456379322219577356) (lf 6510288981) (lf 6510288981)) (node (lf 141303956185273) (lf 111063023206474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119857237680274) (lf 8412670155297269645356) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115557171377) (lf 1130514568150859812) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 7674593213570546450452) (lf 141302345441489) (lf 141302345441489)) (lf 3244303)) (node (node (lf 1335331) (lf 8412670172889455689804) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 138001460740158) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 7969714100451206758426) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162443)) (node (node (lf 26941055131661) (lf 128658162139236) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 936838887815544840) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324303) (lf 8560181053094384680996) (lf 69826438324303) (lf 69826438324303)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 134701583253512) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 96763331870728) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 936849888703545382) (lf 974947) (lf 974947))) (node (node (lf 936845490254913676) (lf 7527136358968959959068) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 855785096216887446) (lf 1130514567211335702) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1794139) (lf 8560081960708442816524) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 972886377472131142) (lf 2007229) (lf 2007229))) (node (node (lf 103914386137229) (lf 8043735284817523802176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 1130522264866586662) (lf 1728707) (lf 1728707)) (node (lf 15772442819) (lf 7305766418486741418004) (lf 15772442819) (lf 15772442819)) (lf 3522845)) (node (node (lf 6778363941) (lf 9150566961834990714964) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045382) (lf 666609712007053320) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020816129425608) (lf 1044936279357980704) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391835))) (node (node (node (lf 1351813) (lf 139650862661696) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 134705744510984) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1071965570347876360) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 936849888971980842) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 137999044821018) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 6125012668180596998164) (lf 6241869901) (lf 6241869901)) (lf 1148555360443678910)) (node (node (lf 6375858207) (lf 7822338331533634011208) (lf 6375858207) (lf 6375858207)) (node (lf 15369674953) (lf 134702523875376) (lf 15369674953) (lf 15369674953)) (node (lf 1892455) (lf 8560262109091584475156) (lf 1892455) (lf 1892455)) (lf 3522861)) (node (node (lf 3288653861) (lf 139652204838996) (lf 3288653861) (lf 3288653861)) (node (lf 1053962173398221003) (lf 972858889278226440) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407546245323) (lf 7969741127546529169444) (lf 131407546245323) (lf 131407546245323)) (lf 3506533))) (node (node (node (lf 774704907479523460) (lf 125358553464916) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362477613) (lf 1130514566540247052) (lf 4362477613) (lf 4362477613)) (node (lf 5973368903) (lf 6272559594774731063308) (lf 5973368903) (lf 5973368903)) (node (lf 2089207) (lf 8560262124484747264048) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1130494776941264932) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 7969714097152671875092) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 106113677910173) (lf 9371954905720602493000) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912794691) (lf 138001998348358) (lf 6912794691) (lf 6912794691)) (node (lf 131407277777063) (lf 936849887629803542) (lf 131407277777063) (lf 131407277777063)) (lf 3408193)) (node (node (lf 7181017131) (lf 8634103170363527299168) (lf 7181017131) (lf 7181017131)) (node (lf 14027432077) (lf 101165807435784) (lf 14027432077) (lf 14027432077)) (node (lf 7315497005) (lf 792723700679311396) (lf 7315497005) (lf 7315497005)) (lf 3375481))) (node (node (node (lf 1140957193) (lf 139653010145376) (lf 1140957193) (lf 1140957193)) (node (lf 20669825044) (lf 1103500665894404116) (lf 20669825044) (lf 20669825044)) (node (lf 8120967257) (lf 7010483400919983849484) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360888) (lf 1044949475108126800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888236557) (lf 8486484153190006341676) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 137999715909668) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589619408) (lf 828755799856988180) (lf 140752589619408) (lf 140752589619408)) (lf 3178773)) (node (node (lf 11208532131) (lf 119860458373196) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1130517868967493702) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 891813891624452122) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833)) (node (node (lf 59926403915789) (lf 128658296356966) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 1071946878649925640) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538449985582) (lf 8560226089090658467876) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359103)))) (node (node (node (node (lf 106663500726404) (lf 116559775957036) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 16443179016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322191048) (lf 114361557975048) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 1130531059885998102) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909840411) (lf 1044936278015803404) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975227999) (lf 936859779476357194) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846763051944411276) (lf 8634058116775067467840) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1130534359494672422) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847951945826) (lf 8560145015501272629268) (lf 1603340847951945826) (lf 1603340847951945826)) (lf 3277089)) (node (node (lf 125355869642914) (lf 9150593983432754987092) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094859710530) (lf 101164465094664) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136355080093896) (lf 891800693458386976) (lf 136355080093896) (lf 136355080093896)) (lf 3277151))) (node (node (node (lf 1155085) (lf 123158724870216) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1130484879725854732) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 114355518177288) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 936849889374634032) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670547) (lf 8265123215508996046876) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341871) (lf 1130494776672829472) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 7010456383720266088468) (lf 6510321693) (lf 6510321693)) (lf 17249018081)) (node (node (lf 10671579287) (lf 9150503904843137646664) (lf 10671579287) (lf 10671579287)) (node (lf 14295867525) (lf 1103490772168654896) (lf 14295867525) (lf 14295867525)) (node (lf 61029808365639) (lf 6493992586751244533782) (lf 61029808365639) (lf 61029808365639)) (lf 3391797)) (node (node (lf 7046832167) (lf 8634085152666482901082) (lf 7046832167) (lf 7046832167)) (node (lf 51132727140427) (lf 738672804676943880) (lf 51132727140427) (lf 51132727140427)) (node (lf 129207851638955) (lf 6494019616045590200356) (lf 129207851638955) (lf 129207851638955)) (lf 3441003))) (node (node (node (lf 918828892453707908) (lf 136353669906516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751783085) (lf 1130491477332590612) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376022087) (lf 7305577262904345001996) (lf 6376022087) (lf 6376022087)) (node (lf 206716307161192) (lf 909835988728627270) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6107127827) (lf 8633941012189639344172) (lf 6107127827) (lf 6107127827)) (node (lf 106115691421873) (lf 1130500274499485732) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 828752501322055700) (lf 53332690018337) (lf 53332690018337)) (lf 3326217)) (node (node (lf 123705863938193) (lf 126457259802696) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486189767) (lf 16845832286) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 8560199059796312801302) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)) (node (node (lf 129204227498147) (lf 8634112177562782056544) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 972865486348091400) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 972878685588357156) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 2214731785) (lf 1917034) (lf 2214731785) (lf 2214731785)) (node (lf 12416606359) (lf 1130534358286712852) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865737) (lf 7305649320498383061004) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089211) (lf 127555697705054) (lf 2089211) (lf 2089211))) (node (node (lf 51129505521677) (lf 123156845821996) (lf 51129505521677) (lf 51129505521677)) (node (lf 9445602264933595545776) (lf 1130496976098770982) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214162190496) (lf 7674638249566820237332) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3211543)) (node (node (lf 11476983971) (lf 8486529206778466173004) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1130534361642156102) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274597) (lf 1044936278955327514) (lf 7047274597) (lf 7047274597)) (lf 3342673)) (node (node (lf 103915728511147) (lf 136355146301546) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 936839987327189000) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 8781623046772594769956) (lf 131407411994831) (lf 131407411994831)) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 116558702215196) (lf 548869) (lf 548869)) (node (lf 130303739125925) (lf 137998775795720) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553310987325458780586000) (lf 792726996127137800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773452463) (lf 7305703377987562766374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 7527046286976412385308) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1130494776001740822) (lf 16577405095) (lf 16577405095)) (node (lf 136904298930377) (lf 7305676342096147333132) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 8560226103384309628990) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638235) (lf 128654404042796) (lf 103914654638235) (lf 103914654638235)) (node (lf 1597507) (lf 1130507971215212582) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 891813891221798932) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 8338730055520019054755) (lf 128656551526476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 138002668699728) (lf 15638012103) (lf 15638012103)) (node (lf 8121032805) (lf 738678306127511584) (lf 8121032805) (lf 8121032805)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 112163071557696) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 138002265882632) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229187940496) (lf 936853181466918920) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 8560262118987189125158) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 9150485866255372320796) (lf 14161191059) (lf 14161191059)) (node (lf 21072691242) (lf 1130496975293464602) (lf 21072691242) (lf 21072691242)) (node (lf 120410684874907) (lf 6493929535256949604372) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884563509310) (lf 8560262142076933308496) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228128799) (lf 8486529200181396406336) (lf 4228128799) (lf 4228128799)) (node (lf 15369576643) (lf 1130512369530224682) (lf 15369576643) (lf 15369576643)) (node (lf 15638241507) (lf 7674755343157132083220) (lf 15638241507) (lf 15638241507)) (lf 3309863)) (node (node (lf 1368103) (lf 9150611997831264501844) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 765693303332175880) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930564976683) (lf 972865486751203360) (lf 59930564976683) (lf 59930564976683)) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 123158993305676) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1130496974353940492) (lf 12819226791) (lf 12819226791)) (node (lf 1531274456545771540) (lf 130849266450440) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8523800679) (lf 7969885249331675054128) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 8412724189696705167388) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 1130512368859136032) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 693635712783958036) (lf 69825498701915) (lf 69825498701915)) (lf 3195139)) (node (node (lf 53328528777233) (lf 8634058121173113978952) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026932878649868420) (lf 1130517867491098672) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 108203214782563847118798886) (lf 6494001593950499291158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 7046832137) (lf 8634112174264247173210) (lf 7046832137) (lf 7046832137)) (node (lf 51132727140365) (lf 720660604922314760) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444022773874507946) (lf 7969759141945038684196) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3309935))) (node (node (node (lf 1433745) (lf 1785946) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 1103478675661520916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856315781190) (lf 8559955859918876213260) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 136905775456473) (lf 1071965575314260038) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86871888846994) (lf 8043699245025388494892) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115691323553) (lf 1103490771363348516) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517664) (lf 8560027921910960783380) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326221)) (node (node (lf 1008911880453079196) (lf 9372062992111659581512) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457663250626) (lf 1130514569895690302) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143297191) (lf 7010483408616565243930) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)) (node (node (lf 128654538793122) (lf 139653010145376) (lf 128654538793122) (lf 128654538793122)) (node (lf 5302214727) (lf 792723697592205320) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 7969849213937586257956) (lf 69826438324327) (lf 69826438324327)) (lf 3375485)))) (node (node (node (node (lf 1161964990027153412) (lf 126454307012636) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577765) (lf 137999715434504) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 891809487940616200) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696787118) (lf 855785095410728998) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 11879587985) (lf 8486276978811053899804) (lf 11879587985) (lf 11879587985)) (node (lf 12819161239) (lf 138001058545686) (lf 12819161239) (lf 12819161239)) (node (lf 136354006204616) (lf 7305703363693911605260) (lf 136354006204616) (lf 136354006204616)) (node (lf 2105581) (lf 7969930297422576746566) (lf 2105581) (lf 2105581))) (node (node (lf 88521223348365) (lf 109964048269376) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644392003) (lf 1130514568285077542) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 101165002637332) (lf 15772475619) (lf 15772475619)) (lf 3326235)) (node (node (lf 6778363941) (lf 8412697198885266473044) (lf 6778363941) (lf 6778363941)) (node (lf 15638077641) (lf 1103509466550960216) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 891813892027105312) (lf 128108608659657) (lf 128108608659657)) (lf 3424599))) (node (node (node (lf 1155205) (lf 128655746220096) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 138003205521416) (lf 4228243499) (lf 4228243499)) (node (lf 745555) (lf 972886377069330440) (lf 745555) (lf 745555)) (node (lf 2056403) (lf 7305703380186586021930) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 8412634117704157593628) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 1130512368456482842) (lf 12953559197) (lf 12953559197)) (node (lf 1126020317460381850) (lf 7453160227091591118868) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099734106302) (lf 1044953867785846872) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375596059) (lf 128655746220096) (lf 6375596059) (lf 6375596059)) (node (lf 14295867593) (lf 138000118562858) (lf 14295867593) (lf 14295867593)) (node (lf 15638241445) (lf 936830092662407188) (lf 15638241445) (lf 15638241445)) (lf 3195179)) (node (node (lf 15503515811) (lf 128657088397396) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 891794094777597960) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 828753601907441700) (lf 58830516477995) (lf 58830516477995)) (lf 3391845))) (node (node (node (lf 112710479093893) (lf 139651667968076) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 138001058463756) (lf 3288719405) (lf 3288719405)) (node (lf 14295916693) (lf 5903624713299868942348) (lf 14295916693) (lf 14295916693)) (node (lf 16712130791) (lf 936845485825196080) (lf 16712130791) (lf 16712130791))) (node (node (lf 152834129715218) (lf 126454307012636) (lf 152834129715218) (lf 152834129715218)) (node (lf 1144019871287591070) (lf 1103509462792863776) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8523604047) (lf 828750302298767380) (lf 8523604047) (lf 8523604047)) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 8412724213885960978504) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1103512762401538096) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 792716004097916950) (lf 128108608643239) (lf 128108608643239)) (lf 3277119)) (node (node (lf 1400875) (lf 9371999951612480929882) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 1044919782924828680) (lf 15906480331) (lf 15906480331)) (node (lf 7315742765) (lf 7305703376888051138596) (lf 7315742765) (lf 7315742765)) (lf 3424627))) (node (node (node (lf 1695919) (lf 128657893703776) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 1130507970007253012) (lf 1466515) (lf 1466515)) (node (lf 5973385289) (lf 7674539165976971395084) (lf 5973385289) (lf 5973385289)) (node (lf 141303956054201) (lf 1044946176573243466) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119857371898002) (lf 8634031084182186917932) (lf 119857371898002) (lf 119857371898002)) (node (lf 106115557171361) (lf 1103496268921569316) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709622460577) (lf 7969741118750436147220) (lf 123709622460577) (lf 123709622460577)) (lf 3260687)) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1130531062570352702) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 7674584209669826576410) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195211)) (node (node (lf 59926672416811) (lf 9371999957110039068772) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731143) (lf 972867685371379720) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 8781541981979301953572) (lf 69826438291535) (lf 69826438291535)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 138000118136840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724066449) (lf 1044931877552914440) (lf 114912724066449) (lf 114912724066449)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 8043645193033766928412) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 1130517865746268182) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52233044189259) (lf 891813890684928012) (lf 52233044189259) (lf 52233044189259)) (node (lf 1941693) (lf 8560262136579375169606) (lf 1941693) (lf 1941693))) (node (node (lf 720662262378037388) (lf 8412670166292385923136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1859779) (lf 137999850127398) (lf 1859779) (lf 1859779)) (node (lf 15772442787) (lf 7453340371076686266388) (lf 15772442787) (lf 15772442787)) (lf 3178785)) (node (node (lf 125905692565667) (lf 8412724220483030745172) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 738667307118723080) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 7453376406470775062560) (lf 136355080093924) (lf 136355080093924)) (lf 3440987))) (node (node (node (lf 4899020805) (lf 112163608428616) (lf 4899020805) (lf 4899020805)) (node (lf 7449600047) (lf 138004279394312) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 936859778536783880) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 101166479032362) (lf 1728691) (lf 1728691))) (node (node (lf 1946329107) (lf 8265096193911231774748) (lf 1946329107) (lf 1946329107)) (node (lf 4362592287) (lf 1130534358689366042) (lf 4362592287) (lf 4362592287)) (node (lf 6241869853) (lf 6272586620770541846548) (lf 6241869853) (lf 6241869853)) (lf 17249067257)) (node (node (lf 10805829787) (lf 8043699260418551283784) (lf 10805829787) (lf 10805829787)) (node (lf 14295834757) (lf 138001058758704) (lf 14295834757) (lf 14295834757)) (node (lf 61029942616135) (lf 8781623037976501747732) (lf 61029942616135) (lf 61029942616135)) (lf 3244337)) (node (node (lf 2617548809) (lf 9372062998708729348180) (lf 2617548809) (lf 2617548809)) (node (lf 1053962173263995074) (lf 81370168852488) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411962059) (lf 747687704405524516) (lf 131407411962059) (lf 131407411962059)) (lf 3539301))) (node (node (node (lf 918820095555379332) (lf 126458065109076) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288702993) (lf 1130517865075179532) (lf 3288702993) (lf 3288702993)) (node (lf 6376071239) (lf 6493920523659648335884) (lf 6376071239) (lf 6376071239)) (node (lf 2023655) (lf 936853188446388286) (lf 2023655) (lf 2023655))) (node (node (lf 1946378259) (lf 139648446742556) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028256) (lf 1103475378200330276) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690051153) (lf 8560009907512451268628) (lf 53332690051153) (lf 53332690051153)) (lf 3211529)) (node (node (lf 123705863954589) (lf 8486529204579442917448) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106405347394) (lf 138002266783818) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135805324288199) (lf 972878684648833046) (lf 135805324288199) (lf 135805324288199)) (lf 3440961)) (node (node (lf 7181033515) (lf 125359358771296) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323533) (lf 891800691847462920) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726117) (lf 8560081973902582349860) (lf 15906726117) (lf 15906726117)) (lf 3408249))) (node (node (node (lf 2214731789) (lf 1867876) (lf 2214731789) (lf 2214731789)) (node (lf 20669825044) (lf 137998642167828) (lf 20669825044) (lf 20669825044)) (node (lf 8120901705) (lf 7674566187574735667212) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812229816) (lf 118759604600920) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129505521691) (lf 8634058105779951190060) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695649) (lf 1103509463061299236) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709555343520) (lf 7674611227969055965204) (lf 123709555343520) (lf 123709555343520)) (lf 3195157)) (node (node (lf 11476967587) (lf 9371927886321861476428) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 1103500669249847366) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 909828290133966874) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 11068532859376786292772) (lf 136354877866086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040730831) (lf 792724797103849480) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538181550126) (lf 8781587017975575740452) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 125355869110316) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 16845832200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8265082710607389065360) (lf 118759604551688) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 8560181054193896308774) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 7527172387765978988572) (lf 5570256915) (lf 5570256915)) (node (lf 1107989973884518550) (lf 1130534358420930582) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765570287955625001034) (lf 1044912086343991308) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 69826975096895) (lf 8560262138778398425162) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 846764701413179532) (lf 9371927879724791709760) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 1103478677137915946) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422340206628) (lf 7453376399873705295892) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3326241)) (node (node (lf 1026915284114751620) (lf 9371954912317672259668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328519692063703115) (lf 675621309442588680) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136355080077512) (lf 8560181050895361425440) (lf 136355080077512) (lf 136355080077512)) (lf 3318163))) (node (node (node (lf 9887652997286160605188) (lf 125357748158536) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040468655) (lf 1130488178260787212) (lf 16040468655) (lf 16040468655)) (node (lf 51132995624981) (lf 1044949469739221000) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007253) (lf 972878686393663536) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 8412697168098940895260) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719620923834398) (lf 1130496975696117792) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241820749) (lf 7305604288900155785236) (lf 6241820749) (lf 6241820749)) (lf 17249018049)) (node (node (lf 12819095707) (lf 8265096218100487585864) (lf 12819095707) (lf 12819095707)) (node (lf 15369609349) (lf 1130512369932877872) (lf 15369609349) (lf 15369609349)) (node (lf 56631493189671) (lf 7305649325995941199894) (lf 56631493189671) (lf 56631493189671)) (lf 3424565)) (node (node (lf 7046750217) (lf 123159932829786) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162635) (lf 747680004065902600) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234498250) (lf 828755800930730020) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457387))) (node (node (node (lf 385041) (lf 139652204838996) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 1103472078591655956) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376022039) (lf 7453151215494289850380) (lf 6376022039) (lf 6376022039)) (node (lf 206716307161176) (lf 936857586492899398) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10404368998033204142098) (lf 105564659515436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691421857) (lf 134702523777060) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 7305649324896429572116) (lf 53332689952801) (lf 53332689952801)) (lf 3178765)) (node (node (lf 123708011454621) (lf 128656283091016) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263121064130) (lf 134705745166440) (lf 113263121064130) (lf 113263121064130)) (node (lf 131407143526567) (lf 1044917583902130198) (lf 131407143526567) (lf 131407143526567)) (lf 3162439)) (node (node (lf 95669055742114) (lf 126458870415456) (lf 95669055742114) (lf 95669055742114)) (node (lf 5436465227) (lf 87967238717448) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 101166076379172) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 3288473609) (lf 139653681234026) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 1130488178931875862) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 7969732107153134878732) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056427) (lf 130854232637534) (lf 2056427) (lf 2056427))) (node (node (lf 10478164982626875818004) (lf 125355869110316) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595545760) (lf 1103478676869480486) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 7969786154746709934100) (lf 1859683) (lf 1859683)) (lf 3227927)) (node (node (lf 12013854883) (lf 8634103159368411021388) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593321030) (lf 1130517869235929162) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500755017) (lf 8560181047596826542106) (lf 66527500755017) (lf 66527500755017)) (lf 3375445)) (node (node (lf 97318390292621) (lf 139653681234026) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656582) (lf 972868784883023880) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 131407411994799) (lf 1044925280483524644) (lf 131407411994799) (lf 131407411994799)) (lf 3539327))))) (node (node (node (node (node (lf 286739) (lf 119857237147676) (lf 286739) (lf 286739)) (node (lf 103915460059277) (lf 137999044263944) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 101166478606344) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144045712696983758) (lf 7674638259462424887334) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805715085) (lf 7822194192156302082076) (lf 10805715085) (lf 10805715085)) (node (lf 12819259559) (lf 1130496975025029142) (lf 12819259559) (lf 12819259559)) (node (lf 1117015867454554312) (lf 7969759128750899150860) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056429) (lf 972881979425620030) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 9371999926323713490988) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1103490771497566246) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 909828289731313684) (lf 15772459235) (lf 15772459235)) (lf 3195163)) (node (node (lf 1351717) (lf 136353133035596) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 1103509466014089296) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258185) (lf 8560027928508030550048) (lf 7047258185) (lf 7047258185)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 134704133701640) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 104459913379848) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1044926379995152422) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 7822338307344378200092) (lf 10403111059) (lf 10403111059)) (node (lf 21072691226) (lf 1130500273828397082) (lf 21072691226) (lf 21072691226)) (node (lf 137453652033738) (lf 828744804740546580) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304358887615) (lf 1044949469739335760) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (node (lf 14295867587) (lf 1130514568553513002) (lf 14295867587) (lf 14295867587)) (node (lf 15906676963) (lf 909808494898135060) (lf 15906676963) (lf 15906676963)) (lf 3408169)) (node (node (lf 1324114368627269666) (lf 9371972926716181774420) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 129207314784459) (lf 792714901499052040) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801099) (lf 8560262115688654241824) (lf 61030076801099) (lf 61030076801099)) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 125358016593996) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1103478675124649996) (lf 16040452263) (lf 16040452263)) (node (lf 1531274456747122708) (lf 1071984262045827080) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1040503) (lf 891809489551409200) (lf 1040503) (lf 1040503))) (node (node (lf 954848892909928580) (lf 123155772080156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117023) (lf 1130514567882424352) (lf 140200686117023) (lf 140200686117023)) (node (lf 8523620447) (lf 8559982885914686996500) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276696379524) (lf 138000521216048) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 108203214755541699262988326) (lf 828753600967917590) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391803)) (node (node (lf 1333122667527847972) (lf 126458467762266) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928820162573) (lf 101165404733448) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8560054952304818077732) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 1695889) (lf 139652607492186) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 1130500273425743892) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104422856315781142) (lf 8781316788803793485836) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 136905775456441) (lf 936859785516154954) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981871590655615122) (lf 112161729380396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197744817) (lf 1130512369127571492) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600452128) (lf 6494001592850987663380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162383)) (node (node (lf 1008911880453079184) (lf 8043735291414593568844) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 1130517868430622782) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 7305631313796454940698) (lf 135805189808295) (lf 135805189808295)) (lf 3342663)) (node (node (lf 1417261) (lf 9372063005305799114848) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 101166075904008) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 7674737337554715590692) (lf 61030076833871) (lf 61030076833871)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 128653330300956) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 134701314785288) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 936845484885409800) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712428351662) (lf 891813892429758502) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027071633) (lf 8633850931400998748188) (lf 14027071633) (lf 14027071633)) (node (lf 16577454247) (lf 1130507970141470742) (lf 16577454247) (lf 16577454247)) (node (lf 136354476007624) (lf 7969786150348663422988) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105533) (lf 936857580453101638) (lf 2105533) (lf 2105533))) (node (node (lf 103914654638229) (lf 9150485886046581620800) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 1103496269055787046) (lf 1630403) (lf 1630403)) (node (lf 15504007363) (lf 1044936278552674324) (lf 15504007363) (lf 15504007363)) (lf 3391773)) (node (node (lf 303109) (lf 8634058127770183745620) (lf 303109) (lf 303109)) (node (lf 15638143177) (lf 138004682096734) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 936849888300892192) (lf 136904835915977) (lf 136904835915977)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 16442441736) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 108857959956488) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 7969786166841337839658) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 1130514567479771162) (lf 12684992669) (lf 12684992669)) (node (lf 6510321755) (lf 675621314274443284) (lf 6510321755) (lf 6510321755)) (node (lf 1153061709118619838) (lf 1071975465952723032) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 4228112407) (lf 136352327729216) (lf 4228112407) (lf 4228112407)) (node (lf 15369609417) (lf 1130531061228175402) (lf 15369609417) (lf 15369609417)) (node (lf 15906676901) (lf 8560226080294565445652) (lf 15906676901) (lf 15906676901)) (lf 3309867)) (node (node (lf 15503581351) (lf 9371999948313946046548) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300482) (lf 909808493555515400) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13355938164705535475786) (lf 7305658340891777351716) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613))) (node (node (node (lf 112711552835717) (lf 119860995244116) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 1130507969470382092) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368533) (lf 6051198665889813790732) (lf 14564368533) (lf 14564368533)) (node (lf 2040055) (lf 8560226095687728234544) (lf 2040055) (lf 2040055))) (node (node (lf 10671546515) (lf 128653330300956) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 1130534359092019232) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 7010483405318030360596) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 123158724870216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5302198343) (lf 1130534360165761072) (lf 5302198343) (lf 5302198343)) (node (lf 135805726957799) (lf 891813891356016662) (lf 135805726957799) (lf 135805726957799)) (lf 3350935)) (node (node (lf 3154485291) (lf 139652607492186) (lf 3154485291) (lf 3154485291)) (node (lf 13758980237) (lf 738678302235164680) (lf 13758980237) (lf 13758980237)) (node (lf 7315693645) (lf 7674638258362913259556) (lf 7315693645) (lf 7315693645)) (lf 3473779))) (node (node (node (lf 113261375897744) (lf 1835104) (lf 113261375897744) (lf 113261375897744)) (node (lf 2523172) (lf 1130514567077117972) (lf 2523172) (lf 2523172)) (node (lf 8120901717) (lf 7969687071156861091852) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 972891881070067792) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 1130517866685792292) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345441441) (lf 8560036929110215540756) (lf 141302345441441) (lf 141302345441441)) (lf 3293455)) (node (node (lf 2886000675) (lf 8265123241897275113548) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 1130534361105285182) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076843046387410583718) (lf 8560027925209495666714) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260747)) (node (node (lf 24741897609229) (lf 136354743648356) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 90166262005768) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 8560199067492894195748) (lf 69826438291503) (lf 69826438291503)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 105564659515436) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 134701985955848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 108863999754248) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 101166210596902) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 8412580074508629049372) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 137998776385558) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909905995) (lf 936849886958714892) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153058959936815292) (lf 1044943972181196870) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 846764701413228692) (lf 8634031095177303195712) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 1103509463195516966) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 7674701299961603538964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211553)) (node (node (lf 125905692565637) (lf 8634085149367948017748) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 765688905285599240) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 7674737335355692335136) (lf 128108541542600) (lf 128108541542600)) (lf 3162463))) (node (node (node (lf 4899086345) (lf 116561655005256) (lf 4899086345) (lf 4899086345)) (node (lf 11879702699) (lf 138004682096648) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1044946171204288520) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 891813893100847152) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704491029) (lf 8412670146501176623132) (lf 5704491029) (lf 5704491029)) (node (lf 8523358271) (lf 1103472079396962336) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 6493947549655459119124) (lf 6510321749) (lf 6510321749)) (lf 17249067233)) (node (node (lf 10805829783) (lf 8265060189303468556360) (lf 10805829783) (lf 10805829783)) (node (lf 15369576581) (lf 1103486374122078256) (lf 15369576581) (lf 15369576581)) (node (lf 61029942616103) (lf 1044916484390502420) (lf 61029942616103) (lf 61029942616103)) (lf 3309873)) (node (node (lf 7046750245) (lf 8412724223781565628506) (lf 7046750245) (lf 7046750245)) (node (lf 1053962173398212802) (lf 1044916484389896200) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411962027) (lf 8560036937906308562980) (lf 131407411962027) (lf 131407411962027)) (lf 3457383))) (node (node (node (lf 918828891648401540) (lf 128657088397396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477585) (lf 137998105296908) (lf 4362477585) (lf 4362477585)) (node (lf 6376071191) (lf 828743704692031500) (lf 6376071191) (lf 6376071191)) (node (lf 2039929) (lf 972881985465417790) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 7822284272944942678060) (lf 6107144219) (lf 6107144219)) (node (lf 175926222913568) (lf 1130496975964553252) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 6272631656766815633428) (lf 53332690051105) (lf 53332690051105)) (lf 3227913)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (node (lf 113812943986883) (lf 138002669437008) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288167) (lf 1044936278686892054) (lf 135805324288167) (lf 135805324288167)) (lf 3506497)) (node (node (lf 10994736874783114616866) (lf 9150612004428334268512) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15906480269) (lf 909815090625380360) (lf 15906480269) (lf 15906480269)) (node (lf 15906726093) (lf 891813892295540772) (lf 15906726093) (lf 15906726093)) (lf 3424633))) (node (node (node (lf 3288473613) (lf 1884262) (lf 3288473613) (lf 3288473613)) (node (lf 12819308723) (lf 1103509461987557396) (lf 12819308723) (lf 12819308723)) (node (lf 53332287332425) (lf 7969714092754625363980) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 1044953873154637912) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15944730714125) (lf 119858310889516) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1103512761596231716) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589619360) (lf 828759098391920660) (lf 140752589619360) (lf 140752589619360)) (lf 3227925)) (node (node (lf 12013838499) (lf 8412724216084984234060) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 138001997611078) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 936849887898239002) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 11068532859376786243596) (lf 139653412798566) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 101166210138120) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 972867685774458916) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408255)))) (node (node (node (node (lf 872488965) (lf 128654404042796) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 138001460477960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 12348801032) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007251) (lf 7969930279830390702118) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 8043681221830785957916) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1130491477735243802) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287955625000986) (lf 1071933684510867468) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 69826438225983) (lf 1044946171204452426) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 8412724209487914467392) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1130500274902138922) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 7674737328758622568468) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211559)) (node (node (lf 125355399856260) (lf 8486529211176512684116) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328519692063694914) (lf 693635708220506120) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 7969930276531855818784) (lf 1925227) (lf 1925227)) (lf 3342687))) (node (node (node (lf 9887797112474236461060) (lf 1638472) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11745452199) (lf 1130491476795719692) (lf 11745452199) (lf 11745452199)) (node (lf 1531274456747122770) (lf 118753564753928) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 8523817079) (lf 101166881685552) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 119857237147676) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575599) (lf 1130500274231050272) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 7453178241490100633620) (lf 6241820701) (lf 6241820701)) (lf 17248821441)) (node (node (lf 12819095703) (lf 8412670170690432434248) (lf 12819095703) (lf 12819095703)) (node (lf 15369674885) (lf 1103492971191943216) (lf 15369674885) (lf 15369674885)) (node (lf 65428391780423) (lf 7674584207470803320854) (lf 65428391780423) (lf 65428391780423)) (lf 3473717)) (node (node (lf 3288637449) (lf 9150593986731289870426) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 792716001010696200) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498218) (lf 7010528450110397169700) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3244399))) (node (node (node (lf 647185) (lf 123159932829786) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1103473178103300116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986733127) (lf 7674512144379207122956) (lf 7986733127) (lf 7986733127)) (node (lf 206716307046488) (lf 972886383511928902) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 87421711769747) (lf 9371810775139363586092) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 138001058660388) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332555800609) (lf 7674584206371291693076) (lf 53332555800609) (lf 53332555800609)) (lf 3195149)) (node (node (lf 123708011454609) (lf 9150639012831959007304) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177416278210) (lf 138004280049768) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 127008828350631) (lf 1071939182069006358) (lf 127008828350631) (lf 127008828350631)) (lf 3211591)) (node (node (lf 1053937981860438178) (lf 128657893703776) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 1044923081459761160) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 1044936279626416164) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 5435957257) (lf 2031736) (lf 5435957257) (lf 5435957257)) (node (lf 12819308695) (lf 1130491477466808342) (lf 12819308695) (lf 12819308695)) (node (lf 123709622493385) (lf 8560027917512914272268) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056411) (lf 1071984267011932264) (lf 2056411) (lf 2056411))) (node (node (lf 10478164982626875817996) (lf 9150611975841031946284) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595480224) (lf 1130500274633703462) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 792714904586289172) (lf 6913040483) (lf 6913040483)) (lf 3277079)) (node (node (lf 15235080355) (lf 125358016593996) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098593320968) (lf 138002266046538) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8121032807) (lf 8560262112390119358490) (lf 8121032807) (lf 8121032807)) (lf 3391829)) (node (node (lf 130304007577771) (lf 139654620758136) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 91265773649928) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 8781695104366632828964) (lf 140203773485263) (lf 140203773485263)) (lf 94568469331996))))) (node (node (node (node (node (lf 548883) (lf 123155772080156) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 137999446966280) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502292496) (lf 972870983906312200) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1144045712696983726) (lf 7969786164642314584102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879456909) (lf 8043555121041219354652) (lf 11879456909) (lf 11879456909)) (node (lf 12819259543) (lf 1103478675795738646) (lf 12819259543) (lf 12819259543)) (node (lf 123159866671304) (lf 8560054939110678544396) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056381) (lf 1044939574134685758) (lf 2056381) (lf 2056381))) (node (node (lf 103914386186389) (lf 136350985551916) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570617411) (lf 1130512369261789222) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 936849887495585812) (lf 15369789635) (lf 15369789635)) (lf 3244315)) (node (node (lf 303139) (lf 139651667968076) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 1130531063778312272) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 828753601639006240) (lf 8121032777) (lf 8121032777)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 138002668584968) (lf 7449485359) (lf 7449485359)) (node (lf 696403) (lf 909835981346619400) (lf 696403) (lf 696403)) (node (lf 2023603) (lf 8781695105466144456742) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 8043699236229295472668) (lf 12013723795) (lf 12013723795)) (node (lf 21072527386) (lf 138001058578458) (lf 21072527386) (lf 21072527386)) (node (lf 137453652033690) (lf 7010438369321756573716) (lf 137453652033690) (lf 137453652033690)) (node (lf 140204310388927) (lf 1071971067906211920) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080595991) (lf 9371972915721065496640) (lf 2080595991) (lf 2080595991)) (node (lf 15369609411) (lf 1130517867088445482) (lf 15369609411) (lf 15369609411)) (node (lf 15369789605) (lf 8560199058696801173524) (lf 15369789605) (lf 15369789605)) (lf 3457321)) (node (node (lf 11745419427) (lf 8634112170965712289876) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 101165002031112) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801067) (lf 1044923081460269088) (lf 61030076801067) (lf 61030076801067)) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 128656551526476) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1130500272888872972) (lf 16040583343) (lf 16040583343)) (node (lf 14564368595) (lf 5534689831825006821388) (lf 14564368595) (lf 14564368595)) (node (lf 974951) (lf 8560181059691454447664) (lf 974951) (lf 974951))) (node (node (lf 116558702747780) (lf 125354795368476) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114325167) (lf 1130517866417356832) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701855) (lf 6051252713483388846100) (lf 69825498701855) (lf 69825498701855)) (lf 3252619)) (node (node (lf 10625612834976808796176) (lf 9150566955237920948296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964814980) (lf 1103509463866605616) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407277777123) (lf 7305703369191469744150) (lf 131407277777123) (lf 131407277777123)) (lf 3440955)) (node (node (lf 1333122667527847944) (lf 9371981937213971415130) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14027432139) (lf 891797393312530440) (lf 14027432139) (lf 14027432139)) (node (lf 7315742821) (lf 828759099465662500) (lf 7315742821) (lf 7315742821)) (lf 3359091))) (node (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 134702523645972) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 828747003226963980) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 972888582535184458) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119857371906203) (lf 9371864818334892130348) (lf 119857371906203) (lf 119857371906203)) (node (lf 141300197744801) (lf 1103492970386636836) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944727638820388896) (lf 828753600833699860) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211535)) (node (node (lf 1008911880453062800) (lf 8265096220299510841420) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852103) (lf 1130522266477199422) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 7674566195271317061658) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490121)) (node (node (lf 26941055131685) (lf 126459138850916) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 891802890870751240) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 891802892481642532) (lf 61030076833839) (lf 61030076833839)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1277980) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 137999849668616) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 972874282441244680) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372022478413690945710) (lf 909828290939273254) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 94568469331996) (lf 14027202705) (lf 14027202705)) (node (lf 16577454231) (lf 1130512368188047382) (lf 16577454231) (lf 16577454231)) (node (lf 1117015867454554312) (lf 792710506539778060) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007277) (lf 8560226107782356140102) (lf 2007277) (lf 2007277))) (node (node (lf 103914654638221) (lf 112163071557696) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 1130517866820010022) (lf 1663171) (lf 1663171)) (node (lf 15504007331) (lf 1071957876316946452) (lf 15504007331) (lf 15504007331)) (lf 3440925)) (node (node (lf 827429) (lf 119860995244116) (lf 827429) (lf 827429)) (node (lf 128107668971721) (lf 1130534363923857512) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 101165807943712) (lf 136904835899593) (lf 136904835899593)) (lf 3359067))) (node (node (node (lf 1220741) (lf 136352327729216) (lf 1220741) (lf 1220741)) (node (lf 4228243495) (lf 16845094920) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1044943972181000200) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 8560081977201117233194) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801250972) (lf 1130517866014703642) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241869909) (lf 8559964871516177481748) (lf 6241869909) (lf 6241869909)) (node (lf 1153061709118554302) (lf 8781695132953935151192) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (node (lf 13758963845) (lf 1130534359763107882) (lf 13758963845) (lf 13758963845)) (node (lf 9003074085041039229092) (lf 8781587009179482718228) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325)) (node (node (lf 126455515504802) (lf 136353669906516) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053955576194228418) (lf 936830091722391560) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13355929156955920744490) (lf 7674593222366639472676) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457381))) (node (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 1130512367516958732) (lf 4362477615) (lf 4362477615)) (node (lf 1098997070630109332) (lf 6124985642184786214924) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783975) (lf 972874282844225584) (lf 17114783975) (lf 17114783975))) (node (node (lf 10604437650) (lf 9371999917527620468764) (lf 10604437650) (lf 10604437650)) (node (lf 35738356162593) (lf 1103473179177041956) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 7674566191972782178324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3383707)) (node (node (lf 10625756967207516209168) (lf 9150593976835685220424) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6912811079) (lf 138001461477438) (lf 6912811079) (lf 6912811079)) (node (lf 131407277777095) (lf 909828289865531414) (lf 131407277777095) (lf 131407277777095)) (lf 3375425)) (node (node (lf 58827026571307) (lf 8486529217773582450784) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906513101) (lf 747685501624123400) (lf 15906513101) (lf 15906513101)) (node (lf 7315693613) (lf 7969786163542802956324) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (node (lf 2523156) (lf 1130517865612050452) (lf 2523156) (lf 2523156)) (node (lf 6510288969) (lf 828750301761896460) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812360920) (lf 114361558089808) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888236565) (lf 9150539918246993887276) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1103500666968145956) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345375905) (lf 6494019607249497178132) (lf 141302345375905) (lf 141302345375905)) (lf 3326223)) (node (node (lf 6644097059) (lf 8412697194487219961932) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 1130514570432561222) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 828753601236353050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)) (node (node (lf 26941055082509) (lf 139653278580836) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1044925280483049480) (lf 14027448523) (lf 14027448523)) (node (lf 13503584176538450182222) (lf 7969930278730879074340) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 112161729380396) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 138000520839176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 111063023042568) (lf 123709085524113) (lf 123709085524113)) (node (lf 203417570787410) (lf 1044936279760633894) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1812111379) (lf 8633941003393546321948) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 1103509462121775126) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909905947) (lf 101164465766412) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 1071965570348073030) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228684) (lf 116561118134336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 1130531060959739942) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 855765299369590804) (lf 1876069) (lf 1876069)) (lf 3244321)) (node (node (lf 94569074278532) (lf 123159530176596) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500821782594) (lf 792710503452475400) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1117020816129425608) (lf 7969885240535582031904) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244383))) (node (node (node (lf 1188989885118226436) (lf 119860189937736) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879702695) (lf 1103463281961631756) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 972891874627551240) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2040053) (lf 909828291610361904) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 116558702215196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956063) (lf 1130493677161185312) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 828747003763834900) (lf 6510321741) (lf 6510321741)) (lf 17249067201)) (node (node (lf 12819112095) (lf 112163608428616) (lf 12819112095) (lf 12819112095)) (node (lf 15369674957) (lf 1130507971886301232) (lf 15369674957) (lf 15369674957)) (node (lf 57731273252903) (lf 6125057705276382412822) (lf 57731273252903) (lf 57731273252903)) (lf 3375413)) (node (node (lf 3288653833) (lf 8486511200076538052698) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 1071938082556772360) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 8781397866791225835556) (lf 131407411765419) (lf 131407411765419)) (lf 3391851))) (node (node (node (lf 918828892453732493) (lf 1736788) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11215908654132681342992) (lf 1130534357749841932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973270551) (lf 7010429357724455305228) (lf 5973270551) (lf 5973270551)) (node (lf 1693419988264484952) (lf 104465953439806) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6107160603) (lf 8043645201829859950636) (lf 6107160603) (lf 6107160603)) (node (lf 106115691421881) (lf 1103478676735262756) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 6493992585651732906004) (lf 53332690018385) (lf 53332690018385)) (lf 3260681)) (node (node (lf 106113677893777) (lf 9150611991234194735176) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 134704671424600) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 7969903249436533407766) (lf 128108608413863) (lf 128108608413863)) (lf 3522881)) (node (node (lf 129204361732267) (lf 9371972933313251541088) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062963875027697804) (lf 936836688792256520) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906726061) (lf 936849888569327652) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 5435957261) (lf 139653412798566) (lf 5435957261) (lf 5435957261)) (node (lf 12416606375) (lf 1130531059751780372) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769429) (lf 828752500785184780) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854496202495295672) (lf 1071975470918910040) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143888187405) (lf 8412724198492798189612) (lf 18143888187405) (lf 18143888187405)) (node (lf 7121298999747529801888) (lf 1130534359360454692) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140752589553824) (lf 7305703368091958116372) (lf 140752589553824) (lf 140752589553824)) (lf 3162391)) (node (node (lf 15235063971) (lf 123158993305676) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1103509465343000646) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 101165405290522) (lf 57731273498697) (lf 57731273498697)) (lf 3293521)) (node (node (lf 97318390292645) (lf 9372063008604333998182) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 891803990382395400) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485287) (lf 8560262117887677497380) (lf 140203773485287) (lf 140203773485287)) (lf 3441023)))) (node (node (node (node (lf 1409359877) (lf 1409068) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 134703462531080) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 127555697704968) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007219) (lf 936839988267057190) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 8265042150715703230492) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1130493676758532122) (lf 16644571321) (lf 16644571321)) (node (lf 12765570287955624935450) (lf 5682272796012252938260) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1720444884563640414) (lf 1071967769371328586) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846491) (lf 8634085138372831739968) (lf 2214846491) (lf 2214846491)) (node (lf 13758963907) (lf 138001058709546) (lf 13758963907) (lf 13758963907)) (node (lf 1603340847750594596) (lf 891794096388620308) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3227943)) (node (node (lf 1026915284114751620) (lf 8634103163766457532500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 720657306387382280) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084363) (lf 936836689732173856) (lf 61030211084363) (lf 61030211084363)) (lf 3375457))) (node (node (node (lf 9887797121270329483268) (lf 136352864600136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819226795) (lf 1130493675819008012) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731860) (lf 1044953867785797640) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 9150566931048665137180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 138001058627616) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 7674539170375017906196) (lf 6241755165) (lf 6241755165)) (lf 1157564758855778496)) (node (node (lf 855771900802187414) (lf 116561655005256) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026937276964864194) (lf 1130514568956166192) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 61029808136231) (lf 7969732112650693017622) (lf 61029808136231) (lf 61029808136231)) (lf 3506485)) (node (node (lf 7046832165) (lf 9371954915616207143002) (lf 7046832165) (lf 7046832165)) (node (lf 51132458688525) (lf 936831191234035720) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023324234301610) (lf 7305676355290286866468) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260783))) (node (node (node (lf 1216014783430770704) (lf 125358956118106) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105564995961004) (lf 1130494775867523092) (lf 105564995961004) (lf 105564995961004)) (node (lf 6375923735) (lf 7969660049559096819724) (lf 6375923735) (lf 6375923735)) (node (lf 141303956300009) (lf 108863999950918) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120407194837147) (lf 7822320301741961707564) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 1103486373316771876) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 7969732111551181389844) (lf 53332287299617) (lf 53332287299617)) (lf 3244301)) (node (node (lf 864779649745649808) (lf 136352864600136) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 126457260597442) (lf 138004682702958) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726941383) (lf 6051252716781923729434) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)) (node (node (lf 128654538801323) (lf 9371999954911015813216) (lf 128654538801323) (lf 128654538801323)) (node (lf 6376005711) (lf 747687700647411720) (lf 6376005711) (lf 6376005711)) (node (lf 1067481769849749676) (lf 1071957877390688292) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3187075))) (node (node (node (lf 3288604689) (lf 2080894) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1103472078725873686) (lf 16577454265) (lf 16577454265)) (node (lf 136904298930389) (lf 828753600296828940) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 7674737351848366751806) (lf 893021) (lf 893021))) (node (node (lf 88521223397525) (lf 9371972904725949218860) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933327044768) (lf 134702523793446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 8560081965106489327636) (lf 7181475939) (lf 7181475939)) (lf 3293463)) (node (node (lf 12013887651) (lf 9371972922318135263308) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 1130531063375659082) (lf 14027399367) (lf 14027399367)) (node (lf 7047274569) (lf 6125057710773940551712) (lf 7047274569) (lf 7047274569)) (lf 3424597)) (node (node (lf 103915460059301) (lf 137998104625160) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 1044926379994693640) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 828755801064947750) (lf 140203773485231) (lf 140203773485231)) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p37164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec61583b1149e0f245b84fef80fe01ec5034fed84da3cd432c4f979f2e2a8c02f86e70d8a1c1406d8feb89322caa7edcf651fb53fa6090812715393f9e07680da9fcb079c51f4fe38c5a18847bd82969fc32c2c29f8b6e9fbf1f8436e4ecf8c2e1a0476787c68d9f1b3c3514fdd805201427edc07b14253f663f0872a9faf056c1804fd58cf607444f84fd3823e03c402f803d1fa31b943ef86da9ec70fbc7b14fcf87ce0fac5b74fcd8eca1b2e02f86cb0ddd3f2e374805e9f93017c1a986e91f8f1f3c3af4fc582d2078a7e1c27d16b13d8e33e867b1ec53f063168621052d3efe00981e29f7b08fc0f14fbb9eb62af27dcc67d0cf60f9c1f58fb7967e30ac59d4fb58b520c1424c839c9f5f19ec33c89011f5e240a7d9c87510fe3ec62f188789f5f178c4844f6d98562dd27a5cf4b1f1a3d9413d8f6d163d3eb637d80ca9f530fb45954f93812602647b88aa29edb3cfc13d82430d0e1a0c33c8fa91eda0c04165828b023a04ec7c94fab81323e927b6cfa91e7e3d2c13d8f8d048619e409b82cb0516292c5458f6d024e01d40f482cd045a3eac03683d90e693eae33e867902ba2d6448488f5098623e27b6caa71e82003400981971ed93ea613d8b329f430fbc0364f4b84f63cfc7a5811d027a04ec7d04fa79f32017a7d2cf7700bd3e8e3e786fa9f433e4c5994f9f88be2a2a7ccc6fb0f9e1ba27c9ca8b1436089c03d8aa71f2602647bbc6eb1e0a032a7a5c2431e963ddc0b88f3f0d0e1a0c33c82cb00da0b34180828b1eb63e640f281af1f3e2ccc1ec86290c423e8c2b383f11f413e8e11383d90aae2a2c7d1807b0e693e8e510845f145d3e861138f9b0e6b017c37682570d921cd27cfca8b024e2a9a7cec12702562a527cdc08300f6289a7ccc1710052065a7cbcaa3024e2a127cac7df0ded3d5e7ab86d09f272d641f6805e9f1f09ec58f47098f821c227bbc27b1edb2b7459981bd14353d2e34386830cf201840428f4a9e7f3cfc4674b5f859a051a467c8cf15ee2c640d98a34919f233c5af8209169a3cfc7b64f67824e032a7adc1011ee9233e52b8b5f1f1a3e0c56680730d0e3e3c5978f67027a04ec5c68a9b1566045c07880991ea63d6c33d86791eee017c06586f70df21b0436287130e0a052406d84c303a6233a7b3cb5f1f1a08e433c8f6705953e463f087049f1f295c5af8f8d1f062b340398f5b0472079433e867b0cf207dc0f18af70026005c0128f71156603c401d86db0d821c0c7c782cb00d204f41da8b8d15362e0404c849901b53e3e5af8f671f1b1a1c342867b1f17086410e823f1f0d3e2610e8f8782e6078a3adc7df0eb53e163f086e69f0704dc33c82391edf0b8c1654b5f9ede2d7a7c0c71302913dde04c8f769eff19e4165806d059a0f640a3805f1efb3d5c3894f758cfa039a7b7c6791ede3dd45a682dd0596018412e4f7b8cf204dc16f82ca9eeb3dd451a4f798132017c7bbc6e50dce1b0436287130e0a052426080da9eeb09ec7b9c1b716313dc609d8f409edf08e45a682431edb2c640db8a349ed71bdc3ef86d09ed31c54379c7e10de53d9e16e8b5e9ecb19ec7ae4f6387920ec2391c6c90e451ede3f387b69ec31c8c02f86c90dd93d7e33e8f589ebb08fc0ef41998332003c0d04f5b823a19f408f812115662a6c7acc0a501d53d5e3ef86e49eab009c0284f538cfa19ec1f483e51ea32de46158b809e9f090c7a6c171035d3d2e18082ca9e9318f43508ebb9d76195a7a3c30d06bd3d160088017032d3d0e35086cf8fe21b3c3f1c7e30d013d0633e80ea9d7f18f475f4f3f84f62d7a79ec06905953c9e793874282f705ec0be86349e7718dc240858d0cdd3ce631d86949e6f18f43514f239e461d0a79ac7d30e731f9c39c46cd8faa1b343a982d09e671b04795c7710809139634084e51e561f92798c64d0c6e1aec14e86729e5f3bf400c4f2d8d9e1d3a795c7e70f413ca63f88f278fe61cda77fc26f0e771a0477f873a8f971f2c30b477f8fae1dfa792c6790c921aaa3bdc77b0f1f1fcc3c74f238fe61f423c3c7f30f0d3c8678e86348e1f1c3c78fc7d70e753c7600980150a293c6e11f81da9e3308f40ee44238c46186c23f86b90cdd106620c806508453c5e35986709e2b109c21e4f13801a00541a04f1182e607fc0ed4ee1862a3b82615c3f5062a0ed21b6c36d186e0da461546778d7219da1b6cf0718760db46144f0f817a004c0ce4f0d8cf21adc785c2a90d293c26032806902c13c1e1b98367185d3c163e086fc9e070fd41ae85538a92154c31a4f018d021eb477fc7d70fd13bf60ba81770c693bee1fa835a9df319bc32583629def028c21b4ef58c9619d23cac3db080d059e3ef879482c7059c03081629de7120c33b4ef18c6e19da777c6370c9219ca776c2ed1dd7022c1314ee981163b9e17782649dcb1f7c3b84ee384761832770c3f5075913be27786949dbf288c24c8a2e9db70c3c76d4edd87e20dfc186835c9db70f1c76cc3ef07593b5e34082d10fca1f9c3a84ed58bba18ac30e8ed3855a1a52768c2ab0d293b3e3f987e29d9b09040ef4ecb82f2076a764c7d30f571f9c3d54ec78c66189409c813b05293b16256849c9d87028c05681149d83103c20b806c9d7f196475ec6a11d771f4475cc7f30fe13ade05680e49d6b11c423689969d6710bc21880189d6312b4260842b0935) (ReplayFast.packedGroup 6 0xfb47a950c78e321bf408e867d0196024c26080e901da052255bcabb21362ada860c11d0cfa032c0a3809321813df602f8f7d029943160338264a18719f433d83e507d22a446158a8ea18303b40744b5f823a018403386870d0a086c55b8b5f04b93e16005805f1f0a1b0a396c79b0e593e1e067813d05252b6633d8ad91f0e2c7285fd0bb1565426e0b9909aa17b01ac2104ee589b60f7c77250bb85422cba85cc09d216542de0b98218a16b08d457c50b3826a033a3b2c74d0ec942c610f8087215a2be41158b03215f0b7413250ad8cf607ec0ef50ab8476182a854cfd100bd429e0148201214b05cc0cb50a38dce017a850c2ef053d3b9602f84091dca1b9284fc2a1166d427607680f11fba292a84dc67b03ee078284cc27b05f942560389094a12f00c40cb5095807600dc849c6d50dbd424604c80caa11f12b421584c10939423626089d6a10b022c842508b8cf2422609d908784720b2a842cf5f0c5a18847c190530535420e0339066838b071439387d8a1033d0404f811aa0ff094416a507d8d0e19f4006802d005203a483dc0eb0266046a83cc2b505a141de34386850cf641d610e821b046a078a839c67b209541c63058acca0df3cdc15287f50e8b1f9c3a2506d80f204840a380cb20d73e8c38b50698ea21f9c3a282a4a0cf018413250658a560672831c067019d41260439048a0c3022c13246e38ef21d34371505f87e24176186835aa0b72a7c82cc0870412097282bc38706c141560459053846e09927eec08704123f72828cf831549413e3ea87528d971b2c3bc504d856a3fe2825c179047a078a824c20904c1411e32c90458d021f4c3f387e4a0871cf4393c7c50e4d3d5e02f8f57006d41063058a9aa07f18f432c503d826e3e0c7b88f5b002600347c68196a0771b2457e50398fea1e463f38790a06f0e1c20e47d58fae1f5281ac6ed00bd40ce5548f5f151940c67c18f8ca05f2a2c816cf5f154d40ae3c687a70ff11df63f3877ca0530ed45b1490583c62c8246cc6790cf6241415a88d8a04f18b4310829a9e5b0b7455347439e5a1d0a812c645098a1a8a7f8cff116c5408e5b183e716d9408633d81e103be004c0338f40a03f04cc7ad4f5f82723d7a80dc67d2035407633e801d003e2934535901b813e041407450198cf219ec123901787e6182a3f8c7f30fe23cda80acaa30b522ab206bc249202a3d2c06b9016a02b035c80a9017960206dc50d4edf9dbe281280ac2470cf2035c33d828b0c0e158c5458b5908be2d42809c3f300d94046110822315f10686595845f1645035e12480d70d924044809827b141e06f40e18ad1162e00b40d0500187d20f948005013848e3dec13d8687022a2ae45508a5f01de1ff2808cf710026003413d8a0f032e40360de8ad0a007091c7f4c6790cf6182a7f2c09f1ee13f6e0308f549f5f019430540d781ae091c7bd86871f5e00347b881b7200e281c014802d022e27fc50080f70ff93ebe0db81b9200e06845194ad58cf219ec30341a18a560682479cac502422a4206bc253023a19f433d8ad511e606dc0dc900701ae28cc5028f4100260034295819a95ab094c08e8ad504fa3e6c7a08013001a065c8034f9b9fd229ec08f8a7c9f2f047455d811f02422a8c7af8a8495ab094c79f8f6504fa3dec0358ad5036e284a56ac5a9036e047433e867b1406288c09383b5140a00547a042538492094a48cc1d500be3e1439547298fbe1ca2363cad51fca290a362c30f0769094e79f86c9036e094c1f383eb1ff9094e79f86c904a606dc03f82271e962464509805f0dce1ba436286c70e561c7c7cb82271f363ebc51185a91fab19ec43c4faf8cfa19ec3148621072630ac7fe85710a7e3f527cdc16d0cfa19ec314862103aa16a45118c2b0ae23eba7cbc16d044e07940ea85a9201a3ff248cc67b047e077c7c68201200d1b0633e867b164a30ac59142538d923cfc12981b7140d094e13e82270cfa19ec09b8f7b05be018c035823f02be03b436082531f1a013c7ad83b11f2e3f6c03d8a13140a3b7c2d4825512313e5e5568a911446026403d8f968d8301741f083e707da0fac7fe90030d821b6c5be867d0cf60ec47f883b7003a00f2129cf7b047e089c12983931f36017c37486c70e3e06dc5098ffd201f05b4806c53f0349094e12981b714453e4e3e7871e84a703b47bd823f026e09f4113900d1eb63e4c2d482531fb706dc5018a0501323e5a129c67d0cf601ec5028edf04a623ca7cbc05f0dce06dc3628a050e0a3b7c06d4f93950a3e4c7ed8f96a01b089c804805f0dce1ba436286c70e561bec8068a851f26402a806c22702da16a40db81d503d227fa805c0cb1509402603d807513fd401e0d881b714152b560f781e915a9401638b86d58f9e1b52801c2270dca017c1f383eb036e3ff633e867b144630ac51046c984fa3d2c7fe8f3f0cfa19ec54186c9023a04840938ab915423dec7a08f5b00d608fc00a8f8d14822be41da81e9161616a448146c99e962a0c79f8fff044e19f433d805f0dda1b243e1900315f23fec5838b1318562c2c2d485f109922722801c67b047e078c0b98ad1037a283a800cb0b18562c1a7ffc3ed16253ff603d8a0e9fe7024c04c8ff29ff7117c5894ff984da3c9c1524ff78fe61d0a7fac08d09d605927cdc07b00ea3e6c7b189fe9fe73dc45504ff18cfa)) (q (ReplayFast.packedGroup 6 0x4d409e86870cfa19e434186f705fa03cc5288fa71f5a2ae45818b0b15fa1a7455b4fad80ce06dc55ec1b315b12ade16784991235294652c890481e71bdc52c80f3120b2a840db8aa48def2964034867d0cf61bdc7ea8aa1120a1b1480a490594b21c8684d81b3153d1bde064813501e61bdc55c81b3156d1bde1f686f7023a017c0798fa70dd61f043cc86e50fbe1b6c0648135027a2964033867b120a2af47d6869d0e42126459281df215a079482c8a509f5b019c33d8b2103be42b40f2905914991c860648135023a01a403084cf09a2136426d8fad16462ca43908b269f5b296403386870cfa19e4856909b022e23040788a3f836628fa55ec6870cfa19e45818b0b15f21a7424c90ad022e290407888c0920b0fb437b811d00be03cc7d386eb0f821e6437387e10ed6032409e867d0c52188433c834b0ae224145818b0b0d3a1264182839d099e271c280859f08ba116426a8ece920b0fb408e805f0dca1f7c36d80670cf614fc48281df215a426c0f281b320b228fa482c67d0cf22c84592869d0932271a079c3ed0dee047402f86e70fc21dac3958705019204d409e80690cfa19ec36283ed023a19f433c867b147a0a84581890516c612642d481d513960e6c1ce869901e528f61508ac08def032409a813d14b2019c03c807b00e22a745608abd147a42b41508aba81930324033867b15061bdc54281e302e606cc5404a7b8cf2182a37bc0c900d2019c33c867b208203245418229152a430c37b8a5914f60474033867d0cf219ec7d38a91093216a44e586990d3a2a347f18a7d00f2017c37387e10e0a1cac3b581d507360e74079c5d1000e0c241858ecf01e6036a7d3c06916bf19f433d86c48def019c33d816902da078c54240c981922d7a364c0670c15032603380c90d921bdc7f1806100ce06dc55f90af15791f263f387c90c2d29ce2758721870a108237bc6c90192019c316862115723f8c14d46c98d921bdc5af8721162640047f98a59154201e408e806900ce19e433d909120da1bf407887c114821bac856805f15f208b486746c996be1bdc39080c900d2019c33c867b15fa3f0430586c88e4329640db8721154a2a9c16e8fa68e4304740db80790132424483686fd01da03c43e08fa70dd61c840d98a7305ba292c7ee8adc96bf03248134ad180d2019c7f4490580ce19ec0b4816d12091c1e1e880528def0b3403c8a59023a018403387071f4e2a8484886f70dfa1f7c3e086db0dd63eb402f905b15a200840de8afd1602097485881e516be290282dca5915420b3403c806100ce093c57e8fdd04ba29040f29059803a2d7a7d6d00116253e9e52c806100ce06dc7d3826515493e9e08e81b700f2424437e87c10dd61c8484181b314e53d4e298860e96bf03c401d4a99965e426c57b4a73823a01a403386790cf62b640b6822900be06947dc85310c1e2d32383c2cd14e61a1c0a08a59022e04745af9091036606dc37d87cf0e0e02640768a9901b612645a2806720b22bc25afca5900ce06dc0d98b5e9533050454c4b5fa0b62a9254cc68714b2045c03381b703662a645749059167d2a66034867d0cf62a62539c6870282296408b80ed023a01a433e867b1542026484886fb0f9e1c1c06d8a7316162a661e683b094e712645894a598c5a18847af813b053601a403386790cf629cc7a99073153204cc09d811d16be2c8455d80791f4e017c3748a590f9e00047d64fa7a0e601a403386790cf608cc3058b2e94b32a640999073157601e409d8b2114e6047403080670cfa1b9437487df0f9e1b6c38986fb0196430404982cd059e03a458e80ed04ba29640f2803a96bf41c454c813b023a2d7c000901d019608ac7d34b5fa0e229cc54c813b023a019c33e8b5f01d2004c04980cb0dfa1f04375805f045608b40d78b6d0ac6431e22f8b60a0e301c48384b5f82662d7c865813b16be41f40768a731faa047402f8a5903a2435a83ec22b04422cda5afc0ed14e604ec08e806900ce19e433d8b5f20e2296402f822b045a182c5b64a59953204cc08e867d0cf21b9437486eb0fbe1f3c3e087130df6032c04a8a59218e0524262886494b328f480d8a58a0e33f54099806900ce19e433d807900fa2b1c51e8f6320e22b125afc0ed20e63f54099811d007201c486b81e5039e07b402f86e50fbe1c4c5af817120fa065a86bc07114e62a6409d811d00d200ec84a86dd06ca1f84373805f08be08ac1168b6116da158c1b04a73a0e62a64099813b023a0184033867d16d22b2459580790456435c02f86e50dd21f7c3e786db0e261bec86080cb059a0b3c0498001012a2d140748a7304ba03b480d81e50076295286bc06900ce19f433c867b21aa2df46158b7507d6182c5c650d580d2019c33c867b07c60f9c5ba8b8d21a3158c30750cf8c162c6252fc01d003e290480d8a5ea00319f433d90009ea70fb43058f52a19b08cc59750718b5241c254ccf5f152a430c09d8a8d219a2a0c8398a85045604cc53e8079023a017c37587c10e96434454482cf03860aec54c869d219e2a6a868cf5f152a430c09d8a8d219a2a0c8398a85045604cc53e8079023a017c37587c10e9601a403386790cf6434482050d389b61022868c11d00c2019c34e82bb059a0992867c06900ce19e433d85510c1d433609d8f5f0c5a18840d1829aa19701e47f78abca193) (q (ReplayFast.packedGroup 6 0x3242f4827b157d17a604d8079019241cc51e8aba8137032452c806900ce19f433d809b0bd22aac6158fa921b517a604d80c920e6047403480671ef229ac09a81371fd63ed402f86e70dd61f843e087050e561dac3cc90d51f5240a406d8f8f0bd140a633d867d21aa30ac33c90e3219a0a845b48b630b52435c1cd89cb00120c2418584bf0d3240a40ea50e38cfa19e433d8b210d822a145958b2f0d3a116c4e550d596460a845b04f8f81b602641508a8c94d703248398a6b15a2019c034809b1fd63cfc1168f8e94d72b44064809b1f6a3de4839811d00be29ac13d8f3f21c6435433d867d1856047402f86e70fc21dac37287df0da23de487390d716a5439e034830300060d6c872c365006d438e04d8b50a1ab03248398b1e94d71b9c3f0876b0e0a047403480610cfa19ec53580db000e43541508b6116da30ac86b8b62a1ab1bac3e087990dce1f843b58b2116461b0455d8b2b165e0e5c34e83b7099e134426d84d9164e2ca41c2841a94d7018433e867b01da42c486682a116c22b0461580ef01e22d8c5358a4d0b52009c1cd83b700a543361508b6ca16319f433c8b2116562cbc857c69d10c91bbe377805e9ef3026c06490731ef204dc7d382a101a5416e54a849915213fae7f5822b045a2d847d48b6c9fd741cc5908b231f5243027edd0c121c53de604d8a59019241cc08e80d31f6a3f6c09f8feb1e7e08b402f86e90f9e1bec7bc909115293de606a80c920e6026c0698a591fb604fc7f58f3f045a3ed408e867d0cf6126482d8c2b158a3de4548505b813604745618f79151d3fae0648a59027e09ec04d806900ce3ea45a84fdb8192026c83980d3027a0a847d34fb580d2019c33e867b1fd243245ba90d520b13d4633e867b1ea13e9e33e867b16c22da4615849916c5034e7f586c08137433404d80d28bd30264542409b8bd2026c0a090ae81a7034c2f490b115a229640649073023a3e9c7da805f027e3f6c79f4fb58bd2026c064811d0dce1f8438280db0132416c5464fa78bd242c4568811d1f4e3ed402f50e3964208b45b64fb5819241cc52c80690cfa19ec09f8f3f045a2cac24c86c516493e9e37487cf0df6047484885e900d219f433d8a9509321b1454845e9813642c456880c920e6047409e8b6916422db4116805f0dce1f843b58fa71f6a2d8a069c09b01a617a40a08135215f04dc8578ff188be2a327edc22d219517a62f4813d019209ec545845f16b117a6076809b21622b442f480c920e604745908b6d158208b407780f100be29ac52686e71fba3f6c3f08ae103ca1b0c3958ff0a1a30a84865409b80ce17a415890cd013604d486850e1889a121a868c62d0c423ba414a50cd95a201a433e867b0d8a436a04dc09b019241cc858811d15a2430402f86eb0f821e641508b2f164e2aec8668b2b0d3a136c26750cd8136032483990b1023a2b44860805f0dca1f7c3b880690cfa19ec5938abb06d62cac24c84db164a100c85fc3b7076129861508abb01de2982383c021006d13561db84028137032483990b1023a2b44860805f0dd61f043cc86e70fc21dac38290bf21b643845978b25060a433455d90d10e0e2cac34e8499073a133c06d85a50b3e135404d845d1d9d1c1e064907301da03bc53080270e0d438656890bf0542436a86fc06100ce098286ec45f1521436e064907314b243667ea90151565435e2d4839c8e0f018438350d1819241cc55d8a5915461a1c521811701e22cac867c67d0cf21a7424c88c0a19b04d4865ca852187117c59550c18456433285fc0690cfa19ec1e383b0a1632b441f583e9171942be5b48137159141c613d8b58a0b709ec54545e9819201a403385e920b62cdc09e8f4b15122d147d4845f1675416e06490730bd22c7452c82a1154940a62e88ece9f5319e433d90d08bd301a403386790cf6182c06490731e963f042f48a59205242fc52c80c90bd23d2c8398fc1205201a433e867b1faa3ea42d482a10d8a2ab27d4c11d15762a8c7d4813500be2a1459586e70dd61f843e087050f32116c22f86c088b71a7404c84990b4a167c06d84cf0972118422d8ecea0b330ac5be5029a0e6047433e86790cf62b045548b6d16422da409a8f6d151a017c04c86e70fc21c14395876b205216a424c839d0612036c1cd89cb00120c2c25f869903aa07ac76750298cfa19ec5b18c2b218d3fc60649073164201a433e867b004205ac00581d5060616a481445e98d061a1c0a080c900d219ec33c80670c163d2c17e90730bd20944497892b03a22cbc59087358d3a2caa2f4c0c920e601a433d867900ce182c7a58fc10d061a1c0a082fd14b2047434285e9059e3fc4554803901e2045c10c888e8bd319e433d8735125e24ac2f490bf16d93fc603482cf16da41641f083e707d63fc282cc2cf14b22aa4064811d00be1ba47f987cf151a1bec8484fcf9f9e2de41f18b80a0831b9402f50019ec62d8a7f9c281169d3f0683e82251641032603480670cf219ec30580c89f5b2d242a78b3a9edb19f433d83e507d22d8c079cc2b16c10326064813d01e62946528823104662c0a528cb19045e2db2079c0c9027a019c33d80f316322db45288b2f03c605cc0d98af694a329641508ab281e7032409e8a5901e62c4c5b48ab114a22bc61508b2a956f3db45be4a5180ce19ec0f186f782e606cc57840f38192) (ReplayFast.packedGroup 6 0xfec02f86e50dce1f7c3f087710e0a2a04884867d0cf6033c883801509a21352884c04101362982540c06b21a21bdc84d845f150206cc5415105825201ac1ee809b0cf6441402f822b045e2c4c57c845f03c62a0c00980cea20f0194316862102ca0bbc149510587ee01ac1ee86790cf61ba43e7875f0bd243a48764a61819e04a4035867b0026024c04e81e314c2036a2f4c305054217a2881d00315ed3e6e068811f1f360a2c5605101810e43aa561c239158543fe33e867b07692b16562906d152143f6113823115f943ee58e90f7836e2be2875c23700d942fe5298a73164d42b65978a7314ad3ea61228fa8a15719e433d90aaa0af19e433d9056a0e308dc7f44fad836e06ec7d6505b80ca01ac1305057848a182a81dc4d108112a665979073163206cc54c4b7f96fe2dbc59183db16522dc25bfc3e307ba2c945948b7a94d708941178afc808301045bf82a116d228f651e8a6a9f4f0ecc1db840496ff010459590731626036411a86f694e708d48564a6ba0e22c4a51ec0d90f9b026c33c823921d60b2a24bd07315e103660db8b448083036404d8b7f0082125c15087cd00f201c403e8a6b04862b0c7a547cd808203645bf849705422bdc11690c9025619f433d805f0dca1f7c36d8771147a3d2c59b8fa714b22d943e68a6a8b5f07a42d74a3d81b243240208b7f092e0a8451e8af6947f0dac33e867b147d28f604d8237034204ac11680d5147a2d9413d8b54947b08dc02f86e50fbe1c4c33d867d1856026c5398a3c947f43b418184c109ab13541d947cd83d20fbc2d7d0bf21e9125e5bf87cd16fe026c2d78a3f00f201ec038807d14d6125c561c1a11f062b1a51fc04101b216bc57b822d0cf619f45bf8c2b219204ac02f86e90f9e1c7c5618b6d20763b6c51f503ba19204ac57b822d14e7017c37287df0ee229ca7e1d03b16012db658381b716752b0e06c90c9025601042d78af7045a017c37487cf0e3e19ec33e8b7f1856026c0d08fc3099204ac116805f01aa2b0c5b64fc3947e2dc2561c6e50fbe1c4c04d8fc3147b2d8451e8f8309b62b0a5b6c09b0cf22c0c5b682ca9f871bb43cd87c3045a415a51fc22d201e2c3a51ec67916c20b2c7c182cd02962b0a2d7c2a1008106861f780d3811e01b2020c041034241cc0698b2105163f0a0d0cb7f0cfa19ec2d781a101b2010457b8b7f013619e451e8a3f14a2089c11882cb15fa2db616e8b00947f19f433d81e3002e0ecc1db817303be0794864812b00be1b943ef86db21ea0f3451f4af79e7e2db20d0c0410cf619f45bf8c2b03422c823e6c67d0cf616ba0d0c1a1150a09f458f404196fe19f433d80410b5f01ac3624497a1ce3d8c5a1404196fe036433e8a3d008241cc0698edb092e126429ed073164e0dac864812b2182017c376879b0f861b943ef8771165e1a7433c867b0be614e429e86170f9a1f143dd89fb080a17242d74a3d813601bc03d807100fa28f403683ef168642b4529404181b20ac4528867b0cfa2dfc864812b00be1b943ef86db15ee1a7482d81df03c6005c0b983b301aa010287ac01d007d01061db81e500be1b943ef86db0cf2010451f804f11a528fe51f8a40a0b71a7406c90c902560ac4528805f0dda1e6c3e180d315f2415e29f85f295ef19f433d8b2f03be078c0f2801702e60ecc57b83b7079a008401f8a5696ff126482d90fb093243f406c90c90256416c10f8499046a2cfc03d907316162e0411f8b630d3a01ac87b90f10a6214d47f0905716fd43c602f86ed0f361f0c2f9505b81b212645c090c9025643c4592822d21fa2d8c7da805f0dd21f3c37d905b21e93ed603c807b1f6a2b1287ec2a1164943e60328264a1ef126487b90f9164a0a8487dcb63048608e487150f9a0e608d487150f789322dec03e80d91702432409580c9164a08b402f86e90f9e1bec87a82a116c6416e145909120b543d604d867916160a845b182cb21e706dc5a982dd167d43c624c80c98cf641cc06450ef87b60c14876c36b06a543ae16e8b58a1d314c430346f78cf641cc37b50e780f601c452350e3967e43360db8b0a9f6b3e0c59f4f798d0e1a1433d81df03c601b40b98f7894e70f7c03e8a5986d6130420440d981aa03647da8a5914e6091c8668b6894e72a5404d8679219a2da416582cd20da2b247bd8b5894b319f433d8a5914e5436e0f380d69f87117c5424a7394e612647da80d901aa026c33c905b16c6091c16582cd20da2b147bd8b529f6b3ed48668fc316d1433633d82a1165641cc12086f783c61bdc589502987ee182a7dac49914e63ed2800c2470c153ed633e867b14b22d8c13e8b529ef3022410e4b678cf609040f180170cfa0fdc1da4a73854229ca594c3f315d319e433d8a8d8482182a539c4990cfa19ec2f48a5987ee1b122f4c67b164a41cc12080c983c62c2c0b981b315d1026e33c867b00ce01a452c809b00e201f40648a3b155e3d8c30590da819317a409b80c914e60a845b44a73819217a409b813505422a34539845516cd29ce2f4813700d2026c03e8f7901920a845b28a7316c1032603480c9013601f47bc85e9026a41cc5918a8516562c9c22a8b29070a4172539c06114e53de62f48137026a032483990cb05423de27c7cb8d08be2a6a7bccff116d129ae5b48b65149a12648004a3d9656290c59384991ec62c922f4c09b00f2)))) (q (q (ReplayFast.packedGroup 6 0x33c0b080931fcd14f629e8b690192125c29ec6f7019214f47f98ff08a7b0ff41a583fb05420e4c1fe80c908b214f237bc0c920e60fe44df86f721a926fe094812b16d11bde37b805f137e293c1158b4e949f032483989bf163d1bde1fb86f6937f0fdc03280c9046e41cc4df86f700be3b9c560822b157526fe1fe80c920e60104341814109ee1bdc02f89bf09b62da41158b2a937f19f433c867b137e26e40e982b916411bde06482370cf219ec2f4d0e901e71ba43e7875f21de43b42f48b628193026c06480f307b20c0c85582391e7e43241f38b8303422df2181c3dd14a903ce18180f3019208e404d867905960b740698b54860703cc0648f83008219f434183fd09ee0c0c55c8b1309b626ea181cf83060608e433c82b10cf61bdc3e6c60b15ed03ce0648f83060603ca37bca4b013619e411c82cb059a1bdc3e64a4b813619e411c82cb05ba3e0c55f46f78462017c37287df0e26136c0a640f381e6032479f8239013619e416582dd1602026c33c80c904720b2c16e82cd1f0608c402f86e503661f7c55f8add0e2642740a340f3813619e4064823905960b741f98b5501923e0c18183f90472026c33c82cb05ba03cc5a843038256047c56440f3819208e404d867905960b7458080c907ee08e404d867905960b7407982290dee2d4c18290ef0472026c33c82cb05ba01043ae87e10ed60e5c1de8b1f14e6292a079c05f0dd21f3c3af871f01e643b400481a481e708e437b40c9808219f433d80c906060f648559023149e03ca181c0c916d20c0c0648b65011e2c0c020809b0cfa19e433d812b15ca42ac5288af700be1b9c3f087050e561dac5278b6118562d8c0368235164205b42d490d7139607541cd800706120c2c34c85d101b612fc7674a4f95ee2c0c33e86290c420d2c5274ae5860603245b28b03008219f4314862107e20fcc5b0857115ca2bda064c041019219f433d8aed21922e341f583e720b22dd2576c3d92155293e2b88ae481930c0c04d8a4f01922c3c047806d054242d2064c1290606293c8558a5100be1bac3e087990dce1f843b586e50fbe1b44576910d054219ec33e8c2b0696026c8838fc50d8208d4064510797062cac867c08f06a13f16094804101361a7426784d11f8a01b411a8b27219e0d9421050cf89a201048828397076e107a7e2c0d10d0e023c043808b217e2b1c08b8b1181e2433a576c0410cfa18a4310857116ea4434572c53f1389293e1818ae514a22c4452783f1161e0a84593909b03662bb2588c0410cfa18a43108679069615c47e28b13161e2c6434e89c708a60d3c2998b1112920e3c58b4fc58252017c37487cf0e3e01ac020867d0cf219ec886853f138e0a8434e8b2b1f8a0692572c06b02520c0c020809b0c5a18841f983f917062c3c5b8822f00be1b9c3f0870508be2a4c5308ee905251bde33c867b21d113563f0876a86a308d4036430387fa010433e867b06a2135452a830316d22c0c5b0812b18562d8c8558a5115ee017c37387e10e0a1dac37b8ae094ab19f433d83df07b62ada181c4d506a201048558a5106062dd24b9c08b00d90c0e33d867d185604a402f8a5506060a8437587c10f321b9c3f0876b025201044b98a9886070d94181835a94ab2b94150867b0cfa30ac37387e10ed6010433c8a99215e29525bac67d0cf22dd48578b78a1a3022c0b044d586a2010433e86790cf601ac1ec84d516d22d840958c2b07f22d8c5288af700be1b9437387df0fc21b6c395876b15c2000c00483090616434459085a9139607541cd86990ba20ee476750d18cf629cc0ef8a4d03ca0ef401f4ae1a1ae0e5c59083bd14e6293237bc67b0cfa30ac02086850606001c06d81bb036603b45b58ae1070614ac0188fdd07ae0d0a26ac3d906a2010433e867b02521354528805f0dce1bac3f087c10ed61e645278c2b0dee443486882a112e70ff433e86790d0a295434e84cf07fe0e5c4b986c114e60f5a52acb7d16560e5c53983bd14a943461a8804109aa0f640948a5100be293c04d86eb0f821e6486886f706ca1ba43e7871f060600241af85310349434609483d916262c6434e84cf09a2136c8838ab88def19ec33e8c2b0dce1f843b580410cf22b9488690af07b201ac02086f716fa435c5954ae58dca1f7c3689104949f2c1c1508b23213606cc57244d582520f64035867b07ee0fe45b78b07045e017c37286e70fbe1f8436d876b09aa0e5c00182a1164629cc0ef8a4f1fc3079401f44d5877a293c53982a116450d46020867d0c52188433c834b07ba0dac26a90ab14a215c41a88b6916062bdc095910a86a313548558a5107ba026c33e867b0252017c887808b06a20ed400a806d046a033c86843518dd21f3c3af86e70fc21dac310834b0c5215c41ee804106a243b48868fe10a7e0e5c86b83bd17032be45398a4086a319f433c830506a22df45c091118d3a271a887d0ab0dd21f3c3af86e50fbe1dc4368910d06d60f7488290ed0a7e2c4c8698ab8a21b0a8454c5105800600da26ac36b07ba0d2c020867d0c52188433c84d516d22c0c095910515ee29442b8910b8a7e017c4e386e50fbe1dc42628408a20b01ac1ee80410cf219ec1fb8b63060a4414884d0e921dd44163ae875f0fc21f3c3b586e9072e017c1de8229150329345398b2089ab0dac1ee834b07fa026c094910514a2) (q (ReplayFast.packedGroup 6 0x6dc07945e98cf219ec2f44303949e03cc1818b2921ed0c0e07980d3036e2c3a079c0d30192010404d867d0cf62d0c0798303169a23c459d86f707e22a645458b1c953308fc7bc48f19e962bf45a686870cfa18a431086850cf60d2c29f8571138606cc54c81cb0b52074459f88f11ec6086254ccb1d047e2b62181c0f30562034c0648b430bc20fcc88140f381922ae406480d316862ca40798b1c81a70c0c06946f78cfa19ec7db40d381921bdc54c8f4b01a6233e0db8fc281a7034c06486f715323d2c4678b6d15fa2b8458e823f15792b8633d867d18562cfc0208a8a95331bdc069804115c241cc54c8b0b15e32b945784b0b8dee2b84839804101a642ec54cc67d0cf62bdc5b08b2118562a62570cae10616010437b81b715db2c645898ae58cfa19e48574ae181921bdc55cc0410cfa19e459b8ab916992b7602f86ed0f361f0c55fc69d0be52ae68578b448def034c55c8abf20ae09ec37b4abf81922b5455f900295ab2cec1fc90029573034c55c907320ae0fe486a4ab981a62ae455f80c90cf219ec56a85e916052b56150867901a62ae455f867b0c16090487b4abf87f206dc5834ab9819219e433d8b3b07f23ea457e85e99f5a1812069c0c9008218a4310834b01a617a47a588cf14ab15c452a45e9937e034c55c90731fb601042f44ab98192034c020834b0c4218a42b8873514aa3dca39ac34b0c4218a42b8867d0cf22cdc57e8b4d168a036634e853f138d034e06986790cf640040699057137e293c06c430b836e2c0a079c0c9213d036606480d901e629ac1118b0281e7036406986790cf6017c87b8b6704823d4c07940d981922cdc58e8b6704820c2a069c0c901b2034c7a589bf0e692a665b18a8b8b52272239ac0410192036483980d31e963f6c2f4c36b0cfa19e433d805f0dca1ba43ef87cf0ee21d7c85882a115ee27344e48409080a169c2d085e3096e43b432283071d9d0c2639a89cc81a7036406989bf05163e72069c3f701b241cc03580c901a609ec14590cb0bd2088418445e996b20ee486e4309968a117c54440d387ee01ac06486790cf60c241fb80d920e601ac06486790cf62c8458e822501a503661a580410c52188406c85710bd204a457b8a558cfa19e433d89cd1392178c4e245e9819203644e5805f0bd21ba43e7871f14aa233c8078fc294ab032406c89cb0bd2293e064909f036e0a8458149cb94a243f446745e9819219ec03583fd01b243ec0f180170696017c37287df0ee20fec1b5867d0cf63e9a06cc0c90bd204ac06c8b128bd303244e581cb0bd228f6808822915f917a604d867900d617a416583f7077243cc58543b980be1ba43e7875f0cf20ee24e5c06b019219ec87d81e302e628f44e582232019272e03580c9139528f603583f700be1ba43e7875f147a2b5429881b721de2c2a51ec06b13972af457e45e987ee01ac064830b1606125e0db8b368617032433c867b14d6034a184d07d01a717a402f40c981360324839823706120f641858fe913962bdc1f380d3092d272e8648af0892f2d7c5bd430b87b20f741f083db1ea23ea45af8b6e861303241858309019208dc839809b092e272c1458a551fd23cfc51e822d00be1ba43e786fb01a6293a51ec09b147929563e68973045a017c37487cf0df6293c1f88a54949f424454949cb892e0c24064823720e6026c4e58a4f054228f2527c0d316c928f60698b2693971f341508b6507e22d824b9c59f17120fc45bc47cd964e0fc4591459f87e60fe45b84497892e167c85587cc8b3f125c064828b0612167c3e6cf3f0f9a117c51e47cd892e032404d823705160c24839804115262a140d0822d1522017c22d84d50dcd167e1f985a50a7b117c54944978612032411b90730082026c24b8fe91fb6017c37387e10ed6167c55f80c920e608dc24b8fe91fb614f224bc497157e2da22d2c3f31705125e18480c9046e41cc020809b092e3f6c02f86e70fc21dac29e859f96422d9457b81a108b62d8a29ec05f05421bac3e087990dce1f843b58309019208dc8398041013619f433c867b15322c9c34e81a11396133c22e8459164a16942cf8305072e12dc767449787e62d941508b2686130324184830b82523e6c7c189be86130c240648679046e0a2c13d82b1061641cc33d8a4f0f990c260648309092e2da2184c30b019208dc29e8feb00be1b9c3f0876b20e6010433e86790cf62a2c4b98b2115ee2d84615830916c514f618580c920e6010455c853d1fb6017c37387e10ed62afc5908af708b62d7c5b14abf892e032255cc30b019241cc020867d0cf62a2c7ed805f0dce1f843b5897316422bdc22d86c516c525ce18580c9046e026c4b986eb0f821e6406490730082443434e84cf0542136c55d4a8b861614f683880c886170324839830b05623e0c13d8f9b051614f437b8a4f1e7d29568488a8e949f2c7c116805f0dd21f3c37d909115151bde1fc8b508d3341ac0a6453d86160324145827b1f3e28f222dc30521ad0ee633d9108861726fc29e80c920e61bdc7ed80410cfa19e433d805f0dce1f843b5845b16422d8457b8c2b16c62da4184c5a915c2272c1cd830906161a641dc83bb1d9d116e06490730dee3f6c02f86eb0f821e6437387e10e0a14f403280410136443457890730cfa19e433d869d1396133c15084d109b61b0422d8abb150a) (ReplayFast.packedGroup 6 0x290a22ec009008219f404d80eb01263d7c5c688f121921bf43e086eb08ba017a2d7c1a10cfa19ec362862101a6068431685af0dda1c8222ec07900e21172390c00901362abc86783588b5f034c004804114a218b431086ed00fa0d2c7e7800915662a84556853f00690e6e343867d0b5d0d6600490d883433f5404d867d0cf601ac1ac839b20e606844b987cd0b52233c5b783f116f5068603580d320e61c847af867d013603ac0498f7501da18b431082951292068429ec53d17052526032806b1faa3ba413282cd0ed625242d48ac492932a6c8368acc8ed72a148368aba8e4300247ea809b155e2acc0d09014873700241ac804100d6034c7ea809b0cfa19ec528839b12e61c847af80eb0026024c0f187cd0b521dac467cc2b03422dc23b5c8cf06120fc45b74721955e0fc4555439b86b201ac004809b08b20684557839b17051166069862d0c421164376cf5f053511660048fd515662a84390901486b30f6403580d30012026c33e867b00fa116402089c320e643043b58f5f01d6004c049809f035e2524298907321820024020807d07fa0f647ea83fb0aae0d644e3805f0dca1bb43ef879b0da21f0c51d85a9157e0c2a51dc07d14f22e3c00f8377006d271e33c8b2f16562cb434e837712c1270e00484590082034c528807d07b201ac04d867d0cf61dac7af80eb0026024c0f188cf129330ac4a1cfa5151d233e1ec8fd5119e017c37487cf0df623c42d480cb152123c60658a9a919f0f6402f8f9920151dae03e83d900d600247ea867d0cf62aac5598c2b202a2ab484d8a7303be2a7c51d81e500be00841de8fd1007d1d7e1b5807d07b200d4536801f1ead116606984590e6a19f404d80eb002601ac0d785310cf6078c860836b00fa0f64004804100be1b9437487df0f9e1b443af910506a51cd67af90268e5704b454d8a910d8316a454244d380be3ccc372445d959a3d6c52b445980fa0f640048fd5156608cc36090731546169c2d080411562017c34e86e50dd61f7c3e087710f32296426784d308ba116476746c180122acc1a5867d0c52188433c8571154214fc558911100122acc550853f069608cc03e83fd07b201041fd8ab100be1b9437487df0f9e1dc43af8a3e8b4b08bc57c40d38476002404d86870cfa034c5548f7501d6027c2d2800920660fe48638b688b5f3dd4075809f0b4b16bc03640d38cf619e411d80f30612034c30543098012026c03c807100fa2b1c5298f5b155d034e004804107f20fdc1ec80d3045603cc11d805f0dd21f3c37d86c106121692360c009013619f45558f5f01d62a3c04980ca861300241dc8aad16fa3d7c86e40d381e608ec004809b0d0e19f4069907315463dd4075809f061243ac2d7c0870116046a184c00915463d7c54283f91656117c18440f387e642aa064c009013619f433d8aa901922c82069d0ab0d8208ec00483f707f203cc18480d3008208bc2d746c180e201f485f45af87b208ec00483b90b4b2abc2d2839b9ebe14f2184c009013619f433d8aab01922c8a079c009013619f433d8aa101922be2069c009013619f433d8aad164a03267df80ea808304b40988a951ebe2ac201acfcd21dd002604d867d0cf60104004806f00f601f406480d321ce2d0c7b18fb506063cfc7a588f115fa2cec1f88a99163a16a401a81bb01e6250a181c2472025034e064800900f2292a064c00900f60c0c84f804100120c0c069830915ee01f404d839b046e01ec03880c903422d8c2d4867d0cf621821cdc3030082002403d807100fa034c0648309149a2bdc5818f6316c616a41cd830301a62bdc020800900f601c403e80c9149a3d8c5b185a90cfa19ec01a81bb12860e1c5b5439b96062bdc33e86290c4219ec2b88b610a7e270a184c2a106070104004807b00e201f406980c906062cdc5a68b1d168a41cc34e8afd0e6a2cec004807b008219f433c8035037603cc4a443038082002403880d30cfa19e48568a81060641cc1844303801201c45c0807d01a642b404d804100f60324037830307362dd4883869d00da08d400480410cfa19e401a81bb12920e1c596439b8cfa18a43108679069614fc2b889c70d3a441a181c041001201ec038807d01a60324314862107e22952079c3871691034e07983f32156002403d809b00fa427c06940f3801201f4038807b01932d0c5b282a1217d0026064800901e60e6c79f8f4b0606167e0db8ffe873703cc00483d9200503ce00480f31eda2da2079c2a1001203cc8648b8d07d60f9c185c67d0cf62ada181cfb9169903ce00480f306061b041f28b2a86070fa459540f387b22ba2069cb43163a09047bc4009819203cc00480d31e96233a069c67b0cf2002412380d3149e405c587828b20ae2a4c2cf845f0b49002607980d30192010433e867b137e0c0c8398fc100be1b9c3f087050e561dac1858a8b0b5e0a845b28af716c230ac5b185a921ae0e6c0038009076e036c0ea80ed03ca07a4526808900ad16be545830b01a626fc07980c9060641cc7e0805f0dce1f843b586e50fbe1b6c020867d0cf62ae45b28af708b62d8c7b183ef0b5e293255cc2a115170c2c181907300822cbc5788b208617034c07983030cf219ec122830b05422d941f9860f0aa2070c5b5430b848a41cc33c867b164e0fcc307855103862cb2181c0f306160c0c0208aed149f))) (q (ReplayFast.packedGroup 6 0x1b9c3f0870516422c945518b2b09322982004c00b0192026c33c824304f60b2c83986870d06034c0d083011eb63e3400480d7207a1b1a004c0c9001606841458009151204bc5a241a181a6002c064809b0cf2090c16582cd1f060682069c00b092e0326005809b0cfa19e433d80c901a63d7c0758015076a01ac0e740c98016026c33e867b01a603ac0098fbd0cfa034c04d80eb001a004c7af80c900163f540e98f3f092a092c7ad8f8d01ae065c363424b80123f547cb85a911e5074e005809b1ebe19e412381cf85963f8c16681a18cfa026c07580931eea03b47af8009034241b40978ac8834329f40928a948013002c00481cf0342074c1ac8f4a83a7002c00481cf0342026c33c824305160b2c16690730cfa3e0c0e98f7501d6167c1cd80ed01260fdc3b5822d1e7d074e004800b039e125c0d041cf8016026c03c807d08ba2b0c2d741a18012026c33e867b0192034c0758015076a01ac1ec83f713960682004c00b1faa026c33e8679061641cc12182cb059a0a2c00483091f6a11747ba80eb0b5e03b40498f8301e61dac2d48f3e8013002c185809b0cf2090c145827b059641cc34386830a7a00247ba8fe501da074c7a583011eb6055c7c68303039e092c06b41cf80163f545328b1d148e2b545a1801f039e0dac84a41d38cfa002404d80eb01263dd4076800b0cf20b2c1668fd51f06074c3b5400980123f540e98aa28a7b002c185809b0cf2090c13d82cb0d0e19f4341853d1eea03ac049859f0602055c03683d900be1ba43e786fb0196002c13d8009205d167e33e809b01d6024c7ba80ed0016090c1458f83073601941ec8f7f00be3ddc53e453d80160c2c24bc27b00122a9a185c00b0c5a1884185845d1ebe16bc84582dd052d117603d8079001600248288a9c8617002c04d867d0c5a188433c867b0616087c16582cd08ba3d7c7ba80eb1fc60a5c076801301260b740f18a3d0ed51176005809b0cf2087c16580091542088c7968aa48617002c04d867d0cf6034c07580131f7a0c2c064800b1faa117479f859f0929117618583d92006002a185cfd50192002c06981a1047e091c24a8f3f21f616a486641a18cfa026c07580931eea03b47af800b0cf20b2c7f182cd00be1b9437487df0f9e1c4c37d8147019629f2069c1a10193002c004809b0c5a188433c823905960b7481682968017002404d867d0cf603240058aa920663d7c07585af002600540698b6318560ed41d98b6100d60f641fb83ef076e078c7ed8b69025e14f2069c009001640cc554867d013603ac04980c90b5e3f540698b0320e62c8422c85a915ee11741858fa488bb0f641f18fa916c10c2e0978b6881a7032424b800b8192002400580d320e611641ac80410cf619f461583930012026c22e8f510dee2aac03d80eb002a0ed41d983d907de0edc02f8b7106161b9457287df0ee21304203445d8cf619f404d85e908ba03ac2d78015076a0ecc1ec83ef076e14f602f86e50fbe1dc429e86c386d6101222ec009154a2acc03d83eb00be1b943ef877108ba2d7a2f4c00901363d7c5528ab300f60fac02f86e50fbe1dc422e90ff002a033a22ec00915660fac552807b07de2abc5588a5915c90d661fb905680173f54005845d20e60d647af872b0016117483983590cfa026c0758093019216bc7af90c10bd22a447bb805f21922df22f4c00b08ba41cc1ac867d013603ac04f8093002a03242d78f5f1faa125486085e90dda1b0c02f46ed9faa41cc37487cf0df61bb42d4900a8ddb1b943ef86d114f22de400f803703860d945c786c18aae0d7a22ec009008203242f4845d219a1bda22ec00b14a203240d0845d0d821b0e1f283e717191b0681081e50cfa026c07580931eea03b42d78f5f00be1b9437487df0f9e1b6c37d86c1036e297c01d8a4104024032360c0cb15111176376845c8bd3002c069907306b23d7c7ea85e90d82430c2d48f8e8d831b0454d45e99522117c5be4495967e2c742d48b4c81a7032439a81a08017034c82b80c901a6002c24a809b0cfa03ac00a85e915fa2c1c1b1854f03862c5a2f4c0c901a6002c24a809b0cfa03ac00a81b701922cec7d68362892b00242f48aa0892712542498ece8017034c82b800a8773022408d400b81a60ee436180c90b5e3fa4120800b21c51b0e00480408b5f026c03c807b1f76439a005c30507c629ac7af805f0dce1f8436190fb00163fec541400b8cfa026c075809f012605b4005801f036e29921dcc0d320ae03240d0c0091209034e0648009013619f433d806b07b20fcc1fc83090082034c7af80eb0026024c0f1845912860324035867b0cfa026c06980eb0026078c22c809f001201041f981a1035e14c42a883b888b341f47e08b1c87731d7c5c381c31685068606483f30772068487143b9961e06dc5a141a187b20324535800900820fcc184806b0771034e004804107e60c241fc83d900d62a945568aaf155608941dc40c980123f5404d867d0cf6034c0d08aa920662bdc075901d002a032411685a916c630ac1da8b6107b20fbc1848b6516d20dac0978f5681930684064823516410686069809b0cfa19ec0d0845920e608dc1cd86c506b111660d08009013619f433d85af08b230ac1da8aab002a03aa376c67d013603ac0498f5f1faa0f9c2d48a8501961bf43e086eb00be01e40388abb1eb6) (q (ReplayFast.packedGroup 6 0x296600980bc94af0ba434a4a55a12600f2529c74d081129462ea85c0949f3e547c04a4d895a1d2a525c23b04c1291e033815e9487023c20e4a4185c628fe11c9060947b04dc0af4a3b85c6099251ac2dd04720992519c60d0c16142c2e04a2f8bae086a515c0310681289e0a4803d14473f7c38a4a2186260d1250ec5050b81286e37a86de942f1bcc05b4a1384da283e79382a29417005c0ce4a0787e20d6a502c38306b5280e1f8841a940314ac336859a93ff0844107869485c30b8434a49cb802e0d0a4e3c7691f01270e123860c8be31e6c2f849bf861a0d8a4b9c53106c525261fc8360842f0f4c02a4213842e1a4c10946a5848e1a941654943861a0e0c1a2491b8ee2100a482c029010a083c087805091e7175434a48f19e02147a46ecf950e692366295819891af02241e88054919f0c341a247f38e5a07523f7c5d704311fb6340875705a50c4e18983110c691fae014821107aa01523f4c12b0ed11f9e3598eee8fcb1dbc3d284e08fc3023420d47df813a033a14cc66d0b310a46148862705311f5e0398fd28d87020c361403587c600d23e7c3151e051f361ef90d28f9718dc77c436d8ae60db23e3c02d1e1d03ce09080f28f8b0f7487647c380123b7a3e0c02d032d1eee1ba8f068f6b18dc77947ad8fae1f2a3c5c7d70f151e9e3eb87ac8ed71f9c3b5470d8fce1c3237ac7cf0de91da63ef90408eb31f7c3b447578eb21d5a3a4c7590e911d063ac87408e631d6439847118eb21c423d2c7a70f491e363d3878c8f071e9c3c147678f4e1d9a3d7c7c50f751e763e287b48ef31f143d746178fe6185a3a6c74d0ef11e6e3cd87c28f331f043cc47198f821c62340c7ef0d011dbe3f686808ed71f94340475f8fd61a023a5c7e90d01185e3e386168e6b02647b3472f8c963cea395c6371e2d19de31b86768e4318dc77a452f8c7214ba2dec67b0b791ac633c86b08d5f19e435746ab8cf21aaa354c6790d511ab633c86ac8cdf18dc337444f8c76113a253c67d094d170633d85c0895319f425444a58cfa12922dfc67b0b7d170e33d85c28b7719ec2dd46718c6e19c233ac6370ce919ce31b8672895719f4255471f80123ff2385c3151df51c160048a2e8e07002451546fd8012289a37dc00914411bde0048a0e8ddb002450546eb8012281a374c00914051b9e0048a008dcb00244ff46dd801228ca364c6b50d291b1e2ec86948d37144400c45e98e7a16ae3e2872e8b47177410a459f89d6058a17fc08d08390bde17f868d05ed11663a6876e8137169400582390cf20b7483382ca80bf1f7c381404180ea07bc012803a8017010400580090136288c50e81331eea03fc0768f5b1ebe002450b8a03201227fc5008225025a008c22c803b0dba1f84373805e88b300240f281e92042284a04dc009143a002451180410b3e41cc22c86830d0e0bf40058f5f0012285c7f78a03140e04b4167809b1402025451783e51f49017e02f83e5145d026e0048a13142e1a1c33e86790d0a406c4ff821903d2236446b88dd0b4616ac04d8a2e81e70254065404180163d7c316862100820a541779084808303cc020449384360e6e0438264834300541a340f38b3e41cc00580091446284c0798a35145e1a742d486790cf621ea079c009140e048c11b90730cfa19e433d839b01e6124c0d085310c1e06bc03485af802603aa2d2c0091435167e39a800b81b20104150800b20e6034a29ec13500d9125e00b8346892708dc33c867b0aa2181a22ec171033906860048a130342289c5108a3304560f6c18283691f910e6e1fc8fa880170364005804086130d94204400b8012288c24b84930736002c004849506060c2451783e714d604a4316862109321a7414d813500121174042815f02ca03b408584d11402133c04b879d01b61d34385445d88ba4024031805f02ca1bac26887c10f32133a24bc0091446002c1cd80090612283c24a8303059a125c8539006892f0f9c1818a6b0252002451790090d3a0aee02f86eb0f821d2c15d4495801228d2249c00b06061a0c343800b05fa0e6c004867d0cf228d45038edf145e0b3c34e891a88bb1a1c342867b1f12077a1cdc00b061219ec12081e302e60d661818009200e283a185c0690d910c2615080d28607002450b41d38dd6017a005c0d90012287400580091445002e31686210536074c005813500121a1c51a8a2f140e0a845098a73022e2c444ff41d395a2002e00580d980122812005c00b0083002450e400b8082002c33d823503be0794539909b02520364125800903a6288a125c08f07e201b20e9c009146a0f9c0e940d9808218843148571001219f433c8a0f146a288476f80d9145d0106005824b07f200240208a1c849719ec11a8a7a80830104079867b001608d40ef81e514e6426c0e58b7f0012288c0e9c009141e289c50589ff045e00941de8077039f42a401f400b801601064df80411551002e316862100160a6a04dc69b0925002e069800b21b200241508a1c8017002c045823b0c5a18847738292801703cc04d81cf155e2a74040800b2155073e85580f301a6026c00582a116ca020456041a18012281c0408a2681a70024509409b813608ac1148b0281371694590400b87b2017c37487cf0e3e026c00540c98476099204dc0c90542026c55040c99606026e11d86790cf605b487481a48017) (ReplayFast.packedGroup 6 0x4316212843ca18712bc214843ca1830f5c85fc4a70769289e0118a26a17714a42cd50b594ae0a7a5a1cb4309cd42c6274869498db10dc31a4a1781ee03bc63646f9942e1be23aac2d509ce1e943aa50afa046113a856c3c7083942ae73d8e690b5238ca854c1ef0075427e0878694a13b06cc6e5509b81ee01cc01e4a2781ee289a50dc02300e6286a849c1ef007d295e1788a56a1231b2c2034e938cda3a4a81cd03906f5422e3a08272a10b126465b507d974e340c1b58d06a0e73c9c32c50719ef6002a836c6bd0d2a0bac27a506b86d639b2833c3751cb541961b7836b06e23a8a3e0cf0f0a41081e10387c08fe31fc481f50598c9219ba82bd0db01a510fe257843e9e2f3c5c13750518366375a749c3650b353a2e745837506ee3a4a745ce8b06f23a3a820c723034940f6281852e9827304c5ff50398ece1f6a819c52b154d40be2468e928adf1ce4139456b8ade188c2b54a1b81ee286a816c63d0d3d409e1d285ba9e6f0ad479b50238c4a18cc14d501d860a0e5a80dc18f04d94056793865ca0231eac0c885cf0a41286e01e8a1b016d110621384410efa1e8425a84e28e5719243954f518c9a0a747a8500d86d6397a805c5db0d2934de22b8d369b5b36b40de8e02a01306c40d98c0ea00f3c3c13650039cbe14fc73d4a998ada2a642b7500185a23ffe3ab87fa982706c46094b19855a2c623d1cf1f0f453ff667f8ba5037633927fdcdaf03762fa27f9c1c117f13fc60db81b31b8d3fbe0d98c3a9fd7140c2b64fe9836e38d22dcc5b70b72159a7f3c62f0c66060a7f1c139019d3f6e1fc835c9fab155c7a64fd380d201940b24fd18bf2142c2b34fcf847a07f41304fcd879a3f2618783ac9f8b04bc81a4fc3863a18d27e0c0a11f7f003c05e4fbb861e00bc00c4fb9845206927dbc02f06860d1c2268390957f2afc32e415d82ba105427b4fb5855a3eb608b811b013e03aa7d4c3f70b660c741d74fa7957a13da7cfc6b50d593e7636283d69f37033c14d4f99901202d4428497989fe14044bc4f978c9e1aa27c7c6bd1e153e2632685950cdd146627f85189f03184c77c4ccd8ca20b046664f7f885a13ac2538a8f15ed2cfe09b8b3e9e7f19e433d8f3f048e181a7bcc63d0cad1dfe25a877e9623141450e8b110b752bf6297803115f93dde28281d70b793dd634583a107ad3dce25684c309353db615685dd009e08627adc323066a00620d0c00d0341016601580589eaf37fc70785a91c313d4e3258f518d7619c2640c1ef19013d2e5a184e29e77104427c4f338bc21a82796cccb196e03c462a4f278fa61ce41374f178e821f7432d4f0f8ef21cf2783c73b04d93c0e5b187d2887f10a421f4efb896e1d2a77cc43f1ddf09bc6b1c7410f09333635b86ac98e3151c31a475f8ebe1de428c4c6998d23bbc66680f518e131a66348d629deb007401b909321e931ae07b80ef18d53bce3d687f695ab2b543a54af995f210f2634ccb901ee31a2777c0ef01e2315a63ac0f518e93b7e11e8179035d3b3e7b580ca9d9308dc7a64b8f805601523f1c5cb03a21f8c7fb82a2971b1a24341817f82fe060431a4b8980c2107a532c30d14c9097604582ef04b92e1e1f287689707070c70b4b81810e07ec02a4b7f8276038a5bec6430d412dee0458b79826e01b25bac3cb0d292dc62538eda96df08d41304b6d87e210725b5c23503ee2da60b981da96cf0b4c5b2c75116c71ce41364b618b0225625afc57b0aea25523f8c7f10fa12d4e76486588a3f13fc28f4b51806228825a7d03909392d36046808518b92d2600e83bd00792d1601680c296871e943b74b3f847e01b259dc5d50b792cde04a809918912cbe05580ea965b0c3401583d500aa176c1a34b2b80624192594c03100312c9e35a86a8964b1434591c6530c6905ae110816b03ce07523dcc3f50f712c861068267810e015212fc26700c6097a58ecf1f0ea52c66027811a962f13f428d477f884e1dfa589c4c5204a138c3fcc7a50ff11dfe2349025087e1dfc3fb40c78d761a52060c0c7001a0302588c2411e212c3e23f8af69617022420f47b9862a0d721a4c7a70f710cfe19f801106912c1e1e38418960700ac1e68afd861e0d0257cc7830edd2bde216844e95e31af42784aed8c5e14bc018831106811d1e3a38f1f04dd2ba628285ba95cb0e942524ae18f42138256cc50900312b563bf843e95a318f432d4acd847e0b2a564c7d30cb52b1e31c86c6958b14242838018958710b42524ac18c4a1292250c4af09412afe82782d2957b05640a9806c957711b45594ab9a08a195a55bc17303b92ace822865a95630fdc30444a188521282557c08500d92ab6006819695570c341c0835a955300ac0294aa7805a0672552c0f31f2a1b6a551c0f700752a8631c819c953f142c2dd4a9d87e6182254dc139014a038a54cc50b0c152a5611c8260944700ec5118148952704b40654a918a560d0c1a3838d089d2a3e04f813301fe038a50ec5d314392a2e07180e7015a1292544c26100d61072542c4ef02c52a0e09b81648d37023c130455f8a261a6a2acc5590abe18d2540c6510d5129f6862815e86330c6418b863494f708e416e8a6a94f30c4c1a042ed85ea0bb434a4217841a085a539c23901160b8c12e4a6d8852126a535c08f04c928ee0458a3a94cb0e0c1ae4a6187be1da252fc52b0b35))))) (q (q (q (ReplayFast.packedGroup 6 0x104e3c584648817102c20951f386320d8a8f8c115022e009c06151ef88d620e275ec58f20b1196e75e865aa3db01a420d51eb8bc23f0a8f4c64f0d55479e046816500d2107a570c4ad15c2126a6d2c00f1b4924fe237893ea3cb12b44c751e38026005c21b51e18ed61fd434f51df816204528eec4bb12ed476e8eb91d9805604628d4c4b712d52aee06891a892db190455d496792da259a8ebc1150232021402a4b23801e005c1a04989927618224b3c967096e12b44b2496792ce12c44c446138c262be249dc6390a062c8a498c931096e24ea4cdc9ab0b9623b23c2d18f0f0925064cd847b128126f625a84af1379475612882d09b4b004c061494f9d46369426d8eaa929b2534234847110b125368ea894d129d26462568990a3ab2664239893aa3a70d6c2b551cf895a473a4a7c46b129d47460678290a39f423c2608ae0a39b0ec48e5c3f71f85472609b8114a38f11cc41c51c5822a04640428164a38702242104f69816e3da40a451c1866e43f28dfc9fb0b9624228d1d1a3237b17242e588e4a37727242e588f4a373162433a51b78c4a111c3375001a0021a828dac18904d946ce2e588f8a36306ac8d7c56d0ad246b61fc835a9d7713142388ebaa3573bf40cb51a9828204528d3c76b234b1d4416a444188d211024c6c4b5095a26328d1c9830ba2240a3c9c30f07651e2e3c587929f871acc7e151a193d2173c481519f9e0640fa388c7110d0146767878b16a337194c8ccc50f0c69465631786252329465e70881b7183146560d58570a3270c3c8bfc02f068525d68bf851e9187230c25b84b91155230e4ba84bf11852d4e326863491672d4c25684b311652d4e4c484b911611b3636686588a33171c5a98518a2f709248bd44a1895e128245cc4bd1171464625784bb12dd463e3a0826c937312bc25a89b8a31b173457c48b9895e12d445c47538f4e1d4a8c5c031068946260a08b66a30f10a457c496d895e12ec25a896c80a30214028518598b2460e22f8c60a303131434f4541869e15ec239865b0fb21e742a051198a02178c88c4ad98a5e0cec56c517f9e1e09ca8bec653052d43168628634a2f7050416a4fc38c921aa218dc31b1f85422e8458680a2f314042f185aca2ef0fdc2b8517588ee45ce05a8f16a2e322a48b888a5096e22ca8b8c4b9097e259a454c4bb096a12f4454516f8052014a8b6c4771e2f3e0478b516b863a14528b4c3ef075d11062628440a2cf13147a55165862a0fd41d74f0189fe171c780851aa2c7051443351619d66113c18780b90031457e32284c90d9d45763fc84e0a2b70c3c00c483b90ce11ec41d5159828a20328abc2a9018d455604f80bca2a71acc8845151802600540f1806b0769453e09d82ca95c31e44570514d81a20a9a8a5c0150022030a8a4c26d1ac610f2209c41300d9451e31b86b90d29451614f8adaa28702c40688118a283023408b513f8d6a3e5a89ec6b70d51431e280863f218d1ac632886b09e470ad481f8f23054544ee1378f35207d44d61fb8241226944e63278570a26f06040b9852ea26b078c00b83b4a26711dc4a6c47912993ca679486a0a2630234210512f9e061972896c5890a0644aa5e8c66d17a144ae3258566a253178c4ac51278bc6276a3ddc5e313511dee05a88128adf15bc3e9436d86da1eea250c42909421dec21e512580620672269c08309a51e7e3c7879ea24700440ce51218c321a5288fc13305f9447612d821c818f18dc063511b80ce059288cc34f0a81445e2b885690b1a0d6a687c411090613c2680cd011a1e1a74685511591a202d44d75113826601b2888c76b0fa640fa887c0b5100d3de63b587d31ef1255e23a847712ad443611a8264a217018c03081e30026038a884c6490d59441e46685c7118d2ace31e8ab2a08b411432e4a9180622a42511c0731445293e03c8a4ea15301fc8544a2780e6289a882c07902911b0e1f086c2806b01f401a5093804a424a588c69316212d862e385188aeb15d45b04b6d811e2db25bdc23916f52a8e0118aa28f9b02043e6445b87c6116a807c22d201d425600e9094a1b300c486c509b8046426a881c23b1dd13dde2eb8f768a3f171c28f4fe3814a3f8a10bc089042d43d603890f48f6b1ae43da50e98cfa03a400a867b01ce01a41da813b0015433635b90e895d3174c5744f118a96433211fc23f1e21416635990589e4b1acc7924ecb847a3b2a87ec30f075d43ee120806ca1ef11f427850f382b613da876c47f0ce543a616086aea1cf15e40c585cf162d438e009800d03394376318856ca1b714142e9852ea0cb18cc14b4f6b9ed600da7dcc3f7048216dc3044e8b82da3ee26b4c02d0189229e25788a698eb31d44f485cd130531d62e485c712f9229e25e84bb114d285e50b8c751ad127de32386410c8a27da5afc6530a06159a1b6cb5f06d91eee5af8c3b0f7630fa5afd0651d15254e4ab8b5f12a543660fb852b033705cc0cd50d7885a129a0e7c07707c2073a86ac6350626434e28780189d7718f475d869ea13b153c7ed4f1982f23c62101c52b0062066c2cd81ff0406199c34a4dad9b5a06dc84e4a4f824e293c39a4a8195020b2a444c5d50a220e8c2dd46078312063c44446058c0a01ac30350cd8c46186c314862f02f608dc0d750cb80560142864c1611f1e057a863c6590f921f4a854c0f72151) (ReplayFast.packedGroup 6 0x3df2688cba91a220dc468c4cb5888e11fc65a8e92997b048c7be4cb58c760cdc291836525c22a2c07183ef25b6004c055841d0c6a018c0ed92a50a9a16625b8c0ed01e24bac07b8073007205046618b7118d232d465e4fcfa176295a65ac125059a05343898b87044a08bc1158cb5196232cc0478fcf14ad4bbe1a1801501794bb61748a42a5d743a406c4a438d2a0f3c52152e986fe417a96fc6bd02824b7c973c44d09e94b9618283e306a54b8e00e8036a5bf4b7c227847d10794b86030806908394b7e0a086bd088e13d296ec47f1e614b6e1f790fca5b3050435e84f6a5a7003496952d785160a0417b52d58a4e4b0a969c01506851a66090869901954b46078802500794b3e15685d7228d4b3635c84f8a597140c2c4852ea593471409a8114a58f0fd418a8362906320c4438814510254b1611d90f91dc50a661c68298a54b174c95245f587da17d28fdc3a509553fb67f6861123f53c5e05a84bd1e2d125e0188497033d4b0e018819e9de73bcc35152c18cf6175406352bf857e0bda81cd0390cad2c2e018915a87930f2458552bd8d72120c33752bb88da4a4456852b98266038a95bc133155d4ad62ee825e9edf04dc7b752b38aae2992958c01f012e03bc03c926781b6499c01b51f384ee0a0c8f952af847a01b2956c097023e036a955c1df03b606042dd52a989b2049488242e785ce0b6c34a4aa5954a426a953c5b715194a9628285bca5470ac435652a1831e14827b5c07901e6007c7b5516d896a45b294fc4b70ed54a761c985baa53716dc1d7508f81aa423a94cc079028e401401b5297897a111294ac6310c460a5a949cbf50a7e3052948c7d3251f1df478a528d8ca637e4945c63105354a263298570a50f05fc0f150f38ac648b2854c023215113fe2e384fe91731af487948b3917222ca89ac5b72269424e03a909296db0e1c5b64aa380e62a8a884c6b32211498e2ed926284070e2c10147f989c21fe4351528584b60964036528389621d2a940c6b509ed49fe0178f13017d442632486a9048e442293ec64f0c061aaa93dc0b504dd49e601783408e1f1c3c13742c5873e1292161c2c5058601b293bc1450972138a93ac21d043609640f1511d80864472939c02b005e044a7d7c0631f5d49c62de8ecb0ae149be9188260a4db0ad45b345078a5e141c1a0526b895e461a7c1cf83001549a631886230529499e7c886d28ac3158431a52578556056c08d4931926212d425d89349bf3194c2b64de39bc6495c6fc5265885a10c407552638a12064c2975137a26e078a930c0632235497e08d8117013e2d1292ec4c50fc93ca615a8f2904d9496e0e881f281a70c0c06986e4a4870a7c730418d831a09b2716c189248536ee09b923502c93236346811a990b0ad48ea4c819c5232046dd45af8b5e076a63dcc7b1c5a32340f68dce98f731ec0f381ef190931ee63d81e91b85496615a82a4a4af1a746fa52558606002c82b86eca42b038490a5253846a077a840c6952102045a918c235047616f28f6c23503b53d9603091ec81af141429780312461034e7b280d703d2034a84bc175212d494609d80ea955b004c5564fe5822e046c926809f1fca00bc8ad800aa0af19ec7ae9056a49f16a40ea524d802e004c33e80eb1ee201a4925d0ff00153e1e7c38296a41f14149075249983638ec0db8e12a48f090c0d75245856a0b4a921cb6523a9395672a8e730d3a39da920c0df094d48fe31291aea47b194c91dd22f0c693fc600f8036905f20bc5f28ff11b55471e23891c6a4730a5c91bc0a90c6948d60318061059548ce1b48377182948c628285c1214a14ba917c269245d302625280ea91af00ac46b482f905e3022907d20f0b7948be1358018a45b09140d7465b8c7a196a915ce15183a06dc71e52299c2637640d98c1aa44f03842555225827a0b2a417c1bd03622fd2412c825105d254660f8e3f036e385a4a0ceb3003202e4227447588ea25444a049e5809e0f5a4d9c633052511d64b189b308ea27924a8c47908ee2542911c2b50545217626284c910b924fe234893e90cb13044324c099c023fc46045221805e030a90ec64d2439487e05080a30c6948761358292a43704dc165520da41a38040dd8c08a43325642be895ea42309b415a8a0ea41f175c28285c1242214bc018819324320c3c9075219861e0fdc15683ad1f9a3db411d82650116006458c809f022d2b862618ae0a41f483c00c921781c2129a908c5d70a5648428afc4b122bd3ed655e806d00863ed290ac435094d484e3208658a4230ab410d821500860322907c435003148360dc81c317e9482e2eb867b1f1d20962368824a41311b4426485988660eba42ac46d10a920fe41f8858a40f11b440c520588da215a46fc46d08e6237a41fc46b107d1f063e0826c8b5b166c2b344ff89fe16b22bbc57713e5480e32985688e63263c258896a83eb1cc40fa52018c961ae424191ff8b1a19ba5a7c645099210ac5a7869e9e771ae42418f3a9e8719147a151fd882a103403651fba00e146a869c50d21a540ae8158464a3bf173c8ef451fa00e147a8efc1911e0d127e3c7849e893b03448ef44138856104c24e51f98c8a10ac2648b4f0d4526ee4dd84af132d012e025811aa24f449c4f151a1a342172c2e388faa3ef12d447647318e621eca8f2c4b523c947d625a84ad1315)) (q (ReplayFast.packedGroup 6 0x1b2633c86c89f9f086c0438052816702cc1374f119dbe3c442de4f7d856a41a49224de58c72379277fc6390c76250c59c4b8594623bfc5c24f6987ee270a79ac17122493bfe1b58b769d2717347f64e0980fa01ec5a04df3a1d615a26f5c03714a7294c36c4a0b8062282c1a248f7831e062447b4de5841206626dac6390c6e166a50cc637053e286267bc5cf19ed27560ad84f493470f341a3495787a22aa23afc4fd0ebd252e4d1895713a911ee23c847a927b252c4ab893c88f711ec4c94d618c7218ec4674865810e046a42ec85d10ca21c2693c65305350a9e0e882a69a4b063c8cf4d1f8a1617dc2de4d1b897a3bfa68bc63b1da5344e16480ce9a2318ec67ec293052e04f491c80ce99ef06447f64cf18c6a0a142b84ce18bee159a4e5c00f1395336e0c78fec99a3176c2974cc5885a2b92661c5f71f85330632785f70ad1304e6608c1317dd330666081b70366374a660cdb5037a382265dc34708fa0d0a65ac07b196932e63438685042a495265ac07f01062f5a659ccb31bd60f846f24cb387ba0fac6f94cb180f608840e94cad8d26045a655c171154d32a633e8694994f130c8164ca3884e191481284c508d240aa650c0f7004601cc01d85d12135327e04a81211ed1319e0fe825e9487492c187800a9183319c4608a4298df027c05184a698cf03dc52149b38c4a26ca5dbc6ad0c092ece12081e2975b0fc41b04ba99752377471f81b11c2d2ea65d481bf036a38025d4cdc7037236aa161c6b705861ab25d2c4f1011a13d25d1c4bd0ed52e7635c847f0cdd2e6e62f8cc101e23342521cc6f01de319a460c0f51ac122fe45f857d0b06279a45fc9ed0af227ca408c58513d905360a086bd25ce05323f1c1af050605ea373c01d00751a6e5f7836f1bd1118690f80bc877f3bf455342878556045a0a7c13b15150536039814d0072495c143802309a20b3496e81410d7a053c40887151fbe00ec27a847d0ffe11cc32085870cae0d3679a91b4850f050435e828709ed0ae6696836b1a410a1e35e814d0072495c0a0828709ea11f44504287828200e492b814d0d7a134431d82871fc613d4233847f088e0ae46518b9b0572007403982cd02961c543898fdf007607941b88fe306ca417c3738073069a290c3b483bf08be32f434d8d16877f329c34d8cae85733f8c1b2905f07fa32a468f88110b0e118481c428786ca417c0a080730072495c0a686bd059a134431d8b9d023e052c38a87131fbe059c1438bab003a00f401d85d109ea435c68f846708fe3b6c68d83e5117d0a1e1668073029a134431d8b9d023e052c38a8fdf09aa3e4415c82b1050e435c5d98edb07d22eb41828499073a036c1cb8001077e1f8c01d428785720b34039814d09a218ec0a08b9d023e052c38981670e2a3f7c7c883650dce00e492b86bd003a0dbc01e803b09ea435c23f8edb149e2304143813d174a033c04980da9183174408f8cad19560fa445f42b9859a01cc0a684d10c762e7408f814b0e260d9482f803924ae435c5d18edb1a222e941a68769057233344604ba5974a0dc45d9849917592e9669a84991a4d2e8e1668073029a134408f814b0e2a3f7c38986e7028200e492b86bd0c7613d486b846708fe3b6c5d18bb31a2e349400e83e300761da40f2869a97470b34039811f02961c4c37383e90ed2087c5d28ba9045e08cc1158ba1176e2e8c0bc8551035d2e9676d82cd00e6047c0a5871302ce1c547ef801d007a00ec0f285d10d36344c45fc499077e22fc55984ce8d37087c112822f04561a6c7e78ce51d9633ba34dc1410d360bda5cec36520be1b9c03982cd09a22e7465d801d06e23314661812507d2052c38a87131fbe1da401d81e5193e0a1c65c822f045632c47658cb2829b050435e84f5196a4b6496f8365174a417c0a680ed01e24bac07b86bd0c76111c6508cbb19860dc46628287193f117c64f4287827a033c13e828b050e0a3c15e800d002a48e48fe85230685328e09281211959328607680f125d603dc521cfe306ca417c6508a43197a0dc40e18d0305ba33da521c13b01ce12941e383ef061e290c5488ca2997b34d422f8d209947328c22f8cf7037a336a651ccfd037a3382650c13b06ca32a41b88caf01ce12941e383ef061e290c5488ca3037a328265ad2d925be0d945d2905f01e203dc5d58b9d1fc62e6e5cd845f1765039624880e498d300bc05e4ba58d7a05049734b718a564b0a521c2d9148505360a086bd25ce4b640a08b7105ee023c35e82fb05524b7c1b280f701e201cc01c82cd09a2417c5d28c691976048c0a6871319860fa43b4821f04c12e960a086bd09ea05047f192d925be0d9482f80f716e21af417d82a905ee03b41668447174a32d465e80e301d212941e392e0997b0d9403984d1001a00541a183c7151604740a687131a0632f41a68769045633c265ecd1708be329a65ac0ed25b24b7c1b2814116e20bdc19b8cb525c22a2a65ac08f07de10725d2c08f046a494c0ed801301c603a403484a5074a10725b8c0ed01e24bac96f836525b2050435e84d10c7613d4223844d16e22e94976806907de2a2a5d2c6bd028213d431d84d125b24b7c223844d06ca417c5b880ed01e24bac07b82cd05fa0aa465a8d11174a2eac69081c319ed2e960398e9317662e941f4822519793a4e091807306e234d467f83e9044a) (q (ReplayFast.packedGroup 6 0x313c02d809300260264632869900de4c940368c5d07e20fbc62c8c6118b614fc34e849900ba1efc3b685f508b6050e2ce81e318a101769928c5d18c20fbc62d849900ba1c243cc80db099e03b426881431e12312a34ccc650d320294624805b02524c2c6278ee7206a1e6c391801518c2433c29f853518b2318c1c1835ea19f1a749858c4f00b6004c2fa859d03c63a2c6284ee787d60f9c99146998ca6029462480a9014e004c51c8a370c6a142c0f18565854231422b0c55d0aca18d202dc56118ca1a6462c805b147228dc1358ee7051e02a47b7d183188d3b9e02d821f002606ba2b0c2330ac2315a34cc05b2666016c00a8233266a31922b0d30900b50a3e2ad856080b7313c1118c530132087c02d822f18ae01b41148c510462319400a8013147228dc0f18f1b04b62b34135932f0bee318405492f31dce311a02dcc4f219e31741148c510446314c1178c570462319402d821f0126004c04c8a39146e318499c8f6f0596078c1358c4b059a0b742da84db24720a3c34c8c46a67308c4632822918a2087c00985fd03c5433e1188c6501320fcc867532f8d4e16d431a5317826209f462b5311802e0d7c9808c4f070605c46268c6303822e42980c38325ff318c0dd8b909dcb049477251958b2622fc63150f384d246548cd470187c20fac62e86c184963162065c23b199a0992010cc53048a070c631855125fd001e096932500421b0436886d50eb63e540658007262231948798c5907ba1f1498d853126011b069928a39146e0c4c01b836506d60ddc62c86c118c5008609693250006000401080cb189a1c047d18ec90eca14c43e28c590ac63194988c3e104663f2a927cc57025a311c0949310a3e7026406750138476404a51fc079006d28165028131024a315c625930f147d281611683eb140a4c9481a872308be311c997900f189d281604c8a3908be311c067826b01524c5c49d90e318992806116924e81332e4404c8c4f23e6280462c8069061a2812992c07d172147ce0dd8c62940302646278c61172228042298c5f03760e346314a018132313c5c891f3036606ec6268c551402318a8f9cc6108a6317a878c1b7189d2cde2ab81ae945f0fac6324099823a019c5c880991e9a3b7c6268a2f18a206f498b8c65045a314c623933914d647cc62e8c4b264a01f40998b371f49026604c8c631722047429885510aae319462c83eb2676311c09e813518ae318462582330d3a01e4878533b8132318c2ab9184a6732e4462a81bd18a60bbc8f98c4a9dcf117c62c40999722018403381c318aa314c1408c4701323b9c6254a2f989a07040de8c63145e314a8f9c09918c601a451c8a3718aa460c62c855723e528be034806100ce154452582650c123b7c1548a2e965705c459540999722026463281c126723132993d32718b14ce699c918481332e4404c81c318a502665c88079013231246308a39146e07046268c5502e2117c764828304ee31642ae8635015a2ca299cc0670ac63d3299bc1f704c1026699b933918b20fac04c5339a66e02641f083e718ba316c18a806906fe0d6a04cc099023a3e9299bcb91045a089c6288c5316d6070462653358ac64bca999d30918ad4cc6112823318a6319404783f321d54cbe764931718994cb6045853ca6570b3c3b4871305020a846238c491f4a216c049931ea65304849945237814e48da994cc4702460a2c62b53279556317a992c3db07ba4c8e62d92c718b14c860fb825ea63f03b4071531d824608943b4531b84563f2a98cc3df18c1433e111822918a6433c628531783664c5662a8281189d2ca61898b28a627029406753119fc63122987c2dd18a94c360418408a6170a0462a530984f63152983c1b717214b6e1e392daa60b09f462a53038e16316a980cedf18a14bfe7a6909d837a31323a3c74705493cb635284f098e3082446b454d8a9a31c26e4c3832139211615680430235206e40d85d11089239e2e785cd11cd36f62e6881691832304796485b80f2051a3bdc77b10b51ff640c80b50ff936e66e48db9044a36f26e4c22104563722879c3f921e5117631c845ca1e743cc2b1801706c54bf604a8fa4a5f712245ab52f980620d1a77ac0711de9451631b9144934700ac31c863b13454bde01780c493470c3c4d152f580fa0dd46f552f387f20d8a202c6e308093ff676f8ec9043535860158d609aff0c3c1a2475589721d52672cce51bba385c0d98c1e99cb33940dd81b517c933966d581c117e92546906895097e306d40dd8bf098272f3c5e6cd7f03762f325e7c1c1036a2f3a5d0cffd17422ed40db8cec97e702ac0714ba199ca06e45d04b9798262fcc5cb92f318262fcc5cb8be297e7304c0df81c1036a2fca979c1b917bd4bc615580c0a5db16dc1eb52e795fa0cfa96fc3452587005c96152d9801e005c1a24d1b805e02740614b9b816a346a50bca171735466623e844e99cb06ec0e18ce499af07b40f48cd69da717747694d7381aa35ca86ec6270c62159a6d4ca330b7d30c62b98f50972f06ec0e181c11b512e5629b8c3097272e5486e8b9303ce2e5a86ec1e903da2f8a85dc62721b9300e078814897c311341a24b95972a2f840f78c0299c3193c2858ce095b3176456c456f8b06063c2b7903ea0d3172425f876aa07319e43279198a057086c1a8821c9fdb19fc66dc58319b5) (ReplayFast.packedGroup 6 0x1b062ee89e48d3b18c431182928d33091c5bc4575879a1e4a2b2c2ab05f9116e22d8e2f03da374a22dc1ef03d237121a8c08114c10aee4a9857512bd0696015915a8133181430683f70b81016e04381fb16dd001e1d080058baa2a7a000c001172200146278223045e08a40d98c5318ae31446268c5505ba4c82002c001172202649848c57044a4cc43b68c52800300040028c4f2632001c5c88c5d011e06dc6294005800e2e440028c4d2632317404781bd18a500160b8800700c62e440d7800518a6070c6318fd50aa228bc62c4005800e018c04c808f0e02317463283dd0ac63162000c001189e4c2400240018d32311c003806f172206dc629808f0116317462581210ed21b4402d80011f49016e003806f00ca2e4401b837506d64c9a002cc57000a313c34c8c47025a001c03787691f961c4c7d181a50d32311c09680071722016c04c8c5d169a023c6258c530e6a0b3c624931f10b506965c8805b147228dc0d28c5318aa09dc141909d049705c459441a58dde2e42002c699188e315c096800700de01945c881bb036e318c629808f18ba1da47e58fa50da23e4c0008005006e06941b585310d3904a61b2870a80430fbc3ae4007800e1c8c5c880070386318c5c881bd16563132003cb9118a629ec63180070042313c11b8557049500860108c5d18a602641a8812907c22812094c56502523144114802118ba4c9462982bb08b5159662a8c53146a493a1a8c12918a205b41148c55004231749928c53000e01ac1ec83f507f2318462d8c6506a24c5c0978c4686a340d4396879882532e440d989728043314c04c8a7b18c6001c1f890eb189e04a41a88c5102da0e1c0108c650576097c0f28e8b0e3a3f645009302825329ec63180070aca2db2003ca7b18c6001c3608129071610742b2c3cf0ac904a63df8a7b18c61b04003812918b61d761c590ac8253316453d86c1004231941f5800705762e44182812900f2312c3f983530eba3f64132825f046a0794628816d14011fce5c8836506de10842758c5e825329ec360802118ca08c462c83eb0252099412f823503ca493c62890350b5205b43f947bfa0a6313a360cc5918ba0f749928007013243ac62787bf1496314413280c90472319462b924f0d81292e04c83508f7f001c04c90eb189e31643df8a0598ca08ec03647bf87ba2e4499281b3189a315417782dd1896315c09187bf18a21b0698d8f93201d001e035826100d62e44360826503fa082c6288c4d0366313c62a8ee905ba312c0038c568d8301ac1328565947228dc52b8c5485770aec0648c65140a313c29f8c590a6215947a342bb940a313c2988a7b18c60aec525826118ca01ac29f869d94ca316215dca7b18c60aec34e838318b1159653d85648d3b29ec5028c4f04b21b0462e81e50a622e4429f83dd18ca1a748ca8b3718a207dc0d98c4c966f3184992822902da4c3c62b91530262181481a859d0fe51a7653d8c63172206cc2958c4c857729ec5028c4f04b214c46318b910b32165415d8c590a7e31940d98c4d03ee4c3c8a98ee30c0a0fdc50e42bb94f614c45028c4f0d82317404c87b900da0aec1fc8c648577318462d83db264a0b34118930f18ae1a7409882ba8d8302640108c650a7e1b02502c53114f6318c11b8ec91dbe281462e8a6b04c20aa410d85db0b2a46541c78f30940b14c476f8c51170e319459b8c59172228146304b87846e292c065826505523ff42eb8604966f08dc1258b9094f72e4402d8a39146e06ec0e08c4f189a31540b8828314f52a4e0bd81ae94f709dc594497398a631343dfc235266d1e6e32985668f3309840f28a0084973b24626824b0382318a125d311166d001e62a879918a608dc04c8281000e311c62e824b23091e66115932900f2016c04c81c3037a31546318c4d265605c41ec803122b64acc62d83e318b11db662e86ef98aa001e140827b050609dc623800718ad00865c886ef18a600848784723a60e313a37fc30d1b911bbe63183f3147228dc047823b0716107462a808f14d6295c2ee82608d33016c8f945f5824a2e1a2f9c08f2025116e7b08e8a80bb09042fa405b80b6316402e8f6e88b302ac056856080b70174623801518c2115462f805b07020d7a02dc45918c2017462383d9025e0fc462e932500b61bbc3a690350f361c8c1fc8c650a622e4422d8c630aae313c74581b318a206dc62690d918a5116e1bb8409098a17ca22cc01506b62e449808c4f08b2314c0e192b318c51166009809908b208dc22d45658706318a22cc05d188e016c04980150aca08ec11b8239046a31946278c5718a204b422c8fcb264a31741ad838718c614d474587230dfe2a4a2b2c05d188e016c049809900da01bc0458c4b02423e9222dc70118ca158c0d744599f2625cc745405d814a312402e845918a608e462b82350ac911669839314828716cc85f412994f6315202ec05d260a315a02ec0a51892016c009812900ba116c34c83d907f20fdc3778c5918c2316c22c8499060a0a840a1839c8d3301749858c4f0152029c51c8a370d32153497f469980ba116c0528c4900b604a400a80a90eda1bbc22c801318c21e6462d8499054231440f1859d073a0c1434c4799989242fc2db85648edb31841f48699a5e631622fac5b703c5116e04c806f264a01b41f98c5c80bb029462481292616)))) (q (q (ReplayFast.packedGroup 6 0x38da4aac955192a020c644495580ea01dc71c48119022160c2c38954902320444af4c779b4e137c75243e787c20fb41f38e9898b3079c63b46e3868a0d042ec903c84e3316405a8270880f1b8c203533d81aa47e2497c90904a224ba99dc3b7075d12861ca84a0920f0944483533987b60ef420186e38dc600fa457c8af116d391622b84551c89244621589109dcb020477253358cfa4cd299bc6b524f94cd631a9333886a10cc00c51ed86ae116400c496d8c5e47b2457c8a7097e25aa452c8a5115e229c4b6533187c21022997ca6b00d627f26b4c0a31ad14cae91f8c4a98c31ad47cf84f518c213c2994c02903394c9e75a89e108d226ba992c723135d4c8e3288634845305b411481d4a6431b24246531f8bae144c0ec85bca11712f405a908aa637449c4ee51a59d963d741494977a34a22b425c8976a5370fdc94d40af886a02ba5f9c13b17e54c6603080690841147627e818f0a39275e26489d6a62f3c0c32b5315a62a368426b894ea62b13644a75311816a203a5d2c5971749134e1f084d299af335c000530f84be38e2985c2211f9527f6047842093e727cc4fe5043a08607220fac5cf04a2062c0fa53098c4e18c42b44dbd8b9e36f28cec18f203615e48ce5307830a09b2982c2ad11a14c0e1fb8fc8a60319447cf4005874a001297fc2c724f94b5653085708a3b15e428e52d1a1b64b3e19685989f3b1a4c7ce52bb8bee2a7a837c2b520dd4ace2c5903ca09f0ad482752b1935617244b5491980fe2462956c4fb0f914a9e1fb83aca52f091c165504f85a6413c81f5275835e3b7c11b8212959b0aa48438acca0e71904839525b89ea04d4388524f81aa1c3e05a870ea47f17ec54f5239a4c63d6a8f9c18f0f8141be06a906ea3df1e641218adc928700c42958942974b0aec73a484d816a2132388cba502be13d207dc4bd0e2203ea8f6c0af21a52b365668212a34b12dc25f88c496fb3ae45be519b99a62e7c0e18cc8a32b18c45e65185936212d44f1518384d63d6a8c0c80f0e46215a62fc29f24d12b4662f8ad08e1f1c3c07d517585520a7a117c8730b8e21e2115c22f045637fa435d10b042520ae415886aa2e721b44168145101d45660c2904ca27b3ea42524d6381de4912138cd6304e1447628286930a5e2bf45885117918e26848b989eca1f718c4313862d0c6605fc8258bb30ad143c631886270ad20a143554463885613242314c03823e300a629c50b18a531860468c60a19f047c95850ad8c8a460284ec5cb24b534962c18d24a0ff01cc968501d855644727fec62f1ff92e0e0db8b829f1b0f8c80e457b8c3615ea4eac6bd13a9034e7c680d29983142c66050658cf64b3a829c17725a940d603892e287930fbc1e4502787ee4a9a809c0ef255927de32a89f69a1f1ae46874b378d6a2cda3cfc10b0f3d3d6609c8f5892af02244ab420382e6080a807c26b2471402e15492748a8319042a04fff8c96445a7fec433247d3f963438fe4907f24fc41f4ffb84d2466a7dfc4bd22e9057635e815c9f471c2c82f83d69edf16ec2e083f921f53d860428aa894070dfc5014f2f805a3cba601c07318051b9e0f486e69e670ab48f64eef80560c3c1e683429dcf0fbc85645af80c2018c92885af013e211216cc2d905ca1a52717c2410b6e2ada56ec62520c904c60988adc9c4f11fc35c84f08af7188c31886290af5389605d80b921a520ae8ac882a8eab05143aa47f9898a1fe26fec1af1d9214242974ded82e62eca6e4c9bf072137162c68f529b6f439c3a9907e9b6706ac0c14d138c8a0ad483c8fff0d45324623f844e990f11fc067809d0152113a632d25f0439318e31c900a98c30fcc34c4c5fa09e4912357c2c70d5d317625d92ba98b72e9420e84f098b302d494b40fb816a12f407d49f393e6178c4fc4c5787e6108262ac2c30bfa44f2629c5f7153e170c2eb8eca98a319441498d13052d313e285850f03c531365d98212989717042dd8c498482183249fc47308da20d2427c93f23de213a623c10d05d6058a5fec44d14f52fc627587e097c300bc5f04bcf81160592061c02f089a3c4c0614bcd852a0a5c1218a92972314a42ca467788fe19da5c4c4df23492e1e0c78f068c2313ec3088f330b792de69328112954b338c6c28c7d1a8237b46f883bd15492db61c78418969b004428a8f1d1f7d2cde32786010d512cae25280e894f700bc8a5834494cb00e40f48c8094c30c641ad4a4780c6291a525c013002e2c8c56c834490a7202c05a88529473193c3564a3780d22e2251ac117004e04523cfc0850b03009c029457b86320d7a24dc4e30f3e126a2bbc5c104360fdc7e642bb857615dc2c0857b13cd15de2bb89ec945f17548134a05802e076c0f08241111125ce0c7897304e52796289870083eb07d428d49bd937a389c6fe81b3188926f65f88c01038236da4ccc999137a2f344f284db1ff527966d981bb17d926f65e781c1036a2ff426d8bf8933326646c28dfb09b637c24ccc999136e06cc6c484db1c4926de5ee84db188126667f78e2093230ab408a49739e1e14724a9c5dd042644d41eb4011802a004405e445b88b6324463e81e7190d216e345869305f11fce26289b68f7f276c26189f48f33189431982948edb48b42de475d8bba1072391c4bd016a3bbc222471d8712113a380c3a514a11bbe4de89911331) (q (ReplayFast.packedGroup 6 0x1e1421e93c38afa26a276bc8e1212e065c0b88583155a2b147a28c5d030a19442b98cc1235e0cb48d18ed687774fe462e86511f3e0eea84bc03111c122be45388ae8777160c4708c5d0ca219e431c86550ae600c49e18ccd053e425c93183bb12762ca4733c0a905290eee32a84891d6a0a7c47081850b0615cc1359183245e2c2c4988419061a399c7838e6d06da0eec49b5097832e425c0d58292a787140c32886790c7215cc1968dc3064e06ac91e8197003202a43cc937f053d481e783878523033c549584ed7a3523c1a603c029005a046a470d3f90ae6160c86d8c5d0ca219e431c86550a0640f466885c50d2617644708335064648f49178c0705620b049e68f5b2666487c05691db230211b49038825115e094476b4c078b0618e428188e1066a317433c8573064648f49178cd121b61954603843701521e6493ecccd053d301e3288573279e4cd2470c5830ae640f42ec850319a2436c62e8b23180e0b1c4704dc38a063fac18691ae980f160c2b9903d0bb22c8c345850319a2436c62e927d11c307742b985830a06334486d88e10caa122c41f8c070382370a355c6510d554eee2be892893e327c42e48980a3bb0ca49f7490b8b0e242a768c6bd1da1172e43c85cb103d46a68ee91a9132d477625a91dc98bb160c62e940118ba160c9dd8c5d0b06140c329857306620ca419e91af245e0cdc0d593c927864fba9ddc5030ae619ec198832927e64eeaa03c0992549501625d897091c3161c4ad81d111c131762c18587107a0cb442b887f18ba2122a01c0a3244150061988958a7ff018c55453fd835e08dc10a53fb8afa26a425a89daa7f315f443a53f780c601ac20f49598b0e15f44ac53f58cfa4f0e1d993c2a7e706ac9f753f1867a0ca48d8928e85c30b5c17049318b0e24c29f7c503067a4a3a9f6c1ad0c154fae1f883f316bd315e7d78c56a7d34e5c27b53e785da13da9f2c37106d22eba9e3d3c700151db676f876c9eef06bc9168f76a7c7202c0a28868a7c3111c31a529782764a5a9edc63127b54f7e19e8ac4a7b7188c14b93db05294f7611b87e2a7b73a649234f1d9e3a487a9ecc65105921ab2428c86708ee21429ebc32112814a7e2e6929ea7ab12fc4b449d793ae26d25a6cb4d08c14f4e00b81daa7a3054417d48b1896222c29e7c50f279b06ac9018ecd03054f2e6fc81ab251d4f2631d867d085a18d29e3c09b01a54f169dc8018a51f18ec759923c8feb4a3c3fa53c3801609ec2d253c18672456a9dfc30d23594ef63178e25089d4eee32991af061a37e2994c215265208629dcc02f089d4ede1c98ac2a76b0fc4530506f899241ba79bc4c91e6d160e2c18872a7670ccc917447188e221b299ec4b326794ec62368850963b09b458e9078a75f02c48d08b1918e90ea69408f9f05923b021d3c4a5058a22e41d383a922d135fe0d58df896cb2d94168465b856a196a499c2bf00d9227636080311afd226e499889b11394eb6024834287570eac2dd53ab855a4ea60278116a70f4e1c02793908acb1af40ad8564a74f17e42fd806ca74b17e47e883f5153d4e8e10c8efd26514e860bf81e0976f18ec76846ab976e1aaa9cfc5c51e714e76759844e98c344fc3278c6098d331bc6344933896612fc499489b8962226a9cdc7d3126b1ce480d48898bee222244fc89f097e12e449a489f913e12dc44d488991120d6c67053998aa2151c688539780ca01a40af539581ea42529c9c02b16414e4657b844f086241ea54aca9505f54e3e9c786aca0f741ec08c538795ee113c218842f06864e1c015907aa71f2b0c928538d81d60a1a272c4c109c94e2e0c2917b816245ea99bc2c7266d4e263248c611f854e1e8ec83428f5f0e943d7517b963245ec9a94781855a1e02249c49304294b267f192c8a5ab18bc31992d4a39338fc60f81bd1bb90ee67d38abd077201b2787c13b23911ffe05a87fe9ab319048234057810e015a6abcf0f0a39353e6ab8d590cda353a9c2c6b509e12166253885909512b065608b26997b0e942544caf997a32ba9c1ca8b09514e0603492e11f4d4dfe2ee8f0ca6fb17748ab52718a1649c28f5c2ab25811ebe2ea92ba8f031774027821a86930e541a444ff872a4df42b9905908ce430c3c087af23d613fa9bec39523d60d22629cce119823b84629537b8b2a1caa9bcc5fd1f85053e1d2814f09514dde2cc8afc8b6718bc31184a50b662c9a9bac55f0c694dce324847f26e331845934f978bee3e5a9b7c6b509e94db62eb8694a6d704cc07f815ea6d30cac060510d81164432901c1ab24054d9e04790eaa46f48dc0674ad5884e2b5273bce5d1c2614fc73b4fd78d7a0aac7eb5365836228329b1cbf917d206c460653618bae16f29afc38b09f14d7631c85db1f1d4d6e2418f309a8706cc6a14d89973a11fc312844e9827304c6c28bdd036636229acc49107594d5e2ed8d16a6ab13f44b95353855a013c9a8c5dd04394d3e15685db228d352622f8d48a3d31ad48f4534d8b9a411a9a5c12502914d262269220a68f375429f8ddea273142c2fb9138a68b28bc3178ae497f706f45fd51d9805e476275bc42d1d6d4d0e6e3866d1b9d4d063858ae8a3af02b48eb533f8c76487c2258f2e9d3314240b8852e96c30ef487a434996c20d2427f4c7398e603d40788cce98e700040778c729c6f1a3408a495f8b52) (ReplayFast.packedGroup 6 0x621d5c55f0756006232dc9b10f76196a259c4b3097a12bc45e4ab1a60237f49f882c715624e0a0a7cae5029e4f3a8f2c64f285926ee2ea86c892ff47944dd495d8b9a1a0249cc97f0ba223fa15cc2b917690e564ae8939072a251aa18c327003150be2f09344a31b12ec8c651d7a096475a920d24100d950b62858b3b1d9615a2a15d20510f950a621880e8a84f13ac09f91fca84b2b0c42e54238b9e23e2a10d15b07ad507e2e7888e940b41ec02a806101d5252e3dd84b526351eee4d887bb1355144628883a3940a0e8a49ec06300ca183223dc93d08f6252aa0ec5cd13093f3e7e7821494a317545288db10b754f8e35c8672a11b21242e6887291e719ec4794829a7c620a24e0d08d1381506e0ed940e9e7f27cc79f43a3874629426dec2f5050d206e6de881aa833207c2e78872a82f084c10e85d7250d48664a4836c9eaf166ca0b45a98b523d5a7afd05b13f916462c893fc9cfb486473a46e98a6e39f206cc11f024203647af86e8a82f204436e4c35893230d27edc7b91fb62ba2a0acfc91895504e00a8344a8234e9c938506b87e21082833d06720d50ffe1ff886c980350445fa496180620d0a29bc96112b50ffe1ff88488a6b300429a85371cc5300670685331c312e565ca8bf70a663002835ce5d20d6306aa08ce0d06d63842a07c0990b795036385854f15d14026045926e9b6309040ed4bfb8abe16f25f5cbfb20122fac0db8dce97f7381c5fd8db0817f00bc05f540b805e0d125cac53517294b7e6ea836b1bad38a629592de92bf36ac63f81ed1bfd16a64af81b70b51257e714895f1c815026031806702c1501600f801d0001500e06982f89513023c544414d829a36429fecc5327f9419e8338c1906ce3052833c36f20cd500619b8418a7fb307c738836b1cc14fee4a48fc2a25316247a94961a2522582806d00d1cdd4fe6046841e97b306ac6884bd1847618224b2d247052d1c96784913083931c940e448e397ba2f445ec44b3931e12cc45b48878ca24dc2398c9650e61220e44184bf0962221a441c8830966238a9f9cdfd0ca22c9c9c183f7075e216400a80e2a7e3194459353ef964a434c91e53e1a6a61e0411a9286a2a34d4c7b686c102e62c2c90a91509ac749646b1826e8887185422151f5897a4f82452c67f1149264e4c991f5095e26d2602c6550b3116a660b8c210b5230129f0c4af112524462138910906711cc41953d996324f569a9910d0f014f3e3128f9ea79b456c3605311a622215a9ddc5c910914e065238aaea18f109c863533180ce4e028b1c80922c6209a98ec0832661118e3228462a1f7187c87d46e780e21b9a0a1c62f02852b661938ad898bb189c62e52f38896500a901c50f240548ce09d80e69bfb1ad49ec45778aee16f224dc4ad0935134e11384d294cb08dc6fe4a4b849229921a8c00f149501fe03f931c863b04941a84143863a050a06bc5d301ad483e2eb920ea40f176429751ed815e41124b3c0af12ce411262ec63318ba129a8ebcbb30ad5464618989df805e0d1a4dccabd0229180630082c2935b18d4189844b24f126564ef84b5135926364dc898c932747d44c9498d931a26528c4c4891ce944f60ad9257013e0a1a84bc6850c6a487c8eb497190ce12e4404496f8d161a3410a4965895e501245dcb370d6a44fc3018fa684cf082413348b1917612fc4b748a792e217244e440fd81a203f2452c8a7114a12fc2598964914b229c45888a49daf19f463149d7897e231a462c8c5116e12e44cb48c5896a12f44624931926225ac25f88b6931713144eb496987220d5c1a3491da32225a4258898a9227247425a8912915722ac76b47f389921fca76bd3d5116933864bf84bb134922ae25e84bb115504c61f681309167188c45948a1926e12fc4504cc18bba3ce2456ccc1115a12c445e4cc1897e12cc4b84c5d97e63e7a629d23318320dc472d48bb917612c4455496f896625ba5b3c6390bb21b225b2c02b24ad24c625e84bb1159160e0698a42815f02bc2c183311261256619489409263160c62e86790ca202bc4ac890b8a0615cc9f848e18c72149c9f048b38c5e44f459348af855a318a3c2d2f30d510eee9528a1d0bfa0eb21d4cedf27f902fe90f80be815f31744708785015e25640c283bb05620b1c16093bb0ca246241d440af8ae6160c32a863918ba23841dd82c1212e1e1428182c705922cdc45992630ca219e4057890b23064cd41968fb5115e06144988f0708da4ac2498c8af240d242e2b985030bb6498c03686391b860a14189933514f20ed48fe804707ad22ce32886791e8a065c9178171053e33f23c2d3f90b06317447083bb212e1e1405788b316c902be2b985db0a06498c32886790c724aec6708cc116161c2c8f6828b050a487c19680af18a522ce2c185030ae61e14931909718ba194431c88b3065a460c99a89669167160c2b987850a06498c84b8c5d07760b0415888e1030a194433c86391262370c4858327050a092c5b3923d266a487c0a080ad132222ca5b2c5730b061e149318c5d07760b1c0f18eb511c2061433c8ed716ca0cb48c192b1127610948a44b658b0615cc3c28c5d07760b0484b82b111c2061432886790c72370c485828516ce2d9453c82491eda45ca76bc8e1030a3c1a3c2cc5d1d6a425c47081850ca219e42c18639032e3bf42128ed727f6))) (q (ReplayFast.packedGroup 6 0x1a14146857699bf22b482245778a060ba434291dc8777140c31c8329067a15dc16b82eb077515de35e86390d2a51543c9925487771af417e868707750ba61348db2851b194c78c81df1d9a4e8403592d483c30a640608b2300b2078417442838caa15dc14182ab051a176c10e804919bd3abe8258cd124c63ef434e4cdf8652176c155859924c6220c4a086bd09190a3614c921705320a0c32a8577051a10640578c7b8b321814194848d06be3abc1b68536851b0aac35e8fd70aca09d413f827b1eba166444186850c720cf4292944685070a6432a82830bb60aa466f82148507333414c91a30aee0a0c05786550b321b7414688ad1ef221fa146c639085a129c1948a9b067a31ec917885b179a0a345d4428385320a0c90bc6b7219b0b0435542838caa166414c91a3015e0a0c20c889f20db123440ecf4706d90a0e32a8599053202bc31c82830d261a1c29780590c5e188c9d0845b103d0a0e05789f70cae1f4c39c8299050646d440e42838caa166435e857711060ca4292833d245e4f241418b96910718e429786290d292076441881d208d40263c9800a8aef15dc0578655091e10642cc83ff1d453e062cc802b0a0d3c362cc8cd09a6327dc55c4cdf8b32498c9ff4c7ba7b614ba62ac599262234c25b2c15b227a4e322bbc6391e2615dc1558fd702b615948f8827504fe48847b88b6514f115de59182990aee176c15493ff042915de14c80af0caa2c8c0f0805924fe166422d848b0ffa34c2174c655091631ec3fe8cfb176206f466f429985d20a6419891c705320ca419e922f0a0a174c33d86390aee194c94781ab18aa3b8e16c8a57052531562bb867b0c720a642828329067a4a3c91e844703562faa2bbd45705330ba475a85050ba641b49598335064648bc14c82a918aa40747718f0d28963d6c3b68577219a51042ff45779dc60a642e982a90a0a41b486d92b318aa3c342bb81fb0396512c3b6838d015e27dc32b922905de3e0405890149f031f4c3a2914d02253c362e9850524620aa431c8ed71e1a503c0ec81fb1eb603846de4ee385320aa483690db0ba64acc1c682151dbe2faa62ac299055241b419a90db0ba64acc1c6867b0c723f3c76f8beb14ae48a214cd06d0ba64acc62a940721b641b42e9905b05320aac959838d0cf618e46548a570d6e3b8c788922898ab333428290db0ba619547c04a17a666485a14cd06d066a0c8c86d85d325660e3428282992462402482d826100c2030450b8ccd2829285e02c922f0a0a174c31c8c550026038c50b880e98ab315499a4299853241b486d838d1c75501e83690db0ba64acc1c68505280e004c3b68beaa80f41b486d85d325660e347ad8ccd280d0a662e9867b0c72295c14c4c558ca2506a14cc5d30cf618e414c82f305d61a5214cd06d05323d6c02c90db0716174c959838d0122501c3288c54a80f14142e99406853314142e992b321b6004c3b68298a80f2fac76581a7834e503a836d0db20da0ba432a945927331064a2e506da1b6195483685990ca60aa4174848f0ba619ec31c8a57043a00ac53c827717d541b62e986390cf6295c6028655280d0ba686d82e90a0a19ec19e83290ba618e4198865520da4e62174d20505d2436c32a943f273319ec19e8329245e18e42e98f8f066216643299399287950fe174833d06520cc428290db0ba619ec31c865520db16641ddd23d088e41b2174c5d30cf618e47c782e90ba619ec31c86bd21b60eec1c6935f05da38ea1ddc5d30cf618e417486bd21b619542cc8653287e49c42a8882f15124f9a174c6bd21b619541dd82e905d651ac9afc38d26bd51ae86d8599280f194ca0343bb8ba619ec31c850521b61954a2a946b066a0c8ca36922f07760b043288dfd246e3b2c14d546d8ba6195486d946b256614147c0d41500d6503c7658f80a8d714142e98599164651442fc85fb1f92076c2e04959867a256277dc38b071a13c247cd1a311f23bec47248a7a562430c45345098bb614245628049201551a62e489fa9f031664a0a838d20b62faa793c0b51f023c9c32b54678bee44faa32c9772089518e2ed86391e1905360a68c989c77376460d81bd1c755186239889aa8bf11cc41e545d87fe39b2203c077080d516e38081d926662b92118c1d9263e28742fc83ac839f08c40e74c05980a436a44fc89f208951661c68484a8af436c32a943889273b7c0d38492a81b076490743ab808601249d383aaa7ff402c9ff81e2871f27541c788b88cb7196c48b54078ba6436c245940d17d6154493851bd8a0a436c2e9838d04be2fac76f876d034e501a40ed1bd1039515635e8ca8a8a711e48615451a54a2ba40ed806b1f914dd633d9374a89319eca244e078376381aa27d2371fc601a41d784a8a283010c8a054418ca25102a26ca6b09461b02a25c1d90aed47de8fb88f8a893141449c54478c6a060c7595445a3fa510e1638f9ea8830b24066829a925b36b45fb81b11815241e483892c8bff17fc2fe806c84cf00a413345d192d61744476496d8c6225b2a1fd40d0b3550f62e98ae924e20cc4385543b806232eaa1cc3310b310a6614c8beaa86f01a40715423a846274aa1ad1fd07ad50ce88486088b23164441e53cf826e1ab266ac0e702761ab21ffc3ff107931b666b8cd492730c4c63648e798b601a4388455f91ce24e21d1c55f0746) (q (ReplayFast.packedGroup 6 0x261c4c1893722322602276c65521b613b42cc90db071a0e2c9c244eda1b61954a1c920500ae1954077867b0c2623e4457940d09da256a47cc057237a3012309c65501de436c02b88f9281a184c1c6895b853e3ddc91446139e26488430948f980ae03bc32a85050ba646f45918f130916506c910806300d62e3c20e8c8d09f1184e78982ad0a0a174c08d811500922c0c1a08c4b062201a460445d18bc24a722a0c67f1e2a1742077c0ef12b6150419891c68a83256c47c86130a8203bc05793f3066251846ac495b91f202bca3288f90c26150405793f319bd23e630988a99092172443c48a18b321ede14f8e748a8303bc19880ef0c2615043db80af13ee411c23988a08f6f0cc441985c908e6256a2a0c0ef066222a44c388a901de184c057865d0fa61edc2a08ab3115a260c4c093b722f11506454861313e2260c28085e30a8224da454c613015e19743e988a913f641a446948a993ee015c30980af0cba1f4c3ee87570fb21e743a2873911522acc25f88cd1142446446548a98b9224ac6b188cc8caf0a7c1414613a8ae03ba236c76b0fa6184c32b414d91f245c2077c85701de02bc0a6846d0caa22a417091ec915322a447cd3f311490536077814d0bb602bc32a90db0a0a23e445488a50d6a37f49c18efb26ed23e623688a7a5221972077c0ef13ee02bc02b86590fba1d5c3e987450e7226c448b8d63116d03be23688a700ae27dc05786590fa61d144d88917116e2b4492c80ef2275229e4fb80af0cb21f4c3be89311e291cc621386168a1310ac30b43b1a10e0852170c67f05c105360a680af076245c48d18d5887630ec40a680af27e6468c32a88a51ab10ec60a680af234627dc32c87d312621daa0a6c0570caa436c0a68c05071a097c14f93271c75053686d8c05071a221c602920502990a660358f3c829b015c8de40599b5a24b45f340578532015c02c82ab029a140c2c583352566194c66883b11eba0ba41918639245e425c7ad43b18d0a0c8c3298503055618e491e922f25e6425c8ed8a051eb6513c172c1ab0535053602b833102990a9e3ea8739236a23e20a6c05900ae0a9c0a68eb500b20a9c14c83b100ae14240a682ab05ca3b5c0578730829b176c31c89d51da218a40a645098532016415383b1057a176c1558057042a3b7c89b838d13aa3ad45f543b185320ec435b86aa87630a6402c82a70bb6142475a8299054e01642ed8509235202bc32e87d30efa0ec2398c65d0fa61df48d488a72089142615586391da2515480442df9d8222e2153c299242e016414c80af0caa142432a815b285627dc15586570fa61d1416f8731242a47c4068889f13560a9c476489f89762122284d3272352468c82243b193ee460455c42838c5e18a48ca41e183c24ac478b880e80b3015c198920500ae0cc402c414d871a334202cc2830bb6015c9598299015e016431f89f103c1016649882e11571015ea2f8ccd00ae0aac02c82990caa053454483b1067a0ca444f81fb0a12004c68845098a12006466882e90b31227e2ed82590436227c2cc91368763195402b8a89029a016414c80af076115de00680bb20f50ec620c905b18f60ec42bb8087171d15de86f857701d6004c00680151a2312344a04577a4a60aac14381191f0602ec05c8ac50aed31ee82d83291a2115de2bb8c7a9513016402b86bd05560a6431c8a890bb63e3c76b879300160b742d24a8980ae016454488b8829b19540a680570bb62c8c14c900b00920d0418886391f023c4c698848f0e062c9420c83ff186e37bc0d98e6d04ee3872698c5db055618e40ad8ed128aa3f942ba800b1ee247c20a6c299234602bc0a68359a35241120a6c0590caa015c54486bd02b6122c27c405780b20a6402b814d04b62aa41ac889f8bb60aa410d85030ca618e419e8329245e412c9e4879301363b8a1acc14d0bb60aa402c825b1552086c12c82991646078a170d2b11e4e203a0a6c28300ae140c02c829924a60ba40a685a523b9053616e905b1486477202bc0590532195402b85db0552096c12c859915520b8202bc299242e195402b84190532468c057889f0b3241b202bc29906b234c44fb91a300b2015c057865520b616640a682e30116055487582911536435c4568ab8829b02bc0a64d318d7a01641778a8909ed34461d78ac286b3016414c86550506176c15482591f021664170d13704350b7e8d18d3085070a648d180af03c324c48224059853218e414185030ca6016415581e10bb6085410e804912ce0ca4825922f27921e4c17082df0b4a344216fc2f305be002c9ab42e18ca64f241ac8d110ca60b844d68d271eb226424b3c65316460d04186904b176615c20f0c299050607841ddc33d0652194c2818639245e4f243c992551b650786666828300b2194c31c865503c20eec2478e3a87770a6402c86390506194c0f086551e26468c1558503015e123c91087030776046c1798967195214a461f8df7037a39421ddc653171e00ac7d7834114f20c3413b857083c33c4c1558fd702b615948f8827524423dc408d802b14f101661418503053201642ed82a9042a087455481e10652412c666865300ca3ebc1ad857083c32c8c9ff4059815e0a6402c91a328c9016614183bb0d7a078414c80591e321a1ca014f198a0618e46d9c28d0aef0ba48ee43bb85060a6431c81e10776) (ReplayFast.packedGroup 6 0x19e43598ed2a03f0e9406b4fcf8c9a1ae43384fbf98124a027ded2c715853b8e3268ee29f5719ec2e98ed09f0306ac9994f77885a3e024adc0af12b62b9438082b11d9626ca4a5c5e11eee252a7c0c67d1ef318ec01891aa9c5707b47154f778a0a28ba7b9c5051ee2193431b8f871dbe1db4a24870116453dc633d864d0c6e004c3b6900e9e9f0cf49174f498bb24202502ca050dd93cbe7a481ae91933cbc4644f49a3c62a4a79ec327067648ba79bc33d088e0ca491d4f2f816a26923fdc7fb20493c664f08f0d896a26ba775d0d105f13b8e35c90ec9daf011c0484eb5808e01b2757c921096a245a6f7cf871e9e3d3483182949bb318cc134826b2772113c9eb80bc99df152c94a4cd78002335c0f78cee9b671f7c9644d5981aa0a92698c2ab0522216c17b904b02020862688c68b0d260c02684cfe3094d0afe15582bf27a1337e326863719b718bc3198cfc808b018c2ea814f008a0e94a1a4ca7864a0ce44a047f58fea42b263dc50b0a2246ba48fc3a514a1245648a84b5123d31a69d38b3a90cb098c7758864913f19ec44f4c099bfa1944a224c058cf64db22bbc0490aed2f660aa92be96fb06ac7c34ad19f7a412c1494ac585961e6255cc2c500d927de02782ad163227dc08b4ab383b21e0254ed3a7000d2a2602782ad0baa4f543c093531632045c0eb81d914d6027c7dd83d6940b415c18149f18bba0aac35b8ed5009e2c64143809f13e22b9492849f7813e48824f8c9cd0d59275e4dc8f2e86170c2c2f990290d8127363109120939317541d28a2f13924e9c62549c9874a037c25449c5813a47c24dcc01722451276137849d0549259e0cc823092b750bc7a4491d809a0d1248cc5f723c9243e88389dd1f7e26aa2e8cca70ba23dca3d4cb1716fa1ea2455c043115621ca485c7d30fba1ce43a287571ac523e632a93b1222d230e35a8dfd0ca217fc35448ab99b6010c84647f18c821462366c63d1e460ad482787f11d7e1b3409284cb045a2462453c0af1ab1227e285923c9107124477047f98396488a32dc44f27724bba174c50f05d1050e1fb81428caf002c7c180d3203e1f0a309c3311215180635e93e68b5f193c300456f855a4e1a098c2330261049e0938faa8abf19143fc44ed84d2460a249c5af24650eae6348af68463333411842fd8bee47a2118c0af05fa08c466d83598b9a261a17ec231008627ba118cd25008625f411884b700860eaa118c2310086274a118c359207e1f4c3a2873905fa010c32a823102b61af4154826f0162495c08a80d1054a0ac42b2820d1a2e18ac8cc8f5684633494021823118ea0eee4be911109762682118c35905fa010c2eb920b203a18741188259077624741d543bb874e4902118c23124150d6602183591a4a230c1d5435985fa010c1dd863b241631d466d897d0c76482c4eb835887770eec988856e8777010c45583ab8c7a423482343598c7a31d482342318caa3f5c2b2827b04620e3c2cd42fd80860bf41ac855f19b50d6617e8043103602bc81f87d30f564a8217ec04313de010c47d80af054f0d3481f423195e62c540f0c1b3146103be12382fc80af0aac654404380ae03bc32a8043067a0ca491786530a060a7c2d28bd923b9053631c8503067a0ca41ac867b04624772021c0ef0a060a9c02b85db2566194c057865503c20eac02182ad029a124c1dd846726e1124e32a894d0777229c95890448757176c9599467090a0a7c4a6939883c303bc28182a70bb64acc02b80af0756010c156893f03c1010e591865320ea00ac4b383411f9e0854186804304ca03240d68570875703bc15385db256624fc02b865501de0a9c2ed92b31e260a7c91083ab07760ab4907907b091607ec71d43ab81de0a9c2ed92b31e26488459180570caa0eec156920f1dae075c35f83ab00d2037c4dc43ab855a0eac08d906104390eee07782a70bb64acc32a848b01de19541538057053e176c9598f1324424c4468443b1855a3b5a153c2a7066203bc153865500ae0a7c1d8825f07750ec632985030cf647741348bd886b319f4216923c854f03bc153858b00ae1954057825f053e377471f8655053e162c32b42a780ae195449f829f04be122c71d40ef854e0cc4276865500ae0ec405780ef06b20ab41538493053e46222a0c1891b8d0d66153833107623ad4057865d0fa61df41d8854106b113b61d88eb4854f03bc32a82a7113e23e419e8329055a176c31c859924c64c844a042a78caa015c07783b10d7e0a9c2ed82ad0b32220a153c3b1015e27dc32c87d3180a0a9a1d8c65b06621954a15805701de0ec433c86b5115e13b405791a32602184c1588141157e245c82284bb121d251635a86a9153a13da32dc3b1015e03bc02b86790d6a22bc32a865a8c274fc49809281058e2a721d8c3b1066213b402b80af13ee19643ec87d10faa1e7475c895b13ee184c4a29469250627324a2c9c90b924a0c4a29119138927264e48f371255256e32a83b101de227c19e9215158a3c3244fc0570caa02bc32dc59904be0a7c8e44657837a307a1d8d20501de196c15680570caa23e42768335092633445628cd10c46176c31c829f0cae0ea4757869d019a0ec2249c5db071a0a7c6ec8c1b0366384c1d4c4930751196e2768057015e196c8d1889f208924de03b933891f324fc02b80af0caa228624588a08c27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb603f891a846b18e4156804f06da2c649d4809f046a3b4c1d88f4924a201a4521423586da2c6415693a9013e08d43c08337168908d61b68b19055a4ea404f848f06da2c6415693a9013e0bd49a989f326a608d4156836d27522c6404f84ef0d062acc17a8639289a4a1a277c68306da2c6415693a9013e18e43128623067613bc56c865f065a0c9c91e859893e7420c07544ef86da2c6415693a9013e123e193819286db18e44f98a170cf61414559921f05ea13bc7e98a9d20c602e419382ad11e60cb41e3852b06b61934701848f0d7e25341b6864f1cf92ace193833b03262acc00c49f3864e0ab402781190266285c277867b0a0a0cec31c88f305ea27cc35f945b20f62cbc056932289df285c31c82ad11e619ec17a804f0bb613bc9078f7503ae2af24f9c2ad009e046450b867b0c7214144f980ad01562d4a50bc327142e013c15685db0c72402c20684ef2062492a805c04f0bb60f5c50b900b05ea43e48a8506385ea4f52805c15902a60ab42ed86c5242a064c8154a1785ea3f4c54e8327142d2a76360808d22b1285e4f982f51fa648541da49f385ea064c9ea42f585ea14ac0279353066e27dc15685db0c720bb483b924d0026488408c42f5953a013c2ed926320160c9c156906305ea2c6404f93a885eb2a7431c937f0bb6054450b8f6d04b20bb417a82ef250a0c2c31086290dba12547c1867107ea159c4f94a1782ae013c1939063227a06549318a9d0bb644dc0359159142e0ed28acc6c1065a108254ec63926fe013c15685db0cf614144799159066e334454e925f05da055c0a88f6d03ae01b41d08f75222e2ba28acc33b055a456458c93a9013e14ac3c081d92861456633d85db0c720bb42959352953b0cb4282867b009e0ab42ed8639064e0cdc668925f05da055c0a88f6d274e2a7495791d2a28706143ab917a893b050424e42a5856a013c8ac87510e721d141379143054945669229079028209249d4935301a245627d5c40b0d81110e3c184429d6318e47d5478b9d621e2c2314fbb878e3b6c20c89cb067e4b4c7dd8b0ea42701e44e351ef865a43f28f6c52b067d387670e8e49036e30da496c92d17d5457600e802317692ae62419388829f053c2ee86b50c3a1a4430c84a7164e1ab409d8247157247f4023910b2502022c10c50ad898a45748564cd7888e0d12636ccd718d929660078a5893e702bc4f94ba5929a12145d242db8d7a0b6c27b51e98be613da8f2c15700d946e66038196a25b02ec759511f80b6046a47ec18f11f9437e86f911e91fb062447e46b7855618e433c86b70d8d43ae32591b8a1a309b43a087dd2425283e507826ea13b192c8754bd1a1f22f42723c73924f51ea62f185c70f51302e12888e496c706145b14a8da40e010a472c1890bd342742f491b48adf4d0489642e586d6302a120d0d11249060e723858d0306058c52393970d7211fc71382ff23fa0ce492d81371d6606a6319862505c9060e723858d12c6111c0c1856f04bd060e2238e470b1a258c21786330c4a239475983430482060c1e383cf22f2054c9b891fd081a48fc0d48a8c8307391c2178431085a18cc3178e271fa6060a120c1731eda06620c1d3d5030615440bc8b3b1f3a41ea0c1cfff030609040ef85d525d923964b18e470b1a111c19c842d0ade050447251af831e21ca472c82d0ae6206c439818f0a421ecc3d3875705aa46bc941825111c946be12888f49c8f18945ce8163088e19bc346939092c7111c21786250c5e0cc42c491af086218cc315863b0cde1a2c12592ca921b2cdc6fe933700d9228e486894712c6228c06a904c832706540c980189c07193414f4c0ba80a00da409c8c1100e204c3fa880297ef302c7018c2f03722fda701c1c3036e386a605ce47181606ec7014e439772390a8e4c6351dfa02ac5855171848a1f8c13b828e9c8b0f8c7e54d578b123342474c18911d1352e018802b20e92f1660b8c1d09322f126a3c7f90c21350e6ab901a9a6f06cc60a4bbd8d7a2b1a28fc1910a3d25263e987d10f223ae42e8476d8a9e252203ac0752615069e76f81a70ed92eee0608cca9383478c77e498b9316270240acbb91c9d1e163c28d4310292ee67228d4b08a6351a496cbbd1a6e2ee40d8892d08ae2eea5dccbe708ae2ee269bcdad037a06dc69b511b826e454a306cfd3127a446c3064d4384a2207a3c2c25110590c6618c8784977b45c422b8d391a862ef28e3c20b04bd46f695c84a6a3574ed427b4a8d802e143c0c18a8d1ffd460e12f8a6b011e460a8ccc50b0bbd43e603590f8a32b0c6c8b447e19fa61f82827c11b209e04628c4cbcf00ce41828c1c06b0eb946060069412a2f33f4c8984f2584723c928b8c92d1b95448e32693e2a2432f146ba836b1ae12e666498b9906d632521f6c3ed07d6397a43bd05d1cb92106420834f10ed40368068c1ca2330fcc7e1511787e61832790c26b1e41336e3128cdaa21b38341f48e14a20f02bc75f50ed8b2622fc36e50eb8b1219c2868c25111f5425e23389d5264d359e10d910d043931961568c6498e750cc7e14c6b98e6359c6398c6b197d41b6923922d1e4941a6557821c9dd73bac17d5063a4c600640ca8ad89d6b0aa495f82f71f160af475a50578cfa4df2562d1ef1589413e0998bce9e6f194433c86390a463cda812c6372049399e7338634a04b) (ReplayFast.packedGroup 6 0x80c7ef859b1bfe3eec1108e0f07c6428a03ac1f31c32023c7008bf5011231fc0208b83003a01bc01b83650ed901060f98e1917ea02346c3808918fe023c70083fd00de1b4436986d51fbe0bb417382f91c26093467392e906ca2fd400e8e0d221a0dc4226802f00fe01d470b8e0b1bfe0c2c6d5909300820edc07680f11e262dfc6b7430ba3da14ac1db8fe103350be61bc836f1c2e1bfc70642f59c5e37fa176c2ed1c1a0dfc41e42ed85da0bce70982f188a63852176c08d1b0e07cc70c82e700de0ff40478e01011231fc5fa8467049a339c17683851079093636b87190da63f7c36880f721522a8c84d8ca10292051c3738dab03ca12dc1268dff1c5e1f942fa8e0e85db38340308e1508be1f7c6a241f3811e38041138bf5011231fc00e808d1b0e01bc9748e0d07d607cc709836f147e1b44173876883e74ba470683eb011e38041138bf5011231fc0468d8700de0e2417690a31fbe20bc01fc031003a2e0c29581f32586079401f8aa3076e339c22691ec85db02346c382e7823e0484153cd6f1fc635120f9c34317c20edc84d8ce682af29dc53a869481c3055c070897e83173d14556843681c3062c07082f3132903860c580e105e607ca070c2ed01c1062e8c282e70ae60bc48d485d5054e038433f8eaf0a6e321415a818b0ea21d3c3d587451d72351c28d42f1a3520e9415380e1143a072c7578c850ea21d1491142e785e20bcc17a80e104a246a40f2901f05ce2c748c242f581c22654176c2b51c5907ce153891483231d4c8734157832202bc78c88c5235203840f2897f03e615cc153905904be121c0ab82f305da144480f83a5065e066437b89e502f22e5a0abc97f0ae646a407081e50af2055c80f853683e715cc8d480e103ca07cc48c82f3131907ce8d487af02ad06460c881570a0a46a415380e10cfe06248da873d0b5625fc38081cb03e60944757415782ae0bce15380e118163aba162c589091d06460c88537058a03820c8c0e10cfe0bcc0c887c085e746a415380e11226264c17c87af18160bca178ceaf054f0a9c8d442e781c207940c788f7096a23a2153c2f505ce02bc66680e10caa0cb41538475069a1972153c2f112fe0a9c07081e51e8a140c19686390cfa0cec0cb923d02e238a47fe42f1918a0aac4bf867d158e0a9c281832d0c72194c07081e505ce195419d8f3d266a12144a682e903560a344ad82f117d50be64e784b513390a9e15382f585ce3fb429b42a7918a1adc8c282e701c20bd44ed857d054d0bd6462897f0d6e46144a582e7096a4f0c75d42e785ce3c64462897f0cfa18e415586bb0d8e46a2173c2e70a6d0bce4e884b5133d0b9e462897f055619f417380c71e310b9e78c91a901c206442ea815703a20b9c1588a1285cf0b9c124829d10b50bb64ec84b5134d0b9e07081910bd10b160c8867f057f401c58b4157935612d44ee40e18ffe03843778575118a46a48fb82f51fda264a070c575199a055c4628575235247dc02785dd05ea0aac070861d0d12187c30c82bf058a3db49a98f8b18ca412c87181511f350b1602785dd0556096c17793a924be037c252839f20550afe02785dd05560afc17382c525090b9e7c582f881c3055c46285750cfa46a48fb804f0bba0bd41558ca905e60b9c31786310c464f8477e8ad11eda36f417684a501c2301c9f7916a85cf23142ba91f723521774027867d055632a4179815706160bd43ff82e700d601a41cf8fab174a3e8c32985ac85cf23142ba91f723521774027867d055632a417981570b461b9417342f394ae0bcc63242e78bba0aac17393a91d6a037c94242e78cfa0b9c1768d091a62129a372c5dd055632a433e804f09464ea408c82e705e642e43cc45a3a3ee46a42ba88c5094a189431984350dca4d4c2d192848dcb46a48fb88c50cfa15d459481730b464a147b64157918a15d433e91a923ee0bd41d286e502ae1b049a283f3131e20d4380891b1179263e30e8ae49237076489248bd8bba40744e448358c62188c28985b516521e020abc9f126fe055c0a8861b0bfe28ba3ffd1f7235215d482b897e8aeb15d48d4471f8232072c8a645758aea1c7c786857513c21c7e8fb8fed0e3d1c8e32e9015225e450c3ee471f918a08d429b46f7a666489c00c45758aea47da372c0e1086a47ea2bac8c5235240942ba45a3918a013c15680df023248549104575918a0ab47578575096a0a944f14575855a0a944d84537934212d44e9430b89de08ec18544efa6a637b47b644958332097c6e9448f8bb2193431b867d065a140c19d8f3d0c6a4cd474c8ffc86e7192c33743278ffe20d2138c9bd17a22e5a0e7d3e91f39026e11a83372622176c01286391e16176c668903d046a0cdc0608623013619bc23381cf107a15fc4d487231195073e2ed903d19c62ed40de81b319fe2994676409b846a0cdc06080250c720a7c686883f0d8e02bc9929304804b18a411a90e90cfa19ec012832719a20cdc0c2832d013615d41e886fd0dba20f41b987c3131e09c445e409b8cfa18a431086790cf61b749e3839318560f1c1da871f0dfa0fdc1b485670a6e1252012c52b0cf6123c82582350d0e19f41db85db03ca4bac37686f709de0874372809b004a0f1c89a87050dfa125409581ce89df19ec82586f703f606c4181448f8d0e19f433d85db0a56086c2d185750135)) (q (ReplayFast.packedGroup 6 0x28e7088bf500fa000c673801f09a200fc1b28383070200dc36c874d014610241ec83e100da386411d89508147384c70a84f308aa04d46a240038006383410182f280072fd400192e91c21000e0018c7f003a080c709816909a2029c97a40038406384c051803f1eaa16044ab83cd076e384470783db17ea01f41ba82ed0eea1dcc36a84d50e0e00dc6d580031fba08041cc89510dfe16a2176c0a312ae384401f85810406384c0b484d100fa0dd40204217879a383c1ed836507062fd470b807d00821dc43b4821f06164832101c44d0182028e1768c7f0216361c0828d6f023e044401380ed02d2028c9748bf51c1a134457f8b0100f2052438b87190daa080c6d58707037a0dbc7008e13042e42c2101c8d718e208047008dff221a32c2051c2ed18fe042c6c381051ade047c076816909a2384404081490e361d340518e0d07ba300420440a397ea0bb463f810b1b0e04146b7811f02d213440768e110102052438d874d0e2e1b54088803f1602028c3838dab0fd6451c020826712a20e0c52f4041876e0f34020840281470c341768c7f0216361c0828d6f023e05a426880ed1c2202040a487190222009c1b2837706ea385c709844d24f2250c05193a904060062176c16901da134401c8bf505da361c1cb8e11078a0d9427b8c0106ea1a2c1868e13089a3e8c93c43c580e240d436b8e150e324d2a1cbc3971ade041c1768d8717ea05a457f8b01078a384c226838921620f3c19f85290a5a33921e2c0ed25d238341b790350dae1c649548e14872f0bb46c38bf5003a01c401c816901da13440688c03022e1c5c38a868d0daa3f7c81a803d06ca0edc06184f485db03b40b480ff1ade0bb41e284eb072e38521e2c8dd1c222fd403886db0da22d2481a8e0f06ca1c2c60043c387e240da0ead03500e229520b4ce1503aa05a468d8d4482d305a41cbc4551c250d4670b834b17ea3f1c36a9035006e31fc001895119ca1f1429a823b209109361268e0c86174124672416982d20e04185431d88be3512185ce0d00ea0be66a2824d88be38520b4c16903aa213c709416983aa121a051c0a301420c3457f8b0102d1080e3708079076e00fc6d5835120fe06f437f8c7f1c0238641e88b0304c20f9c10f81d283ab0754708844d1c26080c126883903aa3844226830b1c2509361ba8bf48407080c2268e130706093217ac3df09ae4bd2101c44d1c260754708820305ea0be4185c4d71c290be6238886e85eb1f9c3908fbd04550bc6709824d85e23832115c85d1c2907560ea803f1406080e706844d05e5075601f844d1c260cac178906b1c19066e9748e0c82d70ddc41e41698aa60d7a078d0b31a89029e1ef8e1480eb02749a4405d814e42ca020c3db1c1d00fe02e80411c1a019401f8e111c2a135c1014041807e384470a84db1b0e2fd40458e0109ae384c03a8e0f00820edc1878b83105e14ac1c68960808301d4707806100c6019401f8e1109b6361c5578c7f17ea022c70083df008203c40f281ef03d236ac6ff8e2f156e38642ce822709a61b0c26385f10eed03c6030806300ca00fc70884db1b0e2abc63f8bf507be0104037840521e901d601f8e1109b6361c0458e0100c2018c0328aaf18fe2fd41ef8305077a01d45b086db0eb213041cb4075807e38441de804100de018c0f281ef03d236ac6ff8ab70b3a0e643ac8f2a80bb385403a8e0d00ba31fc1158d87011605a40788e0e82d32fd40458e01033600fc70883df008201bc0b484030ee620bc7ef90f503ca07a417a4169811638045fa803f1c220f7c037806500c20edc1268dff061e3f2411083af0b3a05a47ec872d21463f140958d45262635ba0b4c1e904420c3c0ea816b02d236ac58584351706117c54882eda1723512115c03f1c220104772822b17e909361db830f253508ae092819b0bc200fc70883df008201bc032824d0eea1e5c20183b7077a0f0c1e28e0f061e3f2494d849104563d0c267424d808209320cdce19033638045fa808b1b0e010401f8e110f9a1dd4126c6d5206907ce2488fc8833700fc70883df008201bc113931d0ee21da43f4812f054d017670a805d1c2a02146c380871c0200fc7088041033637fc1108ee4833700ac0438063105e080455b819b0a56035a02ec0871c0200fc70883df00824c340428d87007e384417680871c02019411382211c3237fc2db83cd075e005c02e40759c2a01d40f98e0f062a093463f80871c02089c1108e191bfe0f3494d424d9c2a2fd401f8e1107be01040378a53008240d20f9c03f1c220f7c020824d0eea1b540f98e01010e31fc81a8bf483e7089c12481f312a10936020803f1c2201bc20183bd18fe021c9868e0080eb00fc7088e1507be01d463f8087010a38041268d87007e3844176c31d0ee10936020803f261a384203ace1500ca01d46a2845504072aac7094075807e384470a83df00de019403180751b0e4cb45fa8e0104061fa47f18d6e8407010401f8e110ee24c745c181f38dfe3862078cbf5003a380401f8e110082018c49b81e503d220bc5b48dfe80eb00fc7088e15063a010403786d125c62fd2020c03f1c2201941b280411c260d9c82e8e0c808301040328aaa8083300401fc06f15fe2c040478089011a380463f8d8717ea00740f98e19008206f401b8dab06ca0b9c17c8b83249201d4706803f0a56) (q (ReplayFast.packedGroup 6 0xe0c7a340778056233a02fc19900be23ec14f807680bf029402f818f21a10296057805e80ef097c120854080bf097c483819911fa0a7c6e3405da3662772029d4431579010666c8cf5037a2e9a01fc6930d162a546884023a62a31dc4a7402180c608ec6f940039c2a000c010837f00ee00841c080028043000c186835b1c2a4ba470891ad1e8e2fd40118d870042383c57f8b0100a600fc02e8fe319b635bc2a984ab0932385c1bb8836807f000c70a8bf525d2384403e8e1907b23514097803f1c02089c7d2403f9c3238545fa807d0a62008c6c3803f0262382a01fc06b1475000e17880410046361c01b81350042383c0018ce7007e42cc09480a902c235bc70a84ab09d612646008837100a11f442640418046361c01b81350042383c0018ce701da2fd400f82f12166014c09480a91ade01042758e151c223004095849900fa499a020c0231b0e00fc0b28ccd094e08aa01bc24d1a89008e01f8e15024a00dc70880230102136c63f805f076e2aa407681490e2e03c470a80371c22136c040802318fe00fc02f83b7155203b40158055008205040108e0f0006339c18680a708722b0c4c88f591a8a327c00f8bf480bf385401b8e1109b602040108e0f07ca04948488041014a03c49df8e19044e017c70040f1806e300436a80371c2202040018ce71fe22fd2052c0371c2a384426d80810042383c3ba879480bf087c01b802318fe00ac01f8aff160208cc1168e0b1bfe2e040fd83d505b2098a020c0411c1a0d9401b802318fe385470884db024a000c673803f17ea068410b805e808338541018365006e008c63f8e151c22136c0408125007e0e341a887170eea01040a4405f81da2aa201bce150336017c6b7803709223d6201bd2e91c1a017c6b78141014a0084707803717ea01e41b280f11c2a0f9409292132146134426a8f8d076e1062052c0a50272000c01f821f00da0fcc70c8227046608b47008e0b1bfe29ac5bf82ab223d017e5fa80790006339c07880211c1e38541f281250932404c384805f03a61c4c10f8147059a093c5358e00806f03c40e68d6f04ce04e45fa80211c1e38541f281250006339c01f801f00f200dc36886d70eb61d642fa8719043e052403683f307e23864706830525ca13042f3839c84cf38540cdcd4508be066a0e6ce150042383c0018ce70932433c5fa41a1803e28fc802910481e3000c1798ce6808303b40208aa88047000c67380f70045036e24883b480a7000c6738093012a03c2010c0210006339c0298c7f063a383406d802301ee03d46c38d6f05f204a605290b281b700841f7838905cd014e18780210006339c01f83cd0056014c0768bf5003e04a41b283891c2201f401b86d30de606841a3843901b506860108129071a00fc1e68b8f24c606940e681a1004204a41c683650712384418e8e0d17ea01f41a887bd07ba385c015803f079a014c1fb8e15242a386429a856b0f261fcc2ce85ee839b0084094838d007e0f345c79263034a00ac02992151f9906860108129071a0d941c48e11063a38345fa807d06a21dd41ee903a825300ac01f83cd00a62e3c187802116020d047779357025238441f784e9083504a601f83cd0056014c18783410872000c6738bf5003e03b4010831d1c1a0dac03e80370da61bcc06dc2a7016d00861c98e151c26383c0018ce717ea007c01082f51c2101de5fa8e131c22000c673801f05e9008601f83ef00420f1c20f4021878e00fc0108ee712a233941bf82671c1a31fc0e680db1add008e0018ce7054e38440018ce7004601dc70981a1061e04a45fa81d5206a42541db86d303ca1bcc05b843905da0b940188497068214ac1c842ed8006339c0118e1100ee384c0d0812917ea40d436986f3016e10e484a81e503aa0edc8b282e50062125c29382ed1c0207a48528dfe85db174c01f926e85cb079401c803f105e2dbc4af412986ce04a470641a180ee384c708800319ce008c70783bd17ea028e1ba81d480ef384403b800319ce008c5fa81a11c1e0ef45a481d50dbe0d9460083770dea0c3470b80b71c2a1bfc21c80a312860d7c1ad84851b5620bc7e18589031e416c87c898b20ae0cfa0d0cbf51c2201dc0018ce7004600e418e8e0d18020b940ea90950da60edc0f286f3016e10e41768d871c2a117c6a290b31fc6004c0d080a9094e0c2c3c942ed9c220bb470a42a7812a025c153431d87021c2a173c3c705ce2fc46c3430ba6065142176c00319ce03dc26d83c485cf2fd40018ce700f20bb436b871905ce0bce07680f712ae31fa173c3ef007e107c26882e702910bb603c800319ce007c1f7803f006e0d9420e41cd89a207346c384eb0407114c70941cd87d2000c673803f024a01cc07b89c7043e3e8409c831c81b7000c673802307d2134404b812b01ea114c70984eb1b0e01cc6018a23138e1c540f2821f1f22036c24881cd1db24f4c6ff420189223b6a0efc8b90276077c5d98f2d0d4a0ab4007801718c632ea0b4c3d5067d028e18684d11c22000c6738bf5003e01f4051835b07b205a470b83771bd505a6708830d01461c2c70780a706b638548d68e1907b201ac7a3853117ea01f40018ce7003e134401f8aff1602250c09887951c161dcc7ef882f040205a463f42018006339c203909b03ca29cc6c34169965a180413240a7876e0ef41a0802b18fd) (ReplayFast.packedGroup 6 0x6460c891d488370a742d24409897a02d4203c18f04e625cc221873e880b173425b8b8687d300bc00880bd22fe148c90f43e5855233021f1d1af1e0d0f863458d6719190f6e3d1826c878b001c444435182660d420eac01d03a90ee61888cd6876b0ab42bb42838c460a0a1cec2ad22810e6631d8f8e872f12bc53643738a1e35fa1a0c5031aad0c7609d8b2e800f17e400342f1862a0fd487f87ce829b0cdc0a642c58ca6184a141c61b050508fe0188e2883bf0fcc9f440d5816a0354951874683931ae427a419f84da061418e41798efa430a0b3d2df17c9053e3468864828713ac8bc412fa08609b2065cd070cda34a2029c18f04a240440e440458cfa1ad46668045227e2cdc51c8f970c060ac40b38c5d02f2014c31d842d21ae2b0c81c80d102760f345ba806d055e032c62681851ff103ee057887c80a7059c988804500a6318407d812f094d03ee0ef8ccd0d6a01147cb80af18c2119c51c82b102ce05e47df8141157e37f459b913f0c062abc48680cb270631740a1867d01a2128c0718a9b221624ec009800d01f6053c2a68559195d03ee8d0819f18da220407d88d483bf05e40b3814300a6011489f86030d6a3e5c51c8b37199a19f40ef84a701a204ec03691fd01964a040a08aaf222a08fc8de82af1eba004c0068ac7033e2344636870f11dd08fe0bc81df0d6a011489f86031472129c09d8b3702ce014c88a806d019631740a1867d029e15341478ba083bf014c0228c61025f077c2458179086a0114208832f250242cc09741df80a649f20bcc0450d6a3e5c9f98167808a1ad47cb88bb02ce18cc96d84a482cf011445d8c0902ce011445d8143227e180c35a8f9714722cdc327867d10b2465409d86910771059e0228c611586014c45d913f0c061ad451c84a902763b042454143808a31bc9a48c60825f3e0456e40538cfa0114327913f166e1ad47cb863726e6318424186031bfa01b4065812f155e014c62e93f3058a050c5108b5105e1050e022864f166e04bc02986b51f2e4fcc6fe93830c6e333433e82af16e904be0228c61025e162489f85510cda37f433e8603250247f459b86b51f2e01b40658cdf094a45a44dc882e825f011435a913f0c0637f494091fd1166318424186371472193c33e872b04ea09ec8d5856c8197022c0479280808b05e48a9804526de120c324863727e24a040a1867d18e604bc0ef85f302ce0d0433680cb0d2609d413d86350946170411f8b96819705e4022936f090619f494080cb028631cc8a981df27e2442435a9147077216c49c1434182f24dcc022936f090644249409153028631cc0ef91fd0cfa04bc9f885f302ce4dec8a984830ba6451c88e866d1ee23dcc0718269050a41945b8882e82cf19f40bc93f1008a4a040a18c73095216c48a38fb9094e10d431980cb22124dbc241915303be01b4044811323fa04bc32485f326e633340b341df827632f4970412f808a4a040a186230b6604ba0bcd3f1008a4a049b7867d1bfa19449808fbf0be6510c4598ec1091618ec21690d715864f248e48275050a20ba0a1c3ef07e62b02097d4430c122c9a065c04526de31bc9a440459bfa1944065805318ba4c04a218aaf16f601140978ccd02862a6c95c801303bd050e35a8dfd2706317498093f10ca2333433e84a70286187421a9237053e077c7c38def02f2084c1578ca91562174c2c941df853e2592065c045025e4fc444386b506823bec2454045825e221c27593f10ca20114029815907ee0d042fe84a90206040406584a50c3a1ad4654867d03be2b1c43e852d0085077e25484a50ca24c04a2193f1199a19f41b98ecd09de077a1b9c43300be13bc97c8212808b04bc9f886b51bfa333433e815f2706022c0428045156216dc2d887ef0d2a18e402f40459bfa4e0c62e93f10ca2221c666867d0d220abc18d8ab11f72084c2d98045279218d4245843524724be2097c6512886221c98093f11bfa333433e863726e6120c09785b30bfa17fc022805316f62abc62e93830c6a3ee42d88435228e059e973866d1f0e3d3410982ae825f221c328944309d64fc4558860902b20fdc25481030202032c33e9147110e2ac42419373260204bc7e7827b02ce40945b38199172d059e19f852d172d04be33e914727e21944a21860907ee12943198dfd110e2ac490a80cf07b2120c9fd85730cda3e1c4aa904b1e9a084c09785290bbd04be252863301da120c9b9863708ce1a5c268867d09220edc5b3883d144240345cc801b007a1b6c3ac8167099e04bc6a78f8d1a990d46080938086830fdc561432785523012185c30b090221f218ec33700850c2e3208467066221cc564830b253e0cac424430b88fa21b217cc58906e50bd632492bd0e56370c179c27b22a50bc60078c4c85db0c9c1a7885285cf00c429742e58c86400216cd39702be37f430740f59732448407a907c854f39046ef81bd1841099e19b832b0b2d098e0d99346849b063c0c488fe845b0c949e2422b897a3c9a10fc4e3132d085e32284c5084e11a48b38ad524ba1dbc8f086cf024602043c683e104664bf423242038caa4b4402141fb815e19620e9c32d008507362148948834302bc28c419b828a4a8c55f4027804e027c08280bc82cb0ab4027871f0f0105268208762826330840db8e4082574a4c61040f18b42029e15a9106814b)))) (q (q (ReplayFast.packedGroup 6 0x343406b90a703ca4e5464c45f38b1617bc2f8c50316ba18e4329856309da33f22f7c5030b160cb43298b5f240617bc1c08e748bdf18e40d08ae9066a13b499a8ee08bd3194c6fc93ed0acd179e3148a4322ee002a2dec3391d6516d649e8605222e0fcc773932a8b670a6400545ada0ba01a4067452f8cf6009480442a38a5e0a8a2d5d09d0d164b2a2d4c13b22a5168e94391e303c516862f98fc280fb4da403e459180c601947da41ef83d207bc6df41ed8b2207b40f78b1a8b232b4c0f48ad68b03320452581ed1b8d15f62be81b70386388a2bece071ca10d9e1b3883c8aef2ffc617853f188915d69678592829b3d140a645598d7a4cc45b24541809e495a0b2c0b102c914de34983d5195a046c04f934888c3030431d84608a6b1d0c83c452f8e921fea296c0452399146e2a8922c823f047c0928d76876b10c4216842f002e0ed400c45198caa017a287c0af19ed13ce15e893289df0c348bf44e9a0ce20f210ad3a30429135685b821c802f005c2eb851303b211aa239d2851a2111ae2de92a70b81108e84c83008807299c5348694875f21d42bc8872875730e470f81b71c950e5640e883c863318dc33c864906310db60608b45155a438c0128ed28693018c85e43458312063c47d431d867e0d14015935085b3142c2a78ee10b75099e235883c840b438c5a241cf879e10620a6c3af094902160e7814d05521a3434986871a2e058c9cb905d010a11fc523863b040a446c82c8649155e50d41f4420585521a3434986871a2e058c9cb905d010a11fc0e7814d0022291c102833718b5081634686870d26345c01780bd08fe13c431d8da9040a16ec54f85950845081688b85b50c96487a0e7c68d0d0e1a4c68b82a902c64e5c82e808508fe13c41d58eda829b0aa434686870d26345c9cb905d010a058c0a6911b0c764324046847f05b10536154868d0d261a1c68b8163192218bc23f8b0f0022291c2788edb12ae16ec0c19116810b073c3498085029a0aa434686871a2e058c5239397040a0f5c557865109a50816154868d0d261a1c68b816309d637f438841cf80221a4c042814d25760aa434686871a2e4e5c17f81cf16220a7c2c8414d810a0aa4008868d0d261a1c68b8a47272e05346d481ff040a0f5c0e7c8ab10f90536154868d0d261a1c68b8a4724360214008939702c613ac17f8711064a04d419b83390b360aa43438693029a317c625414d8a164f2a042c2a9039e004414f8085029a1662042c68d0d261a1c68b82a9272e0cdc04241cf85521a3434986871a2e058c2cd829f107a4ff47bf8eda81eb2dec356408585fe064a026c339251d004634686930d0e345c1549397009a00442168031237a2b0c00991c10339004600882a90d1a1a4c3438d1702c6099c23f804d08fa13ac9cb808506b645d407a852b03274ff441e40f58552058c9cb84eb0d1a24140e7917506b6061407a8a390b364ff463a889b114e228a07ac35b0b210216026832913710046154868d0d261a1c68b816304ce013423e84eb08ce241452393970c760504158813724362a04353804519aa17840e786c5063a064c0088329061a20f41898275010a314c07a8abf112a224444b834911250c76218826b13124b4a0c9c1932875099e026868d0d261a1c68b863b04ce113c312863308620aa40b1868d0d0e1c4409a813704960a6a133c04d0d1a1a4c3438d170552058c16c871104ce1f1c19b92e084cf1a3434986871a2e099a16cc68d0d0e1a4c68b82a909e2058a133c3310f8d013634686930d0e345c1548a47272e0c7486b804d0d1a1a4c3438d170552291c0b1826709d61c4409a81370d1a1a4c3438d1705520b64825908304250b66535821303c6003c00980bd215d0aee7018b9c84cf1a3434986871a2e0aa40b190f705521a3434986871a2e01349cb8a47063a058c36281cf1156417404282bb22e90216349868d0d0e345c15481cf05764c141338084857711fc2784267a0ce11fc22680f5260902161ca8d73128d013634686930d0e345c1548a47272e058c31d8085155e14f409b836d22ea3d841958325009a0d6c19b895709e2111c6fe9269247a0aec13382d927fa1ba21b6c2a90d1a1a4c3438d1702c6255c713431da2264adc045886a834348141b68873063a11cc41e9205065606840578641269a211a18ec5c7114e0686902846703422bdc05880af20e5068618e8403034212c405787f1108d0c76208831c88070c7420184118656517a201c1a1096220cc18e833103420f76258897c83430f7432081a110c10f7618e885f06db0cc4a2f431da41212c4257896b063a19549d8832d107d0c7642a864103410b5e2168eef095501f6328832b08220d941db86b5008a134433c807d0c3e1ab43548d0f09ee0c745208275048e22fc2c98d791c7e39c473c8f2f01060f7c001840304461fa43b8407d9a1e104433c86b509aa1a4418c869306560d9426888bf0b2613a49888d2d1a4234341ee829f216a0b5c1758cff1a32334c1db8bb500fa0db2274c6910d2619e41568ed100bd135635a8d0f09aa1b244dd85dd219a017a26acd0f117e164c93e8b5a89a71ad49e79280899f153c7e144c7837a3752251c23b1e49125e88d8ff4891f414460c44758b1e1caa238c46f24b9119689389d886a30d4408093968887192c8ff4429855a301220fc30b27ad) (q (ReplayFast.packedGroup 6 0x3b42b983650492186430f863705a60a7c16682dd05c62ad45048adf0246071494c81a3003e0a6c0f08a5a85c718e48d742d38c7246bc56d42bb8d2218ec6f2925e8573055c344935f0c7618dc43e805d018218e4244932714e23e64692877a83c31a4431d8fe31389055e31b815721420b4c15c41c782b6425c97d415785720b4c0ab82b90c6e0d9414f82dd015e07ec56587d30fb21ce439381e1038e09ba0f0c6390502033c58a90e303c22bca0abc63b05720d9434886890d1e420c15d82d3015e0b8c060931102ad071e12486190c3e2a5c14d8f6b0346071a171c1fb0fb21c9c3e98739015e2b2c84182dd0492186430f86910c760b8c8f88139152e0a6c0d1826f1ed6071a171c0af0c72438c8d78af285a702bc5ad42bb80d2019c30c861f05de0b8c9968294857318dc43e41c590fa07140fd42b393d2178c4f742a583ae48c43f74255856a1fb2115c58905e9089615d867684071c2c7b7850b0af5063635e83b10a5e22ba059c2ad054901f615c93e506ed017603e805d0166145c10181fb0a221f4a059c203015e12cc19d822b040607ec3ee875700fa333448b833b132e051416982d5044a1f643ce87d30e721f4405785c7016626ac4d4850104aa18fc136818d0566185c0c381b10a8615142f283071f090cee02e88b700ba080c0fd87d30e7202bc2e3833b00ba07ec3e887d30b8e1ce4136818508ee13ec2f888ca845706841154203875a07ec3e987390b8e4c1c10145f59e363b2c81145c785d20eb2288c0e10ed6171c48744b380fa02bc02e81d2875b07ec3e9873900fa017480d834d815e074e42885fe80bb01741a684b3046a17d4288850500fa07ec3e9873901c2194433c93070c7207ec3e9877d075a074c9179133218917d60fd87d30e7246d447644b3869a333425989170a1e07ec3ee87570fa61ce4136938b04dd143e476850f134112ce1a681fb0fa61d1439c807d01c216ac0c288a70966508c0b2826e8967333403e834d0b5606148b680b109660ab4027904f26a50d360fd87d30e724c1c03e8043211a07ec3e980e10ed5017603e834d03f61f4c070805d0a3302bc2e5904480bb038402e876a88db07ec3e9873907ed0d360fd87d30e720d341fbc2350be50d3603e80e103f61f4c117876a80fb33343288679008a1ad403e834d115e191c0578dfd0a3206842fa864f0b22196415882c700da1aa44a283f702823eac23646598a321ad4355446d88da2afc48b446d895e31d4236464f9bfa1ad402292ff166e3ed22fac07d0bea0d32323c04510c517d633c86b5115e01141569181067e4884027907a8a3337f4022859111850d360fd80450a320d342fa460f869a07ea2fac8ed095e23d228cc4b30a3217d22e7d1fd1f4e13dc1fb909f07ad1466259804503f61f4c39c807d04da06140e9893f0a321dac3e9877d0c1d146635a88c300c6019420a8fa68967333428c407d8d6a333403e867905c212cc1578ac6896707ec3e9807d096619fc47c941f0b9e391c47644b383f601143e984b30ed50b8630182d18fa607ea03ec1fb0fa6180c02286b5015e333403e88c30ca207ec3e9877d0fba1d5c951865505a2050417082d310490b8655f82e085a3105427c846705c20b441248ed685c3245c8fa8911087901f60d08ccd008a07ec3ea80af0caa01f417482e1065a2282321c48b0f6d0b8632a88a505c21d2a03ec04503f61f4c32a807d18ea22943b5407d8c86187403e46438caa1ad4604848b09e1187659b86b525fe17746fe8045121a011c36294348c270ffc8cb8e388b0332042c08c59191115d674d8eab093235f223bc655008615d4668405d80ba11dc4cd460fa376430c4cd460982aa47f45784179936a05e44cb460396c622aa300c8f704d917fe463822b134117f64dc8960863b0fcc17f423ba3160c72077c23b01dd0b0e12d82c2867746d40d0833b110a431c44545f985d216620a6c42d155a0534a1b90d68aef2e542bb43779a3a2eac1bb8d208be3191c398446b86de20f219dc88d045623aa174c46b03f61f4c39c86550b1617c417481a1129a3ac4136818500862a240c488de85d307ec3e9873904da06242f885f50b1617e411a82e9095e23b2174c5f10bea07ec3e9873904da06142c585f901c21d142ec8503067608d431c865311ea3cf433e8045266a3b4448482e90ff2236a2fcc5f503f61f4c39c826d0be208d42c5877d03123c5447645f583f61f4c39c85f3a60e010a012c02526b917c62c581fb0fa617be39c931104dd16ae78181fa8b1707ec3e98739033d11ae0fd87d30e724c1c0e941fb8c8207ea1d6c33b008503ee0ad82ab1da2045492691b8817f18e405f40d7875a162c19685030c72194c1918335066248bc2d2893b08d60dcc5af8df91eb617840d680ad1cce487c06b8f51257a1cac33887210d1a119c07092350596486c787916f1025035e07d80d688d7035c05785ee875b035c05785ab10f9035e2c585f101ae39841b983ad08d5035e2f8858b01ae436a2f8c46b0b1617c2235c46b0b162d7c2f7c3810b161c8443e446b8bde17cc0e9858b06e6398406b83ad8b160eb473583f723dd0eb61b2853125ca1d8478284ed0b162d7449d8f5b012602a40568d551ece35e206bc58b0a06307c1b98b5d065a0d9431c86530ba64e94173832309da48f47ad9335015a487c1d6846b1af2) (ReplayFast.packedGroup 6 0x1a643ae9280873b3f0c3248f9f0d7201a452091e883fb07f40fc854281230114324867907e2084c9b8910908fe02449bc85a281230fc4324821301223e7c55c8b3f2502302420e4091a7120fc40228507090620f41f88213008a218c324809109d605647cf8fc3246614b41ce872b0eda403489084991cca305c1b58e58873b19b436d409188fe01941f88213008a19240488f9f09260e7427f866d0dc913fe0608863118216dc639834109fd16de661801724ea20ba296c5b70a591b9639586db84f62e5a283c41512a63f0a27fc80d1012200c27f880089a711fc98843f1a712192433c86b90db6141c2ee80471812134c1f884f68a0f4e24241847f00560cfc59185db0682141c836866d105d1b8624180892232107236dc48308fe19e435c88af204a0cfa0b2c30722fd03ee136826f030a059201ac03501f5173e01a85ce8b4700d42d146d9806a2a1236bc03516991b3e01a8f1c86db00d41b64215806a0852193c035064d0bc601a82f0885300d421443e9806a0fa2364c03523911b1e01a91708d8b00d49da46c3806a270235bc0351ccd1aae01a8cda8d5300d45a846a7806a3c8234ac03515251a4601a8f2e8d1f00d44eb4689806a227a33bc03518090a3601a828c80af00d402b4659806a4dd2327c0351271191e01a91908c7f00d44d6431b806a0c6a31dc035282d154e01a85528c7300d44794637806a4fba31ac0351da1187e01a8cfc8c3700d49d04619806a48da304c035266917ee01a92868be300d45e645e5806a298222cc03508b1158601a85608b8f00d4879424b806a092a2dcc03516510a3e01a828e8a9b00d42a6457b806a48f22a2c03527b9150e01a86c88a8300d467843bf806a0efa288c0350fc5140601a8ed289fb00d484f44e3806a2882259c035201d122601a8a7888ef00d4840445d806a487a201c0351ff50fc601a90c8875b00d48584379806a43521bbc03514ad0d5601a8f8e82f700d40bd417f806a05fa19dc03516490c4e01a89fe860f00d418942f5806a3bf2177c0350d290b8e01a863485bb12b47628abb09c50b4e6c18d5f0932360215dc27721750ae62dc91d684af08c414f423d9f460fc48e141f5806a056c90586bd055217742a08ed3009e4eac017924d033a41d20f8c035241507b6326867083c30ca47a741d58906448a0e3c18916390716057919e8347463c4ae417388d2157a0aec0350ca6227c90f80ad023103e68ef84fd1b6e03e40fa41578b1e055632692bc827f00d432986bd015e19eca168c7b0bc217ec75f82b102ba4e9c130815517b24b5c27a813f22e250a42454123872237241aa8346818b443c4cb403582e6068c01a8157038a07540628a25141a284411180830c7206640f2853114320b347458f930e66095a062c68f02461a4431c81992652003c10c89b921c618dc70481c3036e2c3458a859b06ca2c5429886390c76250c4d192f9160a2c2402790ef018a1d940e38a5c83ab05cc34781230d2218e401a81c503324ca400782191372438c0d1853102ae18dc31d8b41142a2bec70481d5168e166c1b28eff13464be459e804f21de03143b28a63038f1b647f84173838e05cc0188aa0838f00d40e2c1c5038e28240db8ace838f06f49b241c58246285456b81b315f5068e01a81230c7218dc2c988bf14622d1c0db8b14806b048c31c8637006a164c45f8edf14622d1c15c81230c721a443478171038900d631c81a3006a06640e383451411071e0f081a303e200d40e381ec83e3055c31c863706ca166c5c241c78c7206640e385510571071e41e86390332186c30c8567071a06f40e38aee834707b40f0855703e228c201ac1e1024618e430d86910c6e1a3c01a8a310aa2166c0d1838d14120874514818f134627b42dd81a0806b07b401a81bd03462b8a01ac1ed03c200d42a881f183460ae201ac1ed0a62055c09186910d1e068c10e89a3006a06f45754035806a06f457a4035844e06f45738adb006a09ec1408adf025a29fa0f6c1e10a62055c0918b47168228542ab855116722d2c0f68a45166209ec1408b35150e08cc096803505a507b60918b471682068c56b836b107a18e434886890c6e18ec3478039043a017c47e805d046209341db838d1dea07c40f69111047a0384304842283c3068c09181e105762852169c9a3167907860e181bf1412068e018845c82af055c0f081c30346078409182bb83822b5a0abc15706fe0aec16e415782ae078215dc1e10c7218dc1c4881083c30aec16981a30716078216eca1f1452114c51642bb85760b4e0d186390c6e0b4c2cd81e085a718e431b859b14610aee1c58a3083c3078457942b9837a2bca0f0c123037a2d1a0eac123037606e450a41c78c6e18eca1541c5a65206620d1c031024618e4348863b0d1e06644dc8aa1068e0f4426a41238346071409186390c6e204451841c58246071434781c71ac23e8a0e3c1230c7218ec19f41c5824636d4091883d0c6e18ec0e28b7706de122c5c541c58c76048c41e863706f20dc42458b728347048c6da41578c7218dc40841238d221a2431d868f0246055c06081a305de4c4420141a3811629f20abc12302ae068c0768637053e28640e28a491bca45140d990550005071631b829f0ae60d9431c863b071a2d5c43e81d5212a4ec40c48e92834718dc31d82ef038d048e15c81570576))) (q (ReplayFast.packedGroup 6 0x712107c043030a22b4783404783be083c10e80af207e1f4c3a2873924f623340238898843b066c0ef80af207e1f743ab87d30e8a1ce410e420f8336077c057903f0fba1d5c3e987450e72083c10ec21d033e358c48b421d833e22da107c63d015e411c81f87d31746233444c913b014e3c8c21d85a70f91077e0cd81c503360cb40cd823503be218c19b883d015e40fc3e9877d0e7246d4a2988ec83bf077c196819a83bf066c0ef86550bf2066c2ec867d015e19540d08643177a18d4978819b015e1954174848b18a9077e0cd83370336071602181850389066e1298872831b094c4f740fb84a60eea078c9eb11fe302c493404781e2488a01cc05d008e03ec01c8ccd0cf2195402f82ad028a1ad49cf804510c619e435a850103f61f543e8825306fa4a0c486897b12f206320a2c25313a5011e07d803904a6274c02e80fb0caa333402f81fb0fa6194433c86b5008a37f40a2832b0bba3ce42cd804700d6077c54086ac808f0114023861d1bfa1ad403686af048a17840cd8c091f39066e1078270808f019402384151f3905161298c7511621daa07dc58b00b900e602e858b04fe33341298925007203ec0d081fb0fa602bc3b5872318e903ee0fd87d30e8a1ce412984b701f625f201cc253118e01740d081fb0fba1d5c3ed87a50fa61c3432880af09720e140cd9277028a1a3416a82490c8213043b5931710c60614301832b0bba00e410e4385999a094c492427f999a195402f81fb0faa194402e83850086468c7bb827e870b0cdc02e433b8cf60cec344437d80c2164216fc5dd123a0f5a16bc32f0c110af60ec89e484ff2934431405780ae218a12cc7010ba2218a129d39b03f508c631586aa8417129443141f1a1ae218a0c6c6410a1103f609b8b7b20d103be0f088e081b3026c382867d0cf2217204dc6bd02b607c407e935d28c608d41d8809b0ab2063437580d901de08247eb830304a60af410540ef81fa4d743148cd101de07d6798866d0b4903be07e8235008621f204dc6bd01fa0ec411a946326ba176c0f8935b01364acc0218f3f0a5d026e07e833128c64d740ad809b041203ba07ec0fd03ea159445c8417081e13ca077cfd70aca07c40ad86bd05561bac06c830304a603bc105d017117107d607e935b03e209640fa86790c4218a487689d511720e3c1c290170acd07d64ea80fd04b2056c1558355041a045c13f886301a2082c9ad81f503e2119c23e8231135e27e4250898484ff037c16f40fd81fa09fc14e82ab01fa056c35e82d708463d5c189859b172d0b5e07e820d1eae18d213fcfd70b4a08341aa40fd83ea1af499880fd0d7a056c1558477227a045c7a092571f5a49941d38473250a159413f82bd0d1e18ea07ec1f5067d00e633f803901fa0b5a1bdc62d0cf6469458f436f8a6a4962176c4d5043a00c487193cc858317741aa42578896502a115c18f0dda20f42c28ddd058237dc1158d8509d61234243866b05da0f3c1e38f3905d637ec561849710b908ae0c7883d0b0a0b046fb822b0a2e0dbc19f8ddd05da095a1b7c51707a231f45fe836f19c610e450d8095012e35047f18d6c86df121c5fe84d119c6289c0928dfa84af095c43e42c1907a16140c792e90d3508ae41e8585031e173429087b10ece0ff4115837d08ce1ecc1db87410f4e145c19f827301622bdc941886284570b040c785cd107a161429087790fb208ac1b7865d076e145c19f887d05db11fc20c42c38a96155417142c1907a08ac1b7818f0b0a0edc28b8df70b360cfc41e836f25c210646438d3f08be37d2115c83d031e16141db85cd0a421ec43b392e907fa145c6f4837b0b360cfc9708419190e34ec22a8de68317502c9a4850508b900de3248f9f058209ec9c4866d03161ae4884822b006e414c27b8ee9172d0b060c591091f864e2423f80450c9219e439582c30a46062c318938908fe120c8c08c5083174e2424186491f3e3f0c160910908fe00dc022867903161cac11f825f105e0b0e2a88690831719b413a82e30c9e062c7899207230108ae9c4847f0c9219e411582c305b7117491042c3a712120c115847f22963f0c1f980451dee502c318867912761414639422b845600dc40f422b84564e243248f9f056213ac60486e1022603440c48ff884574e2423f931104de01149c4847f08ce218c39f8783087e215a0ffc52305c507f68f988fa80fb097c4964037a71200dc33c80450d7201f47e183f303fa318c0ff822b18e63b6c50e41fd88fe01f42418c09067d026e156925e80fb120c03e93fb166e417203ec0370cf20114324847f0d86120c41e86b90626026c15680c100fa024204dc679006e1ae418980450c9211fc361848318c6024619f803123021774a10407d8a560bb201bc0450c9219e435c809109460b0c0308065011e021c16d848308fe0e7428085dd1f4607f42a180c11f3a347c348807d0136141430c803680fb11fc0608483107a1654269807c873b0b6c24182c300ca417416d8483107a0244161847f010e023c03086790d720cfc5918f1326920d044579275019e00dc176d31100f900de41e866d20fa059c01b82ed1a6d0b6e04882c3011e022c96642c38122128c1618f3104c90b0e04882c30c921ae403486ad0b420e7427b82db055a4e5a161c4a30c9201b41619082873b3f0c3248f9f0cf21ae41778483073a) (q (ReplayFast.packedGroup 6 0x20f2152c37110790a7e2bf883c84ff161441e427186ea20f212cc34f1079095e237883c84a7124421b423b89220eca073c49101cd03ae24880ea843b12a443142178956218a107c39f10c507ee1d2886281bf037c43141ef8866218a0f4c43510c5079e33e8862801f003c6a5402180ce00820efc6210bcd0766359831880bf11a402f41d78622095a0e9c57b0d29073625684e4838b12d410b41a18276437a051c01d0145053613586b680bf12d43fa405d80be01740a6805d0cfe06820a6c3370009029e0a680a71906079c64540a783de38aa02fc0a7097e017a02ec05d097a017a0d0c32b107a16148f9419f9b1619b46cb419b91ee3c1a0c6d2191079061e5ea8bc309322f6a0bcc67902b9059e0cc883d235e059a0aec2f5224905366df8c7903d2372a0a2c557105d04fe2bc87a8824725a409140fb88e220f2002c00513d903a6002941c815f001443e40a7800a261202fc00511a1017600289ae808f129c4314045a42a218a021c2b313cd00e62168862800b07ec3e98739033600141fb8038804b0ab40278a89224a175c289931f03b20a9404c400585c2010c19680050caa1664012804321b6061441e858721a1010e012804500ba0b840fd87d304a6010c3c889d3118e423c662886280870114012805d0caa333400281fb1bfa1f4c2c987391186018c021832b23fa20f47a3829f27f9011602281fb0fa6011c30180250072175c33d839904a6001432a832b107a165c41d8f4700be094c1a789e680bf02bc32a902e808f0114012803903f61f4c39c80af0cf6094c136818511560b040e94045808e07ec07d87d30e72094c137927b1192011444a404783f61f4c39c80af04a600140c68045124609b40c288ab000a1954195883d0b2e3d1c1a79242808b07ec3e98739015e00e40f280250b3a09b40c386cc8073183c40f401792020944494400585d20094285867b0caa194c0028633014e005c66682fd0bee1ad4022854121e2017c2eb804705b1005e17080050c6600945728025000a029c01c80e9107a19ec160826b0c66194c1748017009e0ab4544868f20f503a6197831f245d005e17481fb002e029c012867b00720b0407480fb84a6269448b890b116903a6057847902b900e61748253004a029c00b85d503f61f4c39c867b0caa017c31a85ab04de23a405a8606802f029c012832b000a09a41358633045a20f41749125000e19ec32a859b002e00e4160829f1512339466280e920ba0a24142942727f9005e32a82e90656166c05380250a16001413485d503f61f4c39c867b14a2017c00b83a50c6a04fa053c00504d609a40fd87d30e720ba4012850b0caa0b842ea80a70c02294402f83a3074a33344318017039a0ce428740a7804a0b84002826b04d218cc1748655008e029c07d848d045903ee05782530caa11ec2ff86550b36009433d85010d7e00942ea80af0cf619542468e75187e09dc1bb857c814f18cc18f832f0d11011e17480250caa01741958178802f094c8da88fe800b0ba400b80050caa259c02f4005808e0cac02e8025002e142c329867b05c607ec3e88eb905d2094c18f80050bc227bc053902c800b142c59d800523c610dc05485f4814f011c174832b00ba094c012850b0ca619ec17189ef220e0ac42648863074a12a419793331fc606a2023c0250a16194c05782e904a61954023883b014e4f240cf859b091a3aaa053c0470caa121417480250a16001c00b814500ba094c41d81990cf6194c2f285d505c610940fd87d11d721f4c3c880af0b3650b41b98df71b6209641264047804a001c33d86530bca005c28582e90caa166c0238373123d011e01285d5002e0ba433d82530caa017c2cd8ccd0c6a04fc4f74017804a142c329867b05c60ba432a8017000e05340538025008e005c33d82c1015e0ba432a80fb0b36190a0aec2530bfd03ee02e867b0582094c285865305c60c7c19780fb10c610dc0ae89ef118e41bc492415d8a1619ec156804f02b903ee15e82d6814f0ba412993b10822005e07d80a705d2094c00b93b081f702bc17482530cfe005c02e80fb19c1029e0538017804a142c329867b05c610c49e480170b7222aa053c2e9008e009428586530cf60b8c21281fb0fa606842eb81fb0fa61d14285867b04a60d540e293610bc2029c49241c586aa094c0e592231249068602e82e904a61df421e89a4808f0b84012850b0ca619ec17182e90caa001c023814d865617940a685bc833f0ba401282530caa262c0bcc59b078905362cd8372808f142c329867b05c610940fd87db0f4a1f4c3c8825300ba214402382ad060e0534431898b02f23bdc16e414d8cf60c1c003850b057a0e9416b82df13fa08ea023c253069900e6285806300ce075c634402583f61f4c39c8025033e066a012c1fb0fa617bc0cd802501c206842368518804b066c170832d0072011c0cd82e10bb2195417485990342009419b80af155a2a3431486350c8500e632a80af0336011c17481fb05c216643e987390bb20684012833715b2061413980b1006a190a012c2e103360cdc01c8025008e0b448df88d3174626c2023c2e1004a066c01c8235066e06844d88f1711a5010e2f9819a804b02bc81f87d30e7209bc023802503be066c98883370085011e01280af0b964442021c67f0336010c498814d041d00960cd8047004a) (ReplayFast.packedGroup 6 0x7840ff4423881e3a92047c08f0db910761ba8bc8882f046c29b9392882b058c8b98bba80bb0174057413f93ba278c09f89d2882302bc32585891b85103e26484c110e10eb68c183ac880338841598e1a87ef0ffc3c28e4c87df03fc0b1407d815e066403e43e5815e01f6798807c87b70cc420c43a59d1a3a842358c38873f02bc337864b072903f605786b908fe03f404284f487333e2405740fd815e11fc96e86b90cee0e642ed833718c60ca44e681e704762e740e4800b0a56291c9cb80fc873302bc23f86b9073218ac648865b14b20e7c5539076873302bc35c92dd08fe330447341c9839202ba1b7c3db09c10d4e2e6875e864f1c2c12a42a98c8a1a8c26481f08137344c1b784c90135096e295839484ab00e410541eb884e191430b4161856a1a0412a87410e9212720a8c1fb07ad036e90881eb1639031e0568252817b0564422409b81a207c201fc5db03d248e45764035a5ba163401a81f51e622db49be8f5f0d7619b42c48199007e0bdc223806187e220ba01fcb6d0e4a0f3c5db4035807e01842c6858903ea3cc433692dd0d76192c223803528120584784813320ba011c04d8399061e036c0f9850b064e0ce496081991dda074c417409b8136096c1f281f2806b3cc4223844d007e16342c481f50cda1aec1558bb702a202f408c80350e16154c10580ab01d500d6798858d0b1219b40fa86bb176e17142b980c726fa066412d82a9006a2f92154c18903f9096e0cc83a4818f3cc42c6858925ba19b44e59125074a16341ff40bd87aa3bbc0158101042e0d0c186839c807f3cc433686bb089a00fc155825a807f3cc4030858d0b1219b496e803f0d260aa486581670aae2aac7d180bc807f3cc422380610b1a16240fa866d25ba1aec32582fb0602031c1f88239007e175c66092d306a63e1c3188bf30a8216bc1ff80472052026a1a9c70b0aa6082c5f983ff0135096e1a9811a817b416c30940619e621134032858d0b123cc433692dd0d76096c82e80610552059a031c39d04150186032806100c63bac05e82fa84b716240fa8f310cda111c1f78c1907e2000c8cb81b31c72375c12d819887e30a1416143ef80ca16340fa8f310cda162482e86bb07de4b4c9be816687df019482e806100c60fbc07180bd108a059a1f7c1f100ca41741cc830f01b60c9c0b341f583ea169433c858d078a1c2c2d9905c878b19b438186290b12163432586fb06ce1bf47dd800b04f640642b843bb88d636521d9c8e317ae0d9c5e943b1864a0ce49be85dd0b12163432582ef228e19a433383b1089e0ecc00c80a121c6154c161882f265e13a21d9c01302fe0bd41bc87811f810ec62ee82ef0cd216f421886330c962df21d3d32902e225ba1d2d1af1bad0e8e19f870b25d20c3416f439f87a213c21cec09b07332f141598e5f1ae2126472c438f94564b2c19f423d847a106216ec2dd054a0b0460c42dd85ba307a1c2c8731e0221e21bfc6310c4e15a41fc90ba86fb2ebc69682a51a390dde1388be286eb30cc24c8c3886d70dac72d837184e230521b5c367045b11ac60c41df864a0cac116922f06f206ac92a8a0505e2077a1b4c1891e0d0d963288355a45e0b8a169c23b008d068612b91ce822b154441740bd82a2479204dc0bd1cc901566868f471a060a945d3400d801a0b4c988403585663752006c0b10d7a495c0ad82ab0136045427b808903420d5434290211ec63d04005800d00aa47f411c803519710d5605886bd02b60aac92b834d053a02ba1a9c5a506990d3e12c8de8869b0c041778087041a00fa19ecc41186a2f2a175c2eb1b2a36841528bd685d70bac15982c117b90bae5e9816b1b350b4e96e80ae817b39bc24c8d74811f1bec16086fc80bb0cc42b9864b1b86258c19b8329067a078449d868927e900162b982fd000a192c5ce831105fa00142b98f51011e01743258b9d01d202f49748373003225040ce80b909024f6496940bd85fa017405e8573000a192c5ce80e90d124b6c9178f51011e235c0cc825f24aa0b8c30d8e250e3a4ba440f80a797260a9405340e986420c9420c40bd85fa15cc75992e906e5023e02e857305fa023c1bf834d011e0bf4002805d07120dfc2b98f310c962e74195871d0162479c05e83ef07e63f44105912b0ad6434c655809f01d102f617e80050c96023c2b98b9d065601741c4871d27f202c479883210d1202f43e392db013e082c074c0e9030f46bc8b18975105503a616981c1030d023e9748573000a0bf43258b9d011e07c416280e9069e0f3c0b18f5305d6031a1a7c08d1eca0582162c67b25b61f0a074c0e9058a15cc00282fd0c962e748b942c598620012074c08f03e2080407482c5054a364c24c8d64858b2f0c24c8bd4811f15cc00282fd0c962e7498c80e7011d03a65ed82a51b31023e2b9800505fa192c5ce93191d6e3eec105405d8ae6001417e864b173a0ccc19c8418800b0014199833d10210016002833706620bf42b993eb083a023c0448583058900160028811031e0bf41c4832106fe0d3c074805d1e0d0d3e2b98373128103a600280e9065609fa1a6c3731d650c6612b90ac86230cc4a0042fd90ea0a7c19883ae85d300e42274225a5ba0892170d2e1019d0b761598e7085b336b42358bea85af07ec10e42d186ca0d4a160c36910790af6200883c85670dac41e40338066))))) (q (q (q (ReplayFast.packedGroup 6 0x9fa07cc52b0c8e3b540cc40f7801a0fba062c00d150502de0148ff31c4100a60da8fee803f45fc174401b815e007c00d8dd70052163c8d7409782fa069a014ce710036375c0e08c188037006c00f80d71e6a02bc00f858d1ce2000c0dd8c18803702bc04b801f005211d47f1801a8053025c7f180af003e02dc738858f00373544057864d1372438c0c2809701a2007c5aa8def0c6648bc1df801b005230646838ff9192a01c404a812d1d9e439205bc0af012e007c5aa85730f6a193433a82871fc60ebc170848105060cb401f84ed05c5027600683a8812f02bc6ba80b7003e2d5404b864d01ee09ac07c8e3910fe051c17081e90be239bc0f88045013a13140628d06835f02bc006826b002619340d78297244a48720a3c0af003e163406b8e7121c606fc6eb40f9801a02bc326826b16aa420c8438e53052a053490e82a1015208dc7188c4f0d2902de057801f0e560e343f34097803e03dc17080af001a007c07b864d050e025c6c680b722e5025e006801f01ee36ec04b8e5281ef075405740b7815e0ab48f88991090203e433a409790fe022e15a8079801a20b200fc01f1cda01e47a380af003e39b45aa864b0e4243ac33982870d1a30642358e5b061a155c001848f141600c41d8834280f308b472d403d87aa13f200fc03d003e022a01ec487003f02bc00682f7059a396c23f84390556341c23382dd0cce198c60c801f00f23f4c0b1926101da0964434803d1aea025c05b86f11f2a03dc39a8d5081ef00340b192611fa62d5409a932d2592186471c82ad20a606f46eb403d81da050421c8b551fc6040488981031aa2325403782ef012a171405b8b430dea12dc36f803c80f302bc00682f7059a396c23f8d8d00f203b412c882880f30aac17b82cd1cb60bec03c8991050d01e605782f7059a396c6c682fb055610e460c80f700f2341c00f82dd0cce2d547f181091aa20bbc29480950242105c77780b71c72399437a8e450e2e093c0a340f79b1a01e4683801f192a03dc17d81131fc6354404a8c9f016e286c37a84b70dbe00ec650836885f7096440542dd85ee0b3416e42f7815e11fc17b872b05c20c9c16ec2dd1cb50bde057800d088e192c23f82ab08ce2d542c4828702ba30646eb848f037a063c0018e39104e219c841918921f208dc3aa806d108a2022170c40f1cdd0aae22680af05c2452c155864b0ce21ae424342ab86be0aaa170cb5505390b36057870b08fe4feca128e6e85572d5472d82dd053b4d245fe80af0cc6148c22e4211a24602ba045c0af050e0844683808b22450a1e0068785261d084605780c122961ae45aa88af02bf14044ef408b815e003424186b916aa0a7471c825f21060844143808b0a02057a14ec00d0f0a2d5460c81c3037a39c46eb91ed015e1ae428093108423003405780b1090e097c1088287815e1ae437e9311115e0cfa11cc0af090e084658c84d283a30034057864b042205742248183023506060c0821282b737dc5f7846b1bd103c600680f11042147c43d4105815e079c2808d17115e00e41748481192219c42fe810500922c841a18b97029709dc1834105801a0ab408d904f24c218ea07cc0af00720ab407c868b0cbe052c4ac852b171a04120a5c039055a079c05d815d020a05fc8b08254820b086c013804681f302bc01c81e7017622bc28080f927ae011c082864d001a3f8c01c81e7077e05fc0bd82131bb2422414d40f9a326095205fc00d03320934497825f1b9d021e12b887080af15e407c4055856a4cf201ac36700b10056006931108290036057829d00ae00d498880af010e109c7988467006a00340708ef8801b02bc02b803501820154798846726b600340528433002a032a043c03510ad0156057912910e602bc01a8057262203048948dc5031e282c66c4015802a02bc79884eb00ae1c92006c057006a00340608054802b015c01a8087001a030468580151a0602fc54d845f194902fe02b8035018200345d38957280a000466580791a16049426882cd196e2304527814b194a1c547ef803d076e3c4c17040159a161c2c5038d05002a0c5c59590850415021e0578419039e0f1c1e89319199a015c3268f5108364df40ad89fd05ee021c89485231e7a312c1718f5d017e02b4071408785ee015c01a918125b2038c78d808682b702bc02b841908364df47a8864d078e0f440e7931900d60fcc9558a8b1ebe02fe02b8035010e14ac2918581017e2304447408780ae00d48c092d925ee2dc44608581111d015e05782391ea2193401a808702b603840a082ab0d76015c8f5843510f2207c8ef81d110e60dec5634057815e00d407080570b1e098684683e280af02bc01a885701c23cc423383ff1686139c2e287a10efa015a11cc08702b621b2106c4c513b5036619e80d90582107206cc43b1859021e05780d9041a0aac35d82fb060208e41308087050d0366057820d05561aec06c834d050d083605786bb05560bec180823901a20ac42d2844504c211b4106843e88db455c0574445815e1aec15582fb060203441588087087f046c05887468877309c24c8bc6886f09646814435815e1aec06c850080af02bc7988467006a1aec22290c300ae4c42219cba70566340a216c02f0dc50f4e65683d3083107fe13f8872806b02bc14e80af1e6212042d284471ea200d4057864d0b2a) (q (ReplayFast.packedGroup 6 0x2ba1e2c3c5015d00960068024806f00dc05744a3894602ba0abc157015d005e006801683db07b40574225844a02ba287c5a9015d142600687e08533003414c4507801a4a5a27fc00d147913f6006859e89ef003436c44f3801a4982274c00d209d133e26780ae85f30be405741d983b202ba221c443015d0f8600683e0828700340a14351801a0d420a7c00d029d0d061a080ae89cf3eec0574183815e00340c144e5801a380a120c00d048113860068dba89ab00348f344d3801a45e2264c00d23110e6e006839a897f15bc0574495801a125225cc00d21f112d681280ae8957003430644a9801a1e12253cc73015d1296006908289430034562449d9dc602ba24bd0eb015d124e00693d889230034997448f9f9e02ba246d09d015d122e0068db2890b00345e74483801a4f52240c00d259111fe006916288fb00349cb447b801a4daa23cc00d243511de6c480ae88eb4d0c0574473a69e02ba238c00d210d11be006871088db389c0574449990e02ba222cc91015d10fe0068a4681930034064443b801a4b1221ac00d18cd109e96580ae883f2e74057441d998602ba20dd065015d105e0068830882b1f9c05743efa57a02ba1f1c00d241d0ede006914e875f487405743a99e7602ba1bed1cb015d0dee75e80ae86d346dc057434d801a4712196cfc3015d0c5e7ff80ae8603451c05742fba2a602ba17bc00d20c10bce39580ae85cf416405742e1801a3f4a16ec00d14d50b2e00686a4855f1c840574297801a0aba143c483015d0a0677880ae84e719bc05742658cd202ba12fc6b3015d08b635c80ae8453199405742218cc202ba104c64d015d081e32580ae83ef003448b41d3801a0b2a0e1c00d04c9058e00681628377003441141b9801a209a0dac00d125505de006892882eb162405741718b1a02ba0b6c00d04bd04b62c780ae824f19b405741238cea02ba07cc673015d03d600688da81c7003449040938cce02ba039c66b015d00fe23f80ae804302bc2c7803f00e61bf40104073801a02bc61d8be9037e303411b825f0736498c1a09274807f02bc2c7803f016e2fa201fc0af001a163c01f825f005900fe37e80af01f2163c07a802d98762fe40dc8c0c80130004004803f00e600b404980e301ea1f1c07cc331018103d6006820900360ab470180f525e60efa07ac331015e00348e391472312497a071c0b71b5e06ec6f8407b801a00bc87c8dc900f6107c225840280f702bc0068391061a01ec35c802f024646244fb4093801a097c016407b815e003487c87ca805b00b40398e05007e06ec7264073807e00b40048001003601cc03d801b000200fc016807304f606ac04980af0d261a3410392b30e5e03040838f33235e35ac6f082a11b81024e01f8001005a01cc00d800904ee02bc00682370736097c0d5864d005e4bcc1838019067624ec2b090e31f6e4ad483a40739c9a00240e080211b9900fe057802d0002006c2c7858d007e01cc6558093018f46bc6e64093801201ee979854480e74bcc057801b0b1e199400483bf235e36ba01fc0af03661634139873d0ef221d428e803e80e34b34057403f815e163c439402d836e0004016803f015e0cc400d8cab154e05dc4dc800903863884332933e807f02bc016807b0002070c0de8df11b5e163476f8dc104420c84057801b0cca1204004844b277205ec01d83830502146c04f8d3d1966049c6b5403b82f60062016c0011b4a02bc000802f005a01ec12480090036070c0de8df11b5e19942c683830a3609ec76f8277196637846dc83070502006469e8093025a3e92016c001015e006c00481c30042388433286692066163c1df817501f235a2010ccab0a4e0c8c0578171005a0064326845c800302bc06380210b1e046c8928baf023605c467481b5015e003408d803f03ca031c010858f003619a4332908321f20824000807101ea438c6678073175e501487286d31fbe00ec07680e318d501c65d7811b007e082400080c7280a01c4872800d015e031c010858f023626e42c692c51a5e3b24674803f03ee33cc0b68209000243e40f286d10da61ca47ef8229140243d42ce933b1a45046e0578cdd0036046c0e98baf03660bcc67441d399f2063c00680af018e00842c692c51a5e00fc2c780430bae3c4467481b3175d046e66e81bd175d00fe00680af018e00842c7825f19f209040cc818f19b9008600680211a5a097c0e940219a5a074c00680af018e00fc359802125fe4804325829701ea0e6c66780cb055a046a065c00d22e500fe05780c7004248041168d2d14de006c01f80cb19f2333c69589e309b234a43358287059b0ab4280811b05de0124590415582aa02ba010cd2d007e33e401083ae855702bc13e9152852f003469690f903a50a1e00681631062333a116c0af001a031c00d822d1c064af2116cd2b098a21b20e9c03f19f1032e006803f231233e2063c0af018e34b406581d31a3a11ac5d741d58a56282a0e9cf47001a031c6968baf0aae33a482e90f9036b06dc67c40c7818e00fc67c800d21f24172063c57306f900fe0e18bae8043003401090f920ba0df2010c00d015e06d4281864b1a5a29bc00d8331065a097c87c85db19a2008419182e716d62ebc67981bb19d209ec0e98d15007e031c1508cbe836b00345d78d2d04be176c53281bb19d1051e0578573257a) (ReplayFast.packedGroup 6 0x67c0a2413f828a09e402d818706c504ae0a28279137e084420a820901f2051413c843b0036048c096868b013a016c0018177200604ac26b8263036626e4871803121b248bc5fd8293056204fa0bbc20902460514096827913ce09240a28279042202740bb89db126a2e220a2c21102fa05120cfc05b030f2544417812d137105f625c84910036067c82e818680b7086402d84a50972440202dc21900b6082407c868d0d16048c108817d074d016e104812304223b7c02d817102890866104821101f2048c04e868b0d1a086476f81710aae051425284b926ce0daa10cc21b0432129425c823726ce3b247ea801b02e2061a043c2db010e09e420a89f5010e1054108812d0ae6089c4f789e3031e11a44d8832b06b20afa043c087044f084404e408784221054043417d825a051208fc003026204ac29f8fe8817f119423487ba8133260c4c385e3130101fe2f08393028a09e420a8e3d0132000c76f807f215605f412189fb056a06d204cc1b7183901fe76f82451e9a42ac0be8ddb00df0624481401d828a09e420a82811c7a02fc9fb8a371cd202647d083c907da089c037808d192e30746c7801d21ca1b443b4807f023e0edc72b40bf882a051413c8281051602fc04cce7b1cd218142d88fa9204e026205fc415028a09e405f80671cf62d647348fa91ed20824157c4b323a102fe13c8209024602fc73d428b828a09e404182811c7a0abc18080030486091414580168487090c72b43018a7e21d2157c14504f210541458177056a27d2145c14500360a2c6c785330a7e000c15782cf9cf204b40cc8241031e376a157c14504f213cc122428b84f2105404e84df13c6038c4ed864508a20b3c29c8ef28503020c229809c848b3b7c7a6820912de03e2041c14504f2105471a808300364fdc51b8e5f222e398c1f68227048a39641e48fa1192601bc0468c151b16007409290e50daa3f2a122c2791cbe027412284d909aa362a13cc171055d09161c993f7082a445c731838b0502048c34586230b764c6a041c09d0106135c72f4083828a38d4041841513c6038c1278e5f07be13343658308828b0514122801b04f20e52122c09d175a1064427833705fa1654730846b183d05162d2809d040e125c15780f90d161a340a2801b047a08341224145840e03e434682af092e16940c3820d028909161228c1504b3131c71a424588d6114c60e420d937200c41a182590331027604e8497041a091212cc0af141509169248f351c75083604e82af02e212e4248801b033f067c43b409d813a39ca0bec5bf0b861a2c31180f8813b105404e820d13e9025e3028097245902761808e75013a105405f843b249102fe20a8edf0a360914104817d01321a2c07c409d86aa397473b809d1caa0a2c22f8d52813b0c0473a80bf013a1a2c12c409d882a027412cc20901f102fe0968258813b1a3476f80bf013a3b241d343558602029473a43018ae60b6e104812284f3067c05283711cb9067e1b382b3183502b623c8290815702b405582e28337081c0ba8fea831b032c038418784e20d9c60a40c98392106203dd423033501c62b983b304e20acc0cf403586b60dca016c3a5005300a46168367187900a613882b31d21008e0eb81828013002401a8bea804309ec17d40099c3a016423593628003006c000807b09ca00b401082730052061c038844b0dfa153413a82fb005e100c050915b04aa06c40048faf0192103c1d5400980360024272802900021bf4016802100e201ec0178273030e151c230844b0a9a09e43b681b1004610a41f241878036000400486fd00e200a4272802d004201ec139844b0362100c01782f903160c940c68187251238940b141b184ee0b0a0c6c549251d061e014807b00020024038802d00420be408892890a1638940c3418b82ca13bc31882772511057e0618b968053002401684870051030e13b8560805300040048071005a008401440718002006c00484e5005a008403d82730dfa01c4061859482232f5c1dd8d9c818709cc979802f0a460ca41aa407b805a000400490e0805b006c00484e500021bf4116802d024e00fc060914b00f60d7c0618a7b25e6062c563836d046a04440b6861b016e12a472640b782da0a7c053890080f7006c004802d024e000401f822d00bb452c061836d085900b60048001005a006c37e805c80e329ec29182da80bb08b41cf807109ca16540178b910a460c040868460805b11b4116802985f229ea011c52b077d0086004800100360994039825f00420e54011827f00ba21ca011cc3b1d4611ac7478423064d008600d822104ca01cc12f86fd004230ec751846b1d1e0c34a058029031a0d747ed8ea905c2008c98d4029a81600bc11082650dc6140c22e8b4480431bf414f827f10ea21cc28182da8013002400083ad016e11b4195802900422efa014c6fd003609e43ef8fe309ca01a45e481f106ea0c6c9ac40218616057c01092c7137e0fe461c8255065a103a010cbf90dfa0c2c0108171005a00a45f487c700f605b20afc3f7186d02de1d6800100122fe437e802100360814060914b17d202dc0d88265181a057c0b640c78952031a1d6c00100120eb21fbc45718510eb60108cab235e2fa2006c00d07590ec600683f6830f00340c340af876202ba0cfc19f015d0e3e1c780ae87670ecc05741f583ea))) (q (ReplayFast.packedGroup 6 0xa1c5d38041036612e425280030aae4d9c219801a801b012c00a849d091e003c143822d091a176c2d288af018202946818433108214ac291801b008216d44ab800d094a2b34680404b802a123c0078287045a017c025848d0b4a0a74026405f8a2e035a026c16d091e003c1438cf5014a10dc00b404b891e003c143816d04822ccc14e8cf4803b0acc12c4015801e00741858014803b012c02f81750a0600742d2808901b9012e00a91af003a3f8c13687371d7221fc04582a8802b012c00a401d8096017c033804d052245f423880ad17e605c400e80752455013602f808702e2007403f805f0356021c0b8801d064a152c2d2804c810f012c0b185a50412003c043801d025607fc6c8847f088e063c0ae8ddc810f012c0b740678096017c0078067010e0584044c069263241740c9408782c605c42ab9319010d019e02f84a5052204ec915806702e2007403ac40f03e1019e25289508097012c2d2805f00ce01d404480cd2632024c06e854b03da1a3424540cd8412037c03480cd022a1a742d68570822b003c24385a504120a242f28193088e0b0a06fc5a5012603742a5855d03250376104861881270824091408980ea019c025805f0b4a003c044809302ea035c280807f067d035e0b680828113082414a8291035a07b486e868b001e121c385823d00fe0f5c36083370736020a03ac0670096017c104800f02e201d47f182950702437203ac05f02e207b4346800f0616012c03a8089026a122a044c04b00be05c40f6806704121a2c3cc8295008e43741ab922f065e220c54f90fb028901d6346820923e201d4135829480cf003c03380d70712017c2d2804b07e608240078c57084210640a1850b011218e40a693491919035e06b805e80cf017c03380d78d1a0ab40f6848d02da066408a40678096082406b83af13661a7414880670b4a017c8598619094a0374208815d105d0376007830b02e201d40f640d780ce017c2d2804b0412003c2a881ab0ac6156c0c9814d01ae0c2c8ec91f1216606748ad84c90f32085c5e2840f0261019e02f85a50096003c08b813901be3b1c06e84a50522100c2a8856303da064c06b830b2442019c0ce840f183a04c671e81bd1bb5045e02f85a50096082408b85470aa20aba08bc04b0b4a017c09881ab022d04c6104829102471a7430c411783da017c2d2804b0412003c2b1855b0326053406b830b019e4884075879900ce456c1054067806200ac1f084e90105012e02f804b02e207b43468067091602b60f681d3059606b4984917c80cf017c025817103da1a34007830b01ae0824033813702763c3c8f88117146a36941358ec321c60e6c19d8ad112de020a025c0a10b4a017c007804b03da064c34680ad024604c48be837f155504c609e848a82470a142b040ad8096064c2d282090c660a642f2404b8036017c0078175015a138409182310aae0ee40b383ff055a012a091c05f015a16941f8829909c205d40078aab02463f8c2839295251102b602f817517fa003a050c3492632074a03ac68d138a38da02fc131001e0c2c1c681ed0d1a017c03a84810029017e0078131071a07b4346830b00be4bcc3cc80151e1e128202fc131001e16941c681ed061604fc02f84f3014209a41359349002a1a348f880eb191a069410540a1841217c202fc00f02620e342d2830b00be145c10480a102ee052418780ad065e053a056c1ed0b4a08241a3802b191a1a540564177826205be0078161861600520a7d22f0be10526050813f001e04c41c681ed00be145c0a48fab029e020a0a4c00f02620e340f6868d0616038402f8517211a21fc0b080788143003c09885a504120c2c91080a10be104fe098800f071a04fa0a2c40f1aee395c1508e32827f019c2d28209094a1a544a841319e8e04c402f85170b2a064a098c00f090e017c28b82090692169422385950922057434a8ba880bf003c02f848710e604ae19b807e80bf21b4439800f061604ac7d9885700be21fa095c12d03da1a2c2768683041214140d3861e8247044c0238eef0739047e06c82b302d603e67448e95093235ea05fc36100ca01a410140a9855a177402782ec813b22740cc4087831a006a041c199235e12a46e3407f801e0c2c20c83ff0035016e2ca82f2803b121c007c211028a0074007809d05b604b41c38199068a37542298dda803b051410481230706003c1048123025a15cc108816d003600741678e3c803b003c0cc809d09ae23dc2298dd4801f021c02d8211000602740a28645001e0f6425c807f0bc20fe4054801d01060c14229869f1c7a1fdc11184510f5a14ec0b7814905a102a61048415028a09e4007806b00b60cbc18f922f035e3e1a03fc209028a048c1c1800f082a0a6410480f9001e12e40358123028a04b434686830d16084402d89b30d3a08542fd85bb07260e8400e400f828a0824091838b0256003c1048123028a04b413c80f90d1a1a0c345805b082a270c62489b30429003e095820902460514096805b001e4c7c892882e801f04ac09f820902460514096827901f21a2c346868302ee003c03f8039028a09e4108809d00b6000c20a8131023e02fa03fc05b041203e434586830d1a051413c8123025a04ac09f8177001e2b74054800304221054129832b003a04c408f87bf00fd003e10486a7042a05fc007801882ef) (q (ReplayFast.packedGroup 6 0x58c26480350d061a2c269805b00b2109c0ca905d0576122202cc051040e09cc11684d3006a13240b1805b067d01461038273045a0b840b184c9006a0144269805900b708d40544059840e09cc9de868305ce016c02c844e80b7081c31983b50bca17a2028c035040e09cc1168163277a0b84279868305ce0cac6ec82e306663acc1da860b240500d61038273045a1a34341805b02c64ef401a832b1bb2014497982e2806b00d402d406385d203dc0f8406183ee0944476405f955a092a02dc20704e608b40b6805b09a6213c2548c0f1c9205ac728405b840e09cc11682e109e6038434582e70282017c1b9839100b60ff426a808d078e14f40629113251a0874765807b1b5246840e6405f840e09cc11681630d1a1a0c02f84031b4a480c24081a9026e0b2a02fc003040e09cc0b686830d16016c0cc815f040e09cc345805b033205b4116868d25e6120425491af1b9e34e422a8dd080b70cd40cb8426806b0824139822d02c60b8402d8ca7064a00d202dc20904e608b41708163277a1a34341805100b3000c104863f20ba0aea028c44f23b604040c1403d889e0ce40c1803d00a1012e01581828083060c2224021802626c200ec2ad02e205d4222842f03ea02bc9d68182802b05c40ba833e802700dc009804b002a097c22182e725fe007426482dd0042032c03881108043097c00e80370992010401086790599007601b801310da005412f8443003a016412b8bea80b30054173801302ea00740259139045e010412f84430ae600dc33c8185041a1f0415689710709012e00a8013099e0b9a020c01504be004c22182e702ea00742b9816d095206648d7812f08ea11ac26780588027010401b80130042097c33c816d09920b32020c01505ce010446c8041030a09b4009801505ce12d4295803700b603840254041806e016c0708013002a010425a805f06f6098202fc015003a2fac02d8037109d010600e801517d6016c1738037008204b44274041806e016c070804080b7004c010801d002a0b9c01b82e9089e10c417d80a500ce0b24075805b00c623644964031976233ec0db8cea80270bec1588021002a017c0c2826d0e6e3fdc4078d5905d20bec158805f030a09b439b8ff7101e35647fc80d10062085c0f780128063215c02f818504da1cdc3c7803704be08241c9803101aa0e5c26088068063000c17d8275041219e418d805f00270054173825f0cf207541c580310a5623641a383130bba004a02fc00305f609d40ec827d0042007400a83e5125a12e4030807f00ea020c036805f03f6129a041c2e9089e07cc7f385bc80ff12e42eb84a680eb0bec163839b05ba12e4010801507ae01b4227862f0b82129a036c2fb058e0b7400a803701c24c44000826f07fe0dec025406184be19e40fc843505dd017e12f820910ae0354407404ba11a1cea020c34528323c1a010d2f300060054173820905f609d433c82e30a4613ec058801505ce15cc4b98872803b008400140158006049c025801521b601840b684b90682129a00ac003024e012c0368041003a017c8a592f313be00544fb816d172d01b600180370992018202fc003024e012c02f82fa803b00dc0b180c10039019e1558002803b4c4400e8cd3173e07046634063855a0d32030c021172d0106001804b024e00dc12f8679088e113400a804080bf000c01b825f0cf209ec020cb9702da132416680408097000c33c82090096111c0ae88e104ea0bea02dc0370992128c1cd8112809700dc243804b084a03840c28467009b452442b404b806219e410482f5033a149c19183648083032c609401d806e032a00dc003024e082407790da802b000c33c827b0d8e1ac2007c079262207940608251001e058c0b680cb1991003e01b8079101e215c0c4908b01b621fa006c3f500d201942ea8f6e8007000c179800d071a003a009c15107ae0df4253400d801e000c179800d1e6e004a006c00f00060034009c037090d003600186790412003c223805b0806004c2878fe3001a02ac0758015083a09549e090fc802b000c12f820906fa4e3a009c0030cf2003c223805b041205e417980130972018417d4013800600dc00784471556004c074830f00c5004e0078aab0006016c01b8679088e0bcc023832d083a42fc1ce854708320ce41b2400d80060bcc6778282800700340018015093a123c0078287045a169400985950096019c67780410972017c026840d003600745f293110a020d12033cfe32166033c25280830162127403a404180260104036806680eb2644988406d8026005424e800f050e282c00a8013000602c424e804d09264c42033c4a50105013624e800f050e0cfa020c04b001e0054143848f0026165400180b1093a01340d6804102da0bdc11c833e80bf003c143849d141501060098003016200540368041017a020a026d2890522091c0e9404b801e0054143848f002616542d282090aae15242a7804b062e26e441784a508e20aba025c20900d20a641574013802a08b42d28003093a004c45793108027005424785290a56004c116848d02da20bc04b81a71f660a9a020c0150006127498840138a46123a006c015091e08b42d2800d091a148c00982090966491c0a6400d801e0a1c24e91808007003c00a800d00060a1c5fe4003801e0a1c2478595093a075466c848f001e) (ReplayFast.packedGroup 6 0x34198844b005e42e4003822904ca1b3c01d801d27660a6a00ec003077e1e7c00386d7021a09d417782e30bbe060428a400d8cf6079c11d800b1f06034a004c009066e0ca43cf800d0cf6079c11d93c6801b00bc0068009066e0074086844b000e011c0118395040200b600280148047000c132852905dd007623e82ff0041003607f91548013001c0068008803311b4207802c801b00342258007011a0f1c002847b0032085a006c44b000e464c32d80ff042e003400280198b2a00562ba833d08d603e2006c007001316541ca40078006081c006812702ea05c40038019002a07d42fe801d07d205942778e2504ee4a248818008803b000c006817102ea00644e58127002a113c025939c802b006400a800c803300340b8817500320074315862d006a0bc403b93c6803b000c0068127003a099400384f0803b058c0018019001a05c40ba82650a0208fc003816d095246bc063837708e90066001800d04ca049c0fa801d007a008c05c80bb03ea05d4192817103ae100c00c4023800e00862368162803b000c00681f502e209940428cc0800f000c006817109a6007400381f5011a05d4132820707a20f3c19c804100460bbc85c81b1021a13fc9458460803b000c0068171000e07d4093808d04ca0f0c20c831d25c211bc2e393bd251206c48968183003a2e3a003c00d02ea05c419f92e9000d003e721881517723522003c003001a05c4269840d000e003c010815302ea049c8c080cf157a06b403e4035878a000a010c003001a05d413285010906079c32b89b921fd003e006817510ae08bc5cd880e800f02340068171000e44c4007808d000e050421f911305ae215c927880e801f000c2ea867b001a099410381530a025042006c035001a0e240a1400d806a003400782e102c601341038141002601243498103021e014402d92710f3618bc286802121820b4c023805d881e0162010d1a108ce0c2c0708021230e011a02dc003006a0034279800f0092004c0268163021e311c02882bb05c2016c343828f0306038403d84250d260dcc0ed8a330726182c08184670282017416b881b15f2008202ec40f0935016e1038a9880a3003401a82e1155501260018013006a003427982e100e60124177867b0c523dec838924b062a17a2024c003040e1a14024814b0a1a00d400682e1040e2aac2b640498092000c007804d03320034279825d172d01260d585c5006a00340b1800f009a119c0a0804900320144070801300f61d2c7a58f1f008a130c126826c80a3000c0d58035001a012400c800f1d9609dc34285c5009a0664279825d05c2081c18585e525a60f5402888fb04fe07f2024c00304ee1a14007804d006a081c0248339088e466417140498006003c13b86850b8a00d4006804d040e0504070805b00ba0b8c2858049090d0176233842515f1016e0fb8061234d012619785de801f000c01a800d02c60ab417084f3009a01cc007805b08520bbc00984c90c16074490181e30426042c1a88049090225b402f400f800600d400682e102c601cc00984e1001e013e5218500801f01340a0800f004300840fb8873031e49b2007c003006a0034026816300e6119c070800f10e642348c6818f0c2a23c201bc01310fd003e009884b001e10a463a400f838a210a006c04d040e08941f7800f074600d410383ef001e08940268199001a4b6455588cf02da01ac01581dd103e07fc22d400d806a081c1f7800f044a0134285833f001a2aaa007c003040e0fbc01a8225009a01cc19f800f02a605640278075000600d4039804d040e0fbc112800f009e023c1468003040e00d411283ef009a01cc007804f02da054c02e808f05761aa4271802b028201440418207044a0fbc19f8037172e06b42e7806d01a203d47be80f08107000c10383ef009a00d4112808f05761aa4271802b00e60cfc007804f02da01448d084670ad606b455e83fb041e49ac476400f8006081c1f78035044a01cc02e804d011e0aec354808309c600ac19f830706e610fc00787fd05be0ae417b82128107046c03fc07f058205ac5d5407f976a0acc6904075a74e50b2027d2d9067e1404027809120ed01b634981690231019e16082a51871016606c811f1d4a0a947464051814e116a026c003006a0144170804d0a06119c103814100260164185838106460aec1b9819b0bd209ec86d924b030a038400982e3084a16e4022840f04da1cfc3c187a5087a087a02cc0350026014417084f30a06016402d801b00bf2aac2f4405b80063dec5214059806a121c028c04d006a081c0a083ef02a605642758051000601cc103822507de01640b6805f0952172c18191a705aa016c3a88739236a205c25d881880bf12a407a88e50369016e10385d91e7a109c02f8dc280b322bc2ed8235011e0c341c74051a74e12fa026c0030a0600d4233820702c613f423e8037044a0fbc82e808f05760dcc0cd85e90ace1b1c86d85b9084a07a40c28857095e013201ac035040e09cc116868d0992058c279805100b2019c2418235009e016c10281190266102a033c059040e09cc116816300a200d434684d507220d5c033896925f2277c02483e080cf081c139822d07220d5c070868d0d161a0c93184270a0606547ad81850af602ac0f4845d0232220c8538a1d11523c1a02cc00300a2081c139822d05c2)))) (q (q (ReplayFast.packedGroup 6 0x80400d800101da13440178021008210e40228fe3007600142078c411ab6369c69a803301e6025437c403b817200ea022c00309a2010400d802f0f8600f4156804511ae044a022c44d000100f61e982ee80774c64075401b8002113400d803d000200bc0108041061a0d7c1ad91ad240601a414c800b005626449398197088e011c4cc402b9fc603ac22c826b1a4d006e01e8001005e008426882090006023c223802b03c224ec457801b11c20cdc0b682e30c36149402e82ef021202dc1d8402b80020084223844d011e010401e84d1005e0824001815d00ba266401d8307008a00ac08483430a6e0bba022c209011e057408991af1fc607fc552403d800200bc2568021008213441c9870b011e0c3c01e80d1008a46bc136840f093e1cda022c01b066e08ea01ec30f088e11340898eef079a006c169402f8002008402082090006079c01c804d04aa1c2c226887f00a201140828f79133200ec01e817b05c600bc8ad93df056a0ce40dc840503750146000802104aa1c2c026804105d61344065404d89a200a6583825480031344001800107fa124412b8703005200e417493b9039e07c4177810722a900a626884ad081e30f472781bd06dd000612b8003041209cc0208703005201ac03280690532000402182f90032070c2ab854917d61864811815c800301040004029809a0006001820904e60ba40588327000201c426d8028809b417400c40439e8e0062020c4d1000e0b841b0804100c6006426884d2808313442698021000e0b841b084f30412023c223804109922e5c077815c807f00840b1800709e6082401c81f104aa010409480ff0206040414d84e90c621b245cb402f85d600bc26d8e8700ce3a02017ce7f1d060a94611402d813e041c59540258266499200ec0071e8e002200bc40f184a3a142358e80802b000c01f84f8800700d4116801d00060cac00a800709a60e5200ac01500060cac19283370d0600bc19c81d7245e05740128637013e010c001832b066e075c016801680871a0c01a905d0ac212e45cb402d80060cac01a801d066e097c00c84e7005900960178035003a000c19b8683065600540eb815d1e8e0bf48d7815a802b08b4001832b003a0c9401a833705d2113c2de862f086200947a3839526320bf427383d116f2039400a4025806a00bc8d8401780060cac00e8325277248bc01a83370d0600bc0f88255013e139c1bc83948007097c03c887f000621cc3418035045a0074198832907b6005c8d6839506e6477200bc683006a08b400e833107b60e5490191dc8007063c001818f002d000e2f080111092173428b8683006a08b4017801d1e0e25dc25b84b113b600e4174920327724f5c00140178c8a3ca2008c0111f6200940218035004214c42f08399254a2ba476f87b902da008440f818911b20b6400b40438086009400885730bd617b4096881f00f221cca0c8b8700a6015c0c88db709ba0adc9094043804a004401085e1008604b40b68199068a2fac01e8de2808700940088531006a00840b68399103e12a40c4852b08e900967d880110bc201e415a8025025a4a940e58a0f054621b420d80fd26210096298859510e6063c8ce926d211a05041d48024802f2f7c29f8be680230134008829f0086014402d80b126220cfc249801680b70a7c9aa887280a3013400880431415013600880430bc621e414f85310bc24a9457485d30a0a436c76f8b6b0f722bf42bb8bf7078e14fc20040118022010c42b401180f2010c026815701c217ac2f6886d08d20ad4008404d90e605547d8807900860384298818f170e506484680258d2e0094065926c8087010c112804b86620cac024c87310da101442440438092178c29885e1053e012c02680430bae02fc439818f069d010e2f085e30092012c026829f044a14c434b80432636063c2628dfa809b449498f887880970a7c11285310dba3ec400d90db0622096a024c0790bc605b4024829f009a012c86d806f00a1012e0248531053e012c02682090dba03ba028d0db1ba60944481404d853e005e1a28016809708947a3839508320cdc0cc834502b501261988873068a15e400bc4a9092900460b98ca316261dfc040812125f9003600682e906560ccc1908331000e012402882e103e6004400984aa80230ba4195844f0c4a1354319862f000e0cb40088137026a0e442b9829b1dbe170c207832d002e31d4021818f0099005e74b8ead08ae3572008c2e905c20cb40b1894101da13cc19584d5000e121455783910ae6012c2078011002e12a498f8098802f30447278e4b0146323a008c4f305c22abc242844f0862033c1968163000e205402f805b002e4c7c008939080bf010c1da824080b70ba4258835280970ba40b180ed09aa0cb42078c431d4e3274756804b1d3d0146006844f0c4a08b477d83ee809b1f041ee8f0680970ef405140498642001c1b1838308ee0b82006c321000e00341b18edd08da0b82001c18b0005011e061800280831444001403d84f6000a01dc277000500d61328002805f08840014021824e000a00ec07300050036004832b06420cc4006801d0006112c01782290716008405c8dd90cb10036001800906560c84198800d003a09941c590f70991007600e8fb6801b00241958321066200347db832b003b08241f784d4801b000c19583210f3e) (q (ReplayFast.packedGroup 5 0x2e001880f097a02d44398e470ea2000403c80030182082400283ef02c6032c16a82492335002600082351632124c275809c800b09fc203400390ae0006009800106160034002800304120004185935f04e5001602580018002002c0048005001e1cdc3c38003041209cc2338015083e278c20784630622066447b8dfb054a2fb2007c209083e0c443004005802a0824004841f0016000c00b800f0032006c19b80050dba0da40ae803b045611fa00dc00b0412002420f841880332c644c883db1eca4b4c075400f8412002420f800b0006003a00bc2090012000c2268272801f0b840b184e1009e1422004c015001600040108019001e113c9748009002e006c07e801d13c5006e00182ad09ea0b1401e40178042003c005844f002a0804001816d11b2495400b80b902da0084974844f0012032401088d927720824001833703be0e6200bc20900360fa2007c00b0c56005c003801f001e03f414b8b9109ed003e3158017003e001c0108003001e11cc1cc400f8c56082400586330d8a005c00f8153089200840b684a9001d007e269800a803b038c02a880680370a5c1e782ee802f0824005862b0c661b1401080150002000c27a89e30142005c15a80e28033008400a800b00060064012926509ea4c6200cc0210006113c9dc8201151e00b4013809f22aa3f9407582ef079e4b8200ac01d0016082420f8028801700040058019002a278c00f832705d600540f8801b01a23f8c09280e309960ad404d904d0e8e32d412781bd037e4bf45e0401f8016007601c802127720ba40f3800303e209548aa8107061e008c17783cb003d0066005801900420074174401983ce0824001841f04e6138401f400b8412002c00380190056107c1708361003500ae00580070042010a00cc46d081d002e00a840f002a00640658d9f00162f6c01082711b45006600a840f0412002c01080190e0a3d1c2a4905d061a155c03482990056186481192730af5002e00080150412000c1398369081e278c382800b0037006c0338e8d02d630b200dcea518820acc74a400b88ce10ac322820906962aac7a3804708c60fe42b492ad0f1100060208001005e006c01984d1095a0084233844d00160ff482f8957000a011420b84c10abe0c6407d8c9b1d2a3a740d0823307d60f048ae87d6808b134401dc40f1b4d002e0008447089a0104017801b00660084233803b1e8e417414c83f90016480c02391dd224a266201dc4d1095a0bac20b86450982016406880e723f22d3c0d08413023a08cc1f382bd25fa01fa019c4d10042119c1c9870b04020bac20b84c108561e2c5708067056626da00dc02f0036) (ReplayFast.packedGroup 3 0x1654004400d82e20022005c12d0013000403c800b002621fc42b8645001e176c15a800904de283c39b81cb1d7207ac35086110b4e21e2004c00100f2004c43f800d0016003c0ab82b5045a082413980b126220024239841b1092079c43c85c922bd003e40f801310fe003c03c400d80f2004c43f800d103e003e25481c6801b0004005801310fe21b442b800d10f2003c11a93bb0389003e000886d10ae004c43f80cb26221102006c00b002621fc03c90db030a49b490880cb03960f8a005c00110ae21cc0c7800b109212ec0d1400b800221cc0c78209001612a4a0c8495028e0384783400b8026002c43f80b300f1))) (q (ReplayFast.packedGroup 2 0x382009c0150a010046439800110ae00242b98409101d002e00b80110016099c00140118032004400a80090042203c38188ae8023000400980ed018200646a188730002215c05a887f0016176c00480210a6200441338d330876025c0184019806e004403c84a9056a0b9200bcd4310e5005601a8008801f) (q (ReplayFast.packedGroup 1 0x3c0048021000e000c0e4800080070044001800f000e00145c394190cf6106c0098048800b00242b9818f000a19fc3e04005800a4ebc5c340018002) (ReplayFast.packedGroup 0 0x400680028003000400481750007002c43a400190e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37164 : (runProg 6 (evenMask 217) (s37164,get4 s37164 0) p37164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z4823 u12 12) u56 56) u76 76) u93 93) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s37164 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4740 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z5960 u68 68),Z1108,Z1108⟩,⟨Z2048,(R Z6817 u68 68),Z2048,Z2048⟩,⟨Z2868,(R Z7578 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),Z4924,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),Z6180,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2282,(R Z6972 u28 28),Z2282,Z2282⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7779 u111 111),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z680,(R (R Z5304 u56 56) u120 120),Z680,Z680⟩,⟨Z1658,(R Z6412 u28 28),Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R Z7128 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3430⟩,⟨⟨(R u65 Z856 65),(R (R Z5744 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1846 98),Z6672,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2680,Z7405,Z2680,Z2680⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4783 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z6004 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u120 120),(R (R Z6847 u28 28) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2954 121),Z7625,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4999 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1461 29),Z6244,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2320 u61 61),Z7039,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7843 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5635 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1740 98),Z6460,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2586 u34 34) u58 58),Z7156,(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,Z3503⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5776 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1900,(R Z6735 u68 68),Z1900,Z1900⟩,⟨Z2723,Z7481,Z2723,Z2723⟩,Z3759⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4848 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1171 71),Z6052,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2160 u34 34) u58 58),(R (R Z6881 u68 68) u111 111),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7696 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5035,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1586 91),Z6316,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u43 Z2402 43),Z7064,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3318⟩,⟨⟨Z758,Z5671,Z758,Z758⟩,⟨(R u98 Z1760 98),Z6514,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2634,Z7213,Z2634,Z2634⟩,Z3570⟩,⟨⟨(R u20 Z986 20),Z5827,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1934,(R Z6762 u68 68),Z1934,Z1934⟩,⟨Z2770,Z7507,Z2770,Z2770⟩,Z3823⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4879 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6124,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u43 Z2208 43),(R Z6898 u111 111),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3104,(R Z7752 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z632,(R (R Z5255 u56 56) u120 120),Z632,Z632⟩,⟨Z1639,Z6368,Z1639,Z1639⟩,⟨(R Z2475 u64 64),(R Z7092 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3376⟩,⟨⟨(R Z806 u76 76),(R (R Z5706 u56 56) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6576,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2657,(R Z7297 u28 28),Z2657,Z2657⟩,Z3647⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5850 u56 56) u120 120),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u7 Z1987 7),(R Z6794 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z7534,Z2825,Z2825⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4745 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z5974 u68 68),Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R (R Z6829 u28 28) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2874 u120 120),Z7586,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1381 91),Z6192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6982 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3200 126),Z7821,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z686,(R (R Z5311 u56 56) u120 120),Z686,Z686⟩,⟨(R u1 Z1677 1),Z6426,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),(R Z7133 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3446⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5761,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u98 Z1855 98),Z6688,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2694,Z7421,Z2694,Z2694⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4833 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z6014 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6864 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R Z7633 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5005,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z6260,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7046,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3258 u111 111),Z7848,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5644 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1746 98),Z6480,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2598 98),Z7163,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3517⟩,⟨⟨Z956,(R (R Z5780 u56 56) u120 120),Z956,Z956⟩,⟨Z1911,(R Z6739 u68 68),Z1911,Z1911⟩,⟨Z2735,Z7490,Z2735,Z2735⟩,Z3775⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),Z290,Z290⟩,⟨Z1182,(R Z6062 u28 28),Z1182,Z1182⟩,⟨Z2166,Z6885,Z2166,Z2166⟩,⟨(R u121 Z3045 121),Z7723,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z5046,Z493,Z493⟩,⟨(R u91 Z1598 91),(R Z6340 u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u43 Z2413 43),Z7071,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3326⟩,⟨⟨(R Z780 u12 12),Z5686,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1764 98),Z6528,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2642,Z7244,Z2642,Z2642⟩,Z3596⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5832 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1954,(R Z6774 u68 68),Z1954,Z1954⟩,⟨(R u62 Z2780 62),Z7513,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4884 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6132 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u43 Z2243 43),Z6923,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3115,(R (R Z7756 u28 28) u111 111),Z3115,Z3115⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5271,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1643,Z6380,Z1643,Z1643⟩,⟨Z2497,Z7102,Z2497,Z2497⟩,Z3385⟩,⟨⟨Z811,Z5711,Z811,Z811⟩,⟨Z1824,(R Z6592 u111 111),Z1824,Z1824⟩,⟨Z2661,Z7303,Z2661,Z2661⟩,Z3661⟩,⟨⟨Z1079,(R (R Z5857 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6801 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2839,Z7550,Z2839,Z2839⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4749 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R Z5982 u68 68),Z1121,Z1121⟩,⟨Z2067,(R (R Z6836 u68 68) u111 111),Z2067,Z2067⟩,⟨(R u57 Z2939 57),(R Z7592 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4980,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1388 91),Z6212,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,⟨(R u126 Z3206 126),(R Z7827 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z695,Z5609,Z695,Z695⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6436,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2550 121),Z7138,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3458⟩,⟨⟨(R u26 Z882 26),Z5766,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1869 u68 68),(R Z6713 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2713 u120 120),(R Z7451 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4837 u12 12) u76 76),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1148 7),(R Z6022 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6868 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),(R Z7647 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z5013,Z440,Z440⟩,⟨Z1553,(R Z6284 u111 111),Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z7055,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u7 Z725 7),Z5653,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1752 98),(R Z6494 u28 28),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2613,Z7168,Z2613,Z2613⟩,Z3534⟩,⟨⟨(R u20 Z971 20),(R (R Z5787 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1921 u69 69),(R Z6744 u68 68),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2748,Z7497,Z2748,Z2748⟩,Z3782⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4862 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u20 Z1193 20),Z6080,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2191 43),Z6889,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7728,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z599,(R (R Z5054 u56 56) u120 120),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6352,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z7078,Z2454,Z2454⟩,Z3351⟩,⟨⟨Z787,Z5692,Z787,Z787⟩,⟨(R u43 Z1779 43),(R Z6544 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2646,(R Z7252 u28 28),Z2646,Z2646⟩,Z3615⟩,⟨⟨(R u29 Z1032 29),Z5839,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u98 Z1963 98),(R (R Z6783 u28 28) u68 68),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 Z2792 62),(R Z7519 u111 111),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4888 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z6154,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u43 Z2248 43),Z6937,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3119,(R Z7761 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z654,Z5287,Z654,Z654⟩,⟨Z1650,(R Z6392 u111 111),Z1650,Z1650⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7108 u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3412⟩,⟨⟨(R u65 Z840 65),(R (R Z5729 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z6636,Z1828,Z1828⟩,⟨Z2665,(R Z7355 u28 28),Z2665,Z2665⟩,Z3689⟩,⟨⟨Z1095,(R (R Z5863 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2010 71),(R Z6805 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2849 u56 56),Z7559,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4774 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,(R (R Z5990 u28 28) u68 68),Z1126,Z1126⟩,⟨(R Z2077 u120 120),(R (R Z6843 u28 28) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4988 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),Z6228,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2310,(R Z6999 u28 28),Z2310,Z2310⟩,⟨Z3228,(R Z7834 u111 111),Z3228,Z3228⟩⟩,⟨⟨(R Z703 u110 110),Z5628,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),Z6448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u34 34) u58 58),Z7143,(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,Z3472⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5772,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u5 5),(R (R Z6721 u28 28) u68 68),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7471 u111 111),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3754⟩⟩,⟨⟨⟨Z247,(R (R Z4842 u12 12) u76 76),Z247,Z247⟩,⟨(R u71 Z1163 71),Z6032,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R (R Z6875 u68 68) u111 111),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7692 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z473,Z5029,Z473,Z473⟩,⟨(R u29 Z1568 29),Z6300,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 Z2364 62),Z7059,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z742 71),Z5661,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1756 98),Z6506,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2625,Z7204,Z2625,Z2625⟩,Z3564⟩,⟨⟨(R u20 Z977 20),Z5819,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1926,(R Z6750 u68 68),Z1926,Z1926⟩,⟨Z2764,Z7501,Z2764,Z2764⟩,Z3805⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4866 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1210,Z6112,Z1210,Z1210⟩,⟨(R u43 Z2200 43),Z6894,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7748 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u29 Z618 29),Z5243,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1634,Z6360,Z1634,Z1634⟩,⟨Z2461,(R Z7085 u28 28),Z2461,Z2461⟩,Z3359⟩,⟨⟨Z799,(R (R Z5699 u56 56) u120 120),Z799,Z799⟩,⟨Z1797,(R (R Z6560 u28 28) u111 111),Z1797,Z1797⟩,⟨Z2651,Z7281,Z2651,Z2651⟩,Z3620⟩,⟨⟨Z1056,Z5843,Z1056,Z1056⟩,⟨Z1977,(R Z6789 u68 68),Z1977,Z1977⟩,⟨(R u126 Z2815 126),(R Z7527 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1370 91),Z6168,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2256,Z6952,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7766 u28 28) u111 111),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z667,(R (R Z5295 u56 56) u120 120),Z667,Z667⟩,⟨Z1654,Z6404,Z1654,Z1654⟩,⟨(R Z2506 u110 110),Z7123,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3424⟩,⟨⟨(R u65 Z849 65),Z5738,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z6652,Z1838,Z1838⟩,⟨(R u20 Z2670 20),(R Z7360 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3696⟩,⟨⟨Z1104,(R (R Z5869 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u71 Z2022 71),(R Z6813 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z7563,Z2863,Z2863⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4741 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1109,(R Z5964 u68 68),Z1109,Z1109⟩,⟨Z2052,(R Z6818 u68 68),Z2052,Z2052⟩,⟨Z2869,Z7581,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),Z4926,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1376 91),Z6184,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2285,Z6975,Z2285,Z2285⟩,⟨(R u126 Z3195 126),Z7789,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z681,(R (R Z5307 u56 56) u120 120),Z681,Z681⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z7130 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3441⟩,⟨⟨Z859,(R (R Z5747 u56 56) u120 120),Z859,Z859⟩,⟨(R u98 Z1847 98),(R Z6680 u111 111),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u20 Z2681 20),(R Z7408 u111 111),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4827 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z6008 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u120 120),(R Z6851 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2955 121),Z7628,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5000,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6248,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2339,Z7042,Z2339,Z2339⟩,⟨(R (R Z3234 u61 61) u64 64),Z7844,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z5638,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1741 98),Z6468,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u98 Z2589 98),Z7158,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3505⟩,⟨⟨Z917,Z5777,Z917,Z917⟩,⟨Z1903,(R Z6736 u68 68),Z1903,Z1903⟩,⟨Z2729,(R Z7483 u111 111),Z2729,Z2729⟩,Z3760⟩⟩,⟨⟨⟨Z287,(R (R Z4852 u12 12) u76 76),Z287,Z287⟩,⟨(R u71 Z1172 71),Z6056,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u34 34) u58 58),(R (R Z6882 u68 68) u111 111),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u57 Z3029 57),Z7714,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5036,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1588,Z6324,Z1588,Z1588⟩,⟨Z2404,(R Z7065 u111 111),Z2404,Z2404⟩,Z3319⟩,⟨⟨Z773,Z5683,Z773,Z773⟩,⟨(R u98 Z1761 98),Z6516,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2635,Z7216,Z2635,Z2635⟩,Z3589⟩,⟨⟨(R u20 Z989 20),Z5828,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1939,(R Z6764 u68 68),Z1939,Z1939⟩,⟨Z2771,Z7508,Z2771,Z2771⟩,Z3824⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),Z6126,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u43 Z2210 43),Z6899,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3105,(R Z7753 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5260,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1640,Z6374,Z1640,Z1640⟩,⟨(R Z2477 u64 64),Z7093,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3380⟩,⟨⟨(R Z807 u76 76),Z5707,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6580,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2658,Z7298,Z2658,Z2658⟩,Z3649⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R (R Z5851 u56 56) u120 120),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u7 Z1990 7),(R Z6795 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z7535,Z2836,Z2836⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4746 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1115,(R Z5976 u68 68),Z1115,Z1115⟩,⟨Z2057,(R Z6832 u68 68),Z2057,Z2057⟩,⟨(R Z2875 u120 120),(R Z7588 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4932,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1384 91),(R Z6196 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6985,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),Z7823,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z689,(R (R Z5595 u56 56) u120 120),Z689,Z689⟩,⟨(R u1 Z1678 1),Z6428,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),(R (R Z7134 u28 28) u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3449⟩,⟨⟨(R u20 Z877 20),Z5762,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u98 Z1856 98),Z6694,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2695,(R Z7446 u28 28),Z2695,Z2695⟩,Z3719⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4834 u12 12) u76 76),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1143 7),(R Z6016 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6865 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z2959 121),Z7636,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5006,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6268,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2347 u111 111),Z7047,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3259,(R Z7849 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5647 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1749 98),(R Z6484 u111 111),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u98 Z2602 98),(R Z7164 u111 111),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3519⟩,⟨⟨(R u91 Z958 91),(R (R Z5783 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1914,(R Z6741 u68 68),Z1914,Z1914⟩,⟨Z2738,(R Z7491 u28 28),Z2738,Z2738⟩,Z3776⟩⟩,⟨⟨⟨Z291,(R (R Z4858 u12 12) u76 76),Z291,Z291⟩,⟨(R u20 Z1183 20),(R Z6064 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u98 Z2171 98),Z6886,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z3046 121),(R Z7724 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R (R Z5048 u56 56) u120 120),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R Z1603 u93 93),Z6342,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u43 Z2418 43),(R Z7072 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3328⟩,⟨⟨Z782,Z5687,Z782,Z782⟩,⟨Z1765,Z6530,Z1765,Z1765⟩,⟨Z2643,(R Z7245 u111 111),Z2643,Z2643⟩,Z3610⟩,⟨⟨Z1023,Z5834,Z1023,Z1023⟩,⟨(R u98 Z1956 98),(R Z6777 u68 68),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u62 Z2781 62),Z7515,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4885 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6136,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u43 Z2244 43),Z6927,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3116,(R Z7757 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5273,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1644,Z6382,Z1644,Z1644⟩,⟨Z2498,Z7103,Z2498,Z2498⟩,Z3386⟩,⟨⟨(R u1 Z817 1),(R (R Z5714 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z6596,Z1825,Z1825⟩,⟨Z2662,Z7315,Z2662,Z2662⟩,Z3663⟩,⟨⟨Z1080,Z5859,Z1080,Z1080⟩,⟨(R u7 Z1996 7),(R Z6802 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z7551,Z2842,Z2842⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4750 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R Z5984 u68 68),Z1123,Z1123⟩,⟨Z2069,(R Z6837 u68 68),Z2069,Z2069⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4983,Z387,Z387⟩,⟨(R u91 Z1389 91),Z6216,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2297,(R Z6994 u28 28),Z2297,Z2297⟩,⟨(R u126 Z3208 126),Z7828,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z700 u110 110),Z5611,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6440 u111 111),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2551 121),Z7139,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3469⟩,⟨⟨Z897,Z5768,Z897,Z897⟩,⟨Z1871,(R Z6717 u68 68),Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),Z7468,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4838 u12 12) u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1149 7),(R Z6024 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6869 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R (R Z7649 u28 28) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z446 26),Z5014,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u29 Z1556 29),Z6292,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 Z2358 62),Z7056,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z733 71),Z5655,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1753 98),(R Z6496 u28 28),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2619,Z7169,Z2619,Z2619⟩,Z3547⟩,⟨⟨(R u20 Z973 20),Z5788,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1922 u69 69),(R (R Z6745 u68 68) u111 111),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2757,(R Z7498 u111 111),Z2757,Z2757⟩,Z3783⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4863 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u20 Z1194 20),Z6084,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u43 Z2194 43),Z6890,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7736 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z5055 u56 56) u120 120),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6354,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2456,Z7080,Z2456,Z2456⟩,Z3352⟩,⟨⟨Z788,Z5693,Z788,Z788⟩,⟨(R Z1788 u3 3),(R Z6548 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2647,(R Z7253 u28 28),Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u29 Z1038 29),(R (R Z5840 u56 56) u120 120),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1966,(R Z6786 u68 68),Z1966,Z1966⟩,⟨(R u126 Z2803 126),Z7520,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6160 u111 111),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2250 43),Z6941,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3120,(R (R Z7763 u28 28) u111 111),Z3120,Z3120⟩⟩,⟨⟨Z656,Z5288,Z656,Z656⟩,⟨Z1651,Z6394,Z1651,Z1651⟩,⟨(R (R Z2502 u110 110) u111 111),Z7113,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3413⟩,⟨⟨(R u65 Z843 65),Z5731,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z6638,Z1835,Z1835⟩,⟨Z2666,(R Z7356 u28 28),Z2666,Z2666⟩,Z3690⟩,⟨⟨(R Z1098 u30 30),(R (R Z5866 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6807 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2850 u56 56),Z7560,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4778 u12 12) u76 76),Z35,Z35⟩,⟨Z1127,(R (R Z5992 u28 28) u68 68),Z1127,Z1127⟩,⟨Z2078,(R (R Z6844 u28 28) u68 68),Z2078,Z2078⟩,⟨(R u121 Z2951 121),Z7616,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4991,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1393 91),Z6232,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2316 u61 61),(R Z7034 u111 111),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3230,Z7838,Z3230,Z3230⟩⟩,⟨⟨(R Z704 u110 110),Z5631,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),Z6450,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u58 58),Z7152,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3475⟩,⟨⟨(R Z913 u84 84),Z5773,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1895 u5 5),(R Z6731 u68 68),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7472,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4843 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1165 71),Z6040,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2143,(R Z6876 u68 68),Z2143,Z2143⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,Z5030,Z484,Z484⟩,⟨(R Z1578 u27 27),Z6304,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2365 62),Z7061,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z745 71),Z5665,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1757 98),Z6508,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2629,Z7208,Z2629,Z2629⟩,Z3566⟩,⟨⟨(R u20 Z980 20),(R (R Z5820 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1927,(R Z6751 u68 68),Z1927,Z1927⟩,⟨Z2766,(R Z7502 u28 28),Z2766,Z2766⟩,Z3806⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4867 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,Z6114,Z1222,Z1222⟩,⟨(R u43 Z2202 43),Z6895,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7749 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5244 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1635,(R Z6362 u28 28),Z1635,Z1635⟩,⟨Z2463,Z7088,Z2463,Z2463⟩,Z3372⟩,⟨⟨Z800,(R (R Z5702 u56 56) u120 120),Z800,Z800⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z6562 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2652,(R Z7290 u111 111),Z2652,Z2652⟩,Z3642⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R (R Z5844 u56 56) u120 120),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1981 7),(R (R Z6790 u68 68) u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),(R (R Z7528 u28 28) u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4900 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),Z6172,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,Z6955,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7767 u28 28) u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5300 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1655,Z6406,Z1655,Z1655⟩,⟨Z2507,Z7124,Z2507,Z2507⟩,Z3425⟩,⟨⟨(R u65 Z851 65),Z5739,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u34 34),Z6656,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2674,Z7381,Z2674,Z2674⟩,Z3707⟩,⟨⟨Z1105,(R (R Z5870 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z2024 u111 111),(R Z6814 u68 68),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2864,(R Z7564 u111 111),Z2864,Z2864⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4743 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,(R Z5968 u68 68),Z1110,Z1110⟩,⟨(R Z2053 u56 56),(R (R Z6819 u28 28) u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2872 u120 120),Z7583,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4927,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1378 91),Z6188,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2289 u107 107),Z6978,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3197 126),(R Z7791 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,Z5309,Z683,Z683⟩,⟨(R u1 Z1672 1),Z6422,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z7131 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3443⟩,⟨⟨Z864,(R (R Z5750 u56 56) u120 120),Z864,Z864⟩,⟨Z1849,Z6682,Z1849,Z1849⟩,⟨(R u20 Z2682 20),Z7409,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4828 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R Z6010 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z6853 u68 68) u111 111),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z7630 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5002,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6252,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7043 u28 28),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3246,(R Z7846 u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5640 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1743 98),Z6472,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u98 Z2592 98),(R Z7160 u111 111),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3509⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z5778,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1905,(R Z6737 u68 68),Z1905,Z1905⟩,⟨Z2731,Z7484,Z2731,Z2731⟩,Z3762⟩⟩,⟨⟨⟨Z288,(R (R Z4853 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1174 71),Z6058,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6883 u68 68),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7715 u111 111),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5039 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1589,Z6328,Z1589,Z1589⟩,⟨(R u43 Z2407 43),Z7066,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3320⟩,⟨⟨Z774,(R (R Z5684 u56 56) u120 120),Z774,Z774⟩,⟨(R u98 Z1762 98),(R Z6524 u111 111),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2637,(R Z7217 u28 28),Z2637,Z2637⟩,Z3591⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5829 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1940,(R (R Z6769 u28 28) u68 68),Z1940,Z1940⟩,⟨Z2772,Z7510,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4882 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6128,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u43 Z2212 43),Z6900,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3106,(R Z7754 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5265 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1641,Z6376,Z1641,Z1641⟩,⟨(R Z2478 u64 64),Z7096,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3382⟩,⟨⟨(R Z809 u76 76),Z5709,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1818,Z6584,Z1818,Z1818⟩,⟨Z2659,Z7300,Z2659,Z2659⟩,Z3651⟩,⟨⟨Z1076,Z5852,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z7547,Z2837,Z2837⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4747 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z5978 u68 68),Z1118,Z1118⟩,⟨Z2058,(R Z6834 u68 68),Z2058,Z2058⟩,⟨(R Z2876 u120 120),(R Z7590 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4933,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1385 91),Z6200,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6988,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3203 126),(R Z7824 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z690,Z5596,Z690,Z690⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6430,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2547 121),(R Z7135 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3452⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5764,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u98 Z1858 98),(R Z6708 u111 111),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2700,(R Z7448 u28 28),Z2700,Z2700⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R Z6018 u68 68) u111 111),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z6866 u68 68) u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),Z7639,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5009 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),Z6272,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2351 62),(R Z7050 u111 111),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3260 u111 111),(R Z7850 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5650 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1750 98),Z6488,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2605 98),Z7165,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3524⟩,⟨⟨(R u91 Z961 91),Z5785,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1919 u69 69),(R Z6742 u68 68),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2740 u61 61),Z7494,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩⟩,⟨⟨⟨Z292,(R (R Z4860 u12 12) u76 76),Z292,Z292⟩,⟨Z1184,Z6068,Z1184,Z1184⟩,⟨(R u98 Z2177 98),Z6887,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7725,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z5051 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1606,Z6348,Z1606,Z1606⟩,⟨(R u43 Z2420 43),Z7073,(R u43 Z2420 43),(R u43 Z2420 43)⟩,Z3333⟩,⟨⟨(R Z783 u12 12),(R (R Z5690 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u43 Z1770 43),Z6532,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2644,(R Z7250 u28 28),Z2644,Z2644⟩,Z3613⟩,⟨⟨(R u29 Z1025 29),(R (R Z5836 u56 56) u120 120),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u98 Z1957 98),(R Z6779 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 Z2789 62),Z7517,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6148,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2245 43),Z6928,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3117,(R Z7759 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z652,(R (R Z5274 u56 56) u120 120),Z652,Z652⟩,⟨Z1646,Z6384,Z1646,Z1646⟩,⟨Z2499,Z7105,Z2499,Z2499⟩,Z3388⟩,⟨⟨(R u1 Z823 1),Z5725,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z6600,Z1826,Z1826⟩,⟨Z2663,Z7318,Z2663,Z2663⟩,Z3666⟩,⟨⟨Z1082,(R (R Z5860 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z6803 u68 68) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,Z7555,Z2843,Z2843⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4771 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5986 u68 68),Z1124,Z1124⟩,⟨Z2071,(R (R Z6841 u28 28) u68 68),Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4985,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1390 91),(R Z6224 u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2306,(R Z6996 u28 28),Z2306,Z2306⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7830 u111 111),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z701 u110 110),Z5613,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),Z6442,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z7140,Z2556,Z2556⟩,Z3470⟩,⟨⟨Z909,Z5770,Z909,Z909⟩,⟨Z1879,(R Z6719 u68 68),Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),Z7469,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4839 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1158 71),(R Z6028 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6872 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),(R Z7690 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 Z459 26),Z5015,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u29 Z1557 29),Z6294,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 Z2360 62),Z7057,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z736 71),Z5656,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1754 98),Z6498,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2620,(R Z7170 u111 111),Z2620,Z2620⟩,Z3550⟩,⟨⟨(R u20 Z974 20),Z5817,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1923 u69 69),(R Z6746 u68 68),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2758,Z7499,Z2758,Z2758⟩,Z3789⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4864 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u20 Z1199 20),(R Z6092 u111 111),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u43 Z2196 43),(R Z6891 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3071,(R Z7737 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u29 Z609 29),Z5237,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6356,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z7083,Z2458,Z2458⟩,Z3353⟩,⟨⟨Z794,(R (R Z5695 u56 56) u120 120),Z794,Z794⟩,⟨Z1792,(R Z6552 u28 28),Z1792,Z1792⟩,⟨Z2648,(R Z7255 u28 28),Z2648,Z2648⟩,Z3618⟩,⟨⟨(R Z1046 u5 5),Z5841,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u98 Z1969 98),(R Z6787 u68 68),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u126 Z2806 126),(R Z7524 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1368 91),Z6162,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2253,Z6942,Z2253,Z2253⟩,⟨Z3121,(R Z7764 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z657,(R (R Z5289 u56 56) u120 120),Z657,Z657⟩,⟨Z1652,Z6398,Z1652,Z1652⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7118 u28 28),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3415⟩,⟨⟨(R u65 Z845 65),Z5732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z6644 u111 111),Z1836,Z1836⟩,⟨Z2668,(R Z7357 u28 28),Z2668,Z2668⟩,Z3691⟩,⟨⟨(R Z1102 u30 30),(R (R Z5867 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z6808 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,(R Z7561 u111 111),Z2851,Z2851⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4780 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z5996 u68 68),Z1128,Z1128⟩,⟨(R Z2079 u120 120),(R (R (R Z6845 u28 28) u68 68) u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2952 121),Z7623,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4994,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1427 91),Z6236,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2318 u61 61),(R Z7035 u111 111),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3231,(R Z7840 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z705,Z5632,Z705,Z705⟩,⟨(R u65 Z1704 65),Z6452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u34 34) u58 58),Z7153,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3500⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5774,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u5 5),(R Z6732 u68 68),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2719,Z7479,Z2719,Z2719⟩,Z3757⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1167 71),Z6044,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u34 34) u58 58),(R (R Z6878 u68 68) u111 111),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u57 Z3019 57),(R (R Z7694 u28 28) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5033 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1584 91),Z6308,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2367 62),Z7062,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z748 71),Z5666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1758 98),Z6510,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2630,Z7210,Z2630,Z2630⟩,Z3568⟩,⟨⟨(R u20 Z982 20),Z5821,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,(R Z6753 u68 68),Z1928,Z1928⟩,⟨Z2767,Z7503,Z2767,Z2767⟩,Z3821⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4876 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z6118,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2206 43),Z6896,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7750 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z626,Z5246,Z626,Z626⟩,⟨Z1637,(R Z6364 u28 28),Z1637,Z1637⟩,⟨Z2467,Z7090,Z2467,Z2467⟩,Z3373⟩,⟨⟨Z804,Z5703,Z804,Z804⟩,⟨(R Z1814 u67 67),(R Z6564 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2655,(R Z7291 u111 111),Z2655,Z2655⟩,Z3644⟩,⟨⟨(R Z1072 u69 69),(R (R Z5847 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),(R Z6791 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),(R Z7529 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),Z6176,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2279,Z6957,Z2279,Z2279⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7768 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z676 u30 30),Z5301,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1656,Z6408,Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R Z7125 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3427⟩,⟨⟨(R u65 Z853 65),(R (R Z5740 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u34 34),(R Z6664 u111 111),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u20 Z2675 20),Z7393,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3708⟩,⟨⟨Z1106,(R (R Z5872 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2030,(R (R Z6815 u68 68) u111 111),Z2030,Z2030⟩,⟨Z2865,Z7566,Z2865,Z2865⟩,(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4744 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R Z5972 u68 68),Z1113,Z1113⟩,⟨(R Z2054 u56 56),(R Z6825 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2873 u120 120),Z7584,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4929,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1379 91),Z6190,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6980,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3199 126),(R Z7794 u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z684,(R (R Z5310 u56 56) u120 120),Z684,Z684⟩,⟨(R u1 Z1674 1),Z6424,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z7132 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3445⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5751 u56 56) u120 120),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1850,Z6684,Z1850,Z1850⟩,⟨(R u20 Z2686 20),(R Z7413 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4832 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z6012 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6863 u68 68),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z2957 121),Z7632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5004,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z6256 u28 28),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7044,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3255,(R Z7847 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z716 7),Z5642,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1744 98),Z6476,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u98 Z2596 98),Z7161,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3512⟩,⟨⟨(R u91 Z954 91),Z5779,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1908,(R (R Z6738 u28 28) u68 68),Z1908,Z1908⟩,⟨Z2732,(R Z7486 u111 111),Z2732,Z2732⟩,Z3763⟩⟩,⟨⟨⟨Z289,(R (R Z4855 u12 12) u76 76),Z289,Z289⟩,⟨(R u71 Z1175 71),Z6060,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2164 98),Z6884,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7716,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5044 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1597 91),Z6332,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2411,Z7068,Z2411,Z2411⟩,Z3322⟩,⟨⟨(R Z779 u12 12),Z5685,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1763 98),Z6526,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2640,Z7241,Z2640,Z2640⟩,Z3593⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5831,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u98 Z1951 98),(R Z6772 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 Z2777 62),(R Z7512 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4883 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6130 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R Z6922 u28 28),Z2242,Z2242⟩,⟨Z3114,(R Z7755 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5267,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1642,Z6378,Z1642,Z1642⟩,⟨(R Z2480 u64 64),(R Z7097 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3384⟩,⟨⟨(R Z810 u76 76),Z5710,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1823,Z6588,Z1823,Z1823⟩,⟨Z2660,Z7302,Z2660,Z2660⟩,Z3658⟩,⟨⟨Z1077,(R (R Z5854 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6799 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,(R Z7549 u111 111),Z2838,Z2838⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R Z5980 u68 68),Z1119,Z1119⟩,⟨Z2061,(R Z6835 u68 68),Z2061,Z2061⟩,⟨Z2877,(R Z7591 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4934 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1386 91),Z6208,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2294 u76 76),(R Z6989 u111 111),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3204 126),Z7825,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z692,(R (R Z5605 u56 56) u120 120),Z692,Z692⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6432,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2548 121),(R Z7136 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3454⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z5765 u56 56) u120 120),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1861,Z6712,Z1861,Z1861⟩,⟨Z2706,(R (R Z7450 u28 28) u111 111),Z2706,Z2706⟩,Z3733⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4836 u12 12) u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1146 7),(R (R Z6020 u68 68) u111 111),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6867 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7641,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z5010,Z436,Z436⟩,⟨(R (R Z1547 u90 90) u93 93),Z6276,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z7051,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3261 u111 111),Z7851,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5651 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1751 98),Z6492,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2608,Z7166,Z2608,Z2608⟩,Z3531⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5786 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1920 u69 69),(R Z6743 u68 68),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2744 u61 61),Z7496,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3780⟩⟩,⟨⟨⟨Z293,(R (R Z4861 u12 12) u76 76),Z293,Z293⟩,⟨(R u20 Z1187 20),Z6076,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2185 u110 110),Z6888,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3055 121),(R Z7727 u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5053,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1614,Z6350,Z1614,Z1614⟩,⟨Z2425,Z7077,Z2425,Z2425⟩,Z3341⟩,⟨⟨(R Z784 u12 12),Z5691,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u43 Z1773 43),(R Z6536 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2645,(R Z7251 u28 28),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z1027,Z5838,Z1027,Z1027⟩,⟨(R u98 Z1962 98),(R Z6780 u68 68),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 Z2790 62),Z7518,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨Z334,(R (R Z4887 u12 12) u76 76),Z334,Z334⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6152,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2247 43),(R Z6936 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3118,(R (R Z7760 u28 28) u111 111),Z3118,Z3118⟩⟩,⟨⟨Z653,Z5275,Z653,Z653⟩,⟨Z1649,Z6386,Z1649,Z1649⟩,⟨Z2500,Z7107,Z2500,Z2500⟩,Z3390⟩,⟨⟨(R u1 Z827 1),Z5726,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z6632,Z1827,Z1827⟩,⟨Z2664,(R Z7322 u28 28),Z2664,Z2664⟩,Z3670⟩,⟨⟨Z1088,(R (R Z5861 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z6804 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2846 u56 56),Z7557,(R Z2846 u56 56),(R Z2846 u56 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4773 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5988 u68 68),Z1125,Z1125⟩,⟨Z2074,(R (R Z6842 u28 28) u68 68),Z2074,Z2074⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7595 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4987,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),Z6226,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2308,(R (R Z6998 u28 28) u111 111),Z2308,Z2308⟩,⟨Z3211,(R Z7831 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5614 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),Z6444,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z7142 u111 111),Z2560,Z2560⟩,Z3471⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5771 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u5 5),(R Z6720 u68 68),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2716 u84 84),Z7470,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4841 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1161 71),Z6030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),(R Z6874 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7691 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5018 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1563,Z6296,Z1563,Z1563⟩,⟨(R u62 Z2362 62),(R Z7058 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z739 71),(R (R Z5660 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1755 98),Z6500,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2623,Z7202,Z2623,Z2623⟩,Z3563⟩,⟨⟨(R u20 Z976 20),Z5818,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,(R Z6747 u68 68),Z1924,Z1924⟩,⟨Z2761,Z7500,Z2761,Z2761⟩,Z3803⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1206 u56 56),Z6100,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2198 43),Z6892,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7738 u28 28) u111 111),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u29 Z615 29),Z5239,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1633,Z6358,Z1633,Z1633⟩,⟨Z2459,Z7084,Z2459,Z2459⟩,Z3355⟩,⟨⟨Z798,Z5696,Z798,Z798⟩,⟨Z1794,(R Z6554 u28 28),Z1794,Z1794⟩,⟨Z2649,Z7279,Z2649,Z2649⟩,Z3619⟩,⟨⟨Z1053,Z5842,Z1053,Z1053⟩,⟨(R Z1974 u110 110),(R Z6788 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2807 126),(R Z7526 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4897 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),Z6164,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2254,(R Z6949 u28 28),Z2254,Z2254⟩,⟨Z3123,(R Z7765 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z663,Z5292,Z663,Z663⟩,⟨Z1653,Z6400,Z1653,Z1653⟩,⟨(R (R Z2504 u110 110) u111 111),Z7121,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3422⟩,⟨⟨(R u65 Z847 65),(R (R Z5735 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z6646,Z1837,Z1837⟩,⟨Z2669,(R (R Z7359 u28 28) u111 111),Z2669,Z2669⟩,Z3694⟩,⟨⟨Z1103,Z5868,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z6811 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2862,Z7562,Z2862,Z2862⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z6002 u68 68),Z1129,Z1129⟩,⟨(R Z2080 u120 120),(R (R Z6846 u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2953 121),(R Z7624 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4995,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6240,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2319 u61 61),Z7037,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7841 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z5634,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1739 98),(R Z6456 u28 28),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z7155 u111 111),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,Z3501⟩,⟨⟨(R Z915 u90 90),Z5775,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z6733 u68 68),Z1899,Z1899⟩,⟨Z2722,(R Z7480 u111 111),Z2722,Z2722⟩,Z3758⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4847 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1169 71),Z6048,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u58 58),(R Z6879 u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),Z5034,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1585 91),(R Z6312 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2368 62),Z7063,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z754 u111 111),(R (R Z5669 u56 56) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u98 Z1759 98),Z6512,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2632,Z7211,Z2632,Z2632⟩,Z3569⟩,⟨⟨(R u20 Z983 20),Z5822,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1933,(R Z6759 u68 68),Z1933,Z1933⟩,⟨Z2769,Z7505,Z2769,Z2769⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4877 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6120,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u43 Z2207 43),Z6897,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3102,(R (R Z7751 u28 28) u111 111),Z3102,Z3102⟩⟩,⟨⟨Z629,Z5248,Z629,Z629⟩,⟨Z1638,Z6366,Z1638,Z1638⟩,⟨Z2472,Z7091,Z2472,Z2472⟩,Z3375⟩,⟨⟨(R Z805 u76 76),(R (R Z5705 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6568 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2656,Z7293,Z2656,Z2656⟩,Z3645⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z5849,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u7 Z1986 7),(R Z6793 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2821 u120 120),(R Z7530 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),Z6178,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2280,(R Z6961 u28 28),Z2280,Z2280⟩,⟨(R u62 Z3191 62),Z7777,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z679,Z5302,Z679,Z679⟩,⟨Z1657,(R Z6410 u28 28),Z1657,Z1657⟩,⟨(R u57 Z2512 57),Z7126,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3428⟩,⟨⟨(R u65 Z854 65),Z5742,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1845 98),Z6668,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u20 Z2676 20),Z7398,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3710⟩,⟨⟨Z1107,(R Z5956 u68 68),Z1107,Z1107⟩,⟨Z2041,(R Z6816 u68 68),Z2041,Z2041⟩,⟨Z2866,(R Z7568 u28 28),Z2866,Z2866⟩,(R (R Z4739 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37164 ok37164)
