import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s13796 : Store4 := (node (node (node (node (node (lf 1204357) (lf 8412634141899923931268) (lf 2089207) (lf 999907981276201030)) (node (lf 120409073885339) (lf 1008921229187940496) (lf 3506553) (lf 120409073885339)) (node (lf 162734700625958) (lf 140202833862815) (lf 8633995063081749282874) (lf 162734700625958)) (node (lf 1107989974287171734) (lf 8121032807) (lf 96767761055776) (lf 1107989974287171734))) (node (node (lf 112711552966797) (lf 57729796874309) (lf 1007675) (lf 112711552966797)) (node (lf 12819112095) (lf 14295916741) (lf 123155772080156) (lf 12819112095)) (node (lf 11068532857727317475340) (lf 15101206689) (lf 123158993305676) (lf 11068532857727317475340)) (node (lf 12953575583) (lf 131407411765419) (lf 14496956464) (lf 12953575583))) (node (node (lf 14026940557) (lf 129207314768067) (lf 3440941) (lf 14026940557)) (node (lf 123708011454609) (lf 136354476007624) (lf 1409068) (lf 123708011454609)) (node (lf 16040452263) (lf 107598678076773038304280612) (lf 139653010145376) (lf 16040452263)) (node (lf 106115691323553) (lf 140203773485231) (lf 14497218640) (lf 106115691323553))) (node (node (lf 5704491029) (lf 16040730831) (lf 3391835) (lf 5704491029)) (node (lf 6778363941) (lf 1794205) (lf 1638472) (lf 6778363941)) (node (lf 12550824083) (lf 135805324288199) (lf 96766955749396) (lf 12550824083)) (node (lf 46734412161093) (lf 1859795) (lf 972865490374623252) (lf 46734412161093)))) (node (node (node (lf 1597587) (lf 6912811079) (lf 1693419988264583272) (lf 130856380727406)) (node (lf 981886983952629915) (lf 745555) (lf 3416479) (lf 981886983952629915)) (node (lf 102815948431523) (lf 1144037465621381278) (lf 9371999934020294885434) (lf 102815948431523)) (node (lf 11585104751532957843482) (lf 136904835916005) (lf 91270471270436) (lf 11585104751532957843482))) (node (node (lf 918828892453707908) (lf 119311039013063) (lf 14093884496544902529118) (lf 918828892453707908)) (node (lf 14966579355) (lf 14564368533) (lf 8633913981795782049820) (lf 14966579355)) (node (lf 792728653582860428) (lf 6913040483) (lf 9371999943915899535436) (lf 792728653582860428)) (node (lf 12819325087) (lf 7315742821) (lf 13557497930) (lf 12819325087))) (node (node (lf 936845490254913676) (lf 44535388921869) (lf 3440961) (lf 936845490254913676)) (node (lf 1008911880453062800) (lf 12765696389844703002698) (lf 112161729380396) (lf 1008911880453062800)) (node (lf 4362477613) (lf 128108474179749) (lf 9396248588) (lf 4362477613)) (node (lf 106115624206496) (lf 1144045712696983726) (lf 972858892767887372) (lf 106115624206496))) (node (node (lf 116558232961156) (lf 14966972615) (lf 3490145) (lf 116558232961156)) (node (lf 125355869642914) (lf 1745101) (lf 123159932829786) (lf 125355869642914)) (node (lf 12819308711) (lf 131407143526567) (lf 114359142055956) (lf 12819308711)) (node (lf 117111478853827) (lf 991349) (lf 972865490777276442) (lf 117111478853827)))) (node (node (node (lf 11074117765) (lf 113263121064130) (lf 136904835801273) (lf 11074117765)) (node (lf 18143888236557) (lf 14698569923) (lf 3539325) (lf 18143888236557)) (node (lf 837765199746654370) (lf 193520556703776) (lf 123158187999296) (lf 837765199746654370)) (node (lf 104466155454618) (lf 128108541542600) (lf 127554355527716) (lf 104466155454618))) (node (node (lf 1695889) (lf 128107668971721) (lf 140204243271870) (lf 1695889)) (node (lf 1318945) (lf 1540295950055653398) (lf 116558702215196) (lf 1318945)) (node (lf 11879702699) (lf 15369789635) (lf 128657088397396) (lf 11879702699)) (node (lf 17114325167) (lf 7315693613) (lf 15570763880) (lf 17114325167))) (node (node (lf 14161191059) (lf 13758980293) (lf 3342667) (lf 14161191059)) (node (lf 15235063971) (lf 14967070923) (lf 125355869110316) (lf 15235063971)) (node (lf 105564995961004) (lf 125909249589412) (lf 14497022075) (lf 105564995961004)) (node (lf 13624713411) (lf 1007735) (lf 909828289194442764) (lf 13624713411))) (node (node (lf 10604437650) (lf 53331750395977) (lf 3457381) (lf 10604437650)) (node (lf 1368103) (lf 1826911) (lf 1835104) (lf 1368103)) (node (lf 16577405079) (lf 131407143297191) (lf 96767089967126) (lf 16577405079)) (node (lf 125907840344261) (lf 8121147495) (lf 7674755349754201849888) (lf 125907840344261)))) (node (node (node (lf 13221798021) (lf 1646665) (lf 136904768684216) (lf 13221798021)) (node (lf 10805813389) (lf 1531287650685304852) (lf 3539327) (lf 10805813389)) (node (lf 1053944579064422562) (lf 123710025179297) (lf 126457259802696) (lf 1053944579064422562)) (node (lf 69823350956091) (lf 61030211084363) (lf 14496874534) (lf 69823350956091))) (node (node (lf 113261375897744) (lf 1044953874766045380) (lf 3326223) (lf 113261375897744)) (node (lf 6510092321) (lf 1117015867454554312) (lf 9371972895929856196636) (lf 6510092321)) (node (lf 11745452199) (lf 15504007331) (lf 9371999951612480929882) (lf 11745452199)) (node (lf 175926223028256) (lf 140203773485287) (lf 127556503011396) (lf 175926223028256))) (node (node (lf 12013756563) (lf 936861435992506508) (lf 3490133) (lf 12013756563)) (node (lf 12013887651) (lf 122610245066907) (lf 119859250413626) (lf 12013887651)) (node (lf 1532083) (lf 128108608643239) (lf 84672327663636) (lf 1532083)) (node (lf 14161600707) (lf 1007699) (lf 6051252713483388846100) (lf 14161600707))) (node (node (lf 50031738724379) (lf 8265082710607389065360) (lf 3408249) (lf 50031738724379)) (node (lf 3288653861) (lf 8523620447) (lf 1917034) (lf 3288653861)) (node (lf 855785096216887446) (lf 9076843046387410583718) (lf 87971265249306) (lf 855785096216887446)) (node (lf 125908377247941) (lf 17114800375) (lf 1044953872215113770) (lf 125908377247941))))) (node (node (node (node (lf 1335429) (lf 8412670170696942895236) (lf 2023655) (lf 1071965575314260038)) (node (lf 120409073868947) (lf 1728595) (lf 3539321) (lf 120409073868947)) (node (lf 1400875) (lf 1144037465621479630) (lf 112162668904506) (lf 1400875)) (node (lf 1107989973884518550) (lf 8121032805) (lf 12349341728) (lf 1107989973884518550))) (node (node (lf 774704907479523460) (lf 114912455614661) (lf 1007725) (lf 774704907479523460)) (node (lf 14966595743) (lf 14295916693) (lf 1277980) (lf 14966595743)) (node (lf 97318390292645) (lf 123709622460577) (lf 125358016593996) (lf 97318390292645)) (node (lf 17114341567) (lf 130857656139978) (lf 127555160834096) (lf 17114341567))) (node (node (lf 11879587985) (lf 981897982156300482) (lf 3391803) (lf 11879587985)) (node (lf 1008894837821505680) (lf 1117015867454554312) (lf 8633913990591875072044) (lf 1008894837821505680)) (node (lf 16040583343) (lf 128108474425541) (lf 128658162139236) (lf 16040583343)) (node (lf 106115288670369) (lf 140203773452495) (lf 127557308317776) (lf 106115288670369))) (node (node (lf 85771907383428) (lf 13893198023) (lf 3440987) (lf 85771907383428)) (node (lf 125905692565667) (lf 1843413) (lf 1671244) (lf 125905692565667)) (node (lf 12819308723) (lf 135805324288167) (lf 12349243412) (lf 12819308723)) (node (lf 55530505183301) (lf 1859763) (lf 118759605043220) (lf 55530505183301)))) (node (node (node (lf 1597603) (lf 127007083520195) (lf 206716307161204) (lf 1597603)) (node (lf 981886983818403986) (lf 14698586323) (lf 3441021) (lf 981886983818403986)) (node (lf 129204227498147) (lf 1843297) (lf 112163071557696) (lf 129204227498147)) (node (lf 105015911276715) (lf 128108608659657) (lf 96768029491236) (lf 105015911276715))) (node (node (lf 1216014783430770704) (lf 128107132035271) (lf 14093884496544902398014) (lf 1216014783430770704)) (node (lf 12819095703) (lf 119311307415701) (lf 8412580074508629049372) (lf 12819095703)) (node (lf 96768634470540) (lf 7181475939) (lf 139651667968076) (lf 96768634470540)) (node (lf 17114325179) (lf 7315742797) (lf 13960151120) (lf 17114325179))) (node (node (lf 10134659219) (lf 59928820162629) (lf 3506497) (lf 10134659219)) (node (lf 11208532131) (lf 12765696389844703002650) (lf 116559775957036) (lf 11208532131)) (node (lf 106114751783085) (lf 127558718603460) (lf 1769595) (lf 106114751783085)) (node (lf 106115221553312) (lf 1076488969238724782) (lf 972862191302819852) (lf 106115221553312))) (node (node (lf 954848892909928580) (lf 16040714439) (lf 3514795) (lf 954848892909928580)) (node (lf 125355399856260) (lf 1745053) (lf 128657491050586) (lf 125355399856260)) (node (lf 12819308695) (lf 127008828350631) (lf 14496727060) (lf 12819308695)) (node (lf 125907571876035) (lf 958565) (lf 118759605092378) (lf 125907571876035)))) (node (node (node (lf 13221601413) (lf 126457260597442) (lf 136905708339416) (lf 13221601413)) (node (lf 15944730714125) (lf 14698569875) (lf 3359103) (lf 15944730714125)) (node (lf 1053937981860438178) (lf 15101321433) (lf 126456722931776) (lf 1053937981860438178)) (node (lf 102816283967642) (lf 136355080093896) (lf 130852890460196) (lf 102816283967642))) (node (node (lf 1433759) (lf 972891882211819716) (lf 140204243140798) (lf 1433759)) (node (lf 4362346525) (lf 136904298930389) (lf 9371900838335818137628) (lf 4362346525)) (node (lf 11879702695) (lf 15369789603) (lf 9371999948313946046548) (lf 11879702695)) (node (lf 17114325151) (lf 7315497005) (lf 108864805060676) (lf 17114325151))) (node (node (lf 10403111059) (lf 112713566560397) (lf 3375445) (lf 10403111059)) (node (lf 11476983971) (lf 14698569931) (lf 128654404042796) (lf 11476983971)) (node (lf 97318457409680) (lf 127558718357668) (lf 81373255860236) (lf 97318457409680)) (node (lf 14161584323) (lf 974947) (lf 118759604977676) (lf 14161584323))) (node (node (lf 2214780949) (lf 123709085573321) (lf 3506533) (lf 2214780949)) (node (lf 11745419427) (lf 6510338139) (lf 139653010145376) (lf 11745419427)) (node (lf 12819259559) (lf 135805189808295) (lf 12349259798) (lf 12819259559)) (node (lf 125908377215173) (lf 991351) (lf 8191291205416773091360) (lf 125908377215173)))) (node (node (node (lf 42334217805837) (lf 44535120453701) (lf 1040507) (lf 42334217805837)) (node (lf 10537312397) (lf 12544308434414017740820) (lf 94568469331996) (lf 10537312397)) (node (lf 1417261) (lf 123710025113761) (lf 139651399532616) (lf 1417261)) (node (lf 12953575611) (lf 59930564976683) (lf 127554489745446) (lf 12953575611))) (node (node (lf 5436219409) (lf 1663051) (lf 3424537) (lf 5436219409)) (node (lf 53330676293649) (lf 123159866671304) (lf 9371999917527620468764) (lf 53330676293649)) (node (lf 12819226795) (lf 8634112179769926238370) (lf 139652607492186) (lf 12819226795)) (node (lf 175926222913568) (lf 131407411994831) (lf 114362497499206) (lf 175926222913568))) (node (node (lf 14161240211) (lf 5436465227) (lf 3359063) (lf 14161240211)) (node (lf 15235113123) (lf 1843419) (lf 128655343566906) (lf 15235113123)) (node (lf 1466531) (lf 135805726957799) (lf 87970862596116) (lf 1466531)) (node (lf 15235342531) (lf 2023651) (lf 6125039689778361270292) (lf 15235342531))) (node (node (lf 50031738740763) (lf 941365585509941392) (lf 3424633) (lf 50031738740763)) (node (lf 7046750245) (lf 8523604059) (lf 2031736) (lf 7046750245)) (node (lf 1107989974287270054) (lf 9076870067985174806694) (lf 12349292570) (lf 1107989974287270054)) (node (lf 125908377182341) (lf 16712130791) (lf 1044953872617766960) (lf 125908377182341))))) (node (node (node (node (lf 1597573) (lf 8412670172895966150788) (lf 2039929) (lf 1071967774337515594)) (node (lf 837756402579759250) (lf 696403) (lf 3375485) (lf 837756402579759250)) (node (lf 102816082665643) (lf 1008928926708908190) (lf 8634031091878768312378) (lf 102816082665643)) (node (lf 16711688377) (lf 7047258185) (lf 14496825376) (lf 16711688377))) (node (node (lf 918820095555379332) (lf 119310502125765) (lf 208915397509228) (lf 918820095555379332)) (node (lf 10671579287) (lf 117112149942421) (lf 139648446742556) (lf 10671579287)) (node (lf 97318390292621) (lf 1013431976446263456) (lf 126457528238156) (lf 97318390292621)) (node (lf 140200686117039) (lf 130857656139946) (lf 13154844740) (lf 140200686117039))) (node (node (lf 14027071633) (lf 44535388921925) (lf 3350935) (lf 14027071633)) (node (lf 1008911880453079196) (lf 1794139) (lf 8265006130714777223212) (lf 1008911880453079196)) (node (lf 1450033) (lf 128108474425509) (lf 128658296356966) (lf 1450033)) (node (lf 106115624272048) (lf 140203773452463) (lf 15571026024) (lf 106115624272048))) (node (node (lf 954848892909928580) (lf 14966972619) (lf 3408225) (lf 954848892909928580)) (node (lf 125905692565637) (lf 1843405) (lf 125358553464916) (lf 125905692565637)) (node (lf 12416606375) (lf 128108608413863) (lf 107762072190996) (lf 12416606375)) (node (lf 55531042054213) (lf 1728691) (lf 1044953870738718740) (lf 55531042054213)))) (node (node (node (lf 106663500726404) (lf 127007486189767) (lf 206716307144808) (lf 106663500726404)) (node (lf 981886983952621714) (lf 14295916739) (lf 3473789) (lf 981886983952621714)) (node (lf 129205167038635) (lf 193520556818512) (lf 116561118134336) (lf 129205167038635)) (node (lf 102816351084699) (lf 136904835915977) (lf 12349374500) (lf 102816351084699))) (node (node (lf 1302673) (lf 119311039013061) (lf 140203773386943) (lf 1302673)) (node (lf 14966579351) (lf 14295802005) (lf 8486367050803601473564) (lf 14966579351)) (node (lf 95119165653132) (lf 15504023779) (lf 119860995244116) (lf 95119165653132)) (node (lf 140200551866543) (lf 7315742765) (lf 1769656) (lf 140200551866543))) (node (node (lf 10403094675) (lf 44535388872717) (lf 3522881) (lf 10403094675)) (node (lf 11476967587) (lf 12765696388194831515674) (lf 119858310889516) (lf 11476967587)) (node (lf 106114751766673) (lf 127558718603428) (lf 1044912087619141644) (lf 106114751766673)) (node (lf 5033730115) (lf 1144045712696787118) (lf 972865489837752332) (lf 5033730115))) (node (node (lf 116558702747780) (lf 16040845519) (lf 3391845) (lf 116558702747780)) (node (lf 1026915284114751620) (lf 1679517) (lf 1785946) (lf 1026915284114751620)) (node (lf 12416508055) (lf 135805726941383) (lf 127553281785876) (lf 12416508055)) (node (lf 125907840311491) (lf 958549) (lf 891813892027105312) (lf 125907840311491)))) (node (node (node (lf 11074183301) (lf 126457663258823) (lf 136905708339384) (lf 11074183301)) (node (lf 18143888187405) (lf 981901281160872082) (lf 3383707) (lf 18143888187405)) (node (lf 1053944579064430763) (lf 15101321425) (lf 112163608428616) (lf 1053944579064430763)) (node (lf 1564735) (lf 136355080077512) (lf 96768163708966) (lf 1564735))) (node (node (lf 1695903) (lf 1044949476249747652) (lf 3449251) (lf 1695903)) (node (lf 6509830173) (lf 136903762026697) (lf 8412724189696705167388) (lf 6509830173)) (node (lf 12819243183) (lf 15772475619) (lf 139652204838996) (lf 12819243183)) (node (lf 35738356162593) (lf 1957999) (lf 114362363281476) (lf 35738356162593))) (node (node (lf 12013723795) (lf 14027432133) (lf 3391829) (lf 12013723795)) (node (lf 12013854883) (lf 14698569883) (lf 139649520484396) (lf 12013854883)) (node (lf 105564995960976) (lf 131407277777123) (lf 84671790792716) (lf 105564995960976)) (node (lf 15235326147) (lf 974931) (lf 1044953870201847820) (lf 15235326147))) (node (node (lf 18790744084) (lf 123709085524113) (lf 3482023) (lf 18790744084)) (node (lf 15503515811) (lf 53332690034767) (lf 1867876) (lf 15503515811)) (node (lf 12819259543) (lf 9076870068535266394310) (lf 14496743446) (lf 12819259543)) (node (lf 117111478853765) (lf 1040503) (lf 8560289137286418513952) (lf 117111478853765)))) (node (node (node (lf 95118293082253) (lf 57729259987013) (lf 1007723) (lf 95118293082253)) (node (lf 720662262378037388) (lf 14564368595) (lf 7084324429206577840156) (lf 720662262378037388)) (node (lf 24741897609229) (lf 15101272273) (lf 116561923440716) (lf 24741897609229)) (node (lf 140200686117051) (lf 131407411962059) (lf 130853024677926) (lf 140200686117051))) (node (node (lf 10805715085) (lf 58829979623499) (lf 3490073) (lf 10805715085)) (node (lf 123708011454623) (lf 136354476007636) (lf 112161729380396) (lf 123708011454623)) (node (lf 16040452267) (lf 1876069) (lf 126458870415456) (lf 16040452267)) (node (lf 106115691389105) (lf 131407411994799) (lf 14497136710) (lf 106115691389105))) (node (node (lf 7748434236364146507923) (lf 14027448519) (lf 3490135) (lf 7748434236364146507923)) (node (lf 8338730055520019054755) (lf 1794261) (lf 1523770) (lf 8338730055520019054755)) (node (lf 1466515) (lf 131407277777095) (lf 90169885884436) (lf 1466515)) (node (lf 14161633475) (lf 2023635) (lf 6493974571253223391252) (lf 14161633475))) (node (node (lf 102815008792731) (lf 1008921229322190992) (lf 3449251) (lf 102815008792731)) (node (lf 7046832167) (lf 140202833862875) (lf 2080894) (lf 7046832167)) (node (lf 1107989974287270038) (lf 1908841) (lf 90170691190816) (lf 1107989974287270038)) (node (lf 8412670172896167502018) (lf 2040055) (lf 118760007991358) (lf 8412670172896167502018))))) (node (node (node (node (lf 1335443) (lf 8412670172896167501956) (lf 1693419988264583272) (lf 122060287705182)) (node (lf 981871590655615122) (lf 6107603027) (lf 3391869) (lf 981871590655615122)) (node (lf 129204361732267) (lf 1144037465621479582) (lf 8634058113476532584506) (lf 129204361732267)) (node (lf 16644571321) (lf 8121032777) (lf 127554087092256) (lf 16644571321))) (node (node (lf 918828892453732493) (lf 128106595147973) (lf 69826438225983) (lf 918828892453732493)) (node (lf 12819095707) (lf 14564368581) (lf 8412553052910864777244) (lf 12819095707)) (node (lf 96768634470564) (lf 1859683) (lf 128656551526476) (lf 96768634470564)) (node (lf 140200686117023) (lf 129207784521898) (lf 13289062470) (lf 140200686117023))) (node (node (lf 14027202705) (lf 59928820162635) (lf 3408193) (lf 14027202705)) (node (lf 1008911880453079184) (lf 52232909840411) (lf 109962706092076) (lf 1008911880453079184)) (node (lf 4362477615) (lf 125909316706469) (lf 9372063008604333998182) (lf 4362477615)) (node (lf 106115624272032) (lf 1144045712696983758) (lf 130857453863016) (lf 106115624272032))) (node (node (lf 116558702747794) (lf 16040714443) (lf 3440993) (lf 116558702747794)) (node (lf 94569074278532) (lf 1843357) (lf 1736788) (lf 94569074278532)) (node (lf 12416606359) (lf 131407143526599) (lf 108861583835156) (lf 12416606359)) (node (lf 55531042086981) (lf 135255098540210) (lf 7674566195271317061658) (lf 55531042086981)))) (node (node (node (lf 10000375941) (lf 127007486173379) (lf 136905775456441) (lf 10000375941)) (node (lf 18143888236565) (lf 14295916691) (lf 3506557) (lf 18143888236565)) (node (lf 129205167022243) (lf 193520556818464) (lf 8412724209487914467392) (lf 129205167022243)) (node (lf 104466155454634) (lf 136904835899593) (lf 14496858148) (lf 104466155454634))) (node (node (lf 1433745) (lf 128107668906181) (lf 140204243271902) (lf 1433745)) (node (lf 14966841503) (lf 972894631594852500) (lf 105563585773596) (lf 14966841503)) (node (lf 96768634421388) (lf 15772459235) (lf 125358553464916) (lf 96768634421388)) (node (lf 140200551866527) (lf 7315693645) (lf 14899675230) (lf 140200551866527))) (node (node (lf 12013707411) (lf 114912724082885) (lf 3547567) (lf 12013707411)) (node (lf 12013838499) (lf 14967070931) (lf 123156845821996) (lf 12013838499)) (node (lf 864788446912544912) (lf 1044961022799544484) (lf 101166881923120) (lf 864788446912544912)) (node (lf 13356277955) (lf 1144045712428351662) (lf 882806691430170636) (lf 13356277955))) (node (node (lf 10671546515) (lf 1712209) (lf 3424613) (lf 10671546515)) (node (lf 125355869642884) (lf 1008926177527169180) (lf 139652607492186) (lf 125355869642884)) (node (lf 16577405095) (lf 135805726941351) (lf 91269531746326) (lf 16577405095)) (node (lf 125908377182403) (lf 8523817079) (lf 8191237162221244547104) (lf 125908377182403)))) (node (node (node (lf 13221666949) (lf 126457663250626) (lf 136905708208312) (lf 13221666949)) (node (lf 10805813403) (lf 1531287650685304900) (lf 3506559) (lf 10805813403)) (node (lf 1053944578930204834) (lf 15101321377) (lf 116561655005256) (lf 1053944578930204834)) (node (lf 35738356244527) (lf 1925227) (lf 12349390886) (lf 35738356244527))) (node (node (lf 1695919) (lf 1044953874766045382) (lf 3514795) (lf 1695919)) (node (lf 53330676293661) (lf 136904298930377) (lf 8486511165991677591580) (lf 53330676293661)) (node (lf 16040468655) (lf 15504007363) (lf 128657491050586) (lf 16040468655)) (node (lf 175926223028272) (lf 69826438324327) (lf 14497120324) (lf 175926223028272))) (node (node (lf 14161207443) (lf 14027432077) (lf 3424597) (lf 14161207443)) (node (lf 15235080355) (lf 122610245066955) (lf 116560715481146) (lf 15235080355)) (node (lf 105564995944592) (lf 128108608643271) (lf 87970325725196) (lf 105564995944592)) (node (lf 13624729795) (lf 1007715) (lf 972862191839690772) (lf 13624729795))) (node (node (lf 1269787) (lf 1008921229322191048) (lf 3375481) (lf 1269787)) (node (lf 126455515504802) (lf 69825498701915) (lf 1884262) (lf 126455515504802)) (node (lf 12819161239) (lf 9076870068535266394278) (lf 127553416003606) (lf 12819161239)) (node (lf 125907571875973) (lf 974951) (lf 1044953871812460580) (lf 125907571875973)))) (node (node (node (lf 95118293049477) (lf 57729796874311) (lf 1007707) (lf 95118293049477)) (node (lf 10805829787) (lf 119311307530437) (lf 8264916049926136627228) (lf 10805829787)) (node (lf 26941055082509) (lf 15101272225) (lf 119860458373196) (lf 26941055082509)) (node (lf 12953575599) (lf 131407411962027) (lf 12349472816) (lf 12953575599))) (node (node (lf 11879456909) (lf 12175328513094859710530) (lf 3457321) (lf 11879456909)) (node (lf 106113677893777) (lf 136354006204616) (lf 116559775957036) (lf 106113677893777)) (node (lf 12819226791) (lf 107598678076773038304280644) (lf 128657893703776) (lf 12819226791)) (node (lf 106115691389089) (lf 140203773485263) (lf 127556637229126) (lf 106115691389089))) (node (node (lf 1220629) (lf 14966989007) (lf 3359067) (lf 1220629)) (node (lf 1351717) (lf 1794253) (lf 1572928) (lf 1351717)) (node (lf 12550824099) (lf 131407277777063) (lf 91269397528596) (lf 12550824099)) (node (lf 1613893) (lf 2023603) (lf 828750302298767380) (lf 1613893))) (node (node (lf 102814874558611) (lf 1008921229322158224) (lf 3473785) (lf 102814874558611)) (node (lf 7046832165) (lf 140202833862863) (lf 109963645616186) (lf 7046832165)) (node (lf 1107986675349635222) (lf 7047274597) (lf 91270202834976) (lf 1107986675349635222)) (node (lf 7822338331541218279556) (lf 17114783975) (lf 909834889216999492) (lf 7822338331541218279556))))))
set_option maxRecDepth 524288 in
private def p13796 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x183231bc39f0c6d185e09c86168c6b09b409e8038886f10dc30746118566105a24bc1a30de10dfe1bf80e10762125a2f4c007000203aa2e6c32f06990e86133813d07420f2a2a3c01500d5025604a85cd0bd10fde1fb83f307ea151a2e5c403065a0dd22bbc5870aee01cc2b645c380b61bba214c3ef0c2210a21e4c0d30c69095612a8276878f0f1c01b83c88b7f04340934023824a004c01145bb850e0a5a21ac435081916e614a83e6812b025404785ca8b670f741f281828b4b169c2d2821b0b55087610e85b30b7608842df421d843a16e410d85c2843b087c10e470d865a0d2a385c2e504fd1c2621b840c8c5318a42e245b587f2104a2d1c2e7010d087610e85b48b370cb41a645798b46166a2acc3950726155e19683508aab10dc318455387de10a2049c0930ab6154c0488558812715542ab80930af1155604a808f0aa91b4e22a86d28e0f0fe420a470587fa061420a45a181f216822b9c0730ae51c0e1fe84148933113424c45a381f2168a380c57f01fa160237fc2dd06091bf619683788df705640c846f9814a01c237bc00500160a3c15746f5806a00c4063425384a61bce0e882428de3100421846ef85b2023232bc65708191bb603881828dd70ffc217432b86560cfa374c401034610ca371c32d0dc51b9e17b82c88dcb07ac0fb800c8ceb000433a4029802600a214cc44f07b20a62371c38b06951236246830e8dc308f430546df850e0a62245c35507cd11c62458471067d1b7617b82ca8db710dc14c45eb8d7a0a5a2e6c0930b99174e2f185eb0126174a36cc13901a603da36bc1330c99036606c80db07cd1b5617984610da7119418746d1805a09f2367c04704f9053e02181c3029d1b3602180a300711b2e13582148d9304c409186c7819a0442362c01500d11236234848c8d8700641a480ea8d8300640064337866e055e20183e682a3055c01781508d7f066c0ac818e87070e0c27a449786520d02103c285053101b617c8263061e11a424b406780da000403341fd83fa001410346bd88b2123235dc3e1069a0d2c00c81d303fd1ae608681928d6f0cbc1d146b583e60d2a22bc28708c6115c14c46b387de18f2358c3330662003232bc65703711abe0ca81b88d5b04341d24425884a0f4431e46ab821a063a354c6550c791a9e14486a588c61a8e23d863c8d430a1c166469f807a00e234ec00101cd1a6e00980248d3300540754697866a0e8a34ac2db05ca021c00080248d27029402980848c1b0b64306436d858a0c121b3c36706da0f9a348c21704691a3e200842e83b7059c0b881d983b607641f34257801e095a346c135037a1a22345c1d503fd1a2602381548d0f0cbc1a5468580e20024108442d84da10b2341c269042d1a0613482148cff0cbc1d3467d84d20842216c42d092119ee1ae821684af010404d8257004918ae0e782108c4f002c100449182860f3a247c62101d912262268424890f11340dc41d583aa074c1f3404b809601c20c0c411072505e60bc83df030111f6175862a88eb0054313446f802a039a164c41f05910a6e1f6829a85330fb414c4429883610a2166c41f05990b2e20f82ca831310840c4440d87d2103214bc3ed052d0cfe1f5833e86830fac1a0443b88fa10ea235c47d08dd113e2448486889b113c226446988d611a222cc46b08b111c623a8470884b1244212448d891e1092243c4870849122e24684248857122c2124289883e0a22131c41b0855075e0eb826288a30c640518308888b11142284679825a19de01f81548ceb0024102466b806a19aa339c131007119c602180c28cdf00c401b8152887300c40aa43cd82860f32015c439005519b6016803302a519ae01983cc8cd300dc13f4667815a01c2332c0cd0255198e06680e68cc306f40c1465f82d20722144c28905e60b2a32dc0330cb5194e1f486528cbb05240dd41b7833206da221c4890885196e01681548cb3010c0aa465788f61122204c4090cab109423c8489090d10fe23a843e88170fa4143840a886f10dc22c428185020c3a329c3ef08111186244846088f711f423d445d88ba11ac24b445589121152215c3f505f210aa328c03107990c8e0228323018d03be09d811481d303a400180ee8c9f014c046464d819603da308c611080d192e0e782128c93001400580e6890b121421240d581aa035c1f34647871a104a205c29908b2102c21bc4370901191605a830e886b11ec21a8449036d190e1fe8185082d112e22581b88c83115424484648c7f106c215463d87d2102a22bc47d08ad18ee1fc8430892b01140e5443d886e10f222fc49508bd116e24a845a8c73001c004833a8c6f036c09e81128c6b04e40894633880e119e186828188f611f4233427784ee00c4140463187da0a1414b462f800200240ff462d833a0642315c2e3018a030c05081c4860f075c18346298b82087c2de462780c6001c0754625805a00c4182436186ae0d841f34623884a11bc23e848a8c43033c06883e684c7098c108461f88260fec10b461d80a20a52064c0a306090316064802d0189186e1fc8416860f098c1214303860e00d41814619827a045230bc0d3022118561f48409068211e4236c48908d9184e20f823d0599184623b8493892a124a307c3e907e6102a306c05b010d0a3e146828f0019182e20f82f305120b22203c3e9080d) (ReplayFast.packedGroup 6 0x198e09b803902aa09b4374417182ba015c0b8423f81b204620e6c25b039a08fa02ac0550cc51af60ea86c089170bac15d435b86b6122a10dc5b704361702283c41d0a0d12fe17680668937126c03084be8a0f107c210850686e309ac3c783710016085a2cac0190409164e00b806a8b1709ac10b456f8db21b5c09642518ed216c207ec2510b1215dc2b880fd00e615ba2c4c7010b0d15e603084a481f703ec2c942d18afa03ec2bf42518ac215b407e855e81ff15e407f82510b1603fe2bc80ff01f61652128c0fd0b11088e12882d10f4503b6101800b01d90256111834a81230254048462d840e0fb435e437587f6104a0c9c3ff066a0dd2041c00d010618b20b0c32f001204340b086ad0cfe064c133808304851c660fd87188b7f04342df87b3825a1ec601f80248ce3020439b46378806060a306c6e90d9a125a04fc09f0ce106360c6860d0c6d1ebe0d980708c4f05ec0bf80ab0ee201c21bac3b906e9000e00186268d9b09b436647ad87721ce23d5c26d04ca1a5a2c8c3ff07720dda2bcc5790b21154e17b85528c670fcc179863288bb0a141fa826305f211722d1c2db0b4517861e383cb04da10ca2ebc13d0231069e0d384328b930fb422740918b92175c04885e082df03dc0b780d48f531dbc03147a78c421a623d2c0d902211e8e13286f2810f0b1404346738ce61afa2b8c5710ac112de1a380ec895b12dc05c84ac8f430cb41c4834c830308bc0c040ed803203b23cfc0f501cd074600c81d08f3b0adc209479b8aaa1aca3ccc32f07491e5e24c81b8807700ec0dd479584760e8a3c9c3e307b605fa36dc6db080d1e460f986e28f1f0dc42cb4509883614223c6c14d029600e2032c0170c5e01920a1c3f9085e050c38a478b8c5e01a21e2c3ff078a10c2366c1370d99069e0d381a500711e2605b830e8f0f04bc096814b02311c6e00e871a8f0b004c00b809c8ca300bc3284783874a185c1bd47818eea054a3bfc3dd07be0172198c33103de0d2a3bec353069a0cc40ff457180e615c21b7c36f07cd1dee19980e30699036e06d8118809b01343624779801a01fc316417182e20f9a2b9c5830ae6158a284c421083a14223bbc13102291dd609881370749167e197834d0b3e1a9e00c834a819f0f8c06786a68e2f029c046469d800e1a720e8c1d1001918261f487168aeb15ac2ba80730b09181e09d811883bb077412145fd827e03da0dcc1990371109e2fe8607084e18223b9c4030b1b09e41f3452b8a5616323b8c17f0cc7015c1f3459f865e0e9c331834c84f3056c13c452b8a56167a13cc15d0019097e12f82788b2f050407b452b81f2165a034c01700d1146e28d82710a551dbe027805107cd1db60ae817a8ed31da42cf429987da0a623b5c2b90b591da607e8596866f0b84197810d074a0e9c13382ed0486077419b474d89c6124613884e0866f04340ac873b066e12440c746af88060dda299c41b083a14ca2a1c3fb056e191a22fc2e708bd06be0d7807d032106b60d6874d031d14561f48710891f02040c8445d88ba0ac2246c2dd09d9116600c848e83cb079c0f28514876f1c541958304875b0edc2a043a98a860eb41d484d0865718ec136871485370a6c22c832a888f113c22380b9091a0bc435787148ecf0bcc187476583b2085a370c00f00d11a9e1a5801901cd117e170845e89d70e3c2da445f85da117a242c3f30d4d117e17584f109ce0fb427584bd090a117c370471387d21c4a3b1c0b909191d5e00187568ec31b941a5475f82d2063a3aec00700160a52184c03106110a66186846508aa0a623adc41d089d0336066811289a70cb41a742cd8592134c166446788ce18f23acc003001607fa0abc32d02ad1c7e11e871e8a73107429c46dd850e1b723abc00700d11d5613282670e71134e03b84d289d7107c20e84ea8ea70be417984ee8dc3138c27686e109f11d461c384e08e9f0e0427b465587d21952316c15f0321134e17884d282bf057c0b0800c89a718b4269442589061092089c13102251d3609e84308e9700dc1824637831e18dc1f344d3833a10ca25ec4bd09a5131e13884c6817f02fc0e446ed83360564376474985f6154a3a3c37906ee1d1613582108e87188407345398836107c29c474182b206ac0c8473b82b206ac0c74645883e1cea293c2f90c89134e29383b309a5150e2a183b109a50ce6201833907cd1cf61f083dd0e791aa61f486a88e7f09c4186473d81ea0dea204c3e908110a06140863c8e5705641fe83e688d71cac203444988d6112239dc2870bd510ee224843b00e917ae1f685ea8e730fe421744bd875a0eac25e473782b2066c0c8473580820092316c3df0c591cce0d58731880210ca369c2f90da6081a397c159066d1cb617c848c8c47063c05380868683188c1a0472b88f211843054729816a12aa2acc55906a511ce004800500d1116622c847281b7036c066834c8e3f0fbc352871e8e4f07c43714725814a014c043470d87121c32391c4110b050ede1db853c8e430edc27b471f850e1b9a205c06108151c7600280ea8e370534097471981ca0d4238bc41b089e11e4329413981a604e408c471587f210ca389c41b07de1aa232ac65508191c461f986a889b7108420e84da8e1f13d41d484f88df30f8c0c8469585ce1a52011c03f00451bbe02986f88b8702a42e1460d8152)) (q (ReplayFast.packedGroup 6 0x95404a8401070610141be832d01920bfc3e4830108660bf42188039077205ec1a581df03da0b9411b81870ed209fa11bc78d018207220f6c69d0c920a543b9417b87060cb4283825481930e0c1968255012a1004202837d0c3a03241a581ed030e05ec3bd823702ae1af4256c05702f908de1c1837d07be1d420bdc0e7019e03d40bd41ed86fa0cb41a584010fa21ba424b81ed0ef6098c25687e307be05c431b8371046d12b63458165095907b634e80e7019e03d43e540c9857a0cb4200837d0e4e0d2c25681ed01ea1dcc13c800d0416125402b87a3030e1f4437480c90ae918761c1832d0a0f0df435343d58ec213e213fc50709f21d8413f425584aa1d3a13fc3d509cd08de15e827f046d12b619686fd039e1d1a243c0ad03051096243842487030e04256459f880209242188141030515161c085128a4b0e041d5c54507561492116c1ef0459146627184f9047a13b204ac09505c61d3c1c1832d06fa0d2c0ef84e70f3613f224ac05100d10e1e1be80cb070e125407b4095812a1d3a24ac03705221a421e6c37d06a50e1e00480050fc50dde017869a826703dc0998126852300bc01b827c841b0e1c1c08518812b0e0c3a8879107060cb404a8751092a07dc0f58279080a0af41be8237041a0a442018377079a189c3b981870b3e1dec115820b00ae060c0df861c8b3f0e0c1968405057a07dc0f5837d046e08343b987270b3e0b4c12143cd880619ac1e685cb80aa18da148c3830ea212540fb832d03d6025420282bd0ee60df411b82790e4e100c07a8371001a082c02c8057060e172c2d681870e6e18740e18291013200f22e5c3830ea20df4196849503ee07ac07a800d0d3a0d322cdc5eb09cd125604a8751080a0df415e823884bb1d1c07a822d069509561c1832d06fa0d32127c37d069508b619681fb051d02561c1832d08060df412e824f0ef60d341a580e504aa1c9c1158791012a0f7c0f5822d04fa172c37e820b008a1f0402b861c84ab0df419682550695093e127838284ff09f402286cf0cbe09fa12ec25d04c2172a13fc6cf092a09f2127c24f065a100c1be859b069602540fb879f0df9093e1be82770b360cb41a58019049e039c2cf86930ca209fa10fc21f0ad116f636c85bc8fc70df437286b1069512b605984ac8fc318e43b74301880206cc1808432861300b4184428b85160f9a147c28f0ee51f7e0d880388c3b18742ba476982b21da40c847dd87de0bdc23347d18dd209b424b47258336071a2ffc6ef030517461dd83bd0071173e09586210fa1045e06c8116891f05640548190876f1c940c1437f87d611c20cec0b906fd06360ce84010dd2125c0c686be849b0fe40c281a304c509262f08430848b093412482450b9d09362ff824d0ba106be0ac81ab035e123c1db46798cf2049a3e3c3e107ca1f1a013c03f004d1f6e086873a837702cc0dd43d58bd60f54354413b8232175c09d84308f070cd43c147d983260c1c34b427b808209ea3ebc39306991bae17e842e8d5f0ee4375469381ea1aba02ac05500e1140e15b864285a30b442c344ff858a090a21bc22f06a110ae20f842a8043008409742ab886e18c2052c2ab00d1014e3498053014a1bb211fc13b047d09c627f82710a051f560f8834a8ea70e3c15a841289e70ccc065834c89d31d4c27984e88b270b6c171829484cb0f9c0eec2d704ca0772148c3a3027204aa105c3e705260a4400640598416016400645478a8e164c1a847d38e16099c35647d1802203aa1d6c3ad0a7d1f3e149805c86d7011c130836a89e70bec27947cd833a063a3e5c6670305126624c809c8e2f0274170871689330b8424c43b187620ebc26447c983620f123e3c6d106f51f162e681f10725136620f842109b11f0e059855a8f1310cc23482f10f111ee61f88381080d1dc61c5859a8ec30eac271406b80120014035422b8ef61d8204ac22b012919762108654827f0f8c09f43df87c605743b0422786a2089c1a6423f87be0f9411f464f87c60f7c1bb8173086118fe0ae87b8839b09140e6459184d2114225bc3350b21034606884b687ef10141fb4499814a193a224c15d0ee110961f48424807b00f434d4281850a0fcc31e828108f211dc22a845b040e01cc158437f86fe112432e40dd81ea03720dbc3f5033206dc24c863e8db7018436d47af81a20d1434c427f84c209fa34bc3b90d2d05fe200817b0f5e05fa1e7c3a7074604f41e747c1806200bc1b483ce8f7f1a742a346cd8086031a28bc10f01b904fe0be817f027e0dca131c6cd086507960cc826283c7079428b81e30a391ef6118827685ff0ffc17f83c3085d1b360e381c50d9a10c23ddc01708e6080a368c1d904210f5e01a86d0867f10ac1eb833e8537079c14d4735801e1cd2012c00f004915fe0ec821286f30dec1bc83b506fa10a2129c3a7025a099c129457d8afa160407c857e8b8f1084354459d821a04b207dc5c701f616723dcc7370d7e066c02986d9030518561eb86148f6f0f4432a40638012001403147b589ce018425147a387ba0f940be45bd8b2e0e9210dc21b0b791e3e1fe87698dde05f235ac3db0d691cf614281e7052d1c2e08683a68e03019c2b946d7878e0f3c13383a68d83032c35e437381aa03da1b7c32f06a10dae385827a80b3016402d836b06e60f9a1b4c36906dd0ce60ad873d0671) (q (ReplayFast.packedGroup 6 0xdbc04581f703d609e42e68771045e0cbc20280f10dca025c05e84010dd20b3c1f340bd865e02f2078c32f0ee2173400385bd030102f6212861701e60e9204bc36f03ee07ac13c8771065e166c28b408b8b9a0dbc0458023080a0ae42d6408b86de18bc01185cd080a0b0c034808b0726025c19b840306de0cbc1708253017a070c09284990ae902f61b7812f003e0264131409781160dbc01185cd080a0e4c201862f00d20b0c0ef8059081a13540e1814d0d36025c0ab81670ae9025e23c845505de0a0c16a81ec81170e042e6836f0c5e01a401181df00b2101404582e10776066c39b8097039219bc3798697081a11e422a84c68117100c2e6836f05861d6419782ef007a0e543c183bd06be04441d382d302ae059c2ba814f084900f60ac81230e6d008e171818d02020dbc2e6840501e2008c11785ac80470dbc173803d029a0cbc16d8253004604042ce85cd00ca0e4c31784030b42022c05e81a1038217441bd81770e0102f60e380bd063e0c5c2e885e30ba6109c2bc84b2807b04bc01e81ca8203068c24b87d1060208dc1df40f185ce019c0c6832f06de0b6c2c3859d01e21dc40fb81eb0dca03241e7827902e200c401a869b011204bc3bf866081e30b9c0c6836f065e0b6c129859d0b9a10141c9840309b6008c0e1814506de18bc04585cd080a0e4c2d0832f00b2103423f843f064a03c408043258806019c202837b01260dac252837905e20c9226dc2e709ab04bc01e801304c707240b1868a831b063419782db09b613540d1840104c5136e0cd872508da07120c6c32f06de173420282db031a0eec0fb81eb09aa09e406581a308020c0402a86170305135620285cd06de0eec3b8832f079e00dc1d286170cbd0eee19783930eb2162c1dd83bd0de604441d3418d85b60dbc173832f0b9a10140ac8737031a13543b8859b0cbd13561b785cd072618bc2018524864b0afc19244d183ee07ac3bc44cf89b61022263c4c709a2163c29a44cd88f2115404a44c9876610ac27644c7899e132426684c70fba1352268c4d10a3d14d629d85bb0a69197e1c983cf045e19bc212464d83e6134a04ac09509cd189e32a83b389820ecc27143d987b2195230ec2ff07720ffc34b86eb0de5134e1c584d2837f107c32a40c1807a02f406081bf06a21a5437c46158eb611e2294c3e9089e182420e852889df1024304841f09dd16762df80130b390e061c085cc8b730a5c26586090a690ae611782b88a8b17341b784050a8916861ae83070d6d15361db819086ef1e1c1bb81188a2f173428b854c8b371b643af4599857e17121a7c393069d163e1d986088b171e6435b8111006e1bca1b3c35b06ce162a037c40100dd162e10e823509c1161e08582528a4b0cbc29245858d62082a2c0c401006606cc12440cf80b2033a2b8c3b90f31157e0d987de80df06cc03781828a430a4434443bf87820efc01c44cb8a3a0ecc26543c581b204ea0d2c1a5078908f611e8520872b123c1ca455d8f8a0dba2a6c6e5072515160f9839283030dbc0c0842484cb0ffc19a86af04ca1a5a292c4c306a1143e0a183ca8a0f0e9c1d183c10d8d05f6200817d0cce10ca077c61901de10c2280c2c30ae913462dd851c898b15c42c044c383aa16e2250c4a10321127e05c849e89770f4c1a0449f8166127a228c6f508a112de3d9812686830fac1a044b182220e921d8c3b109a20ecc29143cf8de60f3a257c55d01f2157a101c009040512a62db85c10442171202ec16b00b912863778178892b075c36586b6874b1b5c1d2448f83ae0d7435b446d80861e02212c5990b42163a211c1fd043503b61a480ec82470b541f340c3805e00cc06140cd824603320fcc1f904ed0f7634086cb0e7103d607a8626879b04dc1e543878b0e1c8c2c242fd880e11e423d846d05f90e0e0f084e0870310141c94353816a13121a5c0b3049d0cfe17684e2803b007401c424f849e12ba12ac25501661ca428741a98352123a12ec3d104b90a961528494847f0e3c35a418b831608fa129c25307490cc60c2878e85fb0fac19f429b875e0a6a12ec4230c29095625580b90969093e05c84a0841b0f743e340cf819e19520e8c017040905ee1ec841d0a661b6c25d41738a121952067c05908420f441ec841d09521b6c28240ad884210740b9854d0952006c28040ab815a02ac21940958b7613b202cc37d070602542008059019e1a1c0f9817a819f016404a838306fa1d440f980cf0ef61e44171835306960f7c07286b103a206540d1854505d2149412a41d188020b742cf8249086601bc3a540cf8706025402c875103e610140e8820d019e068c0d8864d049d095617583810849093e34e818702fe0f8c12740cf83a21a740f9840106fa0b8c06782e908660e1c3e5420d870601643c8875083a307cc1e6417b841a0cb41be833104b905ce210841d098504ce2c58683085d032e3cc867f077e090a064c6d9026501663a7837d0706032c3bd8095019205ec0d58255065a0d2c0ef805909f21d4426d872707be1d840ab82830b3501661be832d06961dec2008697032612dc0e881d700b205dc0b9876f0e4e1f3c3ec40cb8e9e09540bd80e701960e0c34e86b10c92025406481ab08020df425b87470e4e12f417e417b82f61d3a17ec3e909b61c4213fc31703910326064874e83db0a5c04884b08193) (ReplayFast.packedGroup 6 0x2fa041c709010502fe206847908aa0f642dc403d807a0bac202801f017e061c15e85ac8183189431a40bf85ce00f204cc1590bfe0642045c3b50f29020e31884ca807b0164206808b010600f41f482dd08f61854215853681170f54041c5450079014e210841d0a0900f62738053007a0164041808b07aa0fcc267408b880206ac39d81050491020e02c836f03be1554206405387ee0164203847908aa139c029836f03be18c201ec03d00b212f403fc655083a13e203ec65507a2101c23c84090a520e0c299403d803e10142e6836f070208bc013c1870b59008e21681dd0745007e00f87710046009c0d1819b00f9009e01e80230132052c0418023004e01f602c85090115009e01e8027003e1afc39b807d02121b6403f84d106a20f6c3764099807a009c0978099039100f6013802308bd009e00f8771004e068c1fb80230336016401e406f87c204fa013c01f00de07cc2698027004602fc37487d10b021bfa05fc023003e01bc02c81f309a60b741fb83d509dd01be00f8771004e008c03784970fa20f341e580c3039101be011805900a70f543db8052804f0b8c00f877100460164013819b0346142401e83f10756195201ec50907aa1022013c01f004e1dc401e814b0046020c01182db00b202fa013c01f004e019c01e802300b2030420084970dd21f44180813706320f2c196838b00aa15da013c03d004e007c0118059097a01bc3bb80c9071619bc1e6849702e501be35f87370226001c33685a2807b007c011806f019600f409380cf033e181c06d8333086d033e18f81c8819701bc06081a30dd20c640e440c1803e008c02c877107ee12f4029406f80de068c13f86e880df008c037803d024e04e4212406f803e0164033806f09a60e2c01485fb0bee17942ea811f093501be1fb8023097a0164029c6550c1205ea01ec12f0336071406081c8803f00f41758023003e014c374803d080a0b9c037814d0ab21d64317878b01961e1c04c86670a01032e3e8873700fa19ca037c03d00a6007c24b813705ce1ba40a982e10c49014e01e82eb0046016402985090caa008c1ea4053880a00f4011855905ce077c02c81590e6e19c403b805302ae0a0c206847908aa118414b85310a3a184c296405387260b0c2e2403d803e008c029832d00de05340a583510d3604b40658759007a046424b86e90352198a065c12d065a0d44201871903de03743c382a101b100f60378053065a0d4400f814d0d3604b40a58403004601643ac8119019600f417740cb85b602fe29c808b87aa1952037c053003e01bc37487d1034a054c016808b05ba0b8c182408b8116101403382c30f6a15aa056c76f0a8d022e029832d00de0c0400f8403080a183403382bf00aa15d2037c0230196014e00f8023080a014c037814d029615641c9869b03f60d343bd812d07b6046431f86b080df007c01180ad004612f402c80bf02e605640cd86bf07921282029c01f00461014037814b01160e4c096856f069a036c1f183db03361cdc02981828193019c2fc85f70baa179408e849a815b068c2008497026e1782041c401049101be01184bd003e01bc0138059080a0e4c056865480df007c01184050d7e044c3ac8333069d007e011806f065a020c0678127025e0d4400f82eb08061d640ff81d3039e1cbc09c85d706f502f6196822d017a0322067c02308be020e0378403065a008c0418127025e0d4434d8013019e07bc13c828b01ba04e407786e905c61892077c40300621944108837a81bb042414740cf8eb207fc1bb81d30e5d020e037832d01ba100c011808301de03240678405045a156206ec06f0046032e04180ca819f008c0378083097a033a064c15b01b902f620183c9022a186408b80370f8d020e201815903361afc39b83c900a618da037c06f05d602f2037c023080a0324093808300de04ba065c059021503260648059080a0e4c2d840c9804610141c980bf0346100424b8249028203fa05fc4050726008c05e8059017e09dc27080c90196042e25e8172819705640cd87370b360b741db40c987b60d3c160864b0c5102fe17180bd80b210141c9859881170e4c2ac80130ef901be045806e812f1db4333817881170f6c3eb4083872615643bd837680df1afc084863f03360564064854d0b0a004c2ac402386de008c0f781fb065e01bc150877280df1514011c32f06de022c3b881f703d609e401180830e360b842c386e50b7a025c24b806f077d025e1b7808b0ee2020c17081df00b20fdc266840681070dbc04581f7004612dc08586e50ee21b642e6822f084a16b419781710386019c2ba402381161dc4011832f01061dd40a98097022202f2041c36f0116020c0f58771012e02f40d184970dd2032c0e480bf014618d205ec36f065e173420283cf006e0e9436c865e812f0b84041c36f011607dc0f5877100460cbc04b80bd0eea11b43378153005a019c04183cf02231894374408384f20cbc0418111000e01c42b941118246082a05ec02305de0dbc04585cd0ee208bc19780bd000e16f421240bd86de022c0fb81eb0106025c13c85cd0ee208bc37280bd034605f2041c19b0d7e043c041409786de022c0fb81eb04f21dc4011832f00ce025c3ba846d037a054c177802d0222001c105808302471004258411186de173411780f180e215d204bc02305de)))) (q (q (ReplayFast.packedGroup 6 0xd4c24e40b787f6191a05ac41302fa106204ac2b709d5022e05c818080df0f6c037407d808a06f2008c01109f501ee20d862c80470f84011407982ca166a02cc01901d9015e1fc80ca807b0874270403b8b4a1382015c4f3023d009e39581ab02b216cc02b818c803f0e241ba401b84421592008c02709ce004427682870036137403e8397003e137c01e84f10c1e11e4240848308aa1184234844d012a01e402c803b00560bd4164825b061900ae03d802b088a022c305403b817600ec1884059803e016400d84df09ba065c0a3843481170b1c0e6830c80f3004401e81c509e100f61f9802709ce0044276840b05ce128a00fc199003600f403e808b003e0ee40d286af07fe070a00fc08b00fa0044276841f03321d3c00f807905da189a00fc4050aba007a03cc01b09ba004427684a300f2066403e832f007a009c273850704761a84231847b0819022e01e807d0202009c278803d09ce1ba4178828080fb016427c803d0036137401384e7002213b4143807d0ec20bb4251807907e6101c23c844308c21a84165839b05e206240ca873080fb00440df84ec807b13f401384e700fa02d401e407d89fa01643298477092600443a484ec807b13f401e80590ca611e422a84f903320fbc00d84dd004e139c008808b0dc6138404a81e109c60bb403e83990b8d00f627e801109da066401e86b7076a02da05ac1df0f3500f611d84fd007a0b9c03ec4fd07de006c26e801109da009c27384a300f21a94350401b802213b40cc801b09f20cbc03e86ad076a02d427e80b780b20bec21440b580fa006c3ed84f880fb00441f481c90c1e11ec17684c8807b0664197801109da009c27384f1007a1aca00dc02700b2139c00884ed081a11e422a86df0396009c00d839700b2103423c846100fa13c4273801109da0a1c27185190e3e0b3427e407d8036016400884ed083e0fa42068479089e009c02c840d090211a423c846108aa137c27880110ec20bb4251807d09fa100405b401b80b20044276841f004e139c1f982e5080e1d842e484788023004427c841d05be0f5428a4011804e0b6c27882df002213f427384e30e260fbc3cd82f90496119a008c2db03320b7c00f80df09c602d407183b30982004433f8697020613dc1f882e10946006c09086a3088100460cc82df003e02d407184c10766138c072801100b20b84251801b0a921952072c24103320b7c00f80b501c613041d9840502be039408787cd09be05440a48515030e153a072c199016a0b7c00f80e701c70cbc38580e301ca0584120800c816b0b7c17084a309ba0fcc01384e7084213c4271863d05561aa4240824b08d202d20e5c2ed0f6906660cc81c9804e139c307847908aa1ed41034199804e139c27a860f08f2115439e833e80ff066426e403d850e01fa013c2e905d6009c06f8059039200f427a41c9891a0ba417181c909c21e4427b87b908f20fc402c84e309e20fa420f863308d6091c22741c9891a0b8c27882e909c60164206848108d20bcc39f41c5890a13b205bc0b70cae10340ca87890901070e19685710f061eac30b87a50d8e089c10641c18032080415a85948097012c0388057055d06f618d825e836f0ba413b41ad8c921a7414a418d88021f2c38a40c78142031a07dc0fb031a03fa0d0c42309c1042e1f5810a816b02d4188419f858a0c0a0cdc21b09c106360a683cc83031e5c0f2417d87fa061a0bdc2f9036d05e60a0816f02ca0da20bbc3450bd105ce12780b5069614420adc5a90b5e0b1c2bd400380061b0a03fc47908ee1184249807e82a70d7436540a380ce177a050c0a101461c520a7c1d90265041e083812c829b00dc21c40338d9a00cc32c414b8002080a09ac1350c7504fe1fe841682731a04365842e824b11f40e541238a1e1ce208fc5fd0b2e18ea08ec38f0e09046603186f6811f18840474117895a0f9a08ac3fd0c21044e17084e8822303dc3ae8372821b0fb4273410b87da1392084c6d50511041610386410a4d03d61ac879281df106c39640e1800e056c0be40dd80aa18e403840db82b2066c198873681b30acc32140cb82b21f6c0d681ab0491023e06c84b681171c8427c408380161c7203fc55301161b9a03ec4a309da139c27886df05ee1b74047830e807b02f401e4027803e13d427183af00b201fc1d78059007a009c06d807d0105009e1d78059004e032a06dc059075e032c0f380dd01b6145206ec65d09ad036e16e84d8819f0b1418340cb87d20bf41e983d108e102f605e84f4819308fc3a940c382b60f7a05fc369013102f61d784e281070384260407d821a16fc000800505ba01f41f186230d7101f638587d3048500f612e84bb0811009e0f384e6803f007c01e8027065a0d44202807d0e3207bc13c8403065a061c07a822c80fb007c202803d0ee2061c03e82e7080a1daa03ec03d0ee2101415f803d080a007c0c3832d06a21dc431780690f6a178a013c03d065a0d4401e80270c9a01f400f8403010610140c380bd03561da2041c64d0b9a0dbc1dc822d091e0ce203ec03d004e101400f818700fa12f402c80830a721952041c2dd004d01f6201832d06de08b40ad80f4804f00f43b8803d00fa0164202801f030e009c25e82bf0aa21952013c36f0c3a0b0c013407d807a1dc402c807d06de077c02c80bf03be020a03ec4bd00fa) (ReplayFast.packedGroup 6 0x1439a800f0a42058434c812e801f00440648276800b0abc1758005001e004c00880c908e9004e0088013082d003e0088005055e0bac000800f0152103c3d787a8801f004415780c90472103c3d340058022001420983fb0472043a002c011000a0abc175800f00270fec0cb80630425003e0028197001e0d842bf400f855e000417583e30f51001600882e905d60abc05b800f004a00c4002400f802202dc17582af0c8604bc0a68005832e018c10b40018022190c0028001016e07d41578015001e04bc09681310d12053410b81968003004417182e9000a190c00082af002a003c00b812f025a084409884388003004400c8013025a04bc09882ad091a0bac00086430cb619640438091094502a6008841307f6043a00bc017029d027e1f080a904561aea042c36d034a067a021c64301b2010c17487bc8087036c1c68643020a0ba4208824d008600ec0eb808501b20bac2468125013e056a06dc643054e190c154864308220e3401d81c7053a0d840ba8572815f02bc1b6408581b60e3406c864308220a9c018802d0076054c0eb8211092e00241758309010a056c24641438022006c01f413d818a05cc2f985f1058e179a09cc37f024f031412a857c824310042c6411784ce13fa088c2e70f6a03640084105854e190a080c4a7096a12e40bd84aa81f707cc0fc40f3870a1382078c22109c103b610484e081cf0b1414a4089858a0222046c2c50119031e16b84ec81830b3c27640ad85b213b2040c08109d902a614984ec80070d2400140a5871a039a04ac13d020101f600d80c680cb006c0d7405982ba045a023c3c50301010e270859100fa169201fc1ab0e82100402b863b0e2a030416c80be80530d641b183e6803700a4189873907f210cc01f8029056e1384023819900520adc1598043005201941fc8433034605a4208801b00b2034439c83e307c20ed40ab832f01f5019602c81430e7200a415982db07f21c1c05280950686019204ac05907c600a415982b702fe052c032405980520adc1fc84330e72068c0a182b300360b6c03280950e0e01640a8852b014b0d7c08840958822058c1f384c3035a0d340a5406580520adc01f84e107f210cc39c8199008f0fe40a987450e0e058c0ec403f863a00a600d8643012a054438a8047060200fc17380a505ca0c5401485b50092019421240a5812a0c5c38a40658c760cac1af8064812b006c321861b02d200fc03540478c3616d41fc8047014a025409c40a5808e006c32181510c3600fc05b814702ca1092023c01b0c860544180803f032e011c27080b704ea09cc0328424812b0bfc1ae81890da101ae0a8842480cb047c0798038808f186c2da8219084a02a40b48165024e0e441b7859e807f16d400d80e9069200fc0328196807f006c30d83f905c60c5419082e708661efc04a401b808e0774023801b062a1ce200dc047062a011c13083f90866006c13a855e803700fc02385b50c360fe4219868d003601ac04185e902560e443d6818b0b260d6a035c03f00d616d430d83f908660b9c00d82e3068a02b404ac16b0ae901ae1908047808e00fc00d85b500ca020c09b81bf0e71019600f809507b9011e01f8197003600642da834901060b941718204807f0c7415b803f07ba0bfc315870d00360adc01f83dd05fe041201fc2e705660adc270803f0332010e17281fc807f0acc033801b056e13840cc834900c9006e172803f05660adc0768155008e010c018802d00d618ac108868508e60b9c15b84e1056607343da801a80d700fc15b84e101da05541598047008600b40cc862f014a0b9c03881cd00cb1ed40dd403f81da055401f8047008600c401683f90b6a0b9c17282e3025a01941c780b700d604cc119867503a203c2035c2e3001201ac078406585ca01941ee862b0241019627082e305ca086c317806501e1055607680e5034e190c0aa41a781da0c4c39c81a7006a198a0d3c0e507f2069c32d803881db03b4097412787f218ec1aa835f0b9503b617282e705c6049c0e581cf00ce1b6407641dd87f2010418a84330e7209842af41cf8a860bfc00f81fd04f604862a184e105fe16d416d83f904360d74090835706ca18ec106818b07cd072e17182e705ca0c7c18e81cb056e13841fc81390332004c34d81fd0c5e1df40168071039b104438041cb863a0adc17282e305fe1e840fe81ca803715b400d8568839713840cc83dd0f9213840cc83dd07f21b440e5864f08220d9429541cb87f2072c1ae837101fd072e0e5836f0795072e2708391027208720e4c2df09d9071617084ec838707bc0fd8278837f09ac33d410581060842030c061020906f63a684f0837715b410f8566817f056405f4199833208720d2c43304da10c2089c45508ca044c187419b880206cc2438432815305b42d640a7814e02a438a419988221692070c1a30e0a06141c6809787f210cc070811f012d065e10d823309c106260b1863a830f0d7c2cb41818b9e049a0b0c665025d057e1708302821f043c270414f84ee066a09bc1370cf9051e1fc814e826f09a4341838d0c3d04d6017866882430cd41ae83070745043e314864b0951040e2f486c4818310043a081ab0e761ccc05480c1086103b63da80ec82030e7c1e540ed895e1582073c35d0cfa1ce2072c1370269038e0508322819712240dd40bb893e)) (q (ReplayFast.packedGroup 6 0x1ec04b81b103660224038401d800a003c06d803100f6025c0d881b30036032434f4005801e00c400680a3003600740e28004803b00ec00780db006201ec0068097036608c42d5801b045e107c00e82f106da03cc122800f01b600c400680630146042c00d84f1017a1d8c048401d8076003c06d8031001a08c42d5822f003a03cc12284e2803b003c01d80db006201ec04b81ab0366006c031801d006600bc046815b09fe002c04181110a5500be00780db006201ec0038111005d007600780db006201ec08e800d012e06cc0d880390d1e08c400d80a300c6012403580590bd2005c1cf801d0009016600780db006201ec04b81b3036200e4347803b035602340ad800f01b600c403d800d012e06cc0388231009201ac051806309fe0e84041801d0e0100ee00780db006201ec00680970366006c0518231045e02bc12c80f303920db4347811d073a0bb402a808f0e0100d6042873080630034007803100360aea018c031054e0032018c00f0062006c01d800f006a041201dc1b7007500d60078031003606dc007803101b6006c01d8035091900fe00780db01ea01ba018c00f003600c2008c08d0139003e00782e7001e004408a87b4802f001c05784490bfa0162008c00f022a0b9c00b400f801e043c0478010801f003c02e812c801f003c01f81c50b5e0bcc2784089800e03dc091802e807f057c007c00f001a028c002400f801e0cf41c8810e801f00340a382bb001e0ba409f400f828e052c17c800f01da022405c81090b5d003e0a582f9001a051c15d84f5015e0ba400785ab0922024404580b904e205642bf8601007e17b20a3c14709e9052e27a800d0a7a051c15d80ed029612542d3414b878e0eb429f860303ae1814174823d0919051e031810e8213003401f858280ef06440098077021104fe2a082770a3616aa096c48b00190176054807b00b900c615d800c805f14ac12880630bd100b61a0832909ed0046027837d00210076018802d005e0074096413d81ce0722001c7bb0686000a004c0090cf100461c380108273111c008401b80360042072c0e50021029e0538010812f025c0084137826e0042052c0a50021038e00480e3002104c60a38010816f02dc008405780ae004205dc009017500ae0158010804f009c008412783820042092c18d002101f6008800900f900ce00480328247002433b411f8012053208ec1230021028605080108233002432d4115822a0042088c11f0021043e3818010820b0f74008406580ca0042080c7a1002103ee195801081e71d5400840e189d6004206dc707002103662da80108193002437a40c580121a2205ac413002102be1fe801081530fec00840a3856a0042049c0090a190246004850a811f002406240898012144a043c389002101ee1c6801080d700240a84063871e0042030c4110021017620a8010809f00240b9404b85f60bcc2a0404380220df43ce80f2807f0024228403782b2064403b86dd010100d600883fb02a602942178431041e02ba014c2e70f69009600484de803f004415a8000800b00243da8004802f019c2b14009802e138c0128009003e00a4273401f8022047400f402989ea0044142801f0a0613c41d7873d08a6115422d846509fa0fd417c82b1061e01cc03d4025849a004200fc011030a0044004801f00ce190c15d81110ac5007e00880090c860b9c15d401785da004400480170a0613c427384a300c2038427e40178022002432182e50575005600c87428013004432182a70022123400a80430c86104417582b501b2005c0cf801f0076075c10a8213006a0024043815a803f004432182b501b206da00bc0110c860ad400a8043082203641ee839100760ba400740158e0a0042009c0810321001606281730145000e3b780688003004432180b5002204fc0088005081e0bac1718003019202dc174801305461e9c0008015032e0a440b7803e802b004400180c905d6004c15180010c86054420787a7000a02dc08c8217006e05bc21240138022001432182eb05c6031400180b70dee004c00b821680270044002864305d60b8c06282e9032e0f5c00a40058022103c32182eb05c6031400180c906fa123420f82e903be0a84156800102a211641d8804b07ce0c9c2ba816d0271000e00882eb05c60ba4002801f001e0034207801305420d0c001800100960f9a009c1190426065a002c011000a190c17582e3018a04640148025002500a600882a305d60ba432180050232123417182770722065c0678211026e0d8401a804f010e06f409e40138026001600282e9001a000c014804b82ca00fa014c2a105d2000c0028391005200fe008864300d5003609f8010800b003400282e305d2053c00882a3051a190c17582e3018a00961088017806a0056025857480270b8c174814e801b004409f82a105d6000600880050c860b8c00080c901f602a40be834303860f9a000c01100020014006801302d6059c377819105c6190c24680c5055a0ba40ef83fd02da023c20983e701d60df41938015024e05143d880930201005620f80bd06fd004e00882e30c8603141568574801b00440008005055a123417182e907f216d4047803f01d612dc09d800d0f5a088c34b400d80220fe409d811f072207a413c800d0242066c1cf808900ba10c2002c01105c60ba415782eb0c86) (q (ReplayFast.packedGroup 6 0x264000819502b20034355818f0df600940058005000e0024066804d098a06d42ad40098002001c0ac800d0d56000c27e841b015e139c08084f50e1e003c0a280110012004e17384f080230004012810d0196128a007c001004a000c27e800d001e019c3e184a2801f00040ac86ab09f21bec27380810042002414384e309e2010c14d400d8002000c00684f109fa139c01280b90da5003600084c105ce0072004c1590026115c01b40018006007c00082e309e10006185800d00020024246819f05d6003c0088017009e005200bc30b009500562f985f501e217ba008c30b036d003e1538000801b0c2c175808e800b01e4002400b82da0012004c0610009001e002800900c20004002800b0012018403d8087000e07f42db400b8012021c03d800703c6148c1c1852e8013003404782eb001a023c176800d0012042c058800b09e202f4077400b800613f2004c009001a002c058800f014600440ef8003038a13c427381130b750046371800f80160bac00482bb001b0b9c005c009063e023a004c0a90169001e17682e5011d000e00d800d01b2000c0038087016e00240058575011e01f402282eb05da0682005c005000e003406c80af02d602ac378835500a90026002800d000e036405780a506ba07640b186f0800f002c03e8045003600cc003800d0012006c06c837d084a152c2e080df037a038405e802d09e900261768008801700240018007001a15d43778015084a00140b58731015e02ac00680d90cce05dc02a4009800a00240b5800e80131cc407d86f1001202540058667001f003400d808f000615d2004c00900160034398801b011e000c33385748017001400380af02ba05c40c140098de203ec00d808f0006001c00680d9015e0f8c0cd8183005e1d94092848d02ee007400580dd07820024035849b017617742ed80f90bb1002e00680d9003602bc0318343065e092409a81968007003400180e1016e006c00584f1098213dc27a819d0049002e005806705da003c239800d00060384081809b025e02bc05b81d1020e03140998196801f002c006800301c2040c05b84730eae001c057833b0fc2009c03486e10276003c094811f01ca031408e8137032d003e006800301c2002c035800702061092001c00b08e6006c00680d9015e000c0078017097e09da007c00d01b202bc0528132801700340004007801a00040028169015e003406c86f1030e0354398835f0282092406b80d30016001c07380c7074d00360028061001e00ac00685cd0046006c08f811902020042006c00500c20034007802b0062006401a803908e60bb40e84031800a006c0578033014203fc0b4803080730014030800d001e0064015803500ca02bc01c80310232029c07f878502ca07541768204807300140b481b101fe0bb409186750e2d00d600d808f00ce00d2017c005015e05ac055803080570014006801b0032003c030802b006600e401782d1038a013a01cc01b00660a940e280358f6a00e42ad402b800a018400780ff02d200bc0608730804703fc080802a80330a9c006401186da0472007c00d054e003400d82bb00320f840e98011001e17a409e4015803600cc072812301390046006801b057600640088143002a13c200cc019015e1884075834703d6048200ac0050022018400681d3024e1dec15283e507c20a0c00d82bb044a077c05784e7052e1154232801507aa064c088809f0456066c0b8803100461a3c08b867f0d9203f40588766802b00140308645013d0046006801b015e005406880e90d3a0a0c1f2829f0d820aec01381f1001a077c1d984e70bd6108426e400d800a018401a803b002200fc074803d001900fe0028061006a0044035803b046a011c07f4011815e004402b81ab0e6606a437d86f1006202b405f4011803600440278011006a028c033801b011e0102008c005007600d40518061046a004402380ff000a006c01980e502320bb405781c5006200240b1803f015e1d5c239813b04ca04ca023c00502d20dc4378403f800a006c057811f02320394091803106da02740b187170d1e016c1b381308023001401d803500c2028c11a801b007e00cc08c80e5024600f40e281030bd2004201fc005007600d403080a3046a0bb405781c5019e00f404185e90266039c34b8046807b030c37181308077001401a80a300c2006c0578229007e00ec0338065007a0bb41eb804901fe1b1408180510d0e0f1412b812a809300140578169005e1cc401880c0807b00143ab805f007e09bc030846f01fe05a408887310326155c17883a9021600f414c809300a604e201ec01b09e100ee002803f01c6006c01d8169005e03ec398804900ca170c01e809c809300d4051801b009e038c020c7b50ab500fe07280c480770014071806100361624027800500c2038c057803b01f600fc04e80a70062071201fc01b007b0104176827c807700140b580fc8073006c027403580360aec0db800500360aec03082a9000a005c0828035042202bc368816502c6076c00d848d05d600c4047811901f900d61e182690d1d00c600d8034805f00140b481790de10076033811b0f6a009403581490ac1005e002819700c200f2007c0630fa90036002819700c208d2002c01d000a003c06d803100f60034051802f007e15cc00b86e0805f001400780db0062) (ReplayFast.packedGroup 2 0x200143da80250006002400384f1032a02e400584fd00fe0022005c15900ed002600080050006001c27884fd09ce1174039806c800f00040148005800613f4012800509ba001c21d81b8800b0014012800900ea10f42254009804a001e05980b90026128a002c0af032a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13796 : (runProg 5 (evenMask 217) (s13796,get4 s13796 0) p13796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have good : Claims4 f s13796 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1761,(R u121 (R u91 Z3057 91) 121),(R Z7751 u28 28)⟩,⟨Z635,(R Z2082 u120 120),Z3863,Z635⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z2437,Z5538,(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u91 Z1392 91),(R u20 Z2675 20),(R (R Z6782 u4 4) u68 68),(R u91 Z1392 91)⟩⟩,⟨⟨Z293,Z1830,(R u62 (R u57 Z3131 57) 62),Z293⟩,⟨(R u71 Z739 71),(R u110 Z2167 110),(R (R Z4945 u26 26) u90 90),(R u71 Z739 71)⟩,⟨(R Z1101 u30 30),(R u110 Z2495 110),(R (R Z5735 u56 56) u120 120),(R Z1101 u30 30)⟩,⟨(R u91 Z1585 91),Z2761,(R (R (R Z6835 u4 4) u44 44) u68 68),(R u91 Z1585 91)⟩⟩,⟨⟨(R u71 Z364 71),Z1914,Z3530,(R u71 Z364 71)⟩,⟨Z804,(R (R Z2293 u76 76) u107 107),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),Z804⟩,⟨(R u71 Z1174 71),Z2582,(R (R Z5851 u56 56) u120 120),(R u71 Z1174 71)⟩,⟨Z1640,Z2866,(R (R (R Z6874 u4 4) u44 44) u68 68),Z1640⟩⟩,⟨⟨(R u12 Z453 12),(R u71 Z2013 71),Z3735,(R u12 Z453 12)⟩,⟨(R u20 Z877 20),(R u126 (R u110 Z2384 110) 126),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R u20 Z877 20)⟩,⟨(R u121 Z1280 121),Z2647,(R (R Z6737 u4 4) u68 68),(R u121 Z1280 121)⟩,⟨Z1723,(R u121 Z2961 121),(R Z7078 u44 44),Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z1773 43),(R (R Z3093 u28 28) u64 64),(R (R Z7765 u28 28) u44 44)⟩,⟨(R Z649 u69 69),(R u57 (R u43 Z2095 43) 57),Z3875,(R Z649 u69 69)⟩,⟨Z1054,(R Z2452 u107 107),Z5583,Z1054⟩,⟨(R Z1471 u30 30),Z2694,(R (R Z6793 u4 4) u68 68),(R Z1471 u30 30)⟩⟩,⟨⟨(R Z298 u69 69),Z1849,(R Z3232 u64 64),(R Z298 u69 69)⟩,⟨(R u71 Z746 71),(R u110 Z2175 110),Z4975,(R u71 Z746 71)⟩,⟨(R Z1125 u118 118),(R u57 Z2509 57),Z5749,(R Z1125 u118 118)⟩,⟨(R u91 Z1591 91),(R u62 Z2777 62),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u91 Z1591 91)⟩⟩,⟨⟨(R Z386 u68 68),Z1928,Z3616,(R Z386 u68 68)⟩,⟨(R Z810 u76 76),(R Z2316 u46 46),(R (R Z5265 u56 56) u120 120),(R Z810 u76 76)⟩,⟨(R u20 Z1193 20),Z2602,(R (R Z5955 u4 4) u68 68),(R u20 Z1193 20)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z2873 u120 120),(R Z6897 u44 44),(R (R Z1656 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R u71 Z2021 71),Z3762,(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z912 u84 84) u90 90),(R u126 (R u110 Z2391 110) 126),(R (R Z5390 u26 26) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u91 Z1372 91),Z2652,(R (R Z6743 u4 4) u68 68),(R u91 Z1372 91)⟩,⟨Z1740,(R u62 (R u57 Z2966 57) 62),(R Z7303 u44 44),Z1740⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1813 u67 67) u107 107),Z3117,(R u65 Z67 65)⟩,⟨Z654,(R u121 Z2126 121),Z3879,Z654⟩,⟨(R Z1070 u69 69),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5635 u56 56) u120 120),(R Z1070 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z2715 u84 84) u120 120),(R (R Z6804 u4 4) u68 68),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z1861,(R (R Z3259 u125 125) u128 128),(R u71 Z322 71)⟩,⟨Z758,(R (R u43 Z2212 43) u44 44),(R (R Z5018 u56 56) u120 120),Z758⟩,⟨(R u71 Z1158 71),(R u121 Z2541 121),(R (R Z5783 u56 56) u120 120),(R u71 Z1158 71)⟩,⟨(R u91 Z1597 91),(R u62 Z2790 62),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u91 Z1597 91)⟩⟩,⟨⟨(R u65 Z422 65),(R u110 Z1955 110),Z3670,(R u65 Z422 65)⟩,⟨(R u65 Z847 65),(R u110 Z2323 110),(R (R Z5300 u56 56) u120 120),(R u65 Z847 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z2611 u118 118) u122 122),(R (R Z6555 u28 28) u44 44),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u65 Z1692 65),(R u57 Z2938 57),(R Z6995 u28 28),(R u65 Z1692 65)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z2041,Z3780,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z917,Z2401,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),Z917⟩,⟨(R u91 Z1377 91),Z2658,(R (R Z6753 u4 4) u68 68),(R u91 Z1377 91)⟩,⟨Z1750,(R u57 Z3020 57),Z7474,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1818,(R (R Z3123 u122 122) u128 128),(R u65 Z71 65)⟩,⟨(R u110 Z693 110),(R (R Z2159 u44 44) u46 46),Z3886,(R u110 Z693 110)⟩,⟨(R Z1075 u69 69),Z2487,(R (R Z5699 u56 56) u120 120),(R Z1075 u69 69)⟩,⟨Z1557,Z2722,(R (R (R Z6814 u4 4) u44 44) u68 68),Z1557⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1870 u68 68),Z3390,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u12 Z777 12),(R Z2289 u107 107),Z5046,(R u12 Z777 12)⟩,⟨(R u71 Z1167 71),(R u121 Z2548 121),Z5834,(R u71 Z1167 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z2862,(R (R Z6861 u4 4) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z1973 u118 118),Z3713,(R u65 Z430 65)⟩,⟨(R u65 Z854 65),Z2334,(R (R Z5332 u26 26) u90 90),(R u65 Z854 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2643,(R (R Z6732 u4 4) u68 68),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u65 Z1700 65),(R u57 Z2943 57),Z7068,(R u65 Z1700 65)⟩⟩,⟨⟨Z609,Z2078,Z3859,Z609⟩,⟨(R u20 Z971 20),(R u43 Z2407 43),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R u20 Z971 20)⟩,⟨(R u91 Z1388 91),Z2663,(R (R Z6764 u4 4) u68 68),(R u91 Z1388 91)⟩,⟨Z1755,(R u121 Z3045 121),(R Z7683 u44 44),Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1762,(R u121 (R u91 Z3059 91) 121),(R Z7753 u28 28)⟩,⟨Z644,Z2083,Z3864,Z644⟩,⟨Z1023,(R Z2448 u107 107),(R (R Z5539 u56 56) u120 120),Z1023⟩,⟨(R u91 Z1393 91),(R u20 Z2681 20),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u91 Z1393 91)⟩⟩,⟨⟨(R Z294 u69 69),Z1845,(R u62 Z3181 62),(R Z294 u69 69)⟩,⟨(R u71 Z740 71),(R u110 Z2169 110),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u71 Z740 71)⟩,⟨Z1103,Z2498,(R (R Z5740 u56 56) u120 120),Z1103⟩,⟨(R u91 Z1586 91),(R (R Z2766 u118 118) u125 125),(R (R Z6837 u4 4) u68 68),(R u91 Z1586 91)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1919 u69 69),Z3591,(R u71 Z368 71)⟩,⟨(R Z806 u76 76),(R Z2294 u76 76),Z5231,(R Z806 u76 76)⟩,⟨(R u71 Z1175 71),Z2589,(R (R Z5857 u56 56) u120 120),(R u71 Z1175 71)⟩,⟨Z1649,Z2868,(R (R Z6876 u4 4) u68 68),Z1649⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u71 Z2016 71),Z3737,(R (R Z487 u76 76) u90 90)⟩,⟨Z897,(R u126 (R u110 Z2386 110) 126),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),Z897⟩,⟨(R u91 Z1368 91),Z2648,(R (R (R Z6738 u4 4) u28 28) u68 68),(R u91 Z1368 91)⟩,⟨Z1724,(R u121 Z2962 121),(R (R Z7133 u28 28) u44 44),Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1794,(R (R (R Z3094 u28 28) u44 44) u64 64),(R u65 Z33 65)⟩,⟨(R Z650 u69 69),(R u121 Z2115 121),Z3876,(R Z650 u69 69)⟩,⟨Z1056,Z2454,(R (R Z5605 u56 56) u120 120),Z1056⟩,⟨Z1484,Z2695,(R (R Z6795 u4 4) u68 68),Z1484⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1850,(R Z3234 u64 64),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z748 71),Z2177,Z4985,(R u71 Z748 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u57 Z2512 57),(R (R Z5751 u56 56) u120 120),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u91 Z1592 91),(R u62 Z2780 62),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u91 Z1592 91)⟩⟩,⟨⟨(R u65 Z415 65),Z1936,Z3618,(R u65 Z415 65)⟩,⟨(R u65 Z840 65),(R Z2318 u46 46),(R (R Z5274 u56 56) u120 120),(R u65 Z840 65)⟩,⟨Z1210,(R (R Z2607 u118 118) u122 122),(R (R (R Z6015 u4 4) u44 44) u68 68),Z1210⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z2874 u120 120),(R Z6928 u44 44),(R (R Z1658 u94 94) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R u71 Z2022 71),Z3763,(R Z491 u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),(R u126 (R u110 Z2393 110) 126),(R (R Z5393 u26 26) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u91 Z1373 91),Z2655,(R (R (R Z6744 u4 4) u44 44) u68 68),(R u91 Z1373 91)⟩,⟨Z1741,(R u62 (R u57 Z2970 57) 62),(R (R Z7358 u28 28) u44 44),Z1741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1815 u67 67) u107 107),(R (R Z3118 u122 122) u128 128),(R u65 Z68 65)⟩,⟨Z657,(R u121 Z2128 121),Z3880,Z657⟩,⟨(R Z1072 u69 69),(R u110 Z2481 110),(R (R Z5644 u56 56) u120 120),(R Z1072 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z2717 u84 84) u120 120),(R (R Z6805 u4 4) u68 68),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1866 u68 68),(R (R Z3260 u125 125) u128 128),(R u71 Z330 71)⟩,⟨(R u12 Z770 12),Z2280,Z5020,(R u12 Z770 12)⟩,⟨(R u71 Z1161 71),(R u121 Z2542 121),Z5785,(R u71 Z1161 71)⟩,⟨(R u91 Z1598 91),(R u62 Z2792 62),(R (R Z6856 u4 4) u68 68),(R u91 Z1598 91)⟩⟩,⟨⟨(R u65 Z424 65),Z1957,Z3707,(R u65 Z424 65)⟩,⟨(R u65 Z849 65),(R u110 Z2326 110),(R (R Z5307 u56 56) u120 120),(R u65 Z849 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z2612 u118 118) u122 122),(R (R Z6713 u4 4) u68 68),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u65 Z1694 65),(R u57 Z2939 57),(R (R Z6997 u28 28) u44 44),(R u65 Z1694 65)⟩⟩,⟨⟨(R u12 Z547 12),Z2061,Z3782,(R u12 Z547 12)⟩,⟨(R u91 Z954 91),(R u43 Z2402 43),(R (R Z5402 u26 26) u90 90),(R u91 Z954 91)⟩,⟨(R u91 Z1378 91),Z2659,(R (R (R Z6754 u4 4) u28 28) u68 68),(R u91 Z1378 91)⟩,⟨Z1752,(R u57 (R u43 Z3021 43) 57),Z7480,Z1752⟩⟩⟩,⟨⟨⟨Z267,Z1819,(R u62 (R u57 Z3125 57) 62),Z267⟩,⟨(R u110 Z696 110),(R Z2161 u46 46),(R (R Z4921 u26 26) u90 90),(R u110 Z696 110)⟩,⟨Z1076,Z2489,(R (R Z5706 u56 56) u120 120),Z1076⟩,⟨(R u91 Z1580 91),Z2729,(R (R Z6816 u4 4) u68 68),(R u91 Z1580 91)⟩⟩,⟨⟨(R u7 Z344 7),Z1871,Z3434,(R u7 Z344 7)⟩,⟨Z778,(R (R Z2290 u76 76) u107 107),Z5053,Z778⟩,⟨(R u71 Z1169 71),Z2556,(R (R Z5836 u56 56) u120 120),(R u71 Z1169 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z2863,(R (R Z6864 u4 4) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R u7 Z1981 7),Z3716,(R u65 Z431 65)⟩,⟨(R u65 Z856 65),(R u126 (R u110 Z2377 110) 126),(R (R Z5336 u26 26) u90 90),(R u65 Z856 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2644,(R (R Z6733 u4 4) u68 68),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u65 Z1701 65),(R u121 Z2955 121),Z7069,(R u65 Z1701 65)⟩⟩,⟨⟨Z615,(R Z2079 u120 120),Z3860,Z615⟩,⟨(R u20 Z974 20),(R u43 Z2413 43),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R u20 Z974 20)⟩,⟨(R u91 Z1389 91),Z2665,(R (R (R Z6769 u4 4) u28 28) u68 68),(R u91 Z1389 91)⟩,⟨Z1758,(R u121 Z3046 121),(R Z7728 u44 44),Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1763,Z3071,(R Z7758 u28 28)⟩,⟨(R Z646 u69 69),(R u57 (R u43 Z2086 43) 57),Z3873,(R Z646 u69 69)⟩,⟨Z1051,(R Z2449 u107 107),Z5547,Z1051⟩,⟨(R u91 Z1427 91),(R u20 Z2682 20),(R (R (R Z6789 u4 4) u44 44) u68 68),(R u91 Z1427 91)⟩⟩,⟨⟨(R Z295 u69 69),Z1846,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z295 u69 69)⟩,⟨(R u71 Z742 71),Z2171,(R (R Z4951 u26 26) u90 90),(R u71 Z742 71)⟩,⟨Z1105,(R Z2505 u128 128),(R (R Z5744 u56 56) u120 120),Z1105⟩,⟨Z1588,(R (R Z2767 u118 118) u125 125),(R (R (R Z6840 u4 4) u28 28) u68 68),Z1588⟩⟩,⟨⟨(R u71 Z369 71),Z1925,Z3613,(R u71 Z369 71)⟩,⟨(R Z807 u76 76),Z2295,Z5240,(R Z807 u76 76)⟩,⟨Z1182,Z2590,(R (R Z5863 u56 56) u120 120),Z1182⟩,⟨(R (R Z1654 u94 94) u128 128),Z2869,(R (R (R Z6879 u4 4) u44 44) u68 68),(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R u71 Z2018 71),Z3759,(R Z488 u76 76)⟩,⟨Z909,(R u126 (R u110 Z2388 110) 126),(R (R Z5376 u26 26) u90 90),Z909⟩,⟨(R u91 Z1369 91),Z2649,(R (R Z6740 u4 4) u68 68),(R u91 Z1369 91)⟩,⟨Z1726,(R u121 Z2963 121),(R Z7168 u44 44),Z1726⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1797,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z651 u69 69),(R u121 Z2117 121),Z3877,(R Z651 u69 69)⟩,⟨Z1058,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5614 u56 56) u120 120),Z1058⟩,⟨Z1490,Z2700,(R (R (R Z6796 u4 4) u28 28) u68 68),Z1490⟩⟩,⟨⟨(R u71 Z320 71),Z1855,Z3257,(R u71 Z320 71)⟩,⟨(R u71 Z749 71),(R u110 Z2180 110),Z4986,(R u71 Z749 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z2535 121),(R (R Z5765 u56 56) u120 120),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1594,(R u62 Z2781 62),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),Z1594⟩⟩,⟨⟨(R u65 Z418 65),Z1937,Z3619,(R u65 Z418 65)⟩,⟨(R u65 Z843 65),(R Z2320 u46 46),(R (R Z5289 u56 56) u120 120),(R u65 Z843 65)⟩,⟨Z1222,(R (R Z2608 u118 118) u122 122),Z6095,Z1222⟩,⟨(R u1 Z1666 1),(R Z2875 u120 120),(R Z6942 u44 44),(R u1 Z1666 1)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R u71 Z2023 71),Z3776,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z915 u90 90),(R u126 (R u110 Z2394 110) 126),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),(R Z915 u90 90)⟩,⟨(R u91 Z1375 91),Z2656,(R (R Z6746 u4 4) u68 68),(R u91 Z1375 91)⟩,⟨Z1744,(R u62 (R u57 Z2971 57) 62),(R Z7446 u28 28),Z1744⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1816 u67 67) u107 107),(R (R Z3119 u122 122) u128 128),(R u65 Z69 65)⟩,⟨Z663,(R Z2131 u107 107),Z3881,Z663⟩,⟨(R Z1073 u69 69),(R u110 Z2482 110),(R (R Z5660 u56 56) u120 120),(R Z1073 u69 69)⟩,⟨Z1553,(R (R Z2718 u84 84) u120 120),(R (R Z6807 u4 4) u68 68),Z1553⟩⟩,⟨⟨(R u71 Z331 71),(R Z1867 u68 68),Z3333,(R u71 Z331 71)⟩,⟨(R u12 Z771 12),Z2282,Z5036,(R u12 Z771 12)⟩,⟨(R u71 Z1163 71),(R u121 Z2544 121),(R (R Z5787 u56 56) u120 120),(R u71 Z1163 71)⟩,⟨Z1614,Z2825,(R (R Z6858 u4 4) u68 68),Z1614⟩⟩,⟨⟨(R u65 Z427 65),(R u110 Z1961 110),Z3708,(R u65 Z427 65)⟩,⟨(R u65 Z851 65),(R u110 Z2328 110),(R (R Z5311 u56 56) u120 120),(R u65 Z851 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2640,(R (R Z6715 u4 4) u68 68),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u65 Z1695 65),(R u57 Z2940 57),(R Z7032 u44 44),(R u65 Z1695 65)⟩⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),Z2074,Z3830,(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,⟨(R u91 Z958 91),Z2403,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u91 Z958 91)⟩,⟨(R u91 Z1379 91),Z2660,(R (R (R Z6760 u4 4) u44 44) u68 68),(R u91 Z1379 91)⟩,⟨Z1753,(R u57 (R u43 Z3030 43) 57),Z7486,Z1753⟩⟩⟩,⟨⟨⟨Z287,Z1821,(R u62 (R u57 Z3129 57) 62),Z287⟩,⟨(R Z699 u94 94),(R u110 Z2163 110),Z4924,(R Z699 u94 94)⟩,⟨Z1082,(R u110 Z2491 110),(R (R Z5714 u56 56) u120 120),Z1082⟩,⟨Z1583,Z2757,(R (R Z6817 u4 4) u68 68),Z1583⟩⟩,⟨⟨(R u71 Z362 71),Z1879,Z3437,(R u71 Z362 71)⟩,⟨Z794,(R (R Z2291 u76 76) u107 107),(R (R Z5197 u26 26) u90 90),Z794⟩,⟨(R u71 Z1171 71),Z2560,(R (R Z5844 u56 56) u120 120),(R u71 Z1171 71)⟩,⟨Z1637,Z2864,(R (R (R Z6865 u4 4) u44 44) u68 68),Z1637⟩⟩,⟨⟨Z436,(R u71 Z2010 71),Z3722,Z436⟩,⟨Z859,(R u126 (R u110 Z2380 110) 126),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),Z859⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2645,(R (R Z6734 u4 4) u68 68),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u65 Z1703 65),(R u121 Z2956 121),Z7071,(R u65 Z1703 65)⟩⟩,⟨⟨Z628,(R Z2080 u120 120),Z3861,Z628⟩,⟨(R u20 Z977 20),Z2430,(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u20 Z977 20)⟩,⟨(R u91 Z1390 91),Z2666,(R (R Z6779 u4 4) u68 68),(R u91 Z1390 91)⟩,⟨Z1759,(R u121 (R u91 Z3048 91) 121),(R (R Z7737 u28 28) u44 44),Z1759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1764,(R (R Z3092 u44 44) u64 64),(R (R Z7763 u28 28) u44 44)⟩,⟨(R Z647 u69 69),(R u57 Z2089 57),Z3874,(R Z647 u69 69)⟩,⟨Z1053,(R Z2450 u107 107),Z5562,Z1053⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u20 Z2686 20),(R (R Z6791 u4 4) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R Z297 u69 69),Z1847,Z3231,(R Z297 u69 69)⟩,⟨(R u71 Z745 71),(R u110 Z2173 110),Z4973,(R u71 Z745 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2507,(R (R Z5747 u56 56) u120 120),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1589,(R (R Z2770 u118 118) u125 125),(R (R (R Z6841 u4 4) u28 28) u68 68),Z1589⟩⟩,⟨⟨(R u71 Z370 71),Z1927,Z3615,(R u71 Z370 71)⟩,⟨(R Z809 u76 76),Z2310,(R (R Z5255 u56 56) u120 120),(R Z809 u76 76)⟩,⟨(R u20 Z1187 20),Z2596,Z5868,(R u20 Z1187 20)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z2872 u120 120),(R (R Z6883 u4 4) u68 68),(R (R Z1655 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u71 Z2019 71),Z3760,(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 (R u110 Z2390 110) 126),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R (R Z911 u84 84) u90 90)⟩,⟨(R u91 Z1370 91),Z2651,(R (R Z6741 u4 4) u68 68),(R u91 Z1370 91)⟩,⟨Z1729,(R (R (R u121 Z2964 121) u122 122) u125 125),Z7302,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1803,Z3106,(R u65 Z66 65)⟩,⟨Z653,(R u121 Z2119 121),Z3878,Z653⟩,⟨Z1067,(R (R (R Z2477 u44 44) u46 46) u64 64),Z5632,Z1067⟩,⟨(R (R Z1495 u94 94) u125 125),Z2706,(R (R (R Z6802 u4 4) u44 44) u68 68),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z1858,(R (R Z3258 u125 125) u128 128),(R u71 Z321 71)⟩,⟨(R u71 Z751 71),(R Z2186 u122 122),(R (R Z4988 u56 56) u120 120),(R u71 Z751 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u121 Z2538 121),(R (R Z5776 u56 56) u120 120),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1595,(R u62 Z2789 62),(R (R (R Z6845 u4 4) u28 28) u68 68),Z1595⟩⟩,⟨⟨(R u65 Z421 65),Z1951,Z3620,(R u65 Z421 65)⟩,⟨(R u65 Z845 65),(R u110 Z2322 110),(R (R Z5295 u56 56) u120 120),(R u65 Z845 65)⟩,⟨(R Z1229 u84 84),(R Z2610 u122 122),(R Z6495 u28 28),(R Z1229 u84 84)⟩,⟨(R u65 Z1689 65),(R Z2876 u120 120),(R Z6993 u28 28),(R u65 Z1689 65)⟩⟩,⟨⟨(R u91 Z531 91),Z2030,Z3778,(R u91 Z531 91)⟩,⟨(R (R Z916 u84 84) u90 90),(R u110 Z2396 110),(R (R Z5396 u26 26) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u91 Z1376 91),Z2657,(R (R Z6751 u4 4) u68 68),(R u91 Z1376 91)⟩,⟨Z1746,(R u57 Z3019 57),Z7465,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1817 u67 67) u107 107),(R (R Z3120 u122 122) u128 128),(R u65 Z70 65)⟩,⟨(R u110 Z682 110),(R (R Z2157 u44 44) u46 46),Z3885,(R u110 Z682 110)⟩,⟨(R Z1074 u69 69),(R u110 Z2484 110),(R (R Z5669 u56 56) u120 120),(R Z1074 u69 69)⟩,⟨Z1555,Z2719,(R (R (R Z6808 u4 4) u28 28) u68 68),Z1555⟩⟩,⟨⟨(R u71 Z332 71),(R Z1869 u68 68),Z3337,(R u71 Z332 71)⟩,⟨Z774,Z2285,Z5037,Z774⟩,⟨(R u71 Z1165 71),(R u121 Z2547 121),(R (R Z5832 u56 56) u120 120),(R u71 Z1165 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z2836,(R (R (R Z6859 u4 4) u44 44) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R u110 Z1965 110),Z3710,(R u65 Z428 65)⟩,⟨(R u65 Z853 65),Z2332,(R (R Z5330 u26 26) u90 90),(R u65 Z853 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2642,(R (R Z6716 u4 4) u68 68),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u65 Z1698 65),(R u57 Z2942 57),(R Z7064 u44 44),(R u65 Z1698 65)⟩⟩,⟨⟨Z599,(R Z2077 u120 120),Z3858,Z599⟩,⟨(R (R Z966 u67 67) u84 84),Z2404,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R (R Z966 u67 67) u84 84)⟩,⟨(R u91 Z1384 91),Z2661,(R (R Z6762 u4 4) u68 68),(R u91 Z1384 91)⟩,⟨Z1754,(R u57 (R u43 Z3032 43) 57),(R Z7562 u44 44),Z1754⟩⟩⟩,⟨⟨⟨Z290,Z1824,(R u62 (R u57 Z3130 57) 62),Z290⟩,⟨(R u71 Z733 71),Z2164,Z4930,(R u71 Z733 71)⟩,⟨Z1088,(R u110 Z2493 110),(R (R Z5729 u56 56) u120 120),Z1088⟩,⟨(R u91 Z1584 91),Z2758,(R (R (R Z6829 u4 4) u28 28) u68 68),(R u91 Z1584 91)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1894 u5 5),Z3512,(R u71 Z363 71)⟩,⟨Z798,(R (R Z2292 u76 76) u107 107),(R (R Z5198 u26 26) u90 90),Z798⟩,⟨(R u71 Z1172 71),Z2581,(R (R Z5847 u56 56) u120 120),(R u71 Z1172 71)⟩,⟨Z1638,Z2865,(R (R Z6867 u4 4) u68 68),Z1638⟩⟩,⟨⟨Z440,(R u71 Z2012 71),Z3733,Z440⟩,⟨Z864,(R u126 (R u110 Z2382 110) 126),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),Z864⟩,⟨(R u121 Z1279 121),Z2646,(R (R Z6735 u4 4) u68 68),(R u121 Z1279 121)⟩,⟨Z1712,(R u121 Z2957 121),(R Z7072 u28 28),Z1712⟩⟩,⟨⟨Z631,(R Z2081 u120 120),Z3862,Z631⟩,⟨(R u20 Z983 20),Z2435,(R (R Z5529 u56 56) u120 120),(R u20 Z983 20)⟩,⟨(R u91 Z1391 91),(R u20 Z2670 20),(R (R Z6780 u4 4) u68 68),(R u91 Z1391 91)⟩,⟨Z1760,(R u121 Z3055 121),(R Z7742 u28 28),Z1760⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13796 ok13796)
