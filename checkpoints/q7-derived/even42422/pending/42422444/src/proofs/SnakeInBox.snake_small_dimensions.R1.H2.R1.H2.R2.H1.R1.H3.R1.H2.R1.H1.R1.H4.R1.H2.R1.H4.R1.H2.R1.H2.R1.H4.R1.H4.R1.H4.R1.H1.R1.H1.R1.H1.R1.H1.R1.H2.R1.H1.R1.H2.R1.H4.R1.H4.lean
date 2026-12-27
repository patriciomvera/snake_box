import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s41971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (node (lf 121506840682651) (lf 1144037459983581280) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405487) (lf 8043699252721969889338) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 7231817308207136849932) (lf 15101305051) (lf 15101305051))) (node (node (lf 110511187370117) (lf 3539291) (lf 110511187370117) (lf 110511187370117)) (node (lf 123705863905425) (lf 981870486713974812) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758963909) (lf 1008918473160179788) (lf 13758963909) (lf 13758963909)) (node (lf 135255904026822) (lf 7674566191972782178324) (lf 135255904026822) (lf 135255904026822))) (node (node (lf 7600842271574581133446) (lf 981870486713761803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 59926672416781) (lf 900814489246040108) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 936859781019861066) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 8191120065332397817882) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 900825487650652224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 119852807929908) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 8191102041038283653128) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 8117414155484147122316) (lf 900803493190090776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028256) (lf 7527172407557188288576) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424395685918) (lf 828753600296828940) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 12013838499) (lf 8043681221830785957916) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1117012562409111638) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949866) (lf 8560181044298291658772) (lf 1949866) (lf 1949866))) (node (node (lf 10805715081) (lf 1008900883591462956) (lf 10805715081) (lf 10805715081)) (node (lf 103915460010125) (lf 1116987273641639980) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 7674476113383164837896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153058410315186360) (lf 8560226083593100328986) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893641) (lf 109956800512007) (lf 1677893641) (lf 1677893641)) (node (lf 136902151184537) (lf 1008908577555300406) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376054807) (lf 1044936277747367944) (lf 6376054807) (lf 6376054807)) (node (lf 3424531) (lf 855785096081817648) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 14966595743) (lf 9150485864056349065240) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695665) (lf 1008911876090413120) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338081) (lf 1044936278015803404) (lf 6510338081) (lf 6510338081))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2617548809) (lf 9372062967922403770396) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 1071933684980760588) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 891813891356016662) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 136348770959412) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 139646432886836) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 828744803935240200) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544902529086) (lf 1044936279357980704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 828750302635278472) (lf 1144026463994478603) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911276715) (lf 112155823800374) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967253) (lf 8560289124092278980616) (lf 8120967253) (lf 8120967253)) (node (lf 3293467) (lf 936853188446388286) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 87046201075363972919820304) (lf 6862963500321660567580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1144024264971288648) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214430625952) (lf 828744804740546580) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 647215) (lf 837753097467133963) (lf 647215) (lf 647215)) (node (lf 10994520702000933650442) (lf 1008900880973873196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 101166210834470) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7010483408616565243930) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371656237074) (lf 136347495350279) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477615) (lf 918844280247222324) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 7305631303900850290696) (lf 6510223439) (lf 6510223439)) (node (lf 17249067201) (lf 828759099465662500) (lf 17249067201) (lf 17249067201))) (node (node (lf 6862900449933387776138) (lf 123154631229526) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 1144050653250650166) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002650) (lf 8781316788803793485836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457321) (lf 8560226103384309628990) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548869) (lf 3408183) (lf 548869) (lf 548869)) (node (lf 121506572230797) (lf 9150287705672744402968) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117023) (lf 981886979388637242) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304989) (lf 8191048000041778364428) (lf 15101304989) (lf 15101304989))) (node (node (lf 900799099506311300) (lf 3277151) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8264866511433774596240) (lf 8043618171436002656284) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630279) (lf 9371954907919625748556) (lf 1630279) (lf 1630279)) (node (lf 135255903748262) (lf 828753600833699860) (lf 135255903748262) (lf 135255903748262))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 3288473613) (lf 3288473613)) (node (lf 11068532859376786292748) (lf 9371846803936382615596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162573) (lf 1071978764957499486) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800631) (lf 8191147086930162090010) (lf 8523800631) (lf 8523800631))) (node (node (lf 83573018345606) (lf 105558753935371) (lf 83573018345606) (lf 83573018345606)) (node (lf 3959840803) (lf 1008926169741606964) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 7010555456314998652936) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 2214846487) (lf 1143997876691976216) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 8265042170506912530496) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195679) (lf 7305676342096147333132) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 801734203301724323) (lf 9150503880653881835548) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 44535120453641) (lf 1144050653250650198) (lf 44535120453641) (lf 44535120453641)) (node (lf 893005) (lf 7305604289999667413014) (lf 893005) (lf 893005))) (node (node (lf 14027071633) (lf 3624304651) (lf 14027071633) (lf 14027071633)) (node (lf 846771849111306380) (lf 9150593961442522431532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936861435992506508) (lf 5903624711100845686792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1040507) (lf 8560027928508030550048) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 981894679258415176) (lf 101715094462613) (lf 101715094462613)) (node (lf 136352328261784) (lf 105558753935414) (lf 136352328261784) (lf 136352328261784)) (node (lf 103367511432038389123694614) (lf 8191210127429340741640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3277077) (lf 7453340386469849055280) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 12819095703) (lf 83568655761432) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 9150566950839874437184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212113) (lf 8191210129628363997196) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7046750217) (lf 94563771777068) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 909808496441638932) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944145) (lf 1071957876451164182) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013756563) (lf 105557411676171) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 102260353220660) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 8191029983444245594120) (lf 14027448519) (lf 14027448519)) (node (lf 141304358887647) (lf 8560145022098342395936) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85231410240267290920763402) (lf 119852807913479) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 119852807913526) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120868889) (lf 6051198665889813790732) (lf 8120868889) (lf 8120868889)) (node (lf 3440925) (lf 936857586492899398) (lf 3440925) (lf 3440925)))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 106113677910173) (lf 9150359765465805717532) (lf 106113677910173) (lf 106113677910173)) (node (lf 945866985711370435) (lf 1144024264971305032) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15570862244) (lf 6125012668180596998164) (lf 15570862244) (lf 15570862244))) (node (node (lf 1302673) (lf 83571944112152) (lf 1302673) (lf 1302673)) (node (lf 12550774955) (lf 837764094328520748) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 891809491497566256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007699) (lf 7674566195271317061658) (lf 1007699) (lf 1007699))) (node (node (lf 702645114753925252) (lf 864793387331960843) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477613) (lf 1008916274136809524) (lf 4362477613) (lf 4362477613)) (node (lf 6510223377) (lf 6272631650169745866760) (lf 6510223377) (lf 6510223377)) (node (lf 1157564758855778496) (lf 1044936279626416164) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 8043618172539877081226) (lf 136348770959446) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211759) (lf 864793388808405050) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350219) (lf 7305586270103599759372) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260715) (lf 8191291225207982391364) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 103914654638221) (lf 9150359763266782461976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287689390) (lf 1008908577555529786) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690034775) (lf 6125039685380314759180) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 8265006124671490523280) (lf 864776895999770652) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027664488512367419398) (lf 136347495612500) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 860233) (lf 8191147083631627206676) (lf 860233) (lf 860233))) (node (node (lf 5435957257) (lf 837764092583575563) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511147) (lf 9150503889449974857772) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531337228) (lf 5903588682303826657288) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2089207) (lf 1044936278955327514) (lf 2089207) (lf 2089207))) (node (node (lf 18143619768341) (lf 105562445103168) (lf 18143619768341) (lf 18143619768341)) (node (lf 102266595197074) (lf 1144037459110920244) (lf 102266595197074) (lf 102266595197074)) (node (lf 6107586579) (lf 7674638242969750470664) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 7674728331454972461094) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 4228112411) (lf 9150422813661565763608) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 918839882871832640) (lf 141300197744825) (lf 141300197744825)) (node (lf 1144037465621479630) (lf 828759097855049740) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29140078338053) (lf 1144000075715477532) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436416069) (lf 9372063005305799114848) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 7674566193072293806102) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 112155286732811) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 105557411676212) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 7231790284410349322248) (lf 1695823) (lf 1695823)) (node (lf 208915397509228) (lf 7674593220167616217120) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 88520954912905) (lf 1117002668079775816) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957909034) (lf 1116998268757737526) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5839167513) (lf 8191237149027105013768) (lf 5839167513) (lf 5839167513)) (node (lf 3227927) (lf 7305793455477668479024) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 53328528793629) (lf 1008889885857857560) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602263833815416992) (lf 918844280784126024) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490593) (lf 7674737324360576057356) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (node (lf 7046832137) (lf 1144008871808237612) (lf 7046832137) (lf 7046832137)) (node (lf 128107132035269) (lf 936831193717538838) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726385) (lf 7674737329858134196246) (lf 7315726385) (lf 7315726385))) (node (node (lf 29139004497941) (lf 112155286749195) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 1144016568389681204) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 7674737335355692335136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008792731) (lf 123154631229524) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 119852807929910) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120770585) (lf 828743704692031500) (lf 8120770585) (lf 8120770585)) (node (lf 3178785) (lf 999913478834339920) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3227993) (lf 1122439) (lf 1122439)) (node (lf 123708011454623) (lf 981870486713958428) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927431) (lf 7305604288900155785236) (lf 16040927431) (lf 16040927431))) (node (node (lf 1433739) (lf 774704900767711243) (lf 1433739) (lf 1433739)) (node (lf 12550758563) (lf 864785692092792876) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1044931878425788464) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 8560027925209495666714) (lf 2023635) (lf 2023635))) (node (node (lf 85772108734596) (lf 900822189384204346) (lf 85772108734596) (lf 85772108734596)) (node (lf 106114751783085) (lf 981896874993221684) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 7674584199774221926408) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1117012562409111563) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 9371810782835944980538) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 8781325796003048243212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 8560289163674697580624) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 6936696433977169445004) (lf 1008889885857579032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1144019321196232862) (lf 9371927876426256826426) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451407) (lf 7305631306099873546252) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 2886000675) (lf 9371810766343270563868) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 1144034160575987796) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712016073) (lf 7305793440084505690132) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731940489) (lf 94563637493771) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 1008900880974118956) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 6493884492663606050824) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303956299961) (lf 7674737332057157451802) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214797335) (lf 1116998268757737483) (lf 2214797335) (lf 2214797335)) (node (lf 1387172460461588500) (lf 918836583665713206) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5704818709) (lf 882806691161735176) (lf 5704818709) (lf 5704818709)) (node (lf 3244303) (lf 1044936280029069354) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 6375858207) (lf 9371810764144247308312) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 1008911876090396736) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144037465621381278) (lf 8191147079233580695564) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 792710508083281932) (lf 4899512329) (lf 4899512329)) (node (lf 1958095) (lf 828759098526138390) (lf 1958095) (lf 1958095))) (node (node (lf 82814444134824463330082835) (lf 119852807651339) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 5771804724) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 8559955857719852957704) (lf 7449747535) (lf 7449747535)) (node (lf 17181671612) (lf 7674638256163890004000) (lf 17181671612) (lf 17181671612))) (node (node (lf 6789122479188201341064) (lf 112155958018059) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124557991190806554) (lf 981894675969933366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120885321) (lf 8560181037701221892104) (lf 8120885321) (lf 8120885321)) (node (lf 3162395) (lf 8191291214212866113584) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293661) (lf 9150593950447406153752) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 109956934828104) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714698912) (lf 8781559983183671934988) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 385035) (lf 94567060045835) (lf 385035) (lf 385035)) (node (lf 25841543503907) (lf 918828887084285996) (lf 25841543503907) (lf 25841543503907)) (node (lf 936859236700815496) (lf 936836691275677728) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657385143260282928) (lf 6051252716781923729434) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46732801187861) (lf 5771804683) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719405) (lf 981890277923356724) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 6125039683181291503624) (lf 16040845519) (lf 16040845519)) (node (lf 1153061708313116862) (lf 8781587015776552484896) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073885339) (lf 139646433132555) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 1008926169741606966) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449651839000) (lf 7453151215494289850380) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3326241) (lf 7674728344649111994430) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 106113677893777) (lf 864776894657511452) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868503918762827780) (lf 981896874993287244) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15637995687) (lf 828750302298767380) (lf 15637995687) (lf 15637995687))) (node (node (lf 1695879) (lf 864776894657298443) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 936853183950094398) (lf 14698504387) (lf 14698504387)) (node (lf 991349) (lf 6494019610548032061466) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 981886979388424203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409680) (lf 119852807913524) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265082710607389065360) (lf 7010510420318724866056) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305586188) (lf 1117015860944044043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823216672815) (lf 8265042167208377647162) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867162) (lf 6272586616372495335436) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522861))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 86322065875085) (lf 1144050653250650123) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 8265060181606887161914) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 7305604284502109274124) (lf 14832853197) (lf 14832853197))) (node (node (lf 110511187435657) (lf 3162463) (lf 110511187435657) (lf 110511187435657)) (node (lf 123708011454617) (lf 1116978477548355612) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495621) (lf 1117004865827684428) (lf 13490495621) (lf 13490495621)) (node (lf 135255904026790) (lf 8191075026037589147668) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 1187857) (lf 1008892084880637963) (lf 1187857) (lf 1187857)) (node (lf 59926403915789) (lf 8043681230626878980140) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 999910175803162698) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 7010555466210603302938) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421443301523) (lf 900825483422728203) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 123151745466420) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 6494019600652427411464) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 8117414157133615890572) (lf 83568521297944) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441187619047604256) (lf 900825484228100160) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658223678075989245982) (lf 7305658327697637818380) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1144034160575987798) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973564586) (lf 7674755343157132083220) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879456905) (lf 1008900880973791243) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580123812) (lf 1144008871808516140) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301325) (lf 8559919828922833928200) (lf 121510062301325) (lf 121510062301325)) (node (lf 140754200477880) (lf 8781587012478017601562) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214797321) (lf 109960223178824) (lf 2214797321) (lf 2214797321)) (node (lf 12886417560) (lf 1116994970222805046) (lf 12886417560) (lf 12886417560)) (node (lf 7986667591) (lf 7231979435594699227144) (lf 7986667591) (lf 7986667591)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 10671579287) (lf 918817892505059352) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 1116998268757917760) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 7305766414088694906892) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7046750245) (lf 900814488306352172) (lf 7046750245) (lf 7046750245)) (node (lf 7047028745) (lf 1071933685383413772) (lf 7047028745) (lf 7047028745)) (node (lf 17114718383) (lf 936849887629803542) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 139646432870411) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 864793387331960884) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902398014) (lf 7305766425083811184672) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828750302635262088) (lf 9060401236) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911276699) (lf 981896874993221686) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510256153) (lf 5534689831825006821388) (lf 6510256153) (lf 6510256153)) (node (lf 3326235) (lf 1044939579503476798) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 87046201075363972919787536) (lf 7084324429206577840156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 981894675970048072) (lf 13624729795) (lf 13624729795)) (node (lf 15637979301) (lf 7305586274501646270484) (lf 15637979301) (lf 15637979301))) (node (node (lf 81605370723245044590002182) (lf 864774695634010123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468587) (lf 1116987273641377836) (lf 11745468587) (lf 11745468587)) (node (lf 50033081294923) (lf 101166881873968) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007735) (lf 7231844337501482516506) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657363) (lf 136347495350283) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477613) (lf 109956800512052) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 7674566185375712411656) (lf 5436448841) (lf 5436448841)) (node (lf 17249018081) (lf 7305703376888051138596) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 136347495612423) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 7379562422871689527354) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844702937114) (lf 5682272791614206427148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162411) (lf 8560289153779092930622) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 88521223348365) (lf 774702704428941336) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551866543) (lf 1008908577555513402) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832738461) (lf 8559982881516640485388) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803497552822404) (lf 3318163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8265006124671624773784) (lf 9150422815860589019164) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98530627489893313900199942) (lf 9372062994310682837068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 7305658332095684329492) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 1144000075715018763) (lf 5435957261) (lf 5435957261)) (node (lf 11068532857727317475340) (lf 918828887755554860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 5460866824533992112136) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986667575) (lf 8560081968405024210970) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871620378758) (lf 105562445086784) (lf 86871620378758) (lf 86871620378758)) (node (lf 3959840787) (lf 1117012562409111604) (lf 3959840787) (lf 3959840787)) (node (lf 5839151171) (lf 7231916385199915925512) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 7674701309857208188966) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 4228128799) (lf 7084387477402337886232) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 9150485886046581620800) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202833862863) (lf 7453250294686092181516) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351717) (lf 85767679016988) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 9150593986731289870426) (lf 7047028807) (lf 7047028807)) (node (lf 892973) (lf 7674539171474529533974) (lf 892973) (lf 892973))) (node (node (lf 14027202705) (lf 102258474123275) (lf 14027202705) (lf 14027202705)) (node (lf 846773498580074636) (lf 9371954890327439704108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 6124985639985762959368) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007707) (lf 6494001599448057430048) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929289) (lf 1008916276754251848) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 105558888153142) (lf 1531963) (lf 1531963)) (node (lf 6510272597) (lf 8560145008904202862600) (lf 6510272597) (lf 6510272597)) (node (lf 3326229) (lf 7674701315354766327856) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 14966579351) (lf 1008889885857841176) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545760) (lf 9150593972437638709312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212065) (lf 7674728317161321299980) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 3288637449) (lf 981879282806980652) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035271) (lf 936830094205911060) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944113) (lf 7305766419586253045782) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161240211) (lf 105562444922934) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 981886979388424244) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 8559964864919107715080) (lf 14966989007) (lf 14966989007)) (node (lf 141304358887615) (lf 7305793446681575456800) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85232590831888008332066826) (lf 119852807913483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 123151745450038) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120967241) (lf 6124985642184786214924) (lf 8120967241) (lf 8120967241)) (node (lf 3473693) (lf 999907981276201030) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (node (lf 123705863954589) (lf 9371720694350722990108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 1605796) (lf 828747003763834900) (lf 1605796) (lf 1605796))) (node (node (lf 1433745) (lf 1008889888475185176) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 9150422824656682041388) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 909823890007081008) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007667) (lf 8191075029336124031002) (lf 1007667) (lf 1007667))) (node (node (lf 85772108734610) (lf 864793392365174842) (lf 85772108734610) (lf 85772108734610)) (node (lf 532529) (lf 1117002666804314164) (lf 532529) (lf 532529)) (node (lf 101553310987325458780586000) (lf 828752500516749320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 7674701308757696561188) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 139647037456470) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 8043645209526441345082) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350171) (lf 7453160222693544607756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 7674755370644922777670) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 121506840682637) (lf 900803493190074392) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019871287689374) (lf 1116994970223034426) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 69825498701915) (lf 828750301761896460) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 1335331) (lf 864776896133988380) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 139646433149012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032777) (lf 8560081965106489327636) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288604689) (lf 864785695515344940) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 9371864818334892130348) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 6051162634893771505672) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 7674701303260138422298) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 981890277923356683) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387172460461703204) (lf 1144050653250650164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 8191147077034557440008) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7674737338654227218470) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 6375596059) (lf 9371783742546483036184) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 9150503900445091135552) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 7231916387398939181068) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185315) (lf 981870486714236956) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 792708309462679560) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735087) (lf 8191075027137100775446) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 5637570571) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 109955995058228) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 7305577260705321746440) (lf 5436465227) (lf 5436465227)) (node (lf 2105565) (lf 8560036935707285307424) (lf 2105565) (lf 2105565))) (node (node (lf 101715631349909) (lf 1144024265575612488) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 918844280247222326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510272585) (lf 7453376393276635529224) (lf 6510272585) (lf 6510272585)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 1116976278525362200) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 8191246158425383026700) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (node (lf 1333122667527847972) (lf 837764092583657516) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912455598217) (lf 765696606900404250) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047094321) (lf 8191246163922941165590) (lf 7047094321) (lf 7047094321))) (node (node (lf 46731190542357) (lf 5637586955) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 900825483422728244) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 7674539163777948139528) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708850118878) (lf 8560181050895361425440) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 120407194837147) (lf 136348502523988) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 123151745466422) (lf 12953559227) (lf 12953559227)) (node (lf 12691792315561036808216) (lf 7010429357724455305228) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211553) (lf 1044949475108126800) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 88521223381137) (lf 1116978477548339228) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953832472922519257092) (lf 9371954905720602493000) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927399) (lf 7674539170375017906196) (lf 16040927399) (lf 16040927399))) (node (node (lf 1695883) (lf 85765396856843) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 864785692227010604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 1044931878828441648) (lf 14698520779) (lf 14698520779)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 918836583665713163) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 1008918473160097844) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 6272640657369000624136) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1117012563684425818) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148511) (lf 900822185693216826) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245001371) (lf 5903651734897633214476) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 1116976278525083672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 9150593969139103825978) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 7674566187574735667212) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 3422904355) (lf 7527172387765978988572) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 1117015860944044116) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 7674728321559367811092) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805715085) (lf 94567060389932) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511141) (lf 1116987273641623596) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 828739306377019400) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456441) (lf 8191246166121964421146) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910025) (lf 1144019866924613643) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 102260219002934) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308434414017740820) (lf 891813890416492552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 7453340383171314171946) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829787) (lf 900803493995544600) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171361) (lf 1116998268757901376) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144036915530023070) (lf 8560081960708442816524) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 10846928735012479320070) (lf 9150566931048665137180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 792710508485935116) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958063) (lf 7305703369191469744150) (lf 1958063) (lf 1958063))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 119852807667764) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 6051207670890045292552) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 8560081971703559094304) (lf 2089087) (lf 2089087))) (node (node (lf 720660063086346376) (lf 981896874993221643) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105016045559979) (lf 1008916274136809526) (lf 105016045559979) (lf 105016045559979)) (node (lf 5839069209) (lf 7674755336560062316552) (lf 5839069209) (lf 5839069209)) (node (lf 3195163) (lf 8560226095687728234544) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 10000375941) (lf 10000375941)) (node (lf 87045020344130017658339344) (lf 9371954879332323426328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6644359235) (lf 981894675970031688) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564941984) (lf 8191291194421656813580) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 385031) (lf 9060401163) (lf 385031) (lf 385031)) (node (lf 90067113590792198824411146) (lf 94563637575724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 999887086058979360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657385142991847472) (lf 6125039693076896153626) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46732801122309) (lf 119852807667723) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416622125) (lf 1008911876090232884) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 6493974564656153624584) (lf 1712209) (lf 1712209)) (node (lf 1148553160883421374) (lf 8560289137286418513952) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407194820755) (lf 119852807929867) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 1117012562409111606) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 7674737351848366751806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899151881) (lf 3440987) (lf 4899151881) (lf 4899151881)) (node (lf 123705863938193) (lf 900805692213346332) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 1008918473160163404) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577847495) (lf 7010483405318030360596) (lf 16577847495) (lf 16577847495))) (node (node (lf 1433759) (lf 85767544340491) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 936856482887630916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958549) (lf 7010528444612839030810) (lf 958549) (lf 958549))) (node (node (lf 84023517438318590189256710) (lf 1008908580172857402) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864788446912544912) (lf 123151745450036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 7231871349203642138632) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 1117015862219309152) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 9150485882748046737466) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253801626) (lf 6493947545257412608012) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 103914386186389) (lf 702645110390882328) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200686117051) (lf 9150503897146556252218) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853149) (lf 7453178237092054122508) (lf 14832853149) (lf 14832853149))) (node (node (lf 684626317392527492) (lf 3211615) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 123708011454609) (lf 1144000075715231772) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931077) (lf 9150566957436944203852) (lf 13758931077) (lf 13758931077)) (node (lf 130857454583974) (lf 7305649324896429572116) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 1140957193) (lf 1116978477548142599) (lf 1140957193) (lf 1140957193)) (node (lf 11068262641749675245580) (lf 8265042159511796252716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551710733) (lf 999913474338046032) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 7453277323980437848090) (lf 8121147447) (lf 8121147447))) (node (node (lf 711652314142883974) (lf 918839882200645643) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 136347495612468) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 7305676339897124077576) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 83568655515672) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 900825484362317888) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 8560036924712169029644) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 42333143932933) (lf 3539313) (lf 42333143932933) (lf 42333143932933)) (node (lf 12013854883) (lf 9371846795140289593372) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1117015860944044118) (lf 5436416071) (lf 5436416071)) (node (lf 1654954) (lf 8191291198819703324692) (lf 1654954) (lf 1654954))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 14026940553) (lf 14026940553)) (node (lf 792728653582860428) (lf 8265123224305089069100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 5534689829625983565832) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905708339384) (lf 8781650062872800903194) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88520954929301) (lf 981894675969933319) (lf 88520954929301) (lf 88520954929301)) (node (lf 16644571321) (lf 900825483422728246) (lf 16644571321) (lf 16644571321)) (node (lf 5839052823) (lf 7305766411889671651336) (lf 5839052823) (lf 5839052823)) (node (lf 3195157) (lf 936849889374634032) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 12819095707) (lf 8265060162915189489688) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 1144019866924793920) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510223393) (lf 7453340366678639755276) (lf 6510223393) (lf 6510223393))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288653833) (lf 918828887084269612) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614661) (lf 792714906532446228) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976937) (lf 999900282413105174) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013723795) (lf 139647305891892) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 900822184887795764) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544365527102) (lf 7674701306558673305632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 5772050443) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1117004865827602486) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120868937) (lf 5682263784414951669772) (lf 8120868937) (lf 8120868937)) (node (lf 3375389) (lf 891820490707484740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 87046201075363972785569808) (lf 774704903452196892) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161600707) (lf 1008916274136924232) (lf 14161600707) (lf 14161600707)) (node (lf 1900740) (lf 7674521155976508391444) (lf 1900740) (lf 1900740))) (node (node (lf 1187979) (lf 900803497418096664) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 1144008871808253996) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 101166881923120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7305631313796454940698) (lf 974931) (lf 974931))) (node (node (lf 86321931657349) (lf 139646432886795) (lf 86321931657349) (lf 86321931657349)) (node (lf 401453) (lf 109956934729780) (lf 401453) (lf 401453)) (node (lf 6510223437) (lf 8191075019440519381000) (lf 6510223437) (lf 6510223437)) (node (lf 17249018049) (lf 7674638258362913259556) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539944263818) (lf 136348502523990) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 7527136375461634375738) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696388194831515674) (lf 6272568601973985820684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 103914654638229) (lf 774702704563159064) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200551866527) (lf 1116994970223018042) (lf 140200551866527) (lf 140200551866527)) (node (lf 1008927827197264028) (lf 8781343810401557757964) (lf 1008927827197264028) (lf 1008927827197264028))) (node (node (lf 900803498022609030) (lf 3342687) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8265006124671624773776) (lf 9371783744745506291740) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027628456416746422278) (lf 119852807929940) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032777) (lf 8560036929110215540756) (lf 8121032777) (lf 8121032777))) (node (node (lf 2214731785) (lf 94561490010123) (lf 2214731785) (lf 2214731785)) (node (lf 11068532859376786243596) (lf 8043699245025388494892) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386436) (lf 5534653800828964536328) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114800375) (lf 936849887898239002) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871553228934) (lf 105562176667712) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550824099) (lf 1144034160575987764) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 7305703361494888349704) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 8560145025396877279270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 6375612447) (lf 837753099212242968) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 9371846814931498893376) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862815) (lf 8191120057635816423436) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140078338083) (lf 1008892084881096732) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528713) (lf 9371954915616207143002) (lf 4899528713) (lf 4899528713)) (node (lf 7315497005) (lf 828750302432985110) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252833928) (lf 105557411659787) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 6493920521460625080328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007675) (lf 828753601639006240) (lf 1007675) (lf 1007675))) (node (node (lf 101715631349911) (lf 1008916274136809483) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576115739) (lf 981890277923356726) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839167561) (lf 7305793433487435923464) (lf 5839167561) (lf 5839167561)) (node (lf 3162391) (lf 8191210149419573297200) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 14966841503) (lf 1116976278525345816) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595480224) (lf 9371954901322555981888) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490641) (lf 8560172032700990390284) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 7046832165) (lf 1008900880973856812) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614601) (lf 792716006044074006) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449747505) (lf 7305793441184017317910) (lf 7449747505) (lf 7449747505))) (node (node (lf 7748434236364146507923) (lf 109960223064118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 1008908577555300404) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 5903651732698609958920) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388959) (lf 7674728328156437577760) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 123154362794068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 136347495596086) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510157849) (lf 6272559594774731063308) (lf 6510157849) (lf 6510157849)) (node (lf 3490077) (lf 1044943977549987910) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3178841) (lf 319495) (lf 319495)) (node (lf 106113677910169) (lf 85767544537116) (lf 106113677910169) (lf 106113677910169)) (node (lf 42336097181763) (lf 9150566955237920948296) (lf 42336097181763) (lf 42336097181763)) (node (lf 15570862244) (lf 7010456383720266088468) (lf 15570862244) (lf 15570862244))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 9371783753541599313964) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 999895882152001584) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 7305649328194964455450) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 900822189115768890) (lf 83572884127876) (lf 83572884127876)) (node (lf 401425) (lf 1144024264971190324) (lf 401425) (lf 401425)) (node (lf 123709085573325) (lf 7305649318299359805448) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7674737337554715590692) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 139646433148939) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956079) (lf 8265006138411358617658) (lf 69823350956079) (lf 69823350956079)) (node (lf 121510733373595) (lf 7674521151578461880332) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 8191291226307494019142) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 103914386137229) (lf 83568521281560) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371810785588751483038) (lf 1144016568389910586) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701911) (lf 7010483400919983849484) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 352267) (lf 3162479) (lf 352267) (lf 352267)) (node (lf 2617548835) (lf 8043645193033766928412) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 1008926169741606996) (lf 13490512067) (lf 13490512067)) (node (lf 2040041) (lf 936849887495585812) (lf 2040041) (lf 2040041))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 94563772039212) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 6124949611188743929864) (lf 121510062301387) (lf 121510062301387)) (node (lf 1693419988264583272) (lf 8560145018799807512602) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1677910037) (lf 1008911876090232843) (lf 1677910037) (lf 1677910037)) (node (lf 1387172460461703188) (lf 864793387331960886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 8560081958509419560968) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 8560181054193896308774) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 4228112407) (lf 8265006119719660945432) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 105558888316992) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144037465621479582) (lf 7305703363693911605260) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185285) (lf 1008892084881113116) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 999873891919446024) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648386740299874350) (lf 828753600967917590) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812127763) (lf 9060401204) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 112155286749236) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 7674512142180183867400) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 7305676353091263610912) (lf 2105533) (lf 2105533))) (node (node (lf 101715094446217) (lf 1144024265844047944) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957843482) (lf 109956800512054) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967255) (lf 7674737322161552801800) (lf 8120967255) (lf 8120967255)) (node (lf 3293463) (lf 7674737344151785357360) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 1143997876692238360) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 9150503904843137646664) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 8781541968785162420236) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 1333122667527831560) (lf 864785690750533676) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128106595131529) (lf 936833392740794394) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657385143260479568) (lf 7674755344256643710998) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801155093) (lf 9328820278) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 105558753935412) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 8191047997842755108872) (lf 14966972615) (lf 14966972615)) (node (lf 1153061708850118846) (lf 8191291205416773091360) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 102814874558611) (lf 136347495596043) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 136347495612470) (lf 12685107373) (lf 12685107373)) (node (lf 12691900401952093700120) (lf 7231790286609372577804) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3244321) (lf 1044957171689521246) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3342681) (lf 1368199) (lf 1368199)) (node (lf 106113677893785) (lf 1144000075715215388) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953868501719538221060) (lf 9372062992111659581512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577798343) (lf 6051252713483388846100) (lf 16577798343) (lf 16577798343))) (node (node (lf 1302663) (lf 85765531074571) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 8043645201829859950636) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 114361558278224) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 7305658335394219212826) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 102260219002891) (lf 47832447000599) (lf 47832447000599)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 6494001586253917896712) (lf 123709085524113) (lf 123709085524113)) (node (lf 3350935) (lf 7010555472807673069606) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 1144034160575987723) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705591) (lf 900822185827434554) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 6051225687487578062860) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)))) (node (node (node (node (lf 1106053) (lf 3309887) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939732) (lf 837753097467379736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356162593) (lf 9371954898024021098554) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 8560027917512914272268) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1400971) (lf 3375473) (lf 1400971) (lf 1400971)) (node (lf 11208532131) (lf 900805693018800156) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1144037459110920276) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 7674737328758622568468) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 94563771711499) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 1144008871808499756) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 7231754255613330292744) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303956185273) (lf 7674755346455666966554) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619751945) (lf 1144019867797536832) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 102260353220662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151175) (lf 936849886690279432) (lf 5839151175) (lf 5839151175)) (node (lf 3293455) (lf 8191210146121038413866) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 10805829783) (lf 900803494129762328) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 1144019866924777536) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 891813890684928012) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 95668720124038) (lf 9150593952646429409308) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047094345) (lf 936825696159399948) (lf 7047094345) (lf 7047094345)) (node (lf 17114718415) (lf 7674638250666331865110) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 136347495333895) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 123151745204276) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 6124994647185017716744) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 891813892027105312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 828750302635278484) (lf 1008918473160097803) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105016045559963) (lf 1117002666804314166) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120885273) (lf 8191291192222633558024) (lf 8120885273) (lf 8120885273)) (node (lf 3244315) (lf 8560289146082511536176) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 87046200935750735069642768) (lf 9372062965723380514840) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 1008916274136907848) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005126304) (lf 8781587004781436207116) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 385055) (lf 702645113813434392) (lf 385055) (lf 385055)) (node (lf 10994466657705893576714) (lf 94563771793452) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249747592) (lf 792724802137096230) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657384043480219696) (lf 6272613645666841002010) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 83417800140907063963435012) (lf 123154362794038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 1116998268757737524) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 828750301493461000) (lf 5436465229) (lf 5436465229)) (node (lf 17249067257) (lf 828753601907441700) (lf 17249067257) (lf 17249067257))) (node (node (lf 120409073901723) (lf 123154362794070) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 1117015860944044086) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 8560199081786545356862) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3473755) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 123708011454621) (lf 85767544553500) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495683) (lf 1117004865827668044) (lf 13490495683) (lf 13490495683)) (node (lf 16577847463) (lf 7231844334202947633172) (lf 16577847463) (lf 16577847463))) (node (node (lf 1695903) (lf 85770967367708) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 936857581996605510) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 7453250302382673575962) (lf 958517) (lf 958517))) (node (node (lf 84023517546404981246148614) (lf 1116994970222805003) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105564995960976) (lf 136347495596084) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322190992) (lf 7305658325498614562824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 1144037459715145824) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608856825886) (lf 9371846811632964010042) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 990912328639266970) (lf 828747003226963980) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 103914386186381) (lf 8264843990133075312664) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117039) (lf 102260353433658) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 7674539165976971395084) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3244383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7084274890716363292816) (lf 7084387479601361141788) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 918844288368394372) (lf 9150593979034708475980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135255501095078) (lf 6494001592850987663380) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 2214731789) (lf 1116978477548142603) (lf 2214731789) (lf 2214731789)) (node (lf 11068532859376786292772) (lf 9150485875051465343020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 1071971068376105040) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 7674638252865355120666) (lf 8523800663) (lf 8523800663))) (node (node (lf 711652314142883974) (lf 105562176651328) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959873587) (lf 139646433148980) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 1044936279760633894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 2214846491) (lf 1116976278525100056) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 8043681241621995257920) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862875) (lf 7010528436916257636364) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013887651) (lf 8043699236229295472668) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1144037459110920278) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973564586) (lf 828747003898052630) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879587985) (lf 1144008871808172043) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123788) (lf 9150566939844758159404) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769924) (lf 5682263782215928414216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140754200363192) (lf 7305649331493499338784) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 84122774184073) (lf 981894675969933323) (lf 84122774184073) (lf 84122774184073)) (node (lf 16644513944) (lf 918839882200645686) (lf 16644513944) (lf 16644513944)) (node (lf 52232641372183) (lf 7674701293364533772296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 1044936280431722544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 7121298999747529801888) (lf 8265123235300205346880) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1585320401457250336) (lf 7674701295563557027852) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7046832167) (lf 94563637559340) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147973) (lf 101165002874900) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976881) (lf 1044936278686892054) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161207443) (lf 102258474139659) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 102260219002932) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 7674521149379438624776) (lf 14027448523) (lf 14027448523)) (node (lf 141304358953199) (lf 8191210140623480274976) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 50031738724379) (lf 9328836692) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 5772050486) (lf 102816351084699) (lf 102816351084699)) (node (lf 5704851481) (lf 5903624713299868942348) (lf 5704851481) (lf 5704851481)) (node (lf 3391773) (lf 1044942878038360132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 88521357631641) (lf 8043555121041219354652) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161633475) (lf 1117002666804428872) (lf 14161633475) (lf 14161633475)) (node (lf 1900708) (lf 6051225691885624573972) (lf 1900708) (lf 1900708))) (node (node (lf 1187975) (lf 83571944095768) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 7084387488397454164012) (lf 11611234467) (lf 11611234467)) (node (lf 12175202411205714526218) (lf 855780694075883568) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 7453205266386399789082) (lf 974899) (lf 974899))) (node (node (lf 702645114753925252) (lf 139647305891894) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737416605713) (lf 981894675969933364) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223433) (lf 8560009900915381501960) (lf 6510223433) (lf 6510223433)) (node (lf 17248821441) (lf 855785095276511268) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 136347495612427) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956091) (lf 864793388674187322) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825607806998102042) (lf 7010438364923710062604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244331) (lf 8191246189211708604484) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 121506840682645) (lf 8043555118842196099096) (lf 121506840682645) (lf 121506840682645)) (node (lf 864796144299262110) (lf 1144016568389894202) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 8265006124671624741008) (lf 7379562406379015110684) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027664485213765386246) (lf 123151745466452) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 991337) (lf 7305703368091958116372) (lf 991337) (lf 991337))) (node (node (lf 3288473609) (lf 94561624227851) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 5682227753418909384712) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2040055) (lf 999900282681540634) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 105558888153099) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 1117015860944044084) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 7453277314084833198088) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 7305793449980110340134) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 2080595991) (lf 837753099346460696) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 918839882737614912) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612367) (lf 8781415867995595816972) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557138469) (lf 1116978477548601372) (lf 3557138469) (lf 3557138469)) (node (lf 57729259986953) (lf 9372063002007264231514) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 109955995041803) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 102258474139700) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989720716) (lf 828743704423596040) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007725) (lf 7305658338692754096160) (lf 1007725) (lf 1007725))) (node (node (lf 101715094462601) (lf 1117002667811340360) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 1008911876090232886) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885333) (lf 7674728314962298044424) (lf 8120885333) (lf 8120885333)) (node (lf 3211543) (lf 8560145030894435418160) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 1318945) (lf 1143997876692221976) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 9372062987713613070400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025113761) (lf 7453376395475658784780) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 7046733833) (lf 1116987273641361452) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147913) (lf 909809595953266710) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726417) (lf 7674728322658879438870) (lf 7315726417) (lf 7315726417))) (node (node (lf 1220629) (lf 109960491499574) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 1116994970222805044) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 6493947543058389352456) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388927) (lf 8191237162221244547104) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87421711769747) (lf 123151745449995) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 139646433132598) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120967193) (lf 6493920523659648335884) (lf 8120967193) (lf 8120967193)) (node (lf 3522845) (lf 1044946176573243466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 123705863954585) (lf 85767678754844) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 9371927884122838220872) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847529) (lf 7231817312605183361044) (lf 16577847529) (lf 16577847529))) (node (node (lf 1302667) (lf 1116976279800709144) (lf 1302667) (lf 1302667)) (node (lf 12550791339) (lf 7379562415175108132908) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 999895882554654768) (lf 120410282221763) (lf 120410282221763)) (node (lf 111830139851395718072385586) (lf 7453223280784909303834) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85771907383428) (lf 900822184887795723) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362477585) (lf 112155823800372) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573321) (lf 7453223270889304653832) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 8560181053094384680996) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1008926169741606923) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956063) (lf 9150449853951027707962) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066955) (lf 8191029985643268849676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375405) (lf 8560226107782356140102) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 121506572181645) (lf 83568655499288) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019871287591070) (lf 9150566947541339553850) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451415) (lf 7231844329804901122060) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 13893181639) (lf 1117012562409111636) (lf 13893181639) (lf 13893181639)) (node (lf 1908937) (lf 1044936278552674324) (lf 1908937) (lf 1908937))) (node (node (lf 5436219409) (lf 918828887084204043) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 981879282807242796) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 6272523563778688778248) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956300009) (lf 7674728324857902694426) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716796102272647188) (lf 900822184887795766) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119860928987282) (lf 855785093397463048) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211535) (lf 8191291208715307974694) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 6375596055) (lf 9150449835259330035736) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 981890277923520576) (lf 141300197744801) (lf 141300197744801)) (node (lf 9371954918371161129118) (lf 7674638245168773726220) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 94569074278532) (lf 1116978477548617756) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028805) (lf 666609718919331852) (lf 7047028805) (lf 7047028805)) (node (lf 2089199) (lf 7305658333195195957270) (lf 2089199) (lf 2089199))) (node (node (lf 3422740499) (lf 5771788299) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 5637586996) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 8191020976244990836744) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 7305703374689027883040) (lf 1810621) (lf 1810621))) (node (node (lf 101715631349897) (lf 112155823800331) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104749883086422042) (lf 109956934729782) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510272537) (lf 8191246156226359771144) (lf 6510272537) (lf 6510272537)) (node (lf 3326231) (lf 8560181059691454447664) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 53328528777233) (lf 9150566928849641881624) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 9371864833728054919240) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942032) (lf 8191264172823892541452) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 253963) (lf 85771235328007) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 900814488306368556) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 909815093511405600) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657385143260479536) (lf 8191291199919214952470) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190509573) (lf 9060401206) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450033) (lf 105558888153140) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 6051252706886319079432) (lf 16040714439) (lf 16040714439)) (node (lf 1153061708849987774) (lf 8560226086891635212320) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120407060603027) (lf 136348770959444) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 139646433148982) (lf 12685107357) (lf 12685107357)) (node (lf 12691900407449786056728) (lf 7305577262904345001996) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3277089) (lf 7305793463174249873470) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 123705863938201) (lf 837755296490635292) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953868503918561476612) (lf 112155958083660) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577798311) (lf 6125039689778361270292) (lf 16577798311) (lf 16577798311))) (node (node (lf 1433735) (lf 837755296490422283) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 8265006130714777223212) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 114361558327376) (lf 14698537163) (lf 14698537163)) (node (lf 16510501042) (lf 7453232287984164061210) (lf 16510501042) (lf 16510501042))) (node (node (lf 47832447049751) (lf 102260353220619) (lf 47832447049751) (lf 47832447049751)) (node (lf 105564995961004) (lf 5772050484) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 828753600028393480) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 1117015861950873696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705567) (lf 8043681238323460374586) (lf 69823216705567) (lf 69823216705567)) (node (lf 999920078253867210) (lf 6125012663782550487052) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 8117414157133615939724) (lf 864774695634255896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028272) (lf 9372062984415078187066) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664121374) (lf 6494001588452941152268) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1663115) (lf 3408241) (lf 1663115) (lf 1663115)) (node (lf 11476967587) (lf 900805693153017884) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1144050653250650196) (lf 4899528773) (lf 4899528773)) (node (lf 1949898) (lf 8191246162823429537812) (lf 1949898) (lf 1949898))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511117) (lf 1008900880974135340) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 7305541231908302716936) (lf 121510062301381) (lf 121510062301381)) (node (lf 140754200477928) (lf 8191291202118238208026) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2214797333) (lf 918844280247222279) (lf 2214797333) (lf 2214797333)) (node (lf 11437512784544503578646) (lf 981886979388424246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054855) (lf 999900281473581064) (lf 6376054855) (lf 6376054855)) (node (lf 3326223) (lf 8191291210914331230250) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 12819112095) (lf 8265042148516679974936) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 981890277923536960) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338129) (lf 936849886958714892) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288653861) (lf 9371954881531346681884) (lf 3288653861) (lf 3288653861)) (node (lf 5436416009) (lf 999876090942701580) (lf 5436416009) (lf 5436416009)) (node (lf 17114718383) (lf 8191147084731138834454) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 136347495333899) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 136347495350324) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 6493929528659879837704) (lf 7449731147) (lf 7449731147)) (node (lf 14093884496544902529118) (lf 999900283084193824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 828746454143238280) (lf 1117004865827602443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399583387) (lf 1144024264971190326) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510256201) (lf 8560226073697495678984) (lf 6510256201) (lf 6510256201)) (node (lf 3277083) (lf 891817192172601406) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 87046201075363972919820312) (lf 774704901438930972) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 13624713411) (lf 1117002666804412488) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564843680) (lf 8781650055176219508748) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647199) (lf 774702701744422923) (lf 647199) (lf 647199)) (node (lf 10994520702001000833034) (lf 981879282806997036) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1044949476249731208) (lf 101166210785318) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974965) (lf 828750302701420570) (lf 974965) (lf 974965))) (node (node (lf 83418980732527781374738436) (lf 123151745204235) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 401455) (lf 1144019866924613684) (lf 401455) (lf 401455)) (node (lf 5436465225) (lf 7231844327605877866504) (lf 5436465225) (lf 5436465225)) (node (lf 17249067233) (lf 7305658340891777351716) (lf 17249067233) (lf 17249067233))) (node (node (lf 120409073868947) (lf 123151745466379) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 1144037459110920246) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696389844703002698) (lf 8559955859918876213260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309863) (lf 8191291221909447508030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 84122371432581) (lf 3490139) (lf 84122371432581) (lf 84122371432581)) (node (lf 106113677861009) (lf 85767678771228) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758931139) (lf 1144026463994544204) (lf 13758931139) (lf 13758931139)) (node (lf 16040648871) (lf 7305631310497920057364) (lf 16040648871) (lf 16040648871))) (node (node (lf 1695919) (lf 85767678558219) (lf 1695919) (lf 1695919)) (node (lf 59926672416805) (lf 900814489111822380) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921925) (lf 999907976779907142) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 7674611231267590848538) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 1144016568389681163) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105564995944592) (lf 139646433132596) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 7674593206973476683784) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 1144037459110920203) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251522628260181950494) (lf 918836584202731578) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 7010456379322219577356) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p41971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde28c0c41d151d45fe09a839b220945f601f80aca2f314cc034845922f145ee0349179895212323cfc79f01c545de034819702f545d609d816ea2e703a407d8378a2e31e0c42c516f81f603d415e5141832e45023cac79501c545b622e8486a2d7106c1be50c581c64314131516985ea0dd28b3c7b10f79432e00d80e321961db23f5c88b0fd5459609d916380e6092c0c34833915220ca8b0c13b0309062603981889087207c421515f885a0df28aec13b02d943d687a80e2a2b7017418b9159853e0ada3cbc79701c540ae071856b20561e528abc11d06e945560348105015201f48a9c7830f19454609a817885b70ebc16d514f8b1218442f0512380ea448a8a6c347082944f607d913ca297025416d51218df244828a4c3630849451e093843f226545161f3841ea2872334408c8bf10214506034810d0452096c0bc913f8f621f523f4c8970fd144f6074837ca25b0474896513b824e0df289cc85d103e1e4a24cc0770a92117424c513780c205b289ac7eb11161e42899c34506f943ee04c811d063a43ea898c2830cc144be4578824a25b0c741bc512b868a0af2894c715224f1cc445688bf11791f8645187e0a24b01cc09d8188a2470d1485a51218e021c5288fc8cd10f322fc43c511d86d6107a457c8b1115d1e763ce80e290c322fc430511b8dfa0e141ca50a7883e203e853880e8e871c1c30a8742a2330e141c950af870e0fd41d948c99196232485747a58f4a22e43c051178df20e141d9880f119622ac38a5115824206ac04251138a9a0402888c5590c6d443e1228418a1e7046487951038dfa440a0c2c07304920612881c38522051f9616e80e321961f923f1c8b70fc5443607e910b81fe1062884c29905751f6e45487daa20f1f543c1c8a90f05441603580e321be0602881c39321360eca880c8cb101d43fe37e8393215a1c52837c05520dd1e2e45c878aa1fb1df43a150fb80ba030287cc8b90fc943de11381ef01c602ac87ac795116e1e22879c09900a60302878c05300aa08823bac84301c61dd43cf47998f32038a877c45521db038c2468799107b22a441e47df8fbe222c42050eb88b2169c24950e9826a4372873c0572079439604f90e38a8e0402870d0df01c5437686e80e28f6322a43d850df8f6222a43cc50dd8f3641a40bc47ad916e1eb286dc18f010942ee07190bb0efd43661a890d780ea0af286ac8970f7d434e41c87d0a1a30d4420c50cf845e05e2866c07101091eee45c87ba907322dc41c50cb91721e5a864c7d104b9431e07190c5a1761f420f2c09b03c9430e07483748fbb04ec0c247b38f66225c3ee50c18f5a22dc3bf50bf8fa642f645c87a48ee71dcc3ef41e98136050c0f450bb916e1e5285cc0e901d6106285bc07506a242d614e82bc811701c404548a18dae1de63bc88a0a167009401c82b6a053016481450058e821df6464877d117722ec398480d813607a2209c7012009104620980fb08211dee3bd880ca137426c40742a5854a1bda858c0b50a5d42be380909ea15b22b43fec8bf0ff91dde4578777104a107a855c0ff0c7142863988647214222f2854d0610075429e3be8820a14b1c243a148079196201a851c36b2039428645f888ea13f1ca43a147ff8ffe10843bb8824a13b232484dc8cb0ff542661ca90638e62418c3ff48639162218a43bc87711961f1284bc70d0ea9425643f8893102d424e4658876a12322c43ff508f8c1602d413d821e8ed70d3417945918b0e1644238801b105e22dc3b5489d8c0613cc29345818e521cfc36a88c9119622722bbc57701da1602846c75d0e41422e38483eb073942260108037090d421e150829f079d0c5614f831505e542162aa904ea10710141e5508180e2048c042465588c61952393c7630e4d41fe8398dbf095636d283ec3d5079d41ee07480ed0c6541e682e8724903722dc40d50778ec241d61ec8738a0e712f42528db8a0e301dc24c506f80e204840d88086a0db002400280010a6a12942d2848b02f641ae41f9069912e1eca833c6750ded4196125818ca0c722c4460506185421bda82fc0770a9e126282ec70d0c61416e0d98166a0b31c3c38f5057824208f40d58286a0ab156408050538c0e14aa828c54b209f0904319504d8eca1c9a825c70f0e49412601b816ea08f184c3235045824208f40d58288a087048403881b70109220e45b8882a083069409d8168a07f181c297429181ce03d4146428b852203a4145503d80e2135c044503b8e1a1c8a81cc64f0a9615fa81bc37d206b03ec146503380e2048c044503180e21354044502f824e10fc1be502d8ad620e4815c8b710a9195604f854f09f5194e32a86530e71408e32686490e7118d604f845f204518c631a80fd0c61407e2a4901ea05301c409284d30111409e120864f0a9618da812c071024a134c04350238a26151c27d50218a92133424c501f899a15fa80ec731083e22f445f8822a037182c80cc3dd0e71405e3058738a02b177c809c73110ee232c45d501185460bca807c307201b1cc43fa88a31185402e3038738a01315bc2ba8100a00f1be438087290d0e1a2434586af200b1c543a088ab2007232c46450018296078a7ffc6f10d0e1a041a982bc9ffb1aac1b486dc9ff71cb41c383e307613fe639586110b12177a7fbc6a90a193fd61b486ab060d3fce2b18567190d) (q (ReplayFast.packedGroup 6 0x882924c1af2101491e1a48374a48b0d241bc51b580e646d2921c3472275490619d8798a47f193c146523d8a721e5291dc24d081d48e61d783390f721f8c91c801505c148e61d78231039143d618f90f4a46f10b41a3837ca46b100c0805233868e09348d55231849a4152917c6450ad548b622a848aa45704ec0c6522980ca121a8ebc24900e6475a913c187244b00dc838522384ba02ac910c78b0fa541561aa9054a43f1e9c3c6521da20e097290dc45d2433155483852178f72072a8c9c7830f4e1ec48c9807ca26b00fc0829134a42b0e141d85213a232426c1d852118a0e02aa907c0eb01d2103a81ec125207948362a49070a4170e4c3fe8823083d4826322825ca40f131c838520582f641a400d52038a9215e287ac11b21e9480611f81ad0315148e1908738842f047c10b8523018510c62188738a3ff0e1c1d991fda20222ea8fdc45d20e122a6454815ca27f19042d0825d227e05ea8fcc5a7030147de3ca90c8a3eb16640af5087a10e0ada8f9c1eb02dd47c60bd9167039547be01582b6a3db0eac20747bf83921efc17051eb875607228f4c0572199479e22a848ca3cb20ac39851e38aae04023a5c3550e9610528f0c8550ad5477e02e811b0642084406051dd8ea20d5420b51af8ff6424c2ef51ad806a05ba8cdc11f0a42031289ac0a9226a0b728c9c15f0b5a05ea8c4c731105610828bfc4610ded45f61198794a2f70d543a58416a0771d7481d51778efa1cfa8aac121222f06c4884c0552199440e267879aa1fb214c45e50f78276061a87ac6530afd41260129048a1d7024487a50af8e5243f2852c705222d164608390f68b1f163c2c8507f8a76466a16dc09505b541ce0889188a0cb025c8c946238a8a188a81bc33d22fd3fde0379108919714f487548c781224552209c72908252316345907e9187049c81b48c180ee46ba45fc077235922e61149176916f14d48bd48b1812245f2454c72d2205229e39690ae9147018415b489b8e52429244cc4bf20e5225e039906480fb01a403e45e78e56179a2f1c72b0bc5177e39585de8393024c0e440ad812202b2058c09101610b7604a82dc8397024c0e541cd81260732247c06f091d1236037848c8153024405444e7812e139a245c06f0915124e0378492892301bc24842bb80da0aea0c0c06b030105ee035817a82fb01ac0be417f80d605fa0bcc06b02f1139604b84e48157024405540af812202ba44ac5651fed0e5e37e8396872b1bf41ca43998dfa0e622cdc6fb0b350e4e37e839285c3025417044e9812e13a238ac6f90e291cfe394873e87631cb41d845e58e5617922f0c72b0bc10ee639683b8876f1cb41db43b58e5a0ed21d9c72d07651d0639487408e8b1ca43a242df812a0b7a042c073010904e64588138901722c44054893917e229a427c8bf109d1fc645f87f08f8f22fc3e3476f91521dba438c8a910e11e9e45487a68f2b22dc3ca4845916e2252416c8b7108920ae416882a903320b440c4805905a20123fcc82d0ff11f3e41687ce9123224c448487f912621fa433c89310cd214e44988528f9b224c3e6485191462142377c8cb0ddd207e40f889a911b207c4464875903e21d242ec81f10b920de40f88369117222c44c4889912e2222439c89710e51f5e44b87d68edb22e43b64831917220c2398c8c70e6122f64628730914f22f439847a191861cc23b8c8c10e611bbe45386ee82731e8409c401b8ee2006a3b7c76f00351db63b6801aa3b70ebc118833907f5433e09a806b219d474611391d0a2c3046402990cca25701d489551198dfa44628a7c72b229d1d0e3948742a22b01c488a476b813a1daa18ac09d0629408603b9020a03f049480f5039825240e227dc09f09f5032604c80c8818b026406242f3813a0bca808c09d20210636039818c810f01c4043408d80e20232061c0990185030604c80c0818f0264063418780e6061a044c0710111400604d900083c7026c0f141e1813607820f3c09b03cd06a60d49160a0bf118c82f503380ae40ca873c12521cd47663af8738a3af0d5488951d580e6014c88a51d383460972892c18f22491f7611e8073034a1f728e8c093026607b40e451cf90021fd645187f4a39b08f40c5c0730315086e3b3900a8433086c39b8218a34b01cc11e81ab2349472e3b383d92015472634d91c78902199286dc053023201c486d5151846201b41cd9150a0a3193c82851c580b6059a8e1c20b00b605c28e0c2410c75207612086388fd30f541e647bf8fd21efa227c88b1039111e2278735088d212e40f884aa103015c840408580aa02123dcc8b70f710af603a8035057946fe08e837ca37b026c12391aaa16b01d485a51bb853a46e61a990d6a36f0d141bc51b5847a04028d9c0e901da18ea812c05920491e6e03880570111038e3cd80e2a363015c82151af899e02228d6c12b0a9204028d5c12b2353152c08050f5a1ea02b2543ca7707d62a1a8d3c1ab00e646960c38021222902160d38084a3470d241be47a9912e1ea28d0c41d04b5467e04a9104a33b20e43bf519b80d2025c3ba9178a3331eec41d519789fa15ea8cad13f04c5464e22c84e8a32304ac8c6518f9076211e45c8846a31b02741a181008c471cf431150df81c6437c0bd518b80ea0d140805189896a15aa8c3d10704c545fe118809322fd4616076918381fe) (ReplayFast.packedGroup 6 0x3cec1628f32a8271ae434054118a36503e22f84faa81b0cd40848798a81717c440642a5854a435aa04c0c1018a501e1eb9016a80b17740e65403845e04d40c0540180d608dc3ce53ff823607f406053fd81ce039422f806300754fee2f98654a7f30cdc15d53f7828e06329fac119011105c61028170a7e70f7410f9297027a20329f8d2c527c94fbe039807127db0a0c0dd41f590ee07d29f5c7110ea54fa63b39074a7cf015404553e58c1219729f1c23f26614f8610f821d00b6031218ac6a5062a1a7a9efc4f30a594f76333866500ca4bba9edc2e30d414f663d088510a214f5e39984ed0a554f5630985dea1fb43f444a53d387ba02fc19353d188fa120c01d53cf87d610829e6c05f01914f2e15593c98dfa4eaa9e3cd771efa128c7bf53c585561bf49e247218eca1c829e2c77121220e4a9e1ceb91ee60e6c7d053c19f32390417c8fa6a77f1a5c33253bd87c21d529ddc5630da94ee604f809b0c0a17ea865c459219500c601890d6a76f0e4437b53b5850606f29d9c5710cc139e6305852a9cd739e473581ef1ba14e7e300939ea7630e0c1ca539987b6026404d9398a74b0abc1c193a507254ebe73a81ef1b914eb637c83f508254be697c8730a757418c88c53a9915a1ff488c53a7a2324e9640288b527354e8e3829126a74322bc9cd539d8e0a4e729cfc09f0136189c2fd539d8e5a449e37c912727371a3c38a53998c1209f410f53978d16199a4f4c9fb13ae16ac4f45395900a21a29c9c01f00620ada9c8c8910c8d4e063d087790da9228645087a092cf4e044b383e712954e061f183f513393b8619380f101ca0df273dc7a10ef21b62736c72d1125385673693811cf607c470a4e6d9cda3b829c7c6a911794e0e4029382a71b027c04e86a4a7170e1484c53898c2617828a9c03f00fa454c458538783e607b470353858ef21e829c1c8b50e2939b673681f31bfd4e060f681ef1ba54dfe02f80c486071bf43fe889306060e629bec2a70ded4dee04a832f0f394bce97983dd01854de631c937781d215f29bad18f09d14dce095857ca6e314fc22c8492a6df04d486f536d85a23e1a9b5c33d04721e629b4c109022634429b3c6410c8a36f29b2c19b02fd4d8e31f86209e9f18fc3228f4ea6c3047418980c4a6bf09141e281e0a6bb049c9adc23f02014d6621f8376a6af049c9aac24102014d4e1a18378a6a30d0c187934f853e0bca9a6c12123d14d2e72080471d2d232646488aaa693161c2f05347a662040404d83cea68b140427f8dd4a6870da480e53418dae4cfe3bc88b2a5274a4c245533d8336370a99dd11f0bc14ce6094811b1bb54cde01f850101554cd62ee84e4a66708bc09a81c8a3eb013c8fa5331813a0d34080532f8b32174a995c4b90b324cac03e532d826204d46e2532b8f4a057a994c64b04260a32993c1491019437e03590dea64b04c40f89323845e07248b3817aa643019401d531f852e0bec8a5531d8ebe1d4a98dc37307b202dc1935319865e0a5c17b82dca62f150c24653158486050c0c650e1845243840bf5313848a0f141a6840ea6230f143b5530f87c20b5c1e4437f823a03121bbc37f01d60dda986d09110494c2e30580bf04454c1e9838450a61315942c05307a4661982982c6090cb54c0e3b2873882e304f40f0416b82e200840b55301869a105a18ac34f06294bfe37d87a0a5fb047c2be52fb8eca0e8439152f98f9e07da97bc6fd0f414bd63d087790db94bce08f80c4a5e3017c28d92ef88be121a976c383100a0e4a975c8671179179e30b85e6a5d30f9c1da52e78d521dc2956c6a925594b8e301870109e617dc971869ea5cb1d9c32b52e38d5e183c39f52e18cce19940328461090d4b7e409909122354b76174907ca5b709f422552bf8c064afa96cc60503b217e296bc6130bc54b5637683b6a5a70d3420a52d19062215a967c565259b1aa428752cb812202541b28308a5930f5439c52c7a25e1082962c27b04d60402961c36906114b060ac81f6a57f13cc2fb52bda2021f1295dc2e90d414ae643f85e4a56f22ec1c29101076d4ad61e98738a5670ba41e452b190a221f2957c385076d4ab604b80910aca143a955c093012209640fa43b9870e0fd41dc52a98b0e1792887c34d078a443a953c0970a7e1e52952c09902360402951c021056d4a8630185fca443096c91080a8a53f017c061523f825248fa94ec78b107546a6120812923514a6e03585a7119641ac0c0529983e602a294bc60904454a5602284a3091a4a4e8ce807ca52312b425c8fb0a51f180430381e30042030a946c05301854a2e121814303c1197e32f87330cb14a26054922104b94a1e091903180b240c2942c235073605e2941c13d047607ec0f052818216012c28380aca4ff07840f2814b0bed49f61bc80ff0af549ee11f828ea4f304ac1bc52778bb618ca93ac54b0c7149ce09f814124e319ec37b526f84221ce2936c7630e7149ae23286f6a4d30d1c216925ea4cf084c933843d888a10f439c52678422194c1be837f01fe02fc2be52658b4205ea931c05321f60c74062860b043a0f6c1bf52618b0e177a92fc12b06f9497629b8794a4b701cc1248100a4b3193c14751ad80c246b4451525788721ce292ac03f096a141c929c07d24a3454c055524f8d7a1d4a0c2c1af030a493601090cca1931eb4864524b87ba))) (q (ReplayFast.packedGroup 6 0x1c4a398d329ab300ac6ac8d8f1b82255a7b6c6411ac5370621c94349b1f1cd4307849b01f203dc073857f0cb610f492f4d598056126c07c80e700ee01cc0388d5912ae363c6cd8d410afe194c68b4d8f92ae126c07c80e700ee01cc038857f095a3b042d0819b11d2194c0e0495780ee255c6bac4ad097e3f226b4c07700e212b446284a51b7d356639c8441286934a634689e49147183c03b807300e235849b38d450b422772015c02b095a00ac03b88a31cc63a1425c84bf1fca198c689c2c11ed9228ea278d290056356432788a300e601c468981c1285a23a42dc88ed0e1e1c8a689c02b0986513c6948d590c92228c6b4873900ee01d47ca82c11a263dba6b4c02b0972513c6948d590c92228c07b80771ad235d4948925724bd35d603b80751ae70b147c74d69a89e34a40158d590c92228c3318d6f1ad135c62dc85ad13a535be1ab82c51ebd35a639c807700ea35bc21c8d689adf01dc03a94351ad33ddc6adc2c11ec53566451849b00ee3f2c25c84bf1fce3fb4a3d8d590cb5228e256807711463f2c25f864d1f91228e3b18767074900aea278d29093601dc038802b118a255c6b48e851b6a36e42588dad0cc635b46ad8767286a228a6b4c95700ee01c4462849b00ea129424f8d7f1b7e36bc3318d711ab61d9ca1a82bf1b21232646491209ab7353c3308d598e72355e0d98029003a08340b34d4f805a0074303848692af01dc0388d9b094a3672015cd29289e255c03b807300e2193c0158d9b1a82345e6ae81c128ed00ae24d80f901ce00ac2bd41719aa20f540f0402ba89e34a44ab8171005619aa686c43924bd228e15f8d8c805700a400e802b114634348114171a89e34a44ab902302e2344e014801d0056228c686c3dd02dd236603b807111b105c60b8866692271c3438f48d99b2a12ac6c641718a42144c27e944f1a52255c327864d0c92487c07a807700ea01cc038866312264ad446c9023084e10e40b88d891b1a35d46ad8d3f1b1e34646a785a50a76041c81b48d988360d5c46c83d906552366686807126d203dc03b807300ce00ac17988d91a26345c6ac8d6d1a76355c6b782291aca14ec8634d5980ea01cc0388049015a1e3c3eb82bf1ab234f46b2c1990452098a68bc07500e20cc41978d729a2701c403a8d13057e3452686c0f700e200ac17a82f31ad2344c17b8d16922734a433185210a26513c4ab864f01ee01dc03980710052007492f90231b820f5c1ea8167031e51f44898d651a1a0bf46b685a51a75244e1b58912a8ff4e0c9d8547d80ee01d4039807100ce36346ba8d5b1a7e363c68c82290b4a025c29d810721c236241de83bb1a9e360c19b936e9b8334a4a2789570a26408c07b802b005200740b783dd05e61a92686c07700e601c468f85a51a1935a617c82fd1ad135964c683691235255e24d80f901ee039c03b80711b3e36dc6b284a50956127c6de8dc11b62198ca3d89570e6a1d9c92f898d0af6364c29083690656246aa3dc02d003a360628f848692af01c46b280751b0203d4073865b036623a42e889e512ae0a1c1068738a8f303dc0738378a8b73d2c2548f4ca89f487ca2889f70b8a27327f7c6e707293a8645687fd27613a7e1cd8fda9d0b01dc03a944f1f25398e25f84c31fdd34a6694807700e234cc7318e9d09823a84a2d80751d16198c1608e849cc701c403b8d291a663a7c0398e6328e2193c0dd819b11d251d62d688e6a8e3126ca124d29895a01c469b849b28e2239403880731a4a51d469494778332169447454758c9e51ce2528d34a8e301c469b80731a4a487ca388d29094a169469a864f13b951c60388073049e06eaa37c83f107a41a43cc800f02f5519e014801d0c1605ba2c8c0930b21487ea2894669dcb07cc90f4e039c063b940f88e189c0707cc0f68e02a8db01dc0398eaf032639faa35c7010e7d51a6279869ea1c30e6c19e90e0a8cf172c2d989e4a8cb02fc297546387ae10526a6c45909c9349e117936e9a231ff41c94d0f9a1e34a468581ef1a4d343e6878d1103e23532687c1f303da343a90fc0ab243e057a846c70d211950e61eb9438a8c3011403e945f88e620c43c0545b80ee516ca2ec4a9096a3a62a2dc07700e25166699849d1a61515e94e80aaa4170e0c90554559046514e1b58424a8a31a54a20529588aa4a527afc07700ea01c46be8f5f05963ddaa27c07700ea01c425284bf1af9268e4d189ab0b5a27724d1c5ab0b7e268aa26c6950e3d23ae07c80f50c71239647288eb13ba17344d148eb8b6e16ec4d548e591d623942d988e8a88720c42384d6580ee01cc0388d490b4a36da4abc07300e235241d088e912ae0664a21842f1ac9512e1b5898ca89306646a0544785761ecc0c05445851e0f6c144544380e601c46a4839b1b51510603b80750e1e1a1aa1fc3eb113650f620f943b90562352985c3dd261550e630281d9043950de6ac82c71ab550d607b80e706f93cae16482d11e5550ce202943187a61132a17c6050e713a4e7498d2d05923a1aa16c07700e601c47608d9b032e3cf2a15c2c505823d82a14c07700ea1a1aa13c07700e2366c1628fa2a84b03e4073857ea847433401190d6a8431e1441f84a90916002403e541f8dea0aa2a0ec149027e0872a0dc6050445506622a849f0915505e0298119010d505629984ff09ca11c441988489e67) (q (ReplayFast.packedGroup 6 0x3b2c769843b06de109c1de84150c4e15fa21dc211045201cc03b822d1da6408ca384211893603e407382110afd0efe6b780771ab50846058802b13461f541df8211033a0434020807700ea01cc21d8eb70262464a21dc211033a01c40a7849b01f2039c03982c5037623742bd80f701ce01dc985852106f24a421dfc0b1005606740a7807300e210ec94b83bf0376237221dc0b10056043402087d30f16126c07c80e7087635448cb80aa9ab7356c7af4d61803a47ba6a8c73700ee03dc03a8e3d1c460b146b88e34887703dc07a80e700ee01d401481eb03e6380c71181e1058a0f4c1ea843a934718f4058802b033a043407b80f501ce01dc014825d04c607ac0f9841b0422380c0f083bf07aa0ef4721841d08770dd471a43bf805602c410881f3033a053c03980771bd201c481183bf1ca508460f5819d00ee01c40a780e700e600740618521042212e476690231fce0efe0dd82918b4223a2108c0e703d6007406081ed01ea01dc03a802906420f540f08eed05823bd2058c07700e200ac6cd8211016105c60f9817083ff025414c876c82e3041c05540b180e201dc0398d45093603d4073802d003a06544e185bf0b3217146d6848702e207fc0588607051a0a241d089f683ff01c403b80731a8a06540a78d6c816302c439c844305221d8c4f240b180e201dc0398d45026201d46be80f5005210ec74c817b0f5e43e40588d5103c207fc1d583bf1b4a361419e829905c102c6038807700e63514098817b0f5e1e2c016801d090e13f403a8d7d01ce024c0588d1f25e214840608db31b6a0c6418f85331b1a360408b936e8163011c99281f101620eac17a83de82e3126c4e1802d003a01dc03885991b5a121c2df80731a8a0654098860b1b1e268c03880771a3e053c6b08223020e05c24d1c8e904ee268a6c7c49b005a0074243860b00ea01dc0388d7d00e635149788521017e36cc6da80970a6623946c68331022e437c114822f1ac24ffc6a84d6d837623a2108c02b00e201dc0398d45026201d46be8d9b029e126c07a80e7005a00a400e8d8f1b3236d40ca88990b4216e42d684b11b6e36b46a78e8b0cc23a3c7728da5250a1ebc85e82111ada35441b781e10be60f54a049053090d35b6038807700e6351409880751afa4a143d790bd042243e419e80e7003a3db468f91df01820c646b682f51b0a0a5416d4f6d808e07c40af421180e201dc0398d45026207ac108815f008e347a772c43b00e201dc07b80f503fe3544207807100ee01cc6a2813101ce00741d583d52812347c02381f12666057c75dc7a70f7907fe07a802903fd3a66038807700e6351407a8029046a08bc6d28d5103ff07fc1de81e09d1f353c39c4e8b80e601c438e8651037623b20b8c07100ee01cc6a28229026201d46be80f701ea05c412e87d50fa61ec43dd92851b4a109c20783ab077a47446a8417180ee01c40f98d1f01ea039c03b8071005200740f581ed02e20302742c1f32445370628180aa9b3300ac038807700e635146c78d991ac206440a781bb28e936e602381071dc93666038807700e6351432785a11b6d363e2d985b928a227da6afcd5f1ac612746b04d81866236026c1c49d1a8d360619b8d829ae3228c92f4d5985fa02b26abc61d111a1eda696c82b083d34a641d8d1b908e139a68bcdcb13d70b146e748e5a86a228e220925686df03d4014880d07ae078a107c805073100ae24d802d003a0dbc015820f1b0201dc03886598cb2366c25c8fc48cb312b424f8d98841f0dbc24d802d003a083c3038609090e00a400e816f00ee01c432c8d3309723a6232cc4ad093e34c2107c02b06de126c07c80e700e601c42bc860b0cb2239410781bb07420a4232cc36f093600ac07c80e728ce15e2107c49b134635c44e1402b86de00ac30789571b1e196410789eb1146126c03b8073134612fc76885a1138527ae30786590936268c2cf89c2841f03d4073820f03660a2232cc029003a197c304905a86df00ac6ac836f12ae363c4f58d171ad2183c24d8071094a167c32c88e513ba06cc7b64d1780ee01c4462860f00e636d46a28db90c7e16844ee86598cae196438e81b313ca174447449eb80ee12b448dce85097e23661628fb486df0dbc256802b1ab20dbc46c94710c1e126c07c80e700ee01d403989eb1d163adc25c84c30b42355c7c7891b1f2927ae6ac836f00ee01cc4f582c51d7527ae0158d5906de2364a38860f093603e4073807713d63a3c9488d57098616847db891b923615ea4f5c2c506dd236e38a90ad072923661b78d5900ee01d425694271efd0dbe6ac802b093603e4073807700ea01cc0388d2d11b2361c6cd8d771a8215042cf849f066208dc6cc94710af6148468d8d1709fa00a400e8653041a059c46d8067031e0a0c4c6836906de43ac00290de91b351c4015860f1a5a355c6ac89eb11b234a42cf8dc1289534a603b807300e235146dc87390b421d8c69449eb8c1e355c03b807300e23dbc6c68d450b4227aa7b7c0e7093603e42bd860f1aae01c42cf849f1236362c4f5c7390ece512a48dc55b0cc61484195891b0e721a2c38e87670ebe27944c689eb1ffa4cfc8904d578e6a355c32d4d2d9ab200ac307849b00ee01cc0388d2d1a6634bc69285a7289603e4073857f1b831d9c39c843b0cb5363e03b8d8f095a12fc74e4d8f80ee) (ReplayFast.packedGroup 6 0x1c52a10c6952815505612c81f8a81b1a5433252eba5d6166aa05c70f0d0150268488398a80b2d4c1f58b32991b184c30a8c8ca51b170c94653ff8b6a172c62c53d58b0e4f52462c15927fd22664628898a5e74bcc2cd53ff84b24ec49fcd30d08494fd611d844ca7e7388c0e0529b86e60caa8f2c7612535108e8f28422a7bf03ec1475379a55e426c88c536f8d321a0a9b5c4810cd54da624282b50cd54d9e4579120a6c71be437d8b7ca6bb08ec080533fa1224ec2994c893115a4482992c7290e02449a991c36b25e94c162d589e4a5f30d0c1be52f3a72a0e62968c5ab18494ade2df85ab16c94a6e34e8758a5331c343ab5291827a05ba947c5bf0b8216ac633528d8b7e16ac51e52898b6a2922931c23b0519488e37683949e9f1cb495b4f4d8df6056497c4e839e9a18fc3228f4f0b323a0a7a6d2231fd219047a652578e0a2d0292ac5c10b562e1291fc5bf0b822daa911c5991d4a190474052218c124fca90fc107251144fe116913ea423047493150a58e5a42923bac5410ee9237608388dca3df0444a104f3388ae5052795cf2b1e654776048940ca3a701b49b551b7821a474a8b3c54b26f1450629b9362a1a308dc94d507f822241fa6c0c0991b013db60998f6c9ab301246ac41ff80da07fa863c3452845425e1199404a107180c9ef507984ee4c1282dc10b242141561209328a0230d1c9ae4ff7826a4c8a7e5c609251d3ede02392988bcf16242f34f958216495216dc33905b5188e11c86229eef0cec7fb48cb80de232a463c03f118d104e37c84129edf1c9c83c4eb78c0a3ada6b6c5331ad935461238d509ec7091c3c84d3b823a34ea0b8c04702e13d7e30594649ea70d248174f4b849243427a1c10f26d13cde09191b69e6b0fac44d4f2f849a4772793c11f25e53bd6120923e830b048c0c248c182462302458c10511613bb61e990829b0b091c6c249138eba244a772c05327e9085e02d82169d971d7484b4ec18696404275bc1d90bf53abe0ec8ea98bf21bd41e74e9f812602549574e998ab20d3c0804e8f8e521e82745c7290e5627d2742c6f30791398e80683089c7b10143aa4e358efe01f2247c455091d388e0c5922b0385386608f80c69bd3156412687510c6d36fe14c93f89b671d7c3ab4d9f80c205ba6c7c12b024e197a462cd8f11893666091837c9133363c44c8dbe9b1f12b47314d858296502a6c0c071023241526bac05309ae4fd26b9c119251935be02a813b034e05a26b6c45709fe13926b4c419082e0f4c1e74d61829617d44064d5b80a212cc2394d518aa217cc31b4d4f89e21a7a625cd4f187216bc6254d4f8b5616d461d4d4b8492105a6a3c2e9064534fe13a83db0ec2112a69ed167039934ee189805f0181344e25885070096042c29a84551a26506441d883d1062216423885c30ad5344e25885070096042c2d885b708e24b442b549dd8b6216dc2de8c9a8eeb024c037859f04661dd4a0c49cd80b2135404349a385124fa41434957811a022c076802520e1019e03383bf939a16d44e140678b8216bc4ee402b8056019c256807300e2126c03a8d3d094a127c2558d471a86352c1df8d3f0cc60afc69d49358c16088a48dc49d1b7923f60fe80c291bb011c74248d986d6098a3c8c5f303c5147e114811321bd11b68a587eb26f50fee0f98107244106e61628f388057019c25680670b4a0fec6b4802b13ba172c34a89e48057019c24f84a500e20fec6d7802b032a16940dc814f093603dc6a7846d13ca1d8c33088e927de26341b5902f1b2111b603385a50a3d0fee015819500ce16941fd88e928e209dc23688fc8a3f17144e1446d8b4a24d40ac89c287f706542d2814f00e601c46b641b9805606e40ca806700e601c42568d408373255c24d80f901ce15fc0dc83fb00ce00ac0a7807300e2193c0df8d9f0b3e23a20dcc07100e60fec6a080670056053c0dc94771ab90fee2568066877f03e407b80e724be15ec2bf83790a3e4fa2148c5130af5084611b80b18b4e05ea033c0b1005601cc03b82111d82064c0338071029e126c6ba81bf284a193c1488fca8423019c058807704220fec1df84c31f6e01dc03a8f770582198c7b143bf87f6019c058807700ea0efc26182c51f2910ee2898486877f084433183be87f702c4033821100ee4a4403b8075097235ca1b7c31b1ac1084621f943480cf02c4015807700ea084479e8f2f06de3cdc0339479063a10ea033c07700ea3cbc0208e19020a019c1fd878d01520bd46b0843b85823c9a1fdc07700e63abc09880751e5e053ca3687b105824a141648f271e863d4c33192691e9612d47a8406780ee38640398eaf026201d4797814f28da010407b80f501ce00a40f58e0303c20eac21d8f43046a0cf41cd92850f6a0b042278f2707f6106c1ba82f5061e019c79a443b805203d40f083ab01ee039c03b842d26be3cd48b4806780ea01dc7978299066e0414048806722961f9c3f5876f0f220b0445882c91e4e11b47a986631e950dbe058821100ea01dc1628f2e842308441b780b100ee246a1b7c36f08760844058802b00ee01d40398fc91f263b440989435083610b474f914088770844058802b00ee01d40f581f306de3e4c728843b21f6344a21dc07700ea23647c9436f897e02c2108c49b01f203dc07a80e700ee01cc1088229044e08ac1168ec11d52)))) (q (q (ReplayFast.packedGroup 6 0x32846428caf0c2a1c1c3549308abc3578c17486a50d42154c76795e10de6027c1ee80bf0c164da427883292a4650a434b86630afe14ba91ac4012469579eaf182e90d4a1a842a98ecf2bc2027c47595e726d213c4033952291d73b3c1ee81d90c0a3aa41e6907711d648c2af3c7132bc60ba435286a10aa613ec22f93bf251d579635f8405020207441e655e38c124fa2af0c09f07ba41f41e481d103b21004080802d09f6501c21a93d29d9f0f740598373064d3b367678ecd0b8e16c463355df96da16e45c345d18b8a174452455ddabba17142d78b00abbb2c542dc8afeabb7308c2dc8c349d9f324452685bb18bd3b3652085ad14a5350e7678d4309523b32aecc1d90bf9575e07580e9082d5756814865eaba70d1c20b55d187d6107aab9d5731175573e383870917a957364238856ab971c3c3b195c98d321c7a99dc7070c2e162499d873eab8f1c1c80255c5919a1d02a75c58729d5570e2b9856d020157060ec83caab7f1bb42f055bd8b6a170458a55bb8b822f22adcc7030e0a2f421d4c18f075156de3f88822a713184c9c4911f113556d689c856a88db0cbc23654e3a9c61dc2ad9c5c90b5e29429cad3950b3556c6ab987faab5f0f84a4a55ad81c6222430e55ab8e0e162430b933b213d56a65ec83eb195942361d1908ca8f70e0ca3d55a7838a0872ad2c797108e35b2ad1c7070e122b72ad0cf352b3f4274a5f559d8e1242baacdc7070e122ce2accd583083d565e9868394ab2b154431951e380ee478aac9c68b122556460aa9550ab1f4244a82558da1263fe2ac5c5630a1956261a982a4ab0f199403282b68b9b173462c85b7147555c6ab88c650b6228faac2c69b1225560e3bc8826ab034dcc09580ff06f555fe357860f23c955f60a38188aaf71c443aa54cfa99e1cc2abcc3650dad55de85e883aaaeb0da44504e7b86d239eaab9d0930bc155c62d685c714a117362d985cd149155be1d0904caadb551cab5c05f044155a69e88664aacf0e04a535565aa464c061e793010795558e01a80390b2d558637e954aaabf1bc42fe436786ce0d6c071555d86c61b5aaadc36506d62bdaaacc363287d555e14e8686aaab0aac186555381da18e2aa8c3832131553e1558668aa9b183c3ab4c818b5e3202aa5c3830ee24244a87554986861132809d0132691551e10e822102360312aa2c0230072121a9c4c5872711550e644846f18e5550623f866aaa7f1c243a0553d86ca0c1aa9dcbdd0b7e2ef2a99c3830e0a0e72a98c363083d48fe91f8b6b2a622e3a91fd4cb247e172c5b154cb96d217145bd53ff979617145dd40278136009ca92528fa9964a3c9ff9532aa730d9458e5535aa460f227a3d4cb251e3d1c52689dd1921532ea9c94cb2a6954e66478c9b0b723172a9bd0710d0942c609490b0aa6b31c42d68ca4aa6732442d98c5eaa6316cc5c2552f8b6a2d92a96c5510aa64792a95c7050e062ce2a94c5510c712e36a948b8d0c222e1aa94c6150c262e02a93c23f043954961e583cd013a548a7efc09b013a0f327a3c5cf0b6a172c51e4f459e8a3f7c3228f469e8b190431f8f44aa470e341c7803aaa43026c04c8220aa3f09cc11181190375547638287031755426637e9098aa370874110811b051d54660af90bf04b9545e3b084050ead43a603590e8aa2b1a54392551387020e4aa1ed43d0e8154469a09120aa1f0abc1c9550d8d0e1a0ca85c55720e15426a3c83eb2879541e30b873e8bbf16242ef5505855e52faa81c7292a03224ca7fc823084907e612c94fb03f153f635786d68a1f1594053850ea9b30f8480e54c385fa0e628f2c75d29853fb61e991e50ec253627f4cfe91fda128c6de54fb8dfa1f243e790910e621bac1ca54f987d61d0aa7bcbdb18920fac65754f58c2e184c65254f3a0be1a12a78c6fd25d953be1f5901ca9db0fac90554eb8b123242a74c585194142c630590b0a9cf1bec44954e1900a5382a72c6fb2025538e84894e18dce0e4aa6fc5af194d537616b8328a9530964a5454db82360302863c123218d53662028e84a9af0afc6e554d5804644aaa69c6150e7d534612c8424a99f20ac8a454cd8b5631a2a65c5af0b8a3192a64c5f50ded531e07d8286a98b0f5c39c54c38e1a1d4aa60c05d019152fe1c183929d5f18141eb8eaea97b119c37b420f841e1cc21bac12b06e94bb69768730a977160c2cd54b9a01a0c2aa5bc02b129952d602e80c2955716d455554b38706529a63bc5b518ed52c61ab8322a95f151c32b4c4b98963102a56c5af170552ae2d58c82a9530faca1354a785560e4aa52c59503be17e2a51c803100a219c39886e90b3552860ac9223a446166a742ce850ead527e5e483eb1931527611d823f0799526e2d78ab4a93341f41e4824503c5525e38786888bbf185c2ef54958e0e185c857549381fa105aa48c6e5213d523e1ec9302a91b1d7494c548b805626caa44c02b135d26060158980a90f0d34a42c2450829520e0928088a9030714957547d806a2032a3dc155072951e638483eb0e8151de1338100a8eb1d843a954738b8a31ba84dd09b24294e2e39686fd271542b688d90ad224151c680992a8a8db1c44344546788be1992a32c29f0ccd4d9e9b388cea89f12049df544b8486050c0f1542d825215faa13c7ff2761479620291e4a84b1ca49944fef91261dc445690911fde) (q (ReplayFast.packedGroup 6 0x1bec851566d8d52224ab35c159223559a60318486accf18b432e5665850a5982963d2c70e29598e1a49356acc310242038100acbf189c32e5597ab2e3ed2b2ec61311354a6e059929aacb7016404556598d423b043445657ac4a0de2b2ac09b013e17f2b29c6f10de60532013c3d701de03c420b8026aca30464062564f995231d42d68c9eac9b0f9c5a2564b8f761e02b24c3db04fa4a5ab23c5870b3528761f38a1caa77093420a53ffa7fe54eab22d2d3047e091410f56438566199a9efc0eb27bd590611d880cac7f088c10f813d226d5846b088c4eac7b3dec1608d96ac7700ec0ea9524abb7173c63d4c25abb616bc2e28c24ac730e14b16563785ee107a60cc72b0e5a3062b1ac2d7242958ce39a8222a8fb51f4179561b813e586ab18c24d079558be1f583e715a558b61f383b2ac5749d42fd562987c62d027ccc1d71f31589e31c85faac4b0d0c1a486a0abfb199cafe962380ca1992861c0fb2185416e025905aab0f0a84ac356218486587e0a18186ac3b091440652a3806a4a8ab0dc45f0075581eb038bf90b8a302ab03c5c12c0d58660bd800f0f29585e098817aab3f119c27d53ffa7fe172cacf47ff8ffe0e4a9b1c6fd26c558560fe82030385584e2d38d26ac23307c1f18be09f6b0f9c2104fb39b223ecc2518fb4a9d353aca748c96ac1f074c2fc559f976a2eec2e08bbca51b567c946560d87ce2e5ab05c04100f95826356830ca8570abc9bc4d879b0e35aca158f5cac0f172c5f9560598760f9c6065603828e1bdab00c0eb01d210526cdc4a70982366aaffcb050b822bfaafec6a522b2199a8cdc05f233557ee5838b290b7e2c6aafbc24b0381361eafb8d8684f709ec3504f8d8a9615e26d5cfaf1b560b147c6528d97de0fd45d84c8d991a4a32afcc3e7213e450c1da55f785960afc6bb55f5839e058c1338218a56f4adc5bb85b316c557ce6d08fa7058a3e1aaf8c2230442099c4064f4f8dfa3d3aaf7c3e707d62e72a9dd53b179957b613b865eabd70f9c1d84a3387c628ca946cc8f0c2e32522e6d28d0b99361e7b9942b1b0d579e1c8917eab9f2f9c1fa8ba8ab3f0fac1f38ba2a9ef0f9c1d891430e895226304926ca8ef04fc0a086f6a8e71ca435494f0a8d71c04ae7541d84e651da6c7cd8f1ee60b246c353a98c1614b2984c6050bed3aa688c83e721352d0e9d491209367567ca3c427b9366199c159866500ca1a9422f827b0aa6027c1ee8ea90c0a2d0c39c93090ed14eae35490aea613181438786bb28521bdc01d813f283a052411085f904824a92966c36b287d3aa622f8553013e0f7427d94110c164f4c1a4837d01ce049c01d930b027a087a4d9c9b304f61a942a98663281a19bc01683dd0ed21ce430586a50c0a13ec01b82b308ce4eda4a6c5631d5109ee352802d136609ec4a65221900a1cac3548730a26b158c9664f998b2a17e2754c6a925e909ee05f93d309e60d241be80e904f648824d9c3dd06520c8c05991a2929b00b420883dd0c1249b435281eb05560acc15a83a5129a26cc35d90d71d523e6489a525787c6482a7ccc6fd0d1e495c7cc920b07c60fac60f4f9997c22f147cc8ba2a4af1bf46198c4f17de1aa439493aaa26b4d8c3478b4f16ba2dd45c98f998e5a0f9c354901c9d530bd47c38f991f863e9c14c833d063a366472091351b412d0e04f86f10b2a50a401d49b387ba0d5c19380b30d4a154c016860924da0acc15a894d0cca117c27d83a5013e1aec86b89b31686363e16382d11aed2d0e7c382c51b4126ce0389029258a0404314865e92db2cc41fa8b42929b027c6c784f91d521bc42ca803b00ea01dc0158697291226cc4a6896d07ea401a754c6090aa6027c35d866f0dee0e44a0e80292589363e2a984fb006e119c1c88c538cde1bda43ec6a9224d00b61ee82e90d4221f401681d90c0a3aa479783cc8bc7159c2b28c52805b00b417486a10d4a154c98484fb08be1994a0695e0805b0ba435086a50aa64c2427d845f0cca1a2c33582ab005a495c43e809f09c21abc1ee860924da1ce4af5875f070253dc18e834906fa4b1494b821f029e0714a35872b1b1e183ca3985e310f621fc84888d3072e1cfc3848b3ea9ef4c2417486a50d42154c27d845f0cca0f74af35473993e322c62786fb0d5222861b588a0a8d753dc6248b8b17b60dac905530990fa0ba4352809f0d420f7405f860b26d24f4c278832906920acc1be80e7024e00ec0ea821ea4af21f417486a10d4a154c04f84e10d5e0f7427d802d08be19ac33282ab0d164c2430487390ebe57ac1c095ed063a0d241be92c50d2e4a5c10f814f038a495a9b3cb5707d62ce292bcd8f0c1e4d9ca3985e310f64244457839724ae1c529b3d36728d551cea398c98abdb0ba435086a50aa613ec22f866507ba4c24af3c02d013e0c9c05995e6abd70f7483e83c903a245eaaf3d5e7079a074435d8100abd31f8c3e855e786aa48c4962865f0d2e15ea984c2e90d4a1a842a984fb08be4c2433255e58e9e1bdaaf0c697251d4c2634b8ecf8e264a3a475c349064d21f617486a10d4a027caf188eb2bc2578c17486a50d42154c76783dd013e138435795e709f600b422f95e5246a19941e6868b038a07440808371064e0284104948f261253ac2f2887d10fe214446995e92bd64b3c65855ebab9e53d439f55e999064cec64553099956) (ReplayFast.packedGroup 6 0x3466137865a9a2b348c70f8d19058e345270fc2c905a2387a691ce3b1c4a348a50fcd8f2be5287650e8a1e9acf3caca1b8d669d1b0f9c1f58ba09a7318dcb1381009a573a4c6958d39058a3a32743c14903c134ae74382c71a5558361f5960caf072f3c60783e31879305660a8bd707c63112bc0c6ad06155dfe394872d17f95df6091977b80b2022228cc5190bd25b7a8aec06322b95de61f3971eaeef1314332577590564512bb9c2ab041d271e4e385af0b8227824e3c9c70b6a27421e8c09f013a026c1e683d10e6e1bd42fe577182b24262bb7c60923b13b8e7718f34ac4f03cc077809f0136589abb6c099013a1cd41944e8785920b44743576ba12a1792acbc09f013a1a9a9d7c6f30d014d0e35593429db3029c2884e75870a565a733d3af1ccd383e7078ed903e239d2865c53b219538460f88e109cd3380c7345769a16a199abb3c6390c0217f2bb2c3f5215d5d8e3e19761909613a2bafc1ef04b95d7641e848caeb7210cb7a5199813a026c8cc47e9813a026c3f4519987a60f32465c8cb2332425ab8cc7112e315d6601c803707215d5e01b859325425b2c2fb42e587aa5d541729534aeab00ec0ef952489d713ac31285f6aea700dc174838f25761a9483e855303be13eaba8c2e907aa351c194811d01855d3e18990f2ae9b0d54350574b89da1a7aba4c5f3209d05f6098817cae8f1c149c194beae8b20e4436519da33a5a5aba1c27d0cb55d063c58170ae7f18f42be573d907220bab9dc535205a5a5ab9cc521253d5cde0ac8b74a8af042cb4b850128ad5cd611a9616ae67049c195573182224a4ab97c705258d5cb655e815919355cae557815514e55ca62ba972785021982b45c04f2d155c9635b86a0ae4704f47b154b187c63fec20f82d729615c861f1971f8e5a4072909c38524255c761518688a77b107c35793bcae37292cab895b32b0a2962b8cc6b70d015c5e35786daae2b016c064571386a20a92b88c72b0ee15c3e0908288ae1b1d74a2656638ab2598ab85c6b723c93ade2798eb6ae1315642a8869eac63091cb1857078e221adc3415705845e089c1198eb2ae07190c130570180d2043c19780e2aa3304c41149518adff180430481e2adfb1cdc193565180a659421d8c3f5070e0ec2a64d4c9079d5bee382939aadf30ba41e683c902923d8c3524edf8df61bf450a4dfdadf23b7c6fe56f983e637f26fbc1f303da37dab7bc5a529fd5bd611581150f3d429e7fd83e3214d3d867b08f691f4e0afc7c34f619ec20b341618f729ec33d841638f5ca79f1d84b3087569dc750ec9e74e178cae04a432d4e019c0207c40f68e169c0338040f98ee29cd339a46eb4e139c26372ab79d20d1cef00940444e719cde07bc73e4e699cfe07bc7384e139cd207bc73b4dfd9c2607b46fe56f1806e063276fc1f11dbd5bbe35592f4806300c40804e25858a3892b76c04300f951260d19448add700fc05456e9826a05eab73c13503955b9635d82ed0d415b8e1ed821ea6fb4df417956e18aa217cca0756df8aa2503ab6ec229032e25eab6dd37d0ed5431619990c4adb30e6c0bf56d7898a1262b6ac4590a761232b69c03f00f95b4607480fd0af55b3e12593f6ad9b0e1c1d956cb848e0782b64c24b03155b1e04a80931bf1579e01c80372bcd4656114919502f15b160c88dd0ad8740a433056c183de5afe02480aaad7b20dc3c956bb87ba5222904c11524115ae634a866685470a8c1a590d6aa37546c11e821cad6f1334044522f894a48bab5ac5450d695ace30086270bf152be31294af0bed5ac63b39372ad5f154427d48858c3a072c3dd8884ad5b13e42fb54258df25092b55c0652c354bf628b92fcad531d8c38f56a7a12a1782b52c5dd1de5438e11d809b0252438a937c21324dd5a8e22b805100355a8610181e2ac97010409981ed021a072cb25807cad3f08dc2d09616ad3b1504a0c569b8a6a1694a0c5699813a0d2c08056978a7611642455695898a486ab49c133044e072a929c4b90a06494ab48c641045a46dab47c1431ec54cae020932aad1b10dc2158738a3f308dc8fc568b88aa127cb44c59908e15a1e08f85470a2e030c01284faad0b15948505681ad02208aaa6c3e12a9943f635490fcad0750ec7da49ab80ce26aab40c81113ed544627992a0a853071c8a74fed82b24ec24fecfed0bed27de1c283b293575144b3e89e492f7043412d910700f925761c383e30739248601589ab12421a5ca144921a8a227dc34796810d5e1bcc388895d13fa4eb4209951112f60f8449092b387aa4acaa88c68f06ca1aaca88568180ea01dc342802b13561a6403389f6acff0aac9b5567d80ce274c2d589f6a3df14d48f754ff832253fa9d4c0bf2751576630295d89b0309346c04d4787aa351a6acc1091ab141e63b19078a0ab046c82a4fb7820e3eda94cc75d25313e663028f9898331ca460c5193832a464a870c06d21c1437603590dca4cf047c933546f80d651baa26c70f289959ee02684ab08aa166423a54ff8452585a949c4b5008a01f245cc19723de12a483488b9002e00149494d278126349aa61c05721514fe618094c286074fe488d43018e5e0c0418194fea987224c3b888232122530c212567986e60dc4080565f8ebe1804b2f56779046447294cc70d0ea60d5494c56758f3e207c35a56738e2259c63618754acdf))) (q (ReplayFast.packedGroup 6 0x3772c00cd0d1b960e6c07d87b50ee60b041628dc91b9e49e41878dbf1b995ffe1879278affb34341648dcaaff71a7434157f98736374aa11c113021e3cde6e388411a1502c61128249048a09346e1932d01623772686c0e901f63cdc6e194231a1a435c01197f59d664332a11c0e901f6063cbf694231a155eb63db884309213cde07480fb21ae008c79b818f219a5fb46854f3781f6435c01180e91a1a022479b86790cfe13346ef97ad1bc13cde07d90d7004603a46868089093621046e382a31b9a025414e8dc9044a375cbfa86731bbe0b346e88dcf0b4a3cdc6ed81150a6a1244795883f067241a46e9817b048a4cb279bc0fb21ae0a8c14e925f1e6e10e419457f59bae03ec86b802301d23434044849b1082371c1518dcd012a0a741128de10a860cecbfa85a51e5604546ed97f7a05219a2bfac49b1082371c26b8ddb0b4a045479557f38a863782686cd0b01d203ec86b829d1b920b2c6e7837d1a1637441658dcf087e10b46868dc68eeb03a407d818f2fda342c86680230eea5fc686b8dca8eeb5fb468588411b8e06646e182431b8a063c07490cd00ae372419e87750586377abf7c59f2d3a18844e6c889107d1dd60d18d0b031e27346ea808d099e135c6eb8ddb022a1dd2bf6d33d034608f46e3516f8b4e1242686d16f1bbe342c0868dd3044a03f407480fb00d242d486b82a31ba2372401180391b9a19e433982cb1bae37846e785432f964a543c18dd52dda126c2548ddb24be34342438441201615fa8b7d16f1a155fae1878378a2df45bc167829d1b915eae03b938d02020d1cbd557e98b4a370abf3c24903195f962a88ddcafc7448c6e457b7824e46d2bd8c5332363115c27350c7af563782420cdd126f621046ef81b72362372416690c71b9d5eb63648ddaaf571b2c6e7537b9b9621046ef937b1bc25eb46e797ab21020b0c6e457ad90825e8a9bdcdcb26f65edc6e7537b86920484bdc837c90834dec6eb88411bc25ec4bd6537b899e4deabd6cdd11ea6373a9bdc1212f590d2ebf08ddb0696373404a83451b9e0d4c6f0806b065a4dec3ca888b0fa21ad407f80fb0e761cf46ee86390c7a193c6e3841d0332098abf0c3451b9e0d4cbda57df846a01ac1cd80110f324414a23c7db002a0aea008c00f0022511aa01c32d068a0d1c6e58dd305320e6c15d87b328055f76bd78ddaac070514b0157db8d92377a797c42d1e5d5f660c78197030e370abebc5a72f815f5629c8ddaaecf09343a8869d2ece18eab6cc1251bb6048c6e784cf2f8d40ae8148dd5024a02243cd902b1b92375c15f8ead1ba2373c41f926920d25b646e9502b80ae372415f8dcf1ba2048c04681b71b8e0b0c6ef802520565e7e8108ddaa05740acbcf561990b221543d89618a05714cc04b8115099e40c40468dd5268a19c46f086791b9601b419f8dd1035e370c32284b1045240aabe9c07102460402be8c30f06ed5f3e0f581e0af9b08ac1998794af97025419c8798a3230cc419b8dcf23223732990c463204145fe8bf9320af8f1b4c6ef5793894a0454127845900de14cc04b97931b9e4454be388490f320894115822d0452089c6e98ddd1b86371429986cd1bc213a42ed944b03d237a4be4c3d7252d5e4ebc997c9031e4a1c9a28123022a01bc29980970c8a48bc42a885b0f2a1f5c196916ba2d6098abe4d7c91bba4a1c9a28dd50246045429990cd004248bc42c883d2d36458c6e157c9a50e4d1408a85330c8615ac42c883d0b3e5a5abe3c53308b25d7288ac331066a44546e557c5885a3742be1c2292f8306346e157bf8a723782bdecdc9059a373abddd07101da0222bd8d7b11b965ede6e891b1057e3722bd8c841222b19cc6f048418d5e44546e188411b9e5eacbdb4841af564a1c6ea85432f625064420877321023724bde83452f755ef66e5833f052a0aec6e8839b087e490c6e957b78242023426b97b2a22b04840d591151bb6135c04651159bc2048411e97b51b9e445400f97b701fe5eee89d97b9887e3742bdbc071231646346e581851b995ed63668de0af671b346ed57b18b4a46946e157af8da6373abd6c08d2f5706dc6e854d5a9aa0222bd4c4c92ef55e9e6e693131b895e4e11482272f26370abd2d0e72f471b2c6ef57a1858e0afc1628ddf1b92342c36690e71bb55e7e82f8dd8af3b1b4c6ed579b87ae24d2bccd75b1ba15e5e1658dc8af2b12b4685575baeb606b46e382272f274c546e2575b844a062a0c2c1851bbe0b0c6e492491ba10616b1784cf030a375ab17c1232c233acc0464185a50e37540918095067e01b42a18455234a371c6e88185035e374c046849b09ae1234bad8dda9d6706bc6e84ead88aa150c2494e6ba5be27da6fec31d23352bb61ee80b304452b9ea98930d2a1d2b966fe8e6a947328e456a8ae707ea2bea51cd62f15ca0f8c5764a33943a28cc51c4a299d6218fc7594a1d943a28a26aecd5d03363ab2946d28d2c215e465d783f517d9387e1ea8e1eaf1f30ec54b815916b9583e302960eaf1b182c2934ea3af1a3a8c2818ddaaf1b141c27f8dd8af17115498b5789845216940bf578782624372bc2c20b2c4d454e0829152ac4f016c0b755f39a36215aa1bc06302dd3cae86f946f1d27005c2454e259ad63da47c382c11b4135ae71282c9058635aa712cf5d059e35da70fd07d048a0f22691c26f0cbd) (q (ReplayFast.packedGroup 6 0xcfc6f0869d1bb20cf46e997af078a37141d583311b9e02c4017832d2ec65f4c68580292022371c070812f006e177484b87bd0f861e0c42584e9001211646eb950b0936490abd7cdcb0662373c058802f065a5d8c19e8dd30052040419b8dcd006a1dac1b9840eaec7372c19e8dd3065a02c4bd78419067e37842a98dd90aae375c22c85591bba0cdc6e6833d1ba6038409783ab078a37142ee9763212d5ebe19f86bd1bc1464619f8de1016215348c8575d89964832b68c5390a8614fc6ed8dd71bb2027c45f562f9e6e01f425484c11bae584633c8ddeabe714e41a08798ab8b01b46e680950efe1e546e8902f9ba608d46e182311b8a050c1158dc7016206b40c341ff8efe20e43c0849b24d2132c2688dd31bae375419e84552b8a373414c81ff025e40bc1a493171bc140beae28dcd24d2374c3c287d70efe1f8c058925f24f240bc20d82f51b8e452c16d81a304560eac6e297cf04b557161a197fe9cef190c116824f0c1e375c29a855b0d92377c32f859f2fde1acc4ef8e76a9af37546eb84550a6a01bc04f849b1e6e02c42a895c51b8e535c03881232fa646341a38dcd1ba608acbae97caa9af57146e38dd729ae3752ae2c55b10821362a6bcd0b0a6a3cdc94a818f032e5b246e154d59086375424d94d51bae14d48f354d58da61b34c008ddea6b3155c0588349271a5f4a8afc3550246457a815c4d7025602340588071271a444c6f08089004a4d646e5902b241a375a815c8411b8e063c4cf8ddd045a58bc6e185a720554d6609584d729a9444e1a49112a65b0afc1638dc921ce377a8a3c4550a86127c24688430f0e01149218dc7228e372c3ef9249af42373a8a3c04508aa150c24f848d10861e1c41e806f228e373c08782cb00fa372499e90b71ba60a8cbad97cb1b99451e24f80452486451c6e35243821a3ab60d1807c8fbf122435788411a1604ac0588dcb0d0a0cfc1608dd11b9249a48179359087e0c3c18d8dd301fe37343298299051e15fc0d684d11b8637541cd85a505761f7c75650efa1de08e41168dd31b8e5f1492150ef8a860cec04a806f1e6e1e7c42187950efe12a405888b722de00246e1807d031e062a73bcf3700de21049438dc71baa08b424e90ee9ab70cec16e499f824a152c03880b1133e377c9c681011cee45041a98d5aa283373c6ef86cb1bc139de2a581250162377c9c6918b1ab71dd46e5499f824a152c2598dd71082371c03880b1133e373c8c68dcd271a04048c592330692372c6e98de1045606146e185a52055267e81490e7024a152c2598dd700e202c46ea8455093e267c6ec809f0202374488a88411b8e044c6e498031b8608a42d28d0d0a8637841a994d69a1b51bc245499f8966375c6ea849f222a21046e38113024a025c29d8dd13006370c11485a51e5512ce90c80250966377c81e80251182373c88a88411b8e044c2318dd9012e11746ea80370162376c2948ea30a661914258856b133e2154be18794896748642318dd908ba37542298d0d1bb63a8c2998ddb09663cdc4208dc70c8a15ac42c88331ab6372481997ae9a1b48640928e76996f02c419683352fa6373a3bac2c3058e37248198dce816332dc6858775093602c46ed80e92ef612c46ea4cb78eea02c425f8dda90eb4a4c6ea47759a1a372c0588ddb0eea14dc6ee824d1ba6092c6e1839b0482371c123932d1e6e19140cc96d123291dd60588ddb1e6e34346e58225196e49246e395f30eea374c1248245049a370c9968ddd0c8606642d090df02f60cfc3db885d10ea22342b585d70ba6450435494e70e0257123bac0b11bb63cdcaf992491b8e34346e5806d044a0cf407187d72c22370c1258ddd0c865b443ba8262ada303a407d841b083a0df46e7477584961dd46ee56119a1a372c03680b11bb63cdcaf98225067a1e643ed839b057600540cc90dcabe702c46ed8f371a1a372c04980d91b8a090c12282471b86374c6ee85a12fbd4dee22e9206a49302c46ed8f371a1a372c112937b047a08ec11f8d0b1b8637149968dd301260cf41cd97ed21b93cde08881151e6d4386af9856a891f127491640b19a1a372c07497fd1a1621046e390e11bbe58446e782c31ba237243cd9249099a123c6e18dd7107e41a40cc8d0d1b965e2405897f8891f5ff4685849b099a134c6eb8dd5091e167c2d298071bb958468708ddf1a1a49961638dcaa1c35ff468588411b8e34346e592651b9e0cc408990e0a4cb135c07e80e901f60de492f857f23965b42870d7fd1a16135c07490e122a3063c04650e19a1a372c8a88ddd301a4384049800f1b8a090c1228dc31ba649941cd9610a2a34544c03c24b1b8545461238dc5049a374c6868dcb07364544b08c7b31a1a372cbfe8d0b21ce372414a82baa1c35ff468584d71a1a372c036822501c641a4b088dc321c2377412682471ba645446e2561181d25842c01c1af01194386bfe8d0b1082371c6868dcb24ca4cb41228dd30b424382932c22524c95ff66868dcb2ffa374c6e8926913d560063388de0affb5ff46ef8d0d1b96089407d833d3002370c121824b047a37146ee8dc701260434bf698071b9e6024c0787d13005603e6868dcb00da08943ca980d8a8a15046f0980b8ce2375ac04c41b24bd601e6869805858a372ac01c64104c56006bf68d0d1b960e6c112980122a205fc6e282470b42) (ReplayFast.packedGroup 6 0x27344f581012fa6049c0958d0b1b8e376c0cb85351ba2584c86e8ddd07363cbc6e949eb80f637840a38dc3045e024c3da8dd700d61f0c29885530ab215343cf8dd91bba376c42184590b4e129424548cb8d3a3762445c69d0832548c6b4477385b6508c3408dcb028e370c3da8dd70ee6169481b47738f6a375c014802f016214c429a81011bb60494bd742dba84601ec6f086811b96051c6e1822f0f6a375c09780b101fe0d541a78dd31b9a0e6c1d782db13d607342a085db1bba1afc31d407b8d02372c0a38dc30ee6222c6e7942320ca01ec685839b2282374a445c7730f6a375c0a38dc3068637342d294028ee71ed46eb86811b96051c6e1812f005200bc058877302063cdca1190d10202376c6e7839b0a96151c6e98dd11bba376421691ed11951dce3408dcb2492051c6e186811b9601ec6e8839b1ba61ed46eb8543045e1f0c049806b0f3a222c058842d2fde105a14ad1791bb101ee3da8dd70a86051c6e1822f0f86024c035879f10861e743b986811b9604bc86e82bb2f42006414a8dcf091a372424d807b2066342a868c7b51bae051c6e1812f005200bc05881031e6e04046ed854b0a8e37748688dd8a18f1d448d946818d02377c68bc6730fbd27ae3da8dd7028e370c049822f025e1f0c2d291048fbf0a8c3504681828e1ed40e2868b0d020d4c15e4681aca61a023dacd171a161ed40a38dc3005200bc8638dcb0736374c3ef8237045237746e38555202227aa3efc1471b861ed48638dcb1ba20e6c6e98d171a161f7c03587c3006e0084014802f016245048ed8dcf117e10b46ed8417081e3cdc39d87112a460b246ef86710dee37840a58dc5012659d28edcd172f5d45061a389eaa18f00d433f86792256450268bc7b5028e370c01a90c71ba60e6c6e58d1721ae1334bf08ddaa18f345c014802f0162125c26796d91bbe04041aa8347218d345e01b80212f7521d607690708fbf1f7c43a8dd28fbf1f7c68587b5028e370c01b80350736372c86b97e12f3d21d63ef8d0b0a6200dc014802f016221d408083551bc24084bea4875adb204942598ddb0a6e37723efc5310f6a051c6e1802f006a02c43ef80eb10ea377c16882c91b9e462c6e548758cf219c46e58de107360b1429c8dd31b9e49a46ed47df8162435c6e582c9058a377c6e786712da237823e0c1471b8600a401780b1246604ac6e9918b0736372a3dac1471b861f0c09787b50a6215542a785491bba37646ed8237012e3cdc2d091048f6b00dc8388d171a161f7c6e587b51b9e0b44b0847b581621ed41a287c08fbf345c68587df20d21e1416288751b9e034c3da4d178fbe1edc26684c91bb653546e787b526b25efa43ac1470592377c26584c7267a21d46ed47df828e370c0588d171ba61f7c06f8229045e371c6e281490296476c9388ddb2672378426597ab1bbd476e3da8dcf24e25ed23efc1471b8604bc3ef4d17828e370c09782350fbf05e43ef933d1a151f7e42081991b8d1ed60a38dc300d61f0c09780370fbe0d141a383431b96374c6e68235012a113c3cc8f371bb641c46df8773099a1ed4685933d25091ece3d98dbe8fbf051c6e187c3025e00a401780b1020222fcbe98103024e376c6858dc7032e08a40bc90dd20d2024c00187851b8a01f40a4814b0982419c6ef47c1ada219de33f8de08c470d1415e444f8fb636fa16dc7c1089e1fac14c839b05b60d8c8ed41478042188c07581471bc20d246e783531b960b14bfa8d0a828f345c31181431b8a024c0a381450f8619dc6e78343068a37346e597a5030a342c1648ddf2fda372c03685430f2e3cdc0868ddb0fbe371abd2c1431b8a188c33b8dcf068e374c1a18dcd075e0d146e582990f8643e41704677af42372cbd28d0b028a051c1688ddf0cee1bdabd2c62301d60084bfa5065857e372436697a51bb5345e31180ff02863714014802f044e08c46e38dd3108240441a88d171a15188e0179065057a372c0a381452f9e377c31197eda0ce375a311c02f005202c483281010206188c6e982bd1b9601b40a18dc501261f0cbf68de12f42150c6e790111b8e089c6e8879d085a222caeb97ef8e761ad2bf6c02f057a372c83297cf1bbe051c0a28c52aec31164bb0879ea0cb41943118dd3057a372c79b89cd1bb63784bd08dcf24d349a46e85065af3214c407686231ba60af46e5806d0286371404987c30f3e212c8328de12f42373cbe2837ca0cb14c42ab85590aa6375c6ee90651bb1188e15e8dcb00da050c6e280930f8608c431189cd2fda14c42ab85590aa61e7c6eb8ddd1bb2212c832c5dd20c95fb631182bd1b96051c0a2802f18a6377cbe7c0b1058e0b246e797d31a155f0e6e797af858a342abb3c74d0ded2736014802f0162040c79b81010a9a376a311c1431b8a00a401780b11bc25d9c0818f370202376c2a4854b0a8e375c6ee8dd90bba167c9b889cd0c455d9e6f082bd1b9601b40a18037005200bc05896030e22062cbb385310a8a14e42a18ddd1bb6375c31c900924195d9e6f08dc50462024c3e1879d01c6222c86a87d70d6a1cf46ee9709031e08c40978029005e02c4080863b0c72176c31e8281039a371c1f38262aec7051437b47c3865a00d486b87c2a12f0b046e447c39b960cdc6e6833d1ba65ebc1e29763067e378405887c31bba1d44bb385950c751f0e6e583371b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x43bc83f868081f3061468597b91b8e043429880ff01f203cc0348011016207fc8d58547232237846ee8dd9045a025c3cc883d2fae4dc214ac1851a1607fc2a982951bb5232e8c187370546448c194484181fe0df43e1c8a31ba112ce2598dd2857b490c15e47b58692478a3d9c1851a160b2416797e31b9512ce2198dc6830b1f0c0c287b51b9d06163e181851bc212cc6ef938d00e202c44208ddb0a9a1eca420c4b32f8d1ed63da8dd7030a37842598ddf271a21046e38071016206041a4874d06fa376c0808dd908363cdc29a84a70ab211646ee848d045a190c41f883d0fae2164131856b031e4d14445c05921991f0e2598ddf02460494bee47b58966377c0c28de126b2373c3da81252f391f0602b91588f6b06146f093591b9e155c2598ddf271a01c405887b382020d4c93247759b9e372415dc3432fd506160c28dd70a8612cc6ef82bb1bb640a46ea84a108aa123441e806f0d5e21046e3801101621a143ba818d1b86448c15190b70452373c6e68dd328465f2a3bac6af0966061434282a30966377c15d8ddb205237240c28dd70a8637542508455091a20ec87c81251b9a5ef414b83450ee70de417a8d5a8d035f946ec4185830a15246ed82bb89665f6a0c2c4b31bbe4e340388011030a373c16382cd1b96372402b829d0076117433241858966377c9c68cb71082371c03880b102464634be9918b1b9a0d1c6e58095053206146e9806d0eea370c11584cd0736376c15d8f370fb657ca259c7b31bc2602c2598dcf222a1dcc6ed8f371082371c3408dc3075314d41148199094a16941d480131e551ece2598dcf0ee65eca1d4c199094a0ea2259d38d0f6612cc6f047b38ee6376c4208dc701624d643a68dd72f263762259d38d09664a1c6ea87731bb621046e384cf1bae39dcbc98ddd29ae3762259d2871baa048c3408dc322a21ecc2d285a11bae12cc6ee47b38ee6376c25888411b8e191429c8f370d02370c1148c650cbe12cc6eb979308aa34346ec8551196d1dce3b9902b1b9d1dce3b984d7024a5bca3b9d11528461a2c0ff8de109ae1a046e188411b8e04948a8899f1bba15141148dd7207a169c02c946f283237523a6c55306925f4a340c01101623acc0c343a984521694686436f8a6a12748f3434b9b9a08acbe541ff83fe373c1a58dde839b08ac0e6434b8ce6372c162932d1a1507fe6ef854d02560d240ff82db1ae237420ffc6731b9640ac685849b09a237540228dd11ea6371c086924303fe425a16dc57b0c0e15fa15ed7b91b8d073620e8262830304ac889407b9a1601ec0c08dcf00ee375c29d8dd900ea372c6e880e70a620b046e4836f11ca408c28a857c80f74e34058807b069246aa0c0c075300901ee6858dcf058a372c685807b028f42d4bcb407b86a66012008c0b1005e00a401b81471b861ed46eb807b1b8a05240a580110a62150c2a0853b0a6a37846ee8dd91bb617cc27d86f70e9a409c6a88dc72b8615c41a983490332372c6e7899f2f5d00463408de1057a372c0088ddd005200bc0c08dc71082598cbe1418183021a046f081cd002237741d4834b028e370c3e1812f04520b6a340c0111bba06041d4834b00f637143da8dd7028e370c3e1812f004200a401780b10d02373c8de8ddb0ee6371c11488b91a165f4c0918551219a37640c7809721bd1dce0c080111bba1a046e7834b028e370c15e8dcb0752222a340c2bd2f42372a0c0c34b057a372c0a38dc30f8606043408de12fbe374c1a39248830303fc1a582bd1b9600446ee81471b8604bc0678f372846376c6e787c1068606043d98dcc8d030d2c15e8dcb028e370c3e1812f06aa0d3c6e98dcd046a0e6c8cf434b8f6a375c0a397e8857b0af41a28dcf2846051c6e183511ba608d41a546238aa25d221d4c029005e02c40818f370202152c6ed4011806a00446e590d91ba600446e586231b9e508c0a38dc3046e00d41a590d68023051c6e1801107360ea46e940118d02373c3da8dd7139a051c6e182370b4e1f0c09790d1002244121d4c8cb1b8e1a046e787b51bae1dcc4e6860f00f637140a38dc30f8604bc0588dd1085a4c4c20b8dcd23ca02541d4810d1b32342a1d4c2370b4e0ea486f48cb8d02373c46589cd8f6a375c0a38dc3025e0d0c1a38dcd1ba60e6c3d991f89197051c6e188cb1e6e43446ed839b24d2374a465c7b51bae1a046e781471b86169c445c7c32fbe374c6e8842d22751dce3408dcf028e370c11b87b51bae169c03d8dc50f8604bc0588349139a073486f91050ee6063c1cd8dc71ba610cc093840f03aa0a1a3b9c6811b9e0d244e681471b8608dc3da8dd70b4e1f0c09790df220a065cb62839b1a16457c6e94681828e370c11b87b51bae169c3e1812f28460b1468588411b8e5e846f081cd05b7066486f41cd812a025c4658dcc80f71ed46eb81471b8601ac3e18093045e1a046e58d691b9e508c03d8ddd0b4e1504b09879f031e210c8b78493093611546ea82c52cb6342a03dc7731ba600bc6b48dcf05b600a4058807b1bc207143da8dd7006e00843a881cd0a76222c6ec41cd80f637843b98dd30ea200bc6b48dcf05b600a4058942313d604040a38dc3045e024c03587c3025e1e5c3dd8419075607342ed91b28ee735a43b98dce9ad301ec6f086811b96051c6e1822f01261ed46eb87c3025e00a401780b10692) (q (ReplayFast.packedGroup 6 0x188424989210e1e1bcc3ba96430cce199415585af13a232345bd95a118724a3c2de93d11496058c13a81d518160fd488c909d113507561ee81d5079e0c5c10c47db89c21abc34f47758d02188424987290df21c3c94785af289e31ec58c86ad2a962dea259c3d709651a0631084930d0231041f587750d161f0e89088b50f670dac69647758d02310424987110cce0aac3ba8b1f005a09ec5c18c1105ae3aa23bac2ab0c42124c3408c4107d60d8c9058b828d6b1aac39846818d0230441ed89e112421c3c37986b50eea0f841e583c903aa1dcc94782f12ad11dce38795e08d6b1a04608862109261ad434591210ee622b23bac6811822188424986ff0e8223343b9c7fd170654140168b1e8d6b1bc4379871107b612cc357869f0d420a8c34294f3289e1952340c6210d0222b4b7d4681970620443fe862109260fd437986f12232485415582d70cce314c350467f826a47c233cc3eb2a6119de0b1930a8c432f4c2d78bca89674b6425995d889271c442498ca6896758c4a9444938b5e3272227c24d0c710d2e17486a4868b13cc35243378182047c44e431b823e030216dc72b0df6404a0c2c53704721e520bcc35526b5038609e96a08163287451983eb07ea28aa03dc7332c65010e08a925c8063146c9bf40118062061468580111b960cc419e83370582373c6e98dcd1b92374421697d0802300c407080111ba60ccc0218dce802300c40708010806300c46e781851a160b146e582db02f100c60bc807b1bae00c407680eb01ca02c409596d11bb6378418d8dcb2f9e19c46ef431b80f6375c29c867680f7061429a85430a82376c6f0807b1bb90b6e0c28d0b05b6373c1688ddf0cf219ccbf98dd685b700c407580b102565b446ed8de10a6a19fc6eb417982f20b6c6e580118022370c0188103030a342c85b8dc905960b3c6e78ddf0256049c33c8ddb1b8e375cbf488b885b705e40088dc30062040c07680eb01ca06146858069058a5f3c6e78ddf1ba204ac093842d1bb6371c0cb822906361e543cc877f107a4a4c16d8dd5001222dc9bd8dd68637025404997a685b700c408181851a1612fc03e41798022370c0188103030a342c0348dd3046a0b6c6e781271b8e065c18d8dcb07360b241608ddf02f2372218dc2db1b9e374c021c1851a16448c6e48043006200446e181271b8e065c0958ddb046a040c03482a31b9a5f2c3c1962e85b7061468582cb058a0b6c6e4829d1b950b6e01880eb030a342c16297f0857b0a748bf417982f21e64a2390dc82f300c40958ddb0022370c08181851a16003c0bc866320d237543c29292852b190c31041ff8b6a170461a40f98936417a008c0110162063203bc547068900c601880771b960614bd74077806201dc1a98de101f25eca0a3c64f0c4503e603b83531bc200c4bd180f90cf2375a07cc07706a6378401881851a160b2c6e48dd10cc6451c6ea4077806206140a38d0a8063373c3d98ddf006201dc33c8dca80ef03e46ed8dcf006201dc05882bd03fe14e42998de11bb20d2404f810083ff0af46e7803100ee02c40ff8de106924e3408041ff9b9e07fc6e6833701f2376c79b81851a1601a416d80950f321f6c6df879d0fd61e7c40f8299052a0d1c35a82e107ea374a16dcdd11b9e48dc81742bd83fe373414c8337030a342c6e880f91bb63cdc6e7803100d203fc29885550aae37746f082952eb608dc6e14295812a1e743f5877283ff061468582c10ee903e66e787b31bbe00c42a486791b9603e4265857f05b60ddc0c28d0b0582372418d8dd124da0e9207cc7b31bbe00c42a484cb069500c63d98ddf1bae03e401881ff1bc20a5415e834b85b61f0a15ec4d11baa11540c28d0b09a23754022849b0a861234421878705790aee16d93e90afd0a5642087b31bbe00c407c8dd7030a342c14a8dd9068a37542518dd70f66377c07c8031052a37641a28dd508aa07fc6f08543030a342c034848d107a49a415d837d1ba6371c1a1810d06950d1626882908577375c3d9803103fe37842a18ddf01f2061468580b1058249a41bb8dc91ba2374c18d86530afe0a3c26881ad1baa370c2d28455073608d4249906b26c90a566eb87b3006207fc6f0854308b20a54246883b21f20df41bb834305ea373414c8d5a852b0614bca403181f2375c0588ddb052a37640188dcd013a46348c58dcb089e01cc6e181851a160aec83f833d11c90aee1148235096500c66eb81851a16376c14a8dd90d0200c46e58337057641fcbcc8dc2806303e40588075068a00c2340c2951bb2375c6ed8681108344cc6e54681830a342c8bc883b21f20a6419b907f234637446f0902f1ab60d1c8b442959bae376c29a81851a163cdc07c8069002202c404f918b1b960a542278dcd06fa468c6e883471bc2374c81797cb0fb63ddc1cd97c0889f02c4a1a918c852b03e4058809f2316372c6eb82951bc20d2408080731b860aec34e8dcc857714d40c28d0b1e6e01a46e8842d1ba640bc1cd844f2f950a5629a81851a1612a479b8069002202c419f82c11b92374421f842d1b8e374c11582bb1b9a5714be5883d091a0024bec807c81f3375c07f884106fa460c29887b3030a342c4658dcb2f72371c08680f91bb61a046f085590aa60a546ee8dd9107a025c8e988e5af8a374a340c1851a160cfc1608dc91ba20c3c2168dcd205e) (ReplayFast.packedGroup 6 0x497a18cc319064219ac97886a4ad031c1446d56538aca1b727f7c6f91fdd2ff6b068bfcac9704843cd563b8d2e199aab8c10b2ae158ceb408420ac5f0e940de56298aa613eab09c355082944be210912f2241584655885c5154957ce33886a0abc30aac33355a7803a00a403895a6abb756e446d55d98d761a7aab4d6432ad157162659776ab63071cad8911aab7f071c2c395b2aae755cc3ea55b3ad4e5b32597c713074929de5978a7702b22e6a542ca8502b22f3a543d4d7150d569e0b781beaae71ec496d54d7a9ae55cc54c5599a11250daab9c3f514f155c6280853321d55576aae972b02a605445be555d949a28240ac8a1aaa970fac1f38b2eaa8f58a45a8553d87ce1ca445d90af22021b9cb165529820e02b2a7ec3e32d99535e1f383e315093ed612c8fb4a9ab1bec37e8b54a9a71724aed542784b20564a1354c78cd6131c333533fa67e1f2219ec33d06723dc2a62d4032305530e0f68fb48bc71cac2f18cf6a9730514bf354af87ea1d0a44dc3f51135528e382870117ad5266a35870b17c14c1e1139306a8c71aacaae519f8252467a83fc22720fd377e0228ddea2df15048b743a9822a0ea2a24c1992f11511e38394d289df13bcbab543b87aa5be2a1ac0952e01508e08396c0a4b3090492c54038c0252ba94dc3db25354db6162936c9a9b14ec6a653b389fe5ec28b4c12b22d1474e3b391d2946715d4519448f8a6a123a3a6c09f0e99491e095924689d71804275537b820a5b4a97ec54725f94dde0ca969ea6e3167cb4e536583da5a4a03ac0752d31009e0198026a0cb1d7c8324dc5841637126e3c1fb1b8d4d6e04896c683d3090c0f45359823e5ce29aac0712985464e0989192a68b0f5cb1d4e7b8d5639ea9a0c6fb2945009e00f80269d9b1744766533d8c0e4eca99cc6052989355e6318c6f0c2a31aa295cd572c2d126682f84990a554cd608d929ea65b1be437e8b8a91fb046c47e48e58be62392854c06121514c1e083975ea5b708bcb7452d984da111a949c53d09fe190c6b695cd20e54a263038526a27f0be4b75479d80d608d43ce42918a8e0a4221ac245266110a621484350e7136be0cc913e89431284bc54dad9b5a12b4252849f1b5d36b66d684b9096236d26d6cfe5097e36b2942c6070ae2120429344238e5a108a935c7e5076d48de30a9236a4d30daca80502f8ec240ba932c6152ec9497638794210d0e493e8dd8666a4931a64826523784b23b8a653c6a9194d094e12990eaa3f31c1c1f391452876427a40fc7670c120f6c983881ea3e3181c8ec51ed838e55ca8f3d3410e29478e0a795a68eef1ddc9cd51bd8e024e6c8de88b4a3b71aaca1251d38c125d0a8dec82b2ba146c6363841ea3571aac3b8519f8a9a05e28c8c62723c9462e355953ca307385c2bd8656a2ff198481481baa2f3180c277847f0a5945a62a6857ea2bf06dc0465151814e40341864c8f8d6e1a7a525c3d70c0a0764aa34a3d828a0e422e8ca3d0b72174251eca3d0b7a172462c4a3d947616bc51e45cd8b9a55c462e8a4b0b76323a3f2c0950fc9451e093828ea2835d64935513386d6208c8a242a985e20aa2894c4050d6e3b2a1cbc385072d44563048660832f3cb475a81971aed0ebe7b883af1ef540be8178756a2271de4a7e51058e0a43be37c9128a1a3434487791050b8216ac59051058b561a6c58050efa1a22bfc34d95bd163543462df85b31629432e02584712d7a02aa85bc3e70e8537a61aa824d0ea237a485b8751049a0d542ac863b03b2106245cc535117142fe114825ca16f087cb7194629bd318143048de8a13b067c9045097833e47d283fc19d2c950cde1a2866b2106017418b8336a0cb1c4481bc62b249d40be3b0844b0892598c3aa43b3902221e4adf83b2a05707840f382470bed409e29f91b0a02749ac8384f7781d6531a7a9c11b018d3cde3b392b48f830c3c3e04f2f8ba621b443888390faa122c06f80d304b93ace2a086410b3e122cba285d29d531c443ab4e7790761e0424580d300f939861f183f5185937862a384fa9bbf12e46eed691220e490a6edc19f241242fc8fa4dd982664caa6ebc53d2669375607e93769ba7087c02d821c9ba3018402e82209b9f025c8654dcd81ca03bc1464dcb87aa0ba4ba9802d2931372609e81e29b8f04f411d81e29b8b046c6e1c05b018536feaf78baa9ae332143568b269ad30d0c3504d5d8d4a0ca42a994109a8318a4b074d2f80720bcc1a78d4e9a5b0f146c24d0b80ae022a65bc2e907aa0ca2653c5650da93236354942497a71bf480e4a5387ba0872522d5990dad28ce140865e94571aa49c049e1806e00940b349dd9652159458845cf93ba27842e485cf191d287604f855126a927864ee89e1194927ae2b8903e93c327742e18c90939b08ecb8748cb919629644cfca4d0b56294a472c2472b29233e4678e6103423502467c19b032a34ba465c8cb2b66292a465c5c1251121065218a450b82291a40fc76707b64b6a3bac3db07a6078215ec07505791bfea248d5c8d031ab405394b889670c14249d1cf07250b0e35786a083ab188424987110dfe1bcc378868103aa1814259877518160e1c1fa881f1136232446688cf0ffa202c1ce8b7b0586446240fc3f5070e1bfc378860f0b4217e41cf81c5101220444fb8b7a8eeb16bc340477385ae1a820eac7730d02))) (q (ReplayFast.packedGroup 6 0x1ca40bb872b18de18044768f37185a3184375872f18ae464463a876326724b245528b0916da029c1b48bbf02b23fb49e5880108d61fd4aaa866aa3231ca40bb929c998b007439481770e5631bc4da88ed198a13cc95f8eb70d4a1bc437a833705e21214bbb4cc58e5205dc3958c6f0c0223b479b8c2d294a318462b91910ec64ce49648aa52eae2c245b6815906d2029c6628011260b58948ab52f998e65334630529d98d216bc63051918e5205dc630872902ee31d42d78c68a0b3156431c4177ae1a05da613c72b08b25b5429d937482ef05dc613928ea06f417cb8e4c6b803a5c14b56803a984f18043af862713521bc495f94c482cf0e3c0b349a9803a189c9cf919f073926965b285af16c51dde35b92ba8ad30ddc672439d8c4e4c72184c36b0eed05de18481770d6e47944768ecb081a1a7ca96863286130e7435b872b02ee31ac82c8c27134e269447686e30e5e31b48c88715115a22cc45a87f10ef220ac95d8b0306d23ff48a4841f0aca15842b4822b04b20d043cb86a10f160b5c7fa96bf06110e7639595930d1e31b20bbc7110ebe23b419f903702ed0cfe205967082ef1adc00e872b253a31b44d491e51d9618b4080810312261a2c3958bb907c2318c82c8c2706d61cac82c8c27134e269437586e30e5e1ca420f8825104e202c3bc839f073a1b5c36e8177067e14e4b3a529d8ebe4a7434586b72f325c6294ec72b20b2309c47686e30e2a22d441591910d5e1d541f0841f06d24aec58151918dc61cac82c8c270e5e0dac8f3505991da40563b084050e223e4635b87549ea331ac2da8c629acf180c95a4bf385ae0b0a4fed5170de218044fe49d38d6e4faa4b8c6270ebe196a490c2d7061123b639688ed17e62fe42d58bf491db1cb449088ed17f524863968bf30e5a16bc5fa48ed803a1cac3968bf70c025dfc31389710e1a467c8c848e9ac82088a37fc72b202909961e281e484bf169c94e40f7824e4be2038d603030d019e3b290588057128c7c8401da8a200ac4e9801d260a2482015c01d00cd00a613280cf04bd00760158071074e4fbc00e802902de03d630483db00e71d9c39c407180e203d407b407181ea23b4015801d00e601c4467802901ea359c37f48e789463d4207bc0f711d216bc4734d6784fa059a68acd6703e63452a20c135135d430629a848a9a23176c27d49af8bb6072a1dfc3e32c6e3fea073c6e71a2100ae073802b077e51444d74b2f87065a024e1c3830e564262073c9c301cd27961ee80bf0655270e34d94409357033c03e498d8ebe55ea4c0d0c125b5039e1d280e6877f2cbc073c981131a239c4c680e701ea0efa4cbc22d04b926364c080e70b82248407a85af11d103d6039807101e9039e073898100e601c44f288ed0382569c13b967c81eb03d40e04981831e01cc0388029003a05b446740f78b9216f44e140f584ee569a073c9ab01ee03d481d8417131a2604073837d132e522a4d5d4b7131b1a644c6499787d60dac7d0498d8e4e26aa4c3c6b728d926064d589871302265a4c3c98d0b5e261a4c0d5cb13015e8637a97052f3f0bc41e7556b80c655aaadec2e9079a093439c917b2575562637b83c726f940beb30902ea75f1bcc37a86872b124eba9a0c69f0d4a0d3c9be52eba6820e5437586ed25d54eee35493ba963f56f458f85af16315be628088b09ccf01540444b8d971a399a9aed35d03e207bc740535d802207b470d4e0fa51235ca6fac09b26b92e3670781f303da37d25c4cb8d2df22e227f8ce4103e63d027adcf5b0c8a3fc2bcec0a700215e6682f869e9fd7103ca3a841890eb117426488749fcb1cb435493c89e57309462185ad18753946b9e84729a1b39447f585031fc9004e79580131a195e5e04880971c0943a604990e8af2b1bdcbc9c5ef0aa2567a79dd7ad02f53c2e0e395aa9c773cec71d81ef1e155d962a18490a9471c0ca5151398a6614042b591390159232e22a90ec8b9f173c46550ed80de150c8764ec98b323aca761d7650c653ae67618ec91d7111d62cc804f08e95e2e307864114515e263af9672aeef1bdcb82c5952e093b263668ec8ae0b164c01d4eeb82e608a4b8282371dd55d9631d875f0ea95d7e11f828ca37746ec3ef575b8d521594ac986dca33f1d7c6d9865b233e195ababcd9f286e19aaba4c525253d0a061a58553257504b6140812cae871ca43968c1eae731d2431c572b85ce1a82b87c3d505d20c9ab80c6fd02b2083a94ec48f253a4a0274cc09d1d3145f6049917ca9af168496d5245848a0f0c74342bb825649142a682bb23452a3607480fd0afd2a1e54394d715195be65c8861717055bae309861118d12c162e285c116095ba639494f0adb3190431f8f56ada716e42e28b14ada32e1c2d78b7ead8f5b1cb688a270b5e2892b68c5b10b922f52b63ca23178e16f45e65565aaca1042b62c7552cc61d5ab60d06b25b53e961bb8fa4ab1b02541978798a7974d041ca4e29812a0244714518f9a9a463cb4b45238de61a0a18ac3dd156e2abc18a85ad15450c561ee8a7327962aa424083d515162adc39b87350cd60aac2918315066e44644f584e115761fecac68abcad4f0aac88c53cb87ba2abc55b86a90b5a2a8c1ea83dd15161cb453993cb2c755a862a9940ead3f1aa445d569da0261a22b19c1c52c655a6612381e4a12b425496b5693ac4a) (q (ReplayFast.packedGroup 6 0x12a47c7402b80563e4a690c041007e004268fcd1d1a42127468f4d8b9b1612746c65801821a098abffc4b509463b427ffc6f11ffd49f6095927c895f12bc6d08fd309523f32bfec17517b9442e126910b089d5fe6094857ca36746cc32f57f5a58a374aa61d6392986446abf9d425179e17145df57f188d64f62bf7c6ab22095fb638a97eb915a1ff4a824ee1813a026477057e98c0247624b8c60112e15f967728d76afc716e458557e187c644724d2c9a50b8a16e45bb4c7798ee31eabefc11100f95f76772928706555f36bc48b770b6a2deab97c3e329fa07b4b9757bb85ae0ec2bcbc36515e55c0e98580f793ca03dc67556e38de236cab51d7bb172158660598100aaaf0454a8c5253820a494a1e8c3d12aad54263009508a9331c0ca4c513f820a44fa14ac537052948be08a922ea94b0454a5248b9821a22e2132c24504c913be30184eea4b304a492c55ff81265e5a9fcc6fd27f147b639691ec9abb35743504dcf80de373aafdc06b2c31494e0259252910b08cc44251938082464a92ec69524b937660d08dd8aacb044cbe64043845a010a14ac22d052952de1e894b6a45f14d491754a5845a5c0aa4dc0972d454cae0d0932aa7931cb49e447e9960a57ea287c6ad0a1d0b963f482e49fbf3f7ca524c079f8e3f3424e8fd2960b57fc58285cb16312aaea4d85c1155516f62de85af0b9228ba2deca2d0b7a301a9dec6f12ac94a7694e85b90b8a324a206c8b5105622cc3bc8369277a518a205c40d08164b42b24c27d0c12592409e96e2aeff03a4bbf437f863a0dfabedc5890c2e47b2bdec159198e5dc2898c76722615ebe3b3828326793aa63b084051d51188631085c10b6a2f1abd5c28303855e262e094aca32315bc2ba946d232218b4bc49008ab83070c09d81c0a2f709148bd54df849609243ab4edbaf5e1704a6f4e1383ba384c2fd86f52c61384e0ee85fc9c23384c6fb8e111db5555e1eb93e32b81542613897bc9fff555c7ff4fc987a654226ced7ab0645366e08d8326895f366c6ce84af1f915f6608f94b4afaf1c043a057d582d60042be9d52503b64a82be7c47f0cc95f1e35086a50d7a13ea190c48123e20c844f557c5a9160a141ec844cac37500c111524b817e492a8cfd61b0c56467a343c68708ba54323bec77d288d5f0ea9285f68897112c32d92330cc15ee601c80372f715f060938378886303ac07f857c884f109c21857bf861e1a92bdec6290cb932062e08c80af772d341f38b5aaf734e3434593cb0cc95ed63968c0eaf67301c2da8c0aaf6313248dd8686af5f32742da8c9283ff07fc62085af18715eb6a3b81bea937526c5565613848a584abd5d4b5064d5e9eac38666af4b03b407e828caf47180439c57a180420312bbfc26907b618140e997779ba60314b715483837a070402a9482aeab06f40e081650111506e1ed941aaaa703a4aa9572788ba542ab8cc639048e17f246ec8dd06195c161268100ac6f15641a48100a2a31ab48a8561b8ebe58dc804961aad8b1804330865b0c524022986d119261a45128cfc75f233d5afe3549710ad5b116487656ab8c4a13dc2fb46c38d861b04080569d8e524012b40c13d02d1537615594dcaa1348d4a5250e38c16438a368c6d10d8a5422b3ec2e9079954660c89518acf3181c330567589f21a7a632cd570c26185c632567187ba599605f860b043d598e30990aeacc3053c0e28a52ac83071c73051d386d65742730c8bb2202229a40fc27d2732207c8e94bfd8d721aec0804be397fa2e945fe8e6117c5504e35c94130a9e1a7a5fecbfd07c658345df52f9a5f21a7ab1bc62d1a3107d60fa85e4ac375c9c080519fa33e1d4ab01cbfb18560f8c5de503581d640d2143c0ed01fa0a1aa91c7610866548aaf8c75506921132474c8e90441570e40696e2ab7b4c348a455a789e6323aab4c3dd017e57c2675c3dd19d5546eb10951aa0275d6480955658dea5a72a93c2452a4d27f631389fcaaab0474063401d803a5e8274cc01d1d3137d600e8df4a05f00748175535803a5ddaa92c01d2e09467e00e919ea15300748545523803a5b12a8bc01d2ac9533600e9568886b007421a481f803a207a50ec01d14394fc600e93f0a1cb007487254c5803a5aaa0c0c01d030105e600e817885cb007417254b7803a5d5269cc01d1a714f3e00e93cea94b0074a9a548b803a59e2a36c01d2cc1514600e9664a83b0074b315345803a4d12a01c01d28394fbe00e961aa46b007491a53eb803a570a9f1c01d2a454f4600e9524a79700749e85357803a4f8a8c6c01d23194d1e00e9356a663007499852d1803a4d1a808c01d20214a9600e92a4a58b007496251a9803a46a2918c01d246148ce00e9232820300740805009803a402201dc01d00753ffe00e8ffe98534b44614531d84b205dc934530384b2514a97cd05f0d1149fe93f85faa1c7007405f930b1ebe4ea48718220a307107c16b835727a526a630086271352460c3789402a32300743889065279d34ee1ed860b260533ae05f832899d35c6432a8c8e998b1af48f24c638d6e1a9a616c5dd18c5309e880969e91db0f54ade489d81924f3402e866a82ef1ca40bb92f9003a1ca40bb872b18de26d44768601198a18a43128f37185a464427986a528d257641a58e992b862c24829889d06d202d469d847f19d641c46138ce8a323) (ReplayFast.packedGroup 6 0x2e4361972b3049110e016866b0cce1a3c38283dd285e1c5445688110c0a4a6c83b903108863b6c74690ad2cc2229a221c4450886361a653c2a907ba181438993e92ede0e94333866b1a2e00b45b74c8d8e260aa459a89a50e0a4e9458f4b358cce345c335938d0c1203d41d28377306e361c844954500b240a4772977b02424fbc01d8db101d6198434f84610e6a19bcac4821e934b1c4c59a89a52c7648fa4d2c713074a199c68b866b055226941ee802d2ede2dbeb1d84112fba3e3cb1e49a58e260e943338d17306e269259ac66b08d61c14154868f01ea2cd45b78b7b15fa4e6a59ac2a901ea5e2257ec8b30ef222b44278ca695b31aac3548ad8953705649ca8fec8553199c34b82a8950b2de42d78b8085532a6c154871327fd0aa659a866b18fe2a6c154868f15fa0f648d9983918322a143548bc10b8a2eca57ecafd2fe52cd63358c7f15361a3c59a8c8d168131fe83286b70e22323c1ce940e95373b3c347866b211255141548767134a50941ec91b330720e446ae957505ae30643828715115a43bc40887fd0d522ffc7f685c515352ffe63f83b117fd50964d2868f0e0a1c5445687fd2a0a57727f7c6a92ca519a634b8668961f1aa43558b0e9ecf1aa43558ac4950b50945428fee8b7331cc2b18c888623532c2e5952e8553199c33585b908fe0aa49b4938d06220c962799469068a0b9c01d95252542052462943118e2619ac33382a90b7260fc68b83a509023094208945d06225f74b1e43118cd61204333832506223d9a612c3d505d235724d4c4f328d20d14173803b2a4a4a8495f81492ecd232631681008b7326a433582a923661044333868f0e260e9468b85b909aa5174b1e45b98e260e942dc9599251e3b34612929d225e2324127860f2baa070a192d63d1dca4a1c19249a9ac761c4cb39928f0ebe26a28d9d75100be32da154c66b0cce1c4c1d28d1706ee46ccc0d984108fe1214a34866f05521044a2e8f6685534e349f182a92a6961063338d1706ee1c4c1d286970cd656648448d872cb65dec0748121031a06f28d9c66706ee345c38983a50d2e19acc208d872ef640a409091b3251d3d9e7b38f7b057e3e82c20c667307f345cc0d42a9871a0aa2c1ec1c3037e08f40c657e38b8a05da57ec6ab0d525f8c57e4ca7912a1f6c653583b8ce2195434f567597fa59d27c7cf8f17c50bae1758fc88553199c68b82a8b0731d9cbd158378cce19ac26a83771b0d60d663e80a7163558f6b1e8f668a5708dc295517f8d421a7c17980ff281d16e660a85b917c509be1378d19049645fac19d15509b960c69c686c2b05f10c492f56c39ea63864330504380b2410cb61582d8a9a152c3ac582786d6609ac0dc7110d6e606c97c51e78d56479ac12c605304a50bac15cc1b181a16ac609582598d61d24b3a445b88b643b21bfc05d06fd59ce38886b7304a323c32a8688880f1d842039672b053321c63e85c3148d609e1b28af8b04b1adc3ef582385ae608627086a4b03f1c4435b9475191d10263b087110d6e323c4e987550aa210243195475a8ea41dac0ecb1b164216ac594581b8d421a7c34b82a32ff535fe34b8d7e887f1544647437186e210fcc0cd0090cc152aea558c86b02b60545e6581789e6180c2fd874928d16056c0a8bd4a1470f8c85158158b562f72c09cabd155e16ac55b51e786ca479aa3ac5e928e9604635586a91621601e35b9674af2b1d7c35b86a113a626341719806ab5356a4b8355758e22274cbca8c8e9f6703ac2bf4e7d8d5655d26c5cfb31cfa362ac07d3eb20a5603665085ab1955602e242866ab013434459457918e6a4ee4bc857838de25e0cbd94e718d4a1a7c35f934e9c0338047388010b00f18b4207423f847e1d5ac02c7470d3d1d6e179876b01f603fc35f8ec30eb5600e51883e3144d5ffe35e869eaf675214a9d85f8aceb1a8404e967500755e46080826f2d895e0e1aa834d0d4156a676097249d1b5ecc2d785c1182136fe6df8e8d2f21516ead48c469abf1ca43958cae91cf357ca2d84b511cd5ca623f803aadd71abca345609ac424c0412483caabdf350408055cf8792105ca49c3c9048a0f3aa2ecf0f182a16bc9465459a68628da9dcc7370e6a5ca2268c4d10cc145deafb93f2a25757649a786a497cb44ac1fa83eb17c944ae5cc83e7174d43669dc8ff3aa4a17e27ebcf4103323b1a7e2c1d90c0a164c27c85fc9f8303fca494d2f9a5e368a6dfcc1d189a0f8c5ef4c15982a36fc1fa95ef17d13ec639491769f271aac58e4f8fa51a1714787d7831d3b573c1f383eb17353a6e3528d7d0d3d36367f98d8c894f3efc2538fc093d31cac3968c16938f271c4f44e6f846e3c3a6d1c4f10d49360e2a5857a9a57029cb0442c18582343a251cd2b1b06128c25a8fda9a573f646d184a91fad345668a8d2a9b4b39a468784a31c0200446d281ef1cdd39fea2e8e9b09463a7273ec4b509523ec2708d4591a69369673e84a31cfd363662a856518e10b065c682c11c21360e6d2849d1b4d35166c68d769a87350cbff8d831a89066e0cd8eb49b6f3f4c7e385071c8136c633593ef0d4936367bf84a91f0535fe82f86710d3d246e6d8891b1b6d35f61a782f29af744ac86c844c85f73d7471082fb1ee1355e25c84ad1f8900ae0158d7b1afd31966328d572dd631ca6bdcd7b093a35f2015c02b096a)))) (q (q (ReplayFast.packedGroup 6 0x1f4c3dd81350396176c318564d8bba2212b24c1ef1c815906bd08aceaaf309e408053f5a2e64fd2a8ac6a10d3e1954b8e54e38df2538c89352bda57a4b0280bc3db0ec2405aa86c3e12b7d53861269330a9871c3ca8a530f8d5655e297cd15b0441479e39894e121dd426e84d911aa3674da41ea82e91b464f8cb249640984b00b4174866b184a0d148d950b586c60abca7643538d2a1c3ca8690b501fe0d4c838942098cf10141e98c66a3730f546334e85ad0642da633c02d1d092ede12c815906052d9637e8e6c96034d0c987900e953f2a7c58086ab176e05dcab08b6497eb1a3c8f34a9f976e46e434a8c672df622b43fe8a9f055652fc5b24a9f976e46e434a8c672df622b43fe8bf503fe2d9462c8fed153e279467580bf05761a7473c51b9976e2fd433386652c860aac5b28c6918ce1c3c8dc868698d31a3cba34bf596ca2fd45808bb72fd6530c63396fb176d2fd6a618c670d424aec16b8bf5176e4be4b7d8711115a31a440883b0a5f31a8415192f8a9970daca7654c3af325082a55c82b100a2064a61549398ea30ac1f38bfaa49b59345a951f9856a0acc01d4fc38c2a47e2555caab30253dd60588fc29b5752ac63e4a3d854228f26cbcd971ef60b247e14d898dee41840a494c49af336ac6bc82d105923dd26bccd89058e35e28ddc06f012e14ec3cc418b9ed646ec7c5418983160624074924ca61b532c9df4e71a92613cc9d48e70a0a75f0c5f9900e9d6f0dac9864e1387ae18142798eb71c26408c82957759ffa593c7fa5673855e4f22452d77511494b760168e1f87aa594c95d82e926d2368c7ef93e306aa4b7470f967320025792c24c2ab27913686b12925f1b4212fc7e958478d56403c73e964f85564e5a809d01320e157360ac8bcc841f1bf4107502db08a57346b64f2780ba3c9c811436f8a0e40b41b7529da53a593ac22c53309fe41cac21c3c3264d61064168d6c9d271eb441c85a70a823a4c1085837808a01f4b98810d1e61558eab19060b04b145439c579786d60d9457854bd85c60ca2631c36b2f2d261e631905f130d451e1119147044139a6a5e84fa8953343c7f484a91cd154be7bf85411f094536969914d064d4e1e64185ad18a94d7635c86a0a2f300dc05f91792a5d19debe786771fcd3fa69ae8ee926ba4e1c739491b92363fa27f3d64300760ad4333491b923612a425a8fe69b3b0acc3354d9b9b363672294cee50a51523e301948ea28f08ec8a3581fa6d226a280dc75d2035606e27995fcb02f156c73d57f388d65fa6155866a9ce319ac2798e70ae2b43cc7a99714afa71aac56757c58bde18cabe1c6ab270a55e2bdac7290e56328abd8c3170a595c56b8a81c288470d5c21157a196360564534551b8d6e596273fc60f23d9384687b951a89e3071c5c544959cfe3842234c49509e211a2bcac7070c2e3ec2bbbc4f127515db639497b48637017418d4c81971e49545be4c77990231dabb3cbfd0d055d665fe86a0aea30b9c76256559dca1e6c092852e89d7181cb2a84eb02015c7e1738ceaad572ff4ba55053a0a61a7c35280b51d3146561cd9194accf13c401d53fd817e0f7430580f719d62794985821f05c60b9c92f813d06fa39e49fe852ea0b3524c82c46218e0a188282cc3d720b1524e30583d70e720764c0b4ec58c0a3e646354ea78c160914126821f0a3617ea737cec51cde3a9a762c22f04663b1282cc60b09e651a475b8e1320b1478e88d91e313ed2dbeb339344888b2dbc222880c8d475c94151970688170f541748cb7017a02dc6d1809927c63f7ca49840b0d8613b435150a5838e4292b39c2e92b9d599e1788fdeaa2354940e29510acc344145e751e1905a4782b29c4f30695592617492b305024c6c91a564185d24aec35d95ceac7b607c204561b85ae1a92af7c3e12e3d57763bb9794a1170afc84555d58e521dc2ae1c75f2ccd436630290d8a8770084a1d50e387ba438aa84c7672a11562e3969640a4cb1c1c932557581ca5f12ab4d5212c3554be3059568a9971354bd8543b81de5f4a635cea118d543a611790e89e57126c7954e8585d250ec74254258d5a4f221d3c3a727ff09fc226498d8d6e26329ccd3990c125aacaf753ad86960a0427d53a58e0a2f3a9cad6310c714a6e35792baa2730d94b2950ad86ca0c32818c35508993f16bac94bc9d43026c04f85fa9b630f74a174b138d522c4a6a0d3ef2f85345e0859138994f4eec3ed958a98f71aa463d4a8f82b22a3a646c66b09aa199a5ffc16f03851116bd0844496df09f430483db2eed2cd6a3b9756888b09f430496492b850aa6c1d898683ff0aa40ff862085530aa4389844505521c4c59a4387870e0eda4d2d3ad10832fcc1d8444381ea18241eb81d91f8a5fa4ab593d1003a3504a8b41ff8886323415483dd134a1c1434787130cd600b46ae82d7088a210438a88ad10223a347fd81fe90830f743358d5d05ae00b43828713273622b43fe881117fe1d84746872d22364abc90a9127029e07141f086a916de534c13a884097ff1c149cd88ad1022306474683b1224e1aa45ff85c119112dbe1ee821906261132222c3dd0cd600b43338d170c124fa4bb783a516dd110e646868f0e0a0aa41ee942f0e2a329c45a882b2eda269438986671a2e110c3b48ea1029e1114127945303fd111630283dd14a601ec57681d703a6) (q (ReplayFast.packedGroup 6 0x14dc08186cd1f121a747b8958d116e20f443a48b782363cb408c8d7730aa0024921487582523e0c08c88b71aed037606e8e21023a615c7b940dd9f0a619443a8f8101ba35dc0918f73066a0cbc756d6651f11037606e98550206615c7b981271e5a3ab4744819d03e648749bd4ead90ea3e0406e81291f0614dcc2a81031e5a3ab43bf87850f0e220c3eb885d0ad613f432a85db0c3e1acc7c492710bea5a44ac1c1ef1de53ab603c985501d23ab49bd487582523e0c29b985501d2617c42c88570f06211c3c588751ee6047409381231c423cb46bb850102e2560c9bd4ead831e43dc0cb487582523e0c1998335065e3dec7c48f711d5a3884c338f7d0ce24db443a8d76b0cf35b482d85db0bba07ac1328ef29d5b0d5c08c8ead143d617ec2a81291f06040c2b585011c4204747b9833530bd61960948f83001a388408e97b7af6e3dcac31d6211de56186034885910aa1e0c021800300f9615e0948f832f6f1b34c2f400d82523e0c7c2853730aa040c048800d1d6a01ac11b87950f3e2154446856b09fa14047c086550bb6168430e400d81da03ac072800d1e5a0484bdb9856b0bf1b4c7c4985d8ce23e1ac2bcd7730ae3dcac2dc6cd1d5961660c79620b0af04a47c186cd26da3ab63388f88831335dc01f80691ee602440948f830a6e615408180eb0a02345c2b582f505f221546c38f7122fa06149a78ef3078a3dea006c09102523e0c7c285371d5a20b4021800d03123e0428084e6831301a46bb905f01060622756d85502523e0c081877f10aa15ac28385011efa3e0482f84c91aee00fc756585582523e0c076849b096212947be91fb1efd60160358eb4aeef3a24ba8c7911f0143260f990c929fd5ca63668f729c471a747b8866326323d72095c36104c504a6081811f024a38846bb803f1c463e24094812b26be01f2095ce231f1204946bb812b26bf130c2568a2b9f0e19c47bf479183d607bc779813d0f2104ae0958f73023e38840928d771c463e24094935f2e3e337c6708a1f0ab61a2c515571fa2a65aae17c96658d3a3dc29afcf812c964d7c7bf564b8efe20e4b6a535f9c463e240928d7702563dcc338936c825304946bb81291e5a03a49af563f9aee3cb49d4d37b26bf063c9d44e239c463df40958f73066a04946bb8069023e388401f809102523cb408184b924861dfc9af8f850a8a08b43ca535f820604ac092811f1c4204a47968e231efa35dc01f84b92486361c3c287d70f021e2c3c181a300d23dcc075935f1de607bc1139253227e02ac054825b23ba3e047b884fd05ea10742a19793269e3dec7bf83c120ce19929afc7810f161dfc7118f7d02563dcc19a81251aee01a408f8e21007e02440948f2d020658fcab287951ef608a475a814326be140c7c085f32d1e07a40f5913f078a3dc29afc0ad01560be40f5935f1ee158fe07480eb01ca150c29f8f7f1f024fec2f993eb20f5388e0958f73066a04946bb8069023e388401f809102523cb408196d71efe150c25692430efe1e541148eb5024a04a40748e22ab07063c9628196a9034c5475a53d79e5a35dc9d4c19725c70674962d0f71d1148ee3ae870d23ca48ec3aa51798fa2043c32288d8a1c71d74a0350b1a1664a8c2cb4f778cce13cc8954f5f84420b5ca4048ed83b20ba44764ec387c6460a4f2c7070e022c82474c2b3056a54d23a3c3dd06560c8c05c97508e33107cac186d88e2f0cdc1a282e725c61214a924287850e3ddc6fa91b5029919de2d785c5153d03de9988e991d8501d61ee80752616599409e80f680eb01d407b867728ee058c30583dd0e721c6433287170b9d1c6603a80f728ee058c33b84810e1e3d1a07bc0f726d24e348fc971f007503de23f977680eb19dc016807522f2279203ac3dd0c1602fc110823b271a19dc9b48739005a01d407b8769135223a4993814b0dee1d1cc0293db09da500c2e74677a71a182c1ee873900ea02fcbb7865304f64f5c17192c481ef0f7430580bf04424e3439c80752d76472433b80f70286052c0a4964b0dee1c640df85cc93cb01d401b802508fe42c414780fb02da438a33bc07523f203da03ac07526d24e341ee86772616599409e89e519d619ac173972893cb4e34331977723f119de305843d04f209a44f293d30cc60b8c9d490e51ebd01d6a27938d017e182c1ee97cf0cce19dcb1f843d04f209a49e997992d5601d4a9b467784ea19dac29d66b0ff6424c88092a930464abac28c6ab309f4bac757d7f32e0123b64768eaeb09b0f5cbb751898dfa1cb4354969f23121cc4880824f30995cce1f087570eaa183c35790a1083a1b62b19c73307ba02ccb998aeca30758cc0a7911b0ff61ff4880882323064852b19c60b017e0f749858221049e58cab39c6ab2ce55baeb7587408767184c0e383b2a5d71bec975584d900a478a802d0050e621abc40c97bb0d41598e38483f52cc542b63559505055e20043fa90acb097184c9ea87db1f61604e16b98210bc953be39494eeafd704348fb5799a71a2ff28afc12122bd2a8662d8b6702b22a82ae6d5cd15055016a028b6ca6972dd41578b1086cf167c1b345059fa64d2c7e78d171c810d9e24f9371107e21cc2eb42d98be65aba156c78f0a0a14f404b81071f6e038c12d82ad05b20d9c80757058a965c1250cc5b10b562862920c095248137a66c08de8ad07) (ReplayFast.packedGroup 6 0x1e2c32281a31aee046471081231ee6040c90f80ab21ee140422f8f80a68f08ac1148f7b258b52e475a51878232388400e86f30dea039402480471eba3a2409f935491630d64796801d0de603a40c7819900e23ad20d1c3591e5a04a47c180ed01d201e4034887511623ad4114864511723dfc22e9071098e07343bf87850f0e1f5c42e91b7230e3e040d191e183e647828c3c1291f06040c04b853330be1e5245cc5a5117145e683f8ef2916300740748145031921d61ac801d0de603a40c78071032d0d6600e86f301d204846bb88b110ea3df407280ed01d64d1c7b980e9254a38840908d77003a1bcc37a985502523e0c9bd877f0fc60d6427e85011f02117c16c8ef321ee231c0f88e89027e018c01d90a9054e3d7498c8f70a1ef007407580e505ea0bf417c8f5d1ee20a8403293e305e50d66c2a835890eb039407680eb268e3dcc07492a51c4204846bb801d0de61bd4c2a81291f06040c28388751de643dc7ca915303e20bf47448f5d027e42a42299460a1ef03a40908d77003a1bcc458c18f00e2066a43ac0e901d603b49528e2102523e0c28380e5268e3dcc0908d7730aa17c443a91528e97176c3a54875b0b2066a2f8c01d0de61bd407582f505f217c23a5cd6d1f0117c6ac48f70839b35dcc2a937b0347388408e8a1e831335dc9d48f7281bb19140d19187248500764588e2102523e0c08e8f731d5a04a47c181891efe14d44588e2121ee3df402f88751aee046c796811d1ee60374c2a81cd2486000c9b685f1003a3dea2f8c1a300d208acab29178839b04a47c188b11c4243dc7be805f10ea35dc08d8f2d0346191408e8f7301ba040c3c287d70da63e1c00e81cd1ef5007607680e901ca1d44863844f0c02198462987350ece1d2c2f8801c831343dc7be88b11c4204a47c1811d1ee603b422e9071098e062287bc8751aee22c4710811b1e5a068c0948f830c8a04747b9985508d61424c1b878710ba1b34c228f891f02417c33884de916321d46bb80e9258a43dc7be940101ca03b406e80eb11623cb49a38f7310ea35dcc2a81291f064dec8a9877f05f220b47b886cd1f121a749d9d3b31f0143dea0080e501da037407588b11e5a4d1c7b988751aee615487b8359a2a60bf47ae866306b1571e2998f80a58b063c0cd81a1258943de43a8d77031e066c0d090f71d11500606e81291f06141c7be80e501da03ac4588f2d268e3dcc43a8d7727534db43318d86a1ef03a487b48b190ea35dc01f80dd30aa04a47c186452486068c3c087850f0e1e2c3eb885d260e3bcc9d48f7d280213f428088b0a80361540948f83020603a40b880ab0ad63a242999750a75321d46bb803f30aa490c3c3885d0f021e2c0948f830c8a0374074850720b661140b89776a3c31e44744516f9f02176c29991e11ad921d60948f8310ea3dfc09197b690eb0464710809102423cb40918f7301ba04a47c1810322de3df443a84fd0a023e0422f96df05b2176c77981ef044e4ea49b281cb1d1204bc09a8eb5034e458a9d4c53500de191486a87b901c61f441b0826090eb04a47c1853502423cb408c8e2101ba6154074922f10b2215c41e88470f1605c474488750012122c2d28eb5034e43da43ac1191c42048479681711d12040c07480ab10ea07ac94ac1ef0bb648766e48ef2a2df048479681191c4204a47c181030a0e012c917885910ae20f4419878b2d365a2c0558eb51d1207ac6b750e19de622c6b708f8090eb040c074817101563534bbb4509823235dc0948f831efe14d4081929486df1b4c7b940dd82523e0c7c2863f01b90d660948f8303131b4c7c340dd82523e0c7c2985501ba3dfc43a8e210a123cb409081271aee3dcc01f836f1f0206241ac8d1686df04846bb81271ee60dbc0948f830a6e615408190e10ad6215c3c596ab116143860938f73024235dc048806f02523e0c29b9855020603a4283869d1efa3dc419790e10fce43e43f587830f2e50049bd82331d6a063cb0f8ef2a1c34c647ae866326d9388e3ee8eb48a130dbc048806f02523e0c29b9855020608b428480430f321e5c42a88b721f215ac6bb85010a0e048c7c08f7d1ee61b4c7118f868a130dbc0948f830a6e61542848d7702463dcc199832f1ef63dc4870885910ae20f4423869d1f02116428096971bae13942d38ef30bb63ad41e281e8a1c361540948f83020615ac280869d1f011426116836f0d5e04a47c1853730aa040c0768cdf19c222dc42c88870ad613f428085090a0e3e047be940f0d3a176c19e861f2b8e187245bc079049e6154074916e86df04a47c1853730aa040c1b78f8108b21404870436f9f1222dc7b98123024e01bc1b7921ca2df1e0c9d4436f916e3dcc0938f2d045a048c6bb81291f0614dcc2a810301da1acc1b78f7d22de2164443856b0c3e13f4971c5db281d45bec2a80e9107a1e0c8b7937b1d6a063c971521d9e5a02440948f8330aa03a4021877f2c7d22de09486cd1f0521d606e8f7f1f0a21d445b4ead8d9a3e2245bcf81023235dc0948f831f0a3ab445b8f7c9d5b611442b8847276522de7c0845902363cb4116811d1ee601bc0948f830a6e615408188b71ee2563441e859f091522de08e81191b0e0c5c33195fc90eb046c796822d023a3dcc03781291f0614dc08188750f0656343668eac90eb046c796822d023a3dcc03781291f06))) (q (ReplayFast.packedGroup 6 0x35dc0038f2d015f068474487dd0335007e71080af003e015c02a8e8902523d84283804b000e3cb400e81671066166423c4175831e01220b3c5070216001c796818f0f1a216482d856b03d607c431e89cd1de504a60c78001011a133c6898f7e815f063c057401d8a7214dc7c4941d1f09001e0c78001000e35dc00e8eb50322442474440af80024332056c5072195007600e819f1d110126000808c803b001c6bb800101090036280856a800f01e4127819d1d1244940cb400181d202b40008e210232059c0008e21023235dc08e8f73000e3e140568f2d02523e0c081801d1ee2003418b8d86803b08b43218537286a1f5c46c400d8002388408c8d7700d204747b980071f0a02b4796822d02523e0c3218537003a1bcc37a810301d60a9c179958907823bcc7bd8093083a4312000c0071f0a02b4796822d02523e0c321853730aa040c04881750ad6215c42a885b0f161f5c00694a504ba02ac0c78001009200fc0218f5d1aee42047b9835b015d00360c38e89015a3cb400680e903d607bc90e417582523e0c28381751ef9061e0948f83000e3e140568f2d0c8614dcc2a8103008e07cc0e68f7d02ea56d40554175801a04a47c180ed09fa1404a078f80815b001c7c2801d01da03a407592a5024e38847b981751d12061c3de80ad05ea0be42f88f711de608cc15382f303e204cc8f540ad830e1e3407480eb01da4a9471081211aee00fc00681291f06040c94096f9015a3df47c084fd281d061e0ba8e8901d203ac07692a51c4204846bb98550f0606849bd417581d203ac07692a51c4204846bb803f024e007437986f530aa04a47c180e5027e05d40c382a12152114c50f82b70cc60bd47be850725025af423941878242049c6c34175824e04840cc400d8bb605d40068ef3030e38840f781f11e5a3a240908127031206660308d86831300742ed8175001a3bcc0c38e2103e23a2409f91f2830f00742ed800d1de605d40f5811b1e5a07b4744813f2c4d00360ba81eb02523e0c0038f850a6e00740748149248a07847bd83c704723dc40068e210232047408d8d771ee63cb4a1a8643083a1f5cc008167831e4f5a006c01d02ea07ac9228f7b029203a40f083c71ee2001c7c2823902523e0c29b8103001a3dcc09381231e5a35dc03488b72f95003600e817503d6052407481e1078e3dc49228f7b067a001c7c2823902523e0c081835705f2061c6bb81211e5a190c006841d03e6098c744818f00aa059a0c3c1291f06001c7c28537003a1bcc37a810300f201a401f957121d6361c7c085071b123df20bac1291f06001c7c2863f020604a47c19855000e3e1429b81751c42061c7968121024e07340c48f7c830f04a47c180071f0a14dc00e81030c8608b40c38f7b29723ad4130861d111a1f640cc825c84c3001c2d08f84839b141cada905a830f001c7c2822d02523e0c321824f02ea388400e810301d2003412e94a5031e10747b98123032e06160a28186801b001c7c2822d02523e0c32180910a6e615408187d10fb2220c42e861f0ad61cf42808f891f021a7419e800d0f2a01bc7bf417582523e0c0038f85003a040c08c811d023635dc7b98f2d00d2190c0ba94b91ef6111c20e8333294a1f440c2865f132905d60948f83000e3e1408d8f2d0c8604747b9811930aa040c75a8197217e1f543e887831d260734c2d8f7e800f0074c2a81291f06040c1ac8f2d268e001c7be81751aee21d4c1b80450efe1e043c287b90f161f5c2b08ef304c2416c4bd825d1c4218f408e907b1ee6176c20e81cb1ef604d4962426188da38841ac8f2d0ac23bcc0f68e89003a04fc13096268ac3001c7be985502520d640ba88751aee60dc3bf882d04c200747c180e90292078c7b1874a88db001c7be985502520d640ba88751aee60dc3bf882d04c23cb400e8f8301d207bc8f08ef31f0205240f185db1ad905d613083591e5a007408c8e2102ea07bc0f98ef31d1205240d1c05502dd05d60038f7d02523e0c08c8e2102463dcc130801d06b23cb49a3905b0f121ee43668f8902ea52e492290c71d6a5104779417582523e0c08c8e21000e3df482d878f0fae048c7b98261003a0d6479693470de6615408180e91ef6111c0d1841d01062a4c12d80711d6a05d453c4261800e3df400e83591e5a4d1c0948f83020607ac236812302323dcc710905b0f1e1f5c3668f891bd23dec20e864504c111b62368ef303d6001c7be801d06b23cb49a3985502523e0c0818d7710ea60dc0228f950efe1e144bd8e210f721f5c08e825d1ee618f420e907b1ef6176ca5c81cb0a1304d475a446d83d6001c7be801d06b23cb49a386f30dea61540948f83020603ac2368d7710ea01a4c1b8f950f06388408e8509016602d47b9958927f63dc47c085332b1911b60f580071efa00741ac8f2d268e1bcc0948f83020603a409181191ee63884025850720b617c43c787d70d9a3e246f48f7b083a0ccc130825b031e1584038980521d5068e7b98f2d1ef6111c8c04007834635dc08c8e2102463dcc00e83591e5a4d1cc2a81291f06040c0748645116207ac0f791e11de63e042f88e870a66345c1d583c70002001c2368f70916322c40d18d770232388400e83591e5a4d1c0948f8324121f6442e90f7230e117422f8f7f1f02140491750f782523e0c45883591e5a00749a392090fa6) (q (ReplayFast.packedGroup 6 0x3740f582891d6a02146bb8111034a3cb4b4882950faa1f642cf878310ba3dfc9bd96ed0ad6131c7108f5d09fa0dfc50f41a585123ad409d817f1efa018c0b6c1a502d90a5631f849b000e5a443ea87d710e247bc2eb8f7f0d1e0d9a144c0dd03d63e0c29b863f02fe3df40cc849b000e08dc2d082951aee0a243d682a102f63cb40028ddc852b168406e81eb1f0618fc0bf8f7d0332126c00384c91efe25ec52881b11e5903767c185370c7e05fc7be80630332001c06e8f2d20823ad42d082a106b60a262d0849b000e0a541448f7f06cf131c7c342a18b4208dc00387ad1106535c30e8ef30bb6371a144c63f05110a56088823720da3a4c71a40dd9f0618fc0bf8f7d0332001c06e8eb50b42294475a85a1049e18fc24d80070382132426a8f7f1f0e3a4c144c86d0d1e175a0e4c0072d02560c50340dd845a3e0c08a85370c7e05fc7be81990936001c00080851aee01a40e4856b09fa4a7c7108091007e4dec06e877f08360d9c02141c9845a0454003885910b661843c187d726f65bb4c008e2106ba3d7487d8f7282ff3e0c0cc849b000e00040e48f850c7e14dc1448f2d02fe3ad40428d772e62377c3c381eb10ba2364839417f845a045429b863f000e168415082950c3a176c0bf8ef3026a535c6d787b703d6217446c856a82ff001c09e85cd11b2078c2b5824510b257ec7bd87b107f205fa2e6c1eb0406073471042a1822a001c444888d10b61f642b589cd217d0a267c181c91f0a14dc31f800700020a8475a85a10b9a08dc77981fb1b8e08ec2ed82890c3a06c44438d770f065cc22e6c1c91f0a3e0c1508eb50b4218fc00394d720d21e14b98835b9aee06c452842a18002069411e8085051217346bb41c983923cb48aa8001033211ac0e48f2d04823e0c6bb84d90b9a1554144874b2076271c1ad41c983923ad4125922a83933e0c32281150332126c0e488d905423bcc09e82471ec645bc0f142a1800e0a847c18645260e388408a8d65039223640cc8c5d1aee126c63c8859245e15ac7bf8539099e3e246c08c6498f300040e4800705423e0c32293071c42026408a8d6518ba35dc0cc883d2d363dfc2678f8718ca48c40944c6588d63dec20e8f7321f619b2150cf83039223640cc8c5d1aee191408a849b0faa1f4c3ec883d0f162174b4d856b1efe14e429984cf1f123e047c386d31ee61d348b982f5250238849399626839331746bb82a104523e0c322800703d648243ea87d3107a1ec43dd878b2d36416c7bf8e210aaa080c77981352d06433c0e496e72076176c319824d1ef634fc1f18c4a98bb08a47c18645022a066424d800700020114b9880dd0f0a1e1c20d87d710ba42fc0f588d920e614e41b58f8923463dca4e6c1eb11b126b6b60848e92f704543218e930fa242fa46cc00109fa141c6e18e20917344b471245cd800e07ac10585cc916f3dfc82f93b28b9b3e547104367865a0d841be8f7283334a3c0cc8f7d000240ec1b385cd116e3e0c733874b8c62176c0038d772e621dfc4168d6d1f02154440e95f70c710d9e1b38f848b47399c6bb4367a0761c4c0cc8f7d0b460d9c79645a3a0de1f746bb8eb50972168454f436783323df400380010c820d9c7bf905f1f02115c29e85a31aee011425c810d00fa31943bf85db105a4a4c2728f8309fa480a2d1c5cd03323df40d3901f1d6a3e0c2d084b1153d066600080630e963dfc2d18f850b3e06622d1d28f207617343a58f7f08d6053c30788b71f06129454f83590b4a168c2ce8d771d6a04440d2824b1e5a18e432285510ab231744d68c731f023e242cd845910be400c359909f045643b245bd03b0a9649d440e824b290522c69488ef29117001c29085131c42064c7c04875a1a65a5a0ccca9f095a06623a5c74b286e51dc387928e8e97018c22e848700ea1d2c7ae94c30fd20abc91f474b88ba0004331977b143e0de407f83492a6d1c8e031813d0e465d540b6472380c605a4bbd81c08c3f168490c8f84854f001cb98878710ba611415345f1800212c425f8f7d1aee018c0444561800e47bc45c90691e5a4b6c6e38ef286b316941ac81a71d6911b600384cf1aee5cc43c3885d05e661147c086550ce213f47c4853920e50d6e8bb8241103a0404203828c86b3167c2d28f8522ca3ad2179c6450c7e3cb48428f84854f417c7c042a180024422130d73109fe115ca218780840313346bb41a18002067e2a3857c833b3714710419bae8a17520ccc0891aed065e0d39024832712b40574191a5b63bca0bac4ad0b4a02be8ce937a803f169454f4007800e3cb400f80ae811b5b5c7bf401f803e3e0c0038f2d011a193c7c2818f204a3df40ba84d7099a3e1c7bf9371107620c48aa934d1d1259ec7ae4189a2aa3cb2046c0071e5a02348aa8e88830f0d3c7b8408d803e3e0c0c790251efa001c7968001032a166475a823d208a061c399860b0c0a0804779808d1f0210c4872408d811a38840c7850318f2534c2ee98291f0a41743914187831e053c0038f2d032a3ad48228001047a51140469621044102360038f2d21b602320b3c9a321e5007e00f818f22c2007c0038f2d011b02340b38e88811b063c0038f2d1aee064c0464167831e470a094c6c91f11007e00f8f7d000e3cb40c78001111602be0578d76811b473475a401f831e000400f849b096a02346bb401f803e) (ReplayFast.packedGroup 6 0x34e02581eb001a18f400380d30b4a16847bf8f8501ba07ec79690bf0fa61e2c05584fd0a064fec7c040dd8aaa012c0f5800d0c7a001c779822f026a037427e80ab0f121e3c3dc87d7039642fc2ed8f2d238208348f840dd9de604d41178555001a012c30481eb0c7a001c06e80ab0f121e3c3dc87d7039642fc2ed8f2d238208348ec40dd82e6207c02581eb000e337c67085070a063e0c7c093210c9e193432a905f1aee3cb44b881c12672126c46396dd01624d0a069c00d103e012c0f5800701ba20fc3c780d320b602ac7bf8f8309fa140c7c086550bb60384779822f0cfd03862a481eb00024fec0fd8f851e5a377c100857a81bb07ac006863d000e41a43eb92db217e3bcc0fd8f2c81a7115424f804b0c7a001cb4d937109165a5c7c18f8501be150c7c0864f1f123cb490f82f5248e5aac7b9400d800e00040cc849b001a03747be80e102d207ac0d084fd0a2e388402582171aee13340428f7f1d6a11542d280d301561e343c4883d0f623a4c98b92db1f0a3e2477982051aa21d24c1240d383320034003849b02d207ac0d084fd01c2145c71080dd1efa012c10b8d77099a3dfc00080851d6a1694069810728323cb441f81fb20d2064210bd37b020a49420d0c00d034203820ced7cd190105a6070800d000205a428b8dc282d305a46bb8199001a135c06e866482571f4409541698332388400680e10a8e05a40cc849b000e00340708547000215f427e915305ea46b20b4c49b1c42001c9bd87810f1600047ae857d09fa454c6ac82f505f63dcc8b9918c81c303747be800101c202146bb80450332126c0b4819d1c42085c921816d04163cb210bc19d1c42000407080851aee03747be8f8108ae1dfc3c2882d0fae085c125823d04863e147968ef32d22375c0f584fd1b85085e3bf819d1c4203840cf8169271a000400680e1010a03740cc84db0a920404196819d1c42085c6bb80691f023df40f5820b042a080c79687391de604346ef8227254e3e14b9c8f88833f04ecb13419d8002038404280dd033235dc7be8f8108ae126c00381050a0651820b4c00101c202146bb80dd1efa3e0422b800d0332126c00384cb1efe14ec0b48e2126f6140c057877f0b3e20b47c284e50a96092c93b41699f02066400684cb1efe14ec06e8f7d000203840428d77008a01a404b849b013205a40f5820b04063cb4779810d2486377c113877f1f0a1e542a5824b02ff0cb4080416980b645d4070cf8101ba3df400681990936001c0008eb502fe132c26b8f7f1aee16940228169015e5a5c710883f1086370c834878709fa4b6c921918f1de63cb42ed823b01c105fe0bf805500c238920bfd38d1d6a00340cc817f0b4216947c28f7f0a9613340ce819f038246a477a84071039067e82585ce833b35dc7c080dd1efa003400381eb24a6388410b820b040607042e78f6f2abe1c920bfceb51f0203747be800d0332126c003817f099a3dfcb4b883b107e1e2c83492db1de606740f581fb04063cb4710804b020e37020cec0070332126c00684cd1efe5a5c41f906925b63bcc06e8f7d2d0206c4796822902f600140ce84fd0a0635cc710419d8332126cb4b883b106203747be845708e505fe75a8f810332126c0038d7702d205b43bf87ad25b622c20b6cd77000e4dec50f8e2521f638820b4c0dd1efa01140cc849b000e07ac9298e210416080c7968ef31302490a06ec00d0332126c00384d3098a35dc7bf80dd1d6a16940b48f81015e5a5c710883f26b241a4101819082d335dc7bf8eb50b4a222c0d040dd801a000406e8513033d03767c08199001a187409d84c51efe134c6bb80630936001c06e935902d23884057859f02d903760cc800d0c3a3cb42628f7f1f02134c6bb849b03d6457406e816da2ee3e1206ec59f10ea5a42006cf8302fe3df4031800d0c8a3cb40b6938d1d6a3e0c00686451e5a03747c2817f1efa066424d800706b63dfc2d283f909aa35dc2b091ef0bb641a496d8ef30be63e048c780af09fa06721fcc35b03323e0c006864530663cb21adc1991f0605fc7be800d0c8a3cb406e8f85048200042638555103a1c441fc400d82fe3df47c18199001a187475a835b0a6a14cc7bf8f81098e027c7c3801d06dd1876031816d827605b21adc0dd1f0a0034120817f1efa0664000835b0b4a3dfc2638555103a1c449c683f98d861a0a1adc00d02fe3df403183f91efe0d6c1178ef303f64a422e6c5011c410fe606e8f85048205fc7be80631f060664003800108ba13242aa8d77271a0444080832d1a4e3bcc09e81fb2506498c175803a86b73e0c0cc849b000e41b40d2877f06b65f7c6bb435ba2aa00360bf8f7d1f06066424d800700023cb408a800d099213540428f7f1f0e3ad42d28535075208a419681a50fa23594369841b039336647b941a590721eb4245801702f500367c18f2d022a03747c2817f1efa018c0cc849b000e35dc0d282a11c4207249bd828903821e1c125885d0f223e04299800c854304540008dc309fa146c7c085330ad6216442b8783108e490c14ac00909cd06966bb8f831e5a03747c2817f1efa066424d800703d60a2471082031de6089c90481a51d6a0704b8d968285130454003803f26f61e043c2878b0fae02ac99b930709fa43820d2c13b01ba225c7c240dd82fe3df47c181990936001c000863f0a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21488481b11d6a3cb42d282290349065e28d8dc2831300bc7bf8197094a14d42ad800d0c7a001c0e48d77022206240bd856b1c423e0427e937b2cd21e1426e87d710e6198c0ff85d70b3e16947c28eb505b21f7477993071e5907260178f7f094a14d42ad800d0c7a001c0008085221206c475a91311e5a16941d48229022a0cb40d287d11aca0d840e44197894a14d4002800108be27847c0808710b205ec6bb977b036211ec796929f0b9a48ba0bdc00d0c7a04440c485cd0ad5021e2528005001a18f4003883d0f065a5c2d283591d6a35dc3ee937b1e5a0a84710402f80c6000422e802f1aee132404381a71d6a187c0bd8f830be22a7a0bdc02f1aee1174810402f805e5b5c7c1402f82f63884017845d001a007427e85011f02027c2a78655032e3e2436492071f0d065e2ad80010ce23e1c3698f7306920404a84913c803b001c25f937b0f0e21743c287d7020a0014006863d0ad614dc29c85331f0a3e247c08f63013e5c7c7798f73260e0074796417b800a001c0008dc326b2146c27e8f831f0214cc0bd8d77022212fc0c4885910ae1e0c423829500f905ee031800109920222017c45d000a003431e8007000204bc09d813d1d6a3bcc0358093045e00bc7108dc326b23e0c06e861f02f61edc42e81892ef635da0c4c00526b23e0c0008dc3001a18f408884bf01a5037628d8f810a66126c26484c71aee3e1c08880d310aa1e5419688b91b1d00be09d8eb5027a3bcc117809300d600bc22e80070002062424d84c9098e13146bb8f871f0604149bd80dd0efe07bc3d68f2d29ae3e14120855524e604047c4832d2479062609d8eb5027a3bcc1178141027e04bc006863d000e187c0bd87b120d21f543c293071e5a41bc6bb937b098601468338f86807f0014006863d000e2364b98917120e5001600680051c4207ec003803f1efa01447c1820b1e5a080c77982270c7a07ac08a825d0faa1e0cb988d770fb2217441e87d10962197c0cb81891efe0d642474189831219542b584ff1f01065e003803f1efa01447c180051c42082c79682031de6089c006863d03d6045412e87d50f065cc46bb87d30f7600042ed96e7032d062629c85331f1206247c041fb800e00fc7be80511f060014710820b1e5a080c7798227001a18f40f5811504ba1f543c197311aee1f6442e87d109fa197c94484b10ad614e47c481899b021a747bd92391ee1014601f8f7d000a38841058f2d04063bcc113800d03d618f400380511aee0114086825d0faa1e0c25c807c80a3001471082031de6085402d81eb001a00040288549099a021c0d38eb50af604d431e85171f02408c7c285dd0b4214f44424051807e3df40028e2104063bcc10a800d0c123dfc24f80510a2e15c47c090231f0a17ec2cf8c2c80a300fc7be845500de0014710820b1e5a080c77982270126085402d81eb001a00040628189063a4d848118f5d1ee23e14028829726e220ec3b680850a11062631e800700023dcc089825d0faa20f49b88f851e4e152c2bd84d71ec100fe0028e2104163cb41018ef3044e07ac006803f2dae06240ccd0291aed06267bf863d000e043412e87d50fae1e0c0c48f5d095a5bb20c4d19b0a4237f418b8f271ee63dc4a979434807f0014710820b1e5a080c7798227012607ac006863d000e3e0c08a825d0faa1f643c1885d007e3dfc037853523ee06246bb8d452dda034c1af8f5d06fe3dca0c4cf83007e3dfc29a80051c42082c796800d0c7a001c0f58115000212940cc403f800200fcbd48d76807f0014710820b1e5a080c7798227001a18f400381eb1f06045412e87d910ba1f543c18079007e5bb47ae80d306fe198c50f40d389fa146cae3856a807f12fc7c14005801a18240f5863d0142034c7be80051aee0624796803f1f0607ec24d8d4508ba1264b3441fb820a001c9bd82890f0a3e143eb8996807f00fc77981891e5a00146bb80d31efa003404d810503d618f400380012dae3dfc256937b0f021e143c587d704ba5a441158f851ef6152c21a923303433dc489f8f72807f062479680051aee00fc08280a1001a18240f5863d000e00040e29307043e1f543e987350f061e2c9bd80ab093613f488a8d830cb5062600280d31efa07ac00681fb04d609f47798e23000e08bc0c4864f1f0a535c3d787bb2dce176c2ee86351f0106266bb810500d202447c180dd1f0e06840c485350a663dfc7c084c720bd06867c18d77020a001c3c4877f266e4dec7c0849b20be35120c4c22f000e1eb43dc8795219e4ccc19683f10756103c7bd40dd845e00fc00384c1042e4dec27e85010efe3e043dc96e70bb65a840944005831200147c1800d01a63df406e800103d618f4003824f0cbe03847bf84a50a6a06660c88197810a3ad20c8c229217e16940d287d081c3132490d4005801a034c7be80dd000207ac31e800709a6065c8378eb51e5a42fc3ea87b1000a3dfc22e87230c3e0642002c0d31efa065c75a81eb000e003431e80dd09a641bc79690bf0fa61e2c3ea87b10fa208a40358001103e02442d2817b000a487c05582f509fa59a422f8f810af614ec07f854d0f2a0dec7c483351ee5037608581071f063cb413b902481a7034c0828107031235da069c00101a63ad406e80e102d33bcc006863d000e12e49bd87850fae4c1c3ee8f2c81c302146bb40dda902) (q (ReplayFast.packedGroup 6 0x5be0028e89044e42747c1810d2d2237647c28f7d2d2a18d47bf85db095a41fa09fc227000a3a240998eb5027e35dc08691931bb21ef47be81cb02d3176c31a413f849e00140de8eb51d1204cc00390251efa47d43d187ad2dee04ee9908f7e8253044c8d041098a8e18f404f800102523cb411d8df5065a042411c8f7b069a05e435041098122151c04f8001027604247b98181231a1a8209dc59f0a8201bc3cc95ad107a176c9b886351ef904a6048854100de00147448007000208b408381f323ee097419687d521ca1ec41218eb50b4e585a043c0051d1218f40f88085800a3a240998541000e167c44285db0c6a3df4038d3712aee47d2006c001001a5ea4006805588ba015483885551f0a542c7c4853101fa417c7c08f831aee04440028e89008218f400380010cbe12fc03e8a9f0d921e1c2d08f8710ba3ad433a856b00e213f42808277253e388202acf831aee04440028e890082001c24d84c700fa3e1c3bf87850f5a1f5c02a805ba71a000436986c91ee61ed47c440558c7a0014744803f1f0a197c9bb823d1d6900fe0028e89000e092c12082471d6a3cb477981ed217d0076b989171308900360028e891efa013c7c180010b3212c40068eb5026200fc796865f045215546ed81f303da388477982471f9619843af801c807f3df47c1863d007e35dc153869709bd00fe01f800d1d6a3df47c184b1000a3a242cc905f18b23e042d084ff1f0a31443258526807f00fc141824f1efa3e0c0028e890b32337c67084cf1f0e1c9c3478c3b0d9e49a201fcf7d1f0612c40028e890b32001c51d84cf1f0e1c9c017c68f14990036006823d234e007e7be8f830c7a001c0008d772e620a9c3c384df10ba61147c0809f0a9e46d43388f890d9a35a47b9400d9efa3e0c25880051d121664027865f0aaa092c00686090cc21cd43af821d003b18ec2ed85f31e663e02006c65f1e5a3df47c184b1000a3a242cc800d0386007454e84cf1f0e1c9c3478aae803b092c0028e89000207cc0f68e211de6014c0618fcb2d1e149a006c0051d12001cb108a0503da3bca002c005005e3df401f8eb5027600347c188d91ade35dc00e805a801b003401f8eb5027600bc7be80051ade35dc25c8084801b007c7bf8549001a41c40029048801b0004002800d0ae2370c71087850fae00fc75a863d000e1f74796930700a34c54779403f803e3dfc002800d0c7a001c0008055006e04fc0a0813d1de60144043803f1f06419c0b6877f0f0a1eb43eb92db29ae187c7c285710c9e370c79693071c4100fe0438d7700aa007c7bf802f1efa00fc29c92731f11021e02a801f1efe021c7c18169099e3e1c939812882d3007c7bf8001001a44240d8865f0aaa4892043c055006e007c8108f7e80a3050409f801f1efe00bc7be84b700a101560178f7d0002015424d84b90b4501560b9800500aa3bcc0438169034635da0b5c36f1f0d05a6796802f1efa0014006863d000e01e402281c10f0a1f5c98391c51c41021e0178f7d000a00340438f850c9e3e0c46c91551aee0074bc28e20810f015477980070002535c8348785010a445c6bb4085800a001c9bd805bac4e388202ac06b005e3df400280851f0a168411b805502d606c46bb805b1f0614dc01f405b800a4a0c6e3816b036235dc1d585db003e3dfc00085491bea05bc196800d0c7a001c02d80611c423d74048937b020a1dfcad687e30a8a4c7c0c38f8880ab02140b9801f1efe001400680010cbe01540e0816a80ab0154b5b4085813605cc035801f1efe00bc7be8005000215541238f631b9204047c085db065a025c0b580851e5a07041148055011213347c18533022a5692042c02f1efa003431e864f03623e0c8168d76808b0114921401f800a007c7108085033e3ad2042c087000200140068607005e3df424f8489000e169454f85711f06149c26c89ad22123bcc0d8813d1ec6197a00fc087005e3df424f800d010a3e0c2b8801f010e003401780a10c0e05a42964087805e3df424f8005000e00046e18e21010e3e04281817b1d6a35bc6bb925326f6064c3bf859f105a1f747c28d4d1e5a092c94a417b810e3e0429d8001000a370c710802f1efa140c0258455093e1694728922c810f00040028dc31c4202147c18489001a18f400381691d6a1694043952f0c9e3cb40bd97231de505eeab9930682d300bc7be849f000a001c6b78d7726f61dfc41c93711f0a5a3c0b44087800a00bc7be849f001a18f400385a5245a20fc834887325b6175c77981ff027a367a042c02f1efa127c002800d0c7a000429a88d9021600fc2b58d7710b2021441e969b1d6900be002800d000e018c0438601005e3dfc0c4817b1f0218d428c8f850cbe54bc2cf8dc720823bcc7378eb5026a3cea0c4c02f1efe129425681991f0505ee0028001010e5d24710800d0c0218f4003853b08b205ec6bb808522123ad40d885a51e5a122c1148107032220fca3781ef20d21f5c77994491aca37241f482451ef505ee29d80050002021cba48e21001a001c9bd81930f0e167c42e8f8502f619247c1401f803e3ad2043c0871f0600bc7bf90291aee12b40438f83205235dc00293591c4200bc7bf8063000e4dec3bf87ad02de04ec09e8eb51de6169496d4087805e3dfc0028007000214d4252818910b221543c180871f02065c710937b1aee) (ReplayFast.packedGroup 6 0x7fc08781e10b322abc7b983d524da4dca0aec1050002004c71080f91f0a145c04f84e103fa3e64796822d0276051c6bb810d00ed051e19680532ca200ec17a82e305265cac7b882dd2bd205ea09dc641000a3a24003845308be118c7be8f7f0b32127c2cf8f2e820b00040098e2101f23e1428b8547000a3a2400396872822195427d81fd1efa3dfc2298f2d0b32127c75940f98a2e027c2f9824705b25a1c01b8025040e203406292bb20461b0c8884013800a3a2400080a1008e004c796810703e604ec00b8f8501f23bcc2f982470c6a43947be8599020a3ad4a8c863d11c904162f9968f02ba07a41eb9297086103e60098f2d02763e140028e8903e6005c0998227027e092c01787a7212e05bc7be87d30c6a1eec4d7402f8faa061a009c09f000a3a24003802f1aee041407c8f7f095a4dec0098ef303e237640c4801702d23df2009c02f09c207247c285f320a2138401781c91f0a17cc6bb80f91efe12b42a881051f06005c0f5968f209e004c75a40f989c200bc0e48f850482000450e85511aee027c002846301f23bcc2f98147002e07ac80081e303ca5a3c010814905de06fc7e4828681f3118c0028e8903e203e40cb402f805e118c810802f04023df42a780a1000a3a247c180170a0e07ac0f88ef303f63ad482f81711f0a4fec2f989eb209d05c608585370b4205c2100c0012f5100be7bf802f1efa05cc7c184a5040100be7bf802f00923ad40028e89093e0814100820da0723e12017cf7f000a3a24003849b0402156c0b984d71efa3e1c2cc820d1d6a06ac0178f8526e220ec85e8f6d30c500be0d59259209a00ba106cf7f08aa0014744824f000e337c67085a5040a0834a0c80df2c2e1ebc4188474841b1664023883b107e20c443984710ba6142c8504205a6ee41ac9b842019efe001474480071f06005c08581eb03e23bcc0fd8eb50026188c1008f848027169429a80051d12001c00082011f0a17cc50e86510c965a641968013046a1ce41de8f7a840316940988535046e3cea0fdc23b2d1e415c82281432dfe4b92024c1ab009104ee27081c9000a3a240038107045a07cc320801704ba05cc3ea8f7d107a4dc409d41c99aee041403b41c18a2e417c26584cd1f0e35dc0878f7306fe35aa0d1c09f0aaa0004361800d0c7101de7c0809f000a3a246bb804100d2001c00080771f0612fc31f853700fa1dfc3c2878710721eb4422887310ba4ddc2b58eb509fa06c40d18f7d0b324dc42e98f7f0caa0a9c2ed84df0ce204247c48101065a5ad430d800d139e1e520d8c8391f02153c2a98f7f1f12167cbb241a380ee3e0c31f8d77097e14dc00380051d12010403e878710ba15ac27e877f0f5a4ddc75a878510e6027c0348001281e176c0848101065a45f477981430342551482f94c51efe07fc2cf85d6834335dc7c184bf000a3a24003804100fa1dfc3d693771d6a042441c853703423dfc2cf84908343016c1b34109800a3a2411e824322f23cb203bcd770002151c03b857d0a8e00147448041000e000427e85170a2a144c7108f7d097201f410b877f03d607cc0f8881b0f5a3cb477993771bea498c75a832d083610f4b46928b1ee63dec1d5971f04720ff439e8f8880ef00147448d770082001c03b84fd0a263df425c859900fa021e3c0883108f101de6bb8001034201dc1488a1f1c4a13141bf8f7f1c4204240438ef2834318f40028e890082001c7be84b90b3201f43bf8785107221cc9b885d91efe118cbae868f1f0d02b60028e890082001c2a385491f023dfc256859f00b3467403e405185ea3d7417e8f7301420bec1a1800106f1005e0028e89002e04c475a813300a1005e0038f83002e02b40cf80591aee231c17a81a100ca068c7b982f922b23dc20d1c0012cad068617a80a10002361c9a982fa80b3005c00097a9034213f47c18f7f002e0164056845f013e000424384d51f0e068c2cf85a51f0a3ad42a8824b020258941b741a39f0602b400b845f034213f402c848709aa15947c3800501421b243698f891ee65a843a683490cce42046cc950904da506c55a41a19f063dfc29a80ad033e042c0028e89008e001c055878d0f2620f43d3885d02be15ac2d58490833f129407c8f7e815b005c7c1810b000a3a24023800700023e0428080ab0f1a1e9c0af80ad1aee067c24d977a833f005c00380051d12011c7c18f810a0202b46bb810b01561e4c42e8533000215ac2d594572f523dfa056c4bf042d005e7c18f7d20b61e2441680170936127445b40179f063df400380051d12416c3c687a7021616648fa80170159065e04f80051d12011c003937b042e13f432a82d90bb606247794171812200147448007000204c411b90df2c2e0cb43d78df50f1605c47964189800a3a240f881330efe1e043dc878b0396001474481f1000208cc1188f851ef615449ab901103410576a25979b03d1006e11480051d1204c403581f3020e011c04b80070002337c67094ff21921ebc3d890690c7a1e2c85e87d502e2057427e85031efa016426984871f1a114c7c282ad003505be0028e8903da04cc003816f23ea35dc0b98f7c830f00048728547000a3a243de91d1030e3dcc8c68347075d061e0028e890266089c3de81cb0bb6001c089825d0c7a151c32086331f0905ee003834906aa3dcc0948f7a82e7117c02c84d30875))) (q (ReplayFast.packedGroup 6 0x70c03484b9021a01143c08783106211c42818e21013248c47c49241044e08a47798eb50286458a054c0051d12021c7be85991f0a00347c08007000202a47c48d812462388404d85031b7202f60998ef28153001474480871efa013c7c2824d0002010c2a593311ee2093c0068f81067602a4919809b01323bcc10c8ae51c42235c2818590815300347c08f711efa00047b980a909ae439c7ae93190fda212c8cb902681533dcc3658f86810f010c0cc8043010e12b40464087821a001474480411f0a093400080430a964cc47b892430f021e2c0438e2103e602a489f82f51ee60d1c93c40878f0242f43bf87e30f0604340028e89008201a412680010a964cc47b883e1000e02648cd935924625c1491982f503d63e241968f731ab6490416f9319002a089c45440439f0a00347c080051d12001c0008f83005e04543228e21013248c47c480431aee010400e84bf24863df43bf87870d9a017c3f1885d1ee6034c062936106fe0bd47b88f5d052e356a021c02f1c423e0c7c2800d1f02001474480871efe02f47be84ff0086033205ecf8300023e140178e21013248c47c486c91f0e135405e40cd89fe5a2a05ec02f00b9021e000809924623e24126855502020d1cb944085893612c42528f7d00ef486c7bf405d9dca3882017c0051d1207cc00b401fa71a000436986c91ee658dc7c44013ae3218c2007c2110b4e1edc421922c801b004c710802f00a601740068f7d0a361324977400d801a07ac02e84630a9e00bc0078ef3003e3e1411980051d1204cc0098e21000e47d43d187ad0f724ddc0e58eb50bb613ec28b8f831bb602f2006c05d002638840178053003e3e140078ef3000a3a2400380010186145c28d8f831efa12c431f859900ee174c2ec85a10e26003475a8aab208a07b47964077800a3a24099800710de21b485e87ad23ea4ddc0f680cc80bb004c710802f00a6007c7c280051d1200047bf859f00ba030c27e85170a363e0c7be848f2e7a5a2a02ec01f1f0a3dfc2cf952f005e0014744800f1de604cc0098e21000e07ac0388f7d0a3605cc7c1819f0c7e2a7c44284d50bb65a84342402f803e3e140078ef30026388427080011aee01dc082810f1f063dcc2a3851703820dfc7bf84ad005e07acb9f8084805f167c0028e89000e4d640ff8f7d0b32066c9b8401f800a3a240078ef30266004c7108007000200bc27e85170a3614747c18f7d00ba02fc0438d772e6204443c0932b106207b4b458f2d1efe287412089a3037e417c26f81a3003e11b433a903528ea1d2a043c02f0026388428d8f7d0a2e3e0c27e80051d12021c7bf968b105e20cc41c88592d3648bc066ceb5017b47547964087805e004c710805d017a146c28b80871f0619b446086711d5a3dca043c02f0026388402e80bf0a2e3e0c00090fb220605aa02ec0051d12004c710802f0a363df42cc804f0a2e3e0c25884fd001e3bcc09980070002017406081eb23ea1eac41b847880bb00147448599009e12c400380531aee021cb98402f8aa20014744800f1de604cc0098e21000e00040668f7d005e031c062965103d600946bb91f51bb213ec3d180cf0bb6485a017c0051d1203347be804f0aa2003c77981330126004c710800700020bd4017802500a6017427d8d771eba176c03484b920fe3cb450e832d05c63dc414b82dd0fce1e0c3b7973100fa11547c181c11efd00be0668f7d000a3a240078ef30266004c71080070002030c0f591f50f4600bc796821301f100be0028e89001e3bcc099800723ea1e9c1138ddb1f0600bc125813e81f307ac779809f000a00045298a1d05c63dc491c8f7b24621a82066c551001e004c710809f000a00049bf8519253e0f745298739143a090432893db0d8618e200cc64f0af9003e0098e21013e00040078f850aa217cc1238101003207ac7b181e50042052406092b324624f6a00cc0f91f06004c710800f1f0a15442f994111efa12c40028e890b32013c1238001013e040400380cd1d6a04c48fa87a30f561f8c41c88372d363dfc32a84fd08e2006409d969903fa3cb4322955682770cb41d582ef05c23dc2066c00f1f0a050c44b404390662164917400f81f23e0c0098e2109c2001474480070c7e0414066815d03fa3cb4116813b022a09743ea87d10f624ddc75a82430286003c7be851b033e06c404f8001028e0402007c1150c7e001c116825d0faa1e9c3e8809f09c2001474480010962425c005800f036205fc021415d819a004c71084e101f23e0c08280530c7e183c0028e891ae6146c28e8f7d0b322ab432f92e50cae1d8c0fd8a91155e3ad41b5868f040a3dcc7c388c11efd03360098e2109c203e47c181050c7e14dc0028e8903d635cc27e851b1efa013c2cc84b1019a15ac42c883308f1033607c8f83002638840f584e1020a35cc28d8f7d09620014744804f09fa43cc31f8537038a001c06680cb022a045c7968f7303f60c4c87d8eb51ee23d742d082970a56163c0fa41059aee044403b40f98026388427080010a2e03e47c281050bda05740f58d731c3235dc03b810f021a3dcc796843d063e194c931415d820a17d400080131c4203e47c2851702ba583c11d8d7326b23cb46bb8ddf1ef9057608285ed000a00040098e2101f23e1428b854709c23a24872815d1ae6030c70c9359296a35dc03b80211efa) (q (ReplayFast.packedGroup 6 0x6c0198d7700e201e4b798f7e80f3167c0054071899a01e2019c01b065a002c0428071006601e62cf8f7e8067126c0028e89000215249bb938d1d6a00cc0804071807e01e40464033801a3e0412196a50211006e06880051d1200fc7be804f001a3e04003801b1d6a01c46bb808700663dfc9e3805880670cb40008549241a2a7c01984bb24b63e1c7bd867106823e22046cd771efa093c0028e89000e070c2cc84b91475021e0028e89007e3df4027800b000e126c03e878510e619049974071801a3e0401f8f7d08ae002c0028e89000e01c424d84cd1d923dfa038c01b1d6a021c7b9832d007e3df40028e8900e204cc779809b048622fc7bf849f153d01c600d8eb5010e3dcc8198f5d01b6034401f8f7d001608b40068f81000a3a24003800100e23dc419e833b052e3dec7c4949b23ae45a43eb809b013218f46fb825c80e3006c75a80871ee60cb401f8f7d001600147448007013a02347c483411ef6092445f8f7f00e2001474481eb03e65d3c710408d801a3e04005853d000a3a240c09169048618f477981ed2c99021e0008333065e0cd47bd8f711f1202748eb401b801a3e0401f8f7d000a3a2400594ff010a35dc00d8e211dca00147448131001a3e0429e8007093613340078f7e810b41a43c287b10faa034419680051d1200fc7be804f001608b4003800100f201f49e3849b0a9215fc31e808704c500fe005822d000a3a24003803f015a3ad404694ff0f621f54042832d01a202a2042c00b015a3ad404680051d1204c4042849b001a3e0429e822d012e001c86f851f021a3dccbbe8d76811b169c04640ad807e40a46bb80cf1de6026c121810d00d200347c0800b0a7a08b404b800700021904056817f2fd5033e6bb810d000a3a24034803f001a3e04005853d045a025c00385dd26ca43543dc80e30fa20cb4054c25b010f106c1ae925f1ee5021601f800b045a00147448641033201460209243220e46da01fc0051d1207ac0f993591c41002e0068f811f0a002c29d85331efe3e0c01f96951ef900fe7c2800d1f02002c29d8f7f0a663e0c29f8f89007e001474480511aee010492187850fae1e04418877f0fc6037c29880010b32115c23884fd0a06138c710907f01323bcc1238e99020206047b8817b1ee607ac98c94b51eb901467c2800d1f02002c29d8f7f0a663e0c266921b1efa010c12596f12419010e0028e890b32093c0068f81000e3ad40de8131282e033c710403f8936486c7be84b730b9002e7c2800b007e02147c1403f80a23e24005935f1aee00fc8148f7c807f01447c4800b093e12dc515400b80a23e240218f7b04563e140068f81012e00147448001001635dc020810d248601dc3c0878506660cf43c587d71ee63a64043803f048e38843228ef306263e0c0f68dd923363df2005c0511f12010c7bd8f85049e00347c080051d120004069800b01520cf474c824704963bcc0de813303da03848128f7d08ae425c23a88370f5503860028e891f0a01447c4800100863dec069800b01520cf474c82471de607b4099824b1d6a08ac0038f830c8a376c0c88f7d01c23dfa005cf85001a3e040028e8900d6002c0378eb51efe04147c180e11efa166427f80f8820b01bc7bf80051d125a542668f7d0b322682069cf85049e001408a810702263e0c7108f73013206046ba824724225fda054cf8500a23e242ac80431ef608ac0068f81012e0014744800700021e643cb879510661e2c3e880871c42026402980a903d607b40618ef309fa091c08083491ee61074131863d0c8a02247c1901f09a63dfcb458f7c815308ac0068f81012e1e543e887991066001c8fb8129241218f47b98f8322d2134c0548f7c810f08ac0028e89000e07cc0178fb70252096c17a8f730836491a028c0431ef608ac0068f81012e00147448341010e3df40698e21008e041c0178051033201de034813a80a3021c7be8f85093601446bb84ad00ed01460698e21005e00147448107010e3df40218f7b068208ac7c2800d1f02025cb4a8f7f00de12ac3cb8f870f16439c0288fb681a7021c7be8f850002034c24d80851f06152c8cd93590a420412069c0431ef60d04115800d1f02025c0028e8901a635dc0348041021a04ee85d924281a7021c7be80431ef60d047c2800101c23dfc03780d31f06152c8cd93590a42134c082c3dd204615e2069c22b001a3e0404b80070002045432296f523ee2174066c1eb01a64a7a043c0431ef60d04115800d1f02025c0028e89000e16640228d77010e01ac005806f1d6a3dfc0678e21019a03e427f8f83099a268207cc00d1f02115c0028e89009e001c238882f106a20b43d484e502be176c0f581ed28963bca067c5031b71021e0068f81012e010c7bd822b068201146bb80051d12021c0668e21020e140cba08796819b126c7724087801a3e0404b80431ef608ac1a080451aee11ac0438115020e044c7c18e211ee635d47c380a9105e20e42508f7f099a40cc33640a9801a3e0422b800508ea3a22043c00d1f02025c1158341008a35dc22b80051d12166402780070f321e5c95387a7106643e43e8847109fa140c71080531ae659440f582f5025247d47b9801526c2356c7b8404580d212e408690bb0089010e7c2824f001a3e040028e8900020934021854b26623dc40438f7d009e166422b80a91aee) (ReplayFast.packedGroup 6 0x2c79680171d6a08f40d59226802f3df400784cd00ba00347c084570a0600147448599009e11dc0028e8900163cb441787ad26ee0832007c00b1e5a00147448007001e006400b801b035640947be85991491006e7bf8d77095a00147448017003600640068f811efe002c7968007015e5a5c71088430f0e582c08792671ee5005e00b800b1e5a003c24d80491a89005e00d800b1e5a07ac00b8e211f06003c01f8111006500fe0068f8100323dfcb4b88430f0e006c0058f2d03d6005c710800f000a3a24003960b006747546bb401b8032003c7bf800b1e5a00347c080051d12001c00d8f83006641146bb8d450082044402c403380363e0c00c800b1e5a003c11e8f7f001a3e04000863d006606ac01f8e2102161404b9d849b009100fe6b981670a4a383a019c01b1f0600347c08f7f0a7635dc6a2802e803700640078f7f00163cb40068f81000a3a24003801b0c7a00cc0d58d77032612b4710969726b220fc7be8873265d00ce00591cd1e59006e00c800b1e5a003c0068f811efe11640028e89000e00048228d770082064c2568e212d2e39dc9ac883f10623df4439968b0b3213f42ea94b503fd00660058f2d001e08f47bf80190b3e3e14019801b1f06414493a903b1556002c796823d001a0014744800127ee063498a80211de64a840f880c31c41006e7bf800f00163cb400c8033208a35dc25680051d1201040068f81000e006a019cf7f0b3e3e1400c800b1e5a003c11e800d1f0214ec31e864f1f06129401791a71aed00be0058f2d001a3e040028e89000e0104088801d00fa3df43c3885d0ad613f428093351c41006600c8f7f00163cb4007823d001a4fdc98a802f0c0a17f2017c59f1f0a35dc25680051d1201040068f8100163cb400390511f06006e088964b00f900660058f2d234a003e7bf8eb50b4a003c0068f811efe116429d802f001a3e047bf8eb5001e006cb4b849b08b214ec00c80051d1204c4037800b1e5a025c00380012c2e084496d9735044a3e147798f7b0f363d7402684e710921dbc14982971ee24c4c9ab910f078a4c44219842b086e18bc0f2926f0655006e0068f8108b214ec69440199d6a3dfc0068f81000a3a240038d770082006400d803f2d2d006e0028e89001e3ad4098800d1f023dfc22c853b000e126c6a2801b1f0a0844017cd1b0f5d006e00590391e59006675a85a51efd003e0028e891d6a04c40068f811efe14ec0058f2d000e000427e801b1f0600bc7be85031c4200cc9e3800f1f0a152c00c403f907e210c83487871356585a019c0051d1204c40068f810a76002c796800700a635cc47e81eb1de608bc24f85a523ea06943d1402f9d6a006c7c184fd1efe002c7968001005e38840198d7709a6010c7c28237007d010e3278f8c807f00cc6bb85a509a60014744800d1f0214ec03780070002585c3db87b110865a5c2558f87250e3dcc2bd91dd0a9a3e22019c00d1f02001c0ba402f9d6a006c7c1800d1f023dfc29d800b1e5a0014744800726b207f4779822f005e3dcc8148d770082043c25685a500fa06943bf402fa4ce4d6200dc4fd000a3a24098800d1f023dfc22c806f00163cb404b80070002140427f8e211efa017c99a937f11fa07ac779822f0036045c7b98313063a3dc47ae85a520da0a5c902401b845e001474481311efe002c796800d1f02006c3d787b10f7646ec0e5832d0bba3e1412092a50ab23e2419a833b1ee60c4c7b8401b845e00147448f7f000e1694b0b400b803600bc7108033001601a4bf2400b8016006c7c18643022a00347c0853d045a025c0028e89000e010c3cc879723ee1ec487c81eb03da3bcc03c803f1efa002c0028e8908ba01449bb8eb480a3000400d802f1c4200fc7be805f01820bd404c814328964a2c01d82e507560f14149914b1ee1010e01f8f7d0066010c75a805100f25c9c7c48335010a3dca03cc01b1f063dfc252800d1f02116441e801b1f0601e48604051803600bc710803f1efa017c04c800b1f06190c08a822d0c1e00340028e89000e00043ea825d04c607ac0f6836101825d247798f7306260c740a1944b1a82507c2fb4043865a006c0058f830c86045411680070002010c7b980851f1201443d887d522d501460028e89026200fc7be80330016001c0284085865a006c0178e21007e3df402f800106820cec7bd8f7126c20c4c292842906f5010e00d8f830d9a010c7c4405184225c9c7bf4043800a3a24098800b00363e0c3218115045a001c36983611f0e098c33887d51efe1ec4108403f8066006c0178e2100163e0c321800d1f02001c00e97e48067002c00d8f830c8604540068f810a7a0014744849b00663df4027845709fe15ac42c88332d1100ce01f8f7f0936006c0178e2100163e0c321822d001a3e0404b80051d1200042648d7700d2014406e8032807f126c00d802f1c42002c7c18643022a08b40068f81000e000422c803f1efa167c860883f107a1f5c42c80cd241100fe0068f8108b2002c00d8f830c86045429e84ff0ad6216403c883d218100ce0f5929e803700fc7be800d1f020014744800b00663bcc021800d1f02025c01f8f7d001614f4116801b008a35dc0028e890b32115c003849b099a3acc7bf4043812e14f4116801b008a35dc98a804280e315248cb4033826607b42ee90971d764d9200dc00b0002)))) (q (q (ReplayFast.packedGroup 6 0x5a8c07c872d02ce2dcc3548b5b2cde007a0aec1c72ed64ba209fc15d16b6059c5b986a90eee2e443948b3d02e604fc4664173a53651e20b3c16716b605741b597250eee0b5c07c90a71679059e5ad815d12762e4459e870906d6474c00c88230d5e20448d986a12f7603e20aec15d02da5c345c7415d82ce2d6c5c8872902da2e3c56686950cce0aac0b9944f16e6007c35686fb25fe224c3fa88cd1fea0b5c35086af02b905ce5b48691159a059c5ad836902da2e3c34a8b910e521c3c49d94130cce19941bb92a32b0e42cc67882bd2a6e1abcbe1416782e605b45c7924902ce2da20b9c16d171e0e8402687650e1e2e0c38f86990b762da20b8c72b235505be38a88ad11661fc43bc80519fea2fcca3140078d6e1c44003805082db52b400f416b88fa4efa0b3cb830b5a007a0aed4791679051e9278686827f539c00f413b89de26a2099c72b0e622064a9e962d25d2186414d87e482531bf435588bc822f2874647411385563092087c05b184904261a2981b0cc6456c8414105af9e3f9a071ce8d01c6306a07cce8d18362e845a680f90d36561433391c9183a0aaca398c0281f3007c5fc85ad1821038e5d08bed0d2a0dac0718c1d0cce0aaca768b4c81c71a54846870f25f65c345f68ba1183a2d34af094ca80bf017c4b8404f82160732023cd21008e00446988d371a4a34d412f8d32808f011c0278d1c80bf017c313875f0c02038c2fd85f70de21d5c98986a481c7017c313875f01c60e743ac86f12d664c4c35040e38c4e1d7c30085530d7e385c9cf86271bea05e4b7196b280bf4e7c313875f00be25c41389451050a040435f875880bf038c31389fd0ebe180407f80ed01fa03e4b2f85470ada60b42a6805f24fd03e607e862713fa180413e84f724fd038e3af860120e903866be917e81a71d84a19405386d65de2026c0d3142a0134ae5805281bf1a5438796a881a7034c50d40dd8c0e4b2206dd625237d034e50b85af14290346c1a80a72e6d033e5678b1b2c824baa066ca770731030e0ac92ea817b588c33340af9e2259247a040adab9a2cfa054c73707920f341c796fe811b071cc294087880650c2042caeb165a0f9c57c4079890a11fc1eb940720b207649f183d104ee1d7c84783cf1f823a9c9984071850a09c420390650201019eaae97d480bf3fac22286f1273101463b086b7080e274c388805080bb4dac0ff405b86960acc15a975309f200ea02cce71066d015663f866480a7285c2d68a1280a35c94b2c97091d824df49a794c72779013650a8a19142d012630583dd017e3d7c67540258c0e49b200fc025003e0124b5c86952f9e0d4a024c01f004a010ea0696b924ba01948b6401f803e009434c8066803f2f2c61c836b003e2dec012920b007f0aacb5c401f803e2c6401283e107d60f8c64e8c0b0eba46e2012cc9b0d1e326c01281ff05562f2cba38b7a804b326c5e5801f16322dec0128c9d0e0a274403a868f155a1c5445688ab2e8e204480182ab184a1c5c6058c950067071c453402599362f2c382801f16322dec0198c0b004a01d4556868f2e8e51fc38a82ab115a2044b978c3907b241dc3018c95038e4abc16b83290a3a1a92012cc7b004900ce5bd8bcb193600cc1558c688067007c6128b18804b007c58c877719362f2c9ce8c0a803f2f2c012801f0d1e326a00fd70d193a1ca400f402597962dec017802518721ca43968c9d181600cc8948c9a8067009461c8729193a1d843968c0b0e5632545bd8bcb2e8e0aac6b381fe805f1aacab040258d560d8c012841b17960bd45bd83a50ad25582012c0250e523274375802f1d960f845738b7a805f1ca435b8c9c804b2f2c00fc6ab2ac22dea00ec6ab0dfa0abc829401b8c0a23b200cc3eb2879005eb1096c92afa17e2007c60703fd0036375950e80171c4415240078ec238f2002d6d91eb5000600080071f0900060008f7d001e00642628f83001a3e0400285011c42017c27e800b1e5a23f477980171aee04442ee81a0800f002c79680011efa003c00c84c51f06131c7c3824100b5001600380171aee006424d80051d12010400780011efa13147c1811100fa1e1c42e800d1f0214cc2638f8700163cb42b5863f1f0a090400f40018032126c0028e89002e35dc020800f00163cb40068f81000e16641308f83099600043c0937b02da38849338a1e800300147448599000e005c6bb800d1f02115c00780190082126c1308f8309963e1c1678f5d00163cb40008831217a11c427e85031c4252d40f581fd017a47d200cc01b00323df400b84b91aed006e00e8f83001e006c8388025000a3a2400b8d7700163cb4003802f2c164dec0878e211ee6499c87a94da805f00347c0802f00323df422b80051d12005c6bb804128bd00be00e8f83001e0004038401d801a3e0400c8f7d08ae005c6bb8007022212d427f9460803700647be80171aee003c0068f81000e15242aa8f831f0a12d4b98801d153e1dfc30898408033005c6bb800f00163cb4003845d2dae41c4a858f8301fe14c42aa8f891f0a015425f863f005e28fc366827522763dca00bc00f0402005c7c1800f001a3e040028e89000e3df40278457096213fc2cc84711e6620d42ed88730032133c7c3868f0bb218f41794019800a3a247be800d1f02005c7c184ff0b3212c42948c50802f40a400784cd0a92) (q (ReplayFast.packedGroup 6 0x36f47cb82c51f71095e6f785a51ca509461499218847f48d41e541f78d36199a0f7c7292b21078e8b9808683c31ca401741938b862dda0b6c47b08d104e61b28d2a826f16ac09f412fa2e64b62052c6f9112622b438a81a12a5501de3af862d047e570a034c15525d5011688c80f8802b1854383873b0e5218f40b684fd0d5215940c986b10d6601a40f190af1cda22ec45e9265214216ac2db85b307ee21ac88087cd10a6095c956812f002a07141d681ef21d2094496785830b16138403b84e8802b18540b686a90aca18f438384fd03261ac4359872900d242bc93290a10b6e0fdc45d9101117a214c12b92ad0e7616cc3e6812f026e39b443585ab03c607ac1d58015259e14440fb84e1008a232c22b97870b520a542748583251601de42585ff13921e7a00ac61502da1aa42b2863d0e0e13f40c986b10d661ca403490af24ca42842db83f71176440445e885304ae4ab439d85b30f9a04bc09b8e6d10d60f9c3b881eb0756029405383fb00ee005409c81e104a2167414a928b1aaa407c78d42959da6407c6a442518b52116c37741e18e5218542d986b30e0e1bb41c485a91196373c87e41398b1a0e2c09c413783d60eac0f080a703de3c7c9458ed7002b1e7486e87eb002a04dc16e83b683c313f42888e5b008a35cc6de412f89fa07ac1d591672aa6094431c85510aaa04bc0f7851108d601144658d0d1ae636d2097c12f03c24a2c78e96ad1e31078676a96ad1da104be2d290dd1e3204bc0f0425189fa091c12582511d5601acbc390dd03ee005409b80a724d509460f581ed03de43a47328dc31bd901a60b684fd0d5215940c986b30d6218f439d80690c62459c2ed829504aa095c128829b089e18e467c824704960fd466a90e919a10a6e2a885551a0233f404b806f2ec10a5639d863d00d218c42ed816d09fa459c354856503261ac466c881d0aa215546808cfd08b213a4424883d0b661232034c16d09fa1aa42b281930d661ac431e86151a0a15dc24d806919b6191cbfc888f0a92151c43c8cff1a0650a422c93752da901a631e85770936095412b825100d215242a38cff1a06116404b90ec80d315dc24d857d26e6049408f8ced196a32fc034937b0f0647720c9c6150e0e1cec31e94471f62160446888d30ef2224436c864703263424682854d0afa04941688cb4832707ac8b395531a0e156431c824719aa07b40f78ccb1b8632f20b6c16d289e16cc0b6819307ea16d430a8707052a233439f86af28d21a8434f82d720be2ee40e3942911022064957942116d50a560b6819307ce16d43fe887928520a545b2966b0d56308c62d8c5f291e2bfa14ac879285205b40c985b5075649341d58b6b16ce523c14a41938e86235441588cd076616d42d585b31f6a308c5b18c5b18be2d94a4786ab15fd05b60c9829b02da059c2d98c2082db0a6c2d582a10e86235441585b702da3ed461742a187ea2f0214dc5b50b5631f20b6c16d14850a5e6d194071fbe45ec35042938e1e5722148ca2f05220a4c07c429184e2572c14842958d2a3dda148c29100850a4e2d58a2c852328bc2d68a2c851301d438b42878e0a4e82142c6f909fa5afc0ff827da12252ca138c5bd146109ae8d9826384724b72021ca3b00862904130c5af153d097e37e8bd327921cc41ab82ab103258d4191404380865ae212ec3f52a7d05ee3948771101605eca77425b86ae4512120c609203108f6395938084731d84633410fa71a043a11bc70517e908d6339924e84674c34b1d41bf8ece06fa113ce1320b1085e01a943a842b0914c2142138d725d2a108c44106e1083639690a2840b112c228420181e20baa0fdc4d52fb9078e39597da839b1ca43be41cb8d5244e20e4c2a92e0d070e3568ed883831aac96141bf81d255d20d8c1590b0e071cad8954d1cd506ae17e82ff03f1068e35082d71fe9068637c91e680871a541a997cf0085067e6158369160d066e35593c883331aac3548b0700ea31520cbc6ab1611064e12c8e84832331d463985c118c106261eb83c8830f2efc0c3818917661aa499286951779062634a818883032eec0c08bb48313062453d868b177a448445687fd10c20644155866b08d652845da419194f6065c1cc41898d1601d456b836502ee00720c3cbbf02ee061c0c98bb50312064403a8ad70d560abc69d94e3177906465df894f02ee29ec0ac819115ae199c8d982ab172e0e6404687fb1772400ca478717177906260c38bbf03262ed40bb8ba50312066453d81592e024bac155846b0cd906665df818703262e940c4836b00ea2b5c1578eb7172e0f5c03a8ba5129e5f3c37e8177017a199c9f1915929b20f220c9c17717661aa40c9814f176a1bf43b892eb212211acaa7839883272ecc0c98a7b0d521bf40bb88931046227c9928bbd0e1e5aa45dd856503322e941d0872083332ecc354836b223a514c36c960d049e1abca1c95148327064c0cbc1591769064e5d986a902ee1bf43b890912bc20e620c8c6fd23560abca044189977e253c3558ad70cce46cc1558eb7172d061e5108a9f0b622ed20c0c5ab153d05fe1b58fc282f70e0c84596e882eb4e341a5802d298a387cba9416d8d3655ba09fc13f02da2e3a09fc13f02cf1d94a26413f82ce2dcc3548b5b027e03e439681752e4a0b5c0bd8b8f0df21cc440c8ffb167905eeb868175827e) (ReplayFast.packedGroup 6 0xde00d88e5291a4a64122840e80371d74001801b006e025c04980951dfa000c030876b053e3bbc7608ef700364c1406c40618006006c0498097012a3b2c0308efd1d8235f477b829f260a3bbc06cc2bf1e090186001801b0eba00de10382090e71006e38695ff003652346c2934080371c340488097012a38acaff96db1a5a5c2a001c003003600b406c80372bfe0184a4691e52c3a08540a595e480c3018400180372bfe024404b80951c5600b40e78e452c0210d20e7c097006e024400181cf1cb2006c01680d905f2395a0e7c0030122025c01b802d2bfe584c722801b03d237ac06c8e570b420a3a030c01b005a000c01b80d9198a024404b80ff2bfe07a46f58e57290a391403085570476393a030c0970122395c17c8e58806f00b400d803701fe03f4a968553082a073c9938d610e1e1bda01bc0d9005a006c001806126b6088401b870d2036523410a8e68806f0f749ad88eb01220254b098e2704ae4f4c89e803684af0254048935b03d2379471686551c5208ee2d3828e806f203401b813d22764c2c27d422181b200b48f284110122000c04a8e2f01b24794716802d00360be471340618e1e0364016801b0d3a479403092d3039e4c9c6b086f6839f03648f2802d0036000c04980911c12383417c8dfe80c30364016869d23ca000c1ee80930122095c305964500c2382470682211bfe1cf40a782e280c30f746a7972b0006023c11d81cf126a00ec03093fc84af03648f2802d0036000c048865509f600dc18981e92c3a0c5c1478257051e024417c8e550b4e37c218bc0911c92390c6f385a713be27b430989da862703648f2802d0036000c04980911c12383417c84111bfd0be639e828f13fe18444fa40d98036000c0498091012a0364123824d2bfe37e434e8ecb0c61036600d802d0006565482e95ff264e361437b401b80360362171c97f05fe250a06cc07507ba0364099c75d285d0366302800307ba024c048809506fe04cc06c821f1bf259146ff83af2bfe024c048856509ee5fe47034133812602544de89ff01c6007c354872925d21bec8fe40d98266554c07680eb0c0a075c001808f05c64c2427c80d905f20b9c01d831300c2018c335431389f2023c302901923f258ca17cc3dd06520c9c89b914681b34c2427c860507ba55a40b28ec505ce036419442e387ba000c0e9914d0c0a023c04b8091012a17d47158e451cae0b9ca92828f05c638440b2956885c7025c04885a11bd50a3e4c789ed07ce25da099c08f0006181414781d307ba04cc0b297990d421a7c17184f72ad10a3e0eb81d3051e00ecbcc972a851f075c0e980392ce904ce0eb81d30c0a000c1ee828f044644dc19594bd06f9036638790a880075c3400140d785f24ab206ac8511d1d032e74f8942817f25a474f892c800702fc17a80cb01aa035c06c8093012e02540018313005a0c5c4ca89bd13de038c35492e90266205c37092b8862f024c04b8091012a0e7442692cf07422612189c9ff07122702001c003017e18141bd838b017e024c04a801b06fe0eb41d98eff1e260c5c189834d2a761d1a1d9c093012a15944e0897325d2206446a90b713710eb605f83ad0aca0ebe4e083e712e50eb61ee8093012e025478e8eff06261a74a178f071e461b2c786871d1e410e2e97e8dd52c550dfe0498095130a25a43548f4f12590dee00180b9017e26f4354801b13fe1ca44ca8093012a038c974881911aa0dec86c860f1136257a1bdc093012a0b9c669873080070dfc00181d3016602e434f86a505ce3a64762400386fe0dec3ae81fd040602fc17a81eb0126025c0488095071607a4001839d109a4b3c4c289c1074325cc4dd909525d10e76049809522020e744c989f525d225e21ced1012126024c04b809525ae179496a897e8007032c00180d501ae03640498097132a26f44ff89ef01c61aa409986fb19ae333ca8c8cc887170dfc1a543898126025c04889f513da4b3c958914e86ff0dec3ae837f062e09ea1bfc0b9017e19ac333845f0d36121a1bdc20920310ceeb5d82ad06750dbe39e892706d2266a19dd5cb067624b4486948907ae24ac1b7893286770ceca444379812202540e0433b87ae0cec83c860f06f20dec4ba896f0b5a25da1bdc37b131e260c2d6898886f7024404a835886f3024c04b8095122a246448e8911121e3a7c38588172bf221fc49392a900be247a1b8c90f0e1257e21adc969128e55644bf433b87ae0d6c19d815505fe171c4b7433b87ae0cea1b7c72d0df60d9e048809506bb0704355900c86b7024404a88e311be23841acce9f068f205419ec7f503810cee0498095123250ac4ba432f838256dc8a442ad82ce0ab449f42f3a9ca4aa2156c32f120e024c04882ad07a625f474f88170f9a0bca156c32f120e0ab40498097012260e44f889d5066f4aa443b92c086674b0449f432f81ea0ab218fd2a913a90c7674f893e85ff4b7c74f42fb8126025c9548ff913890be6429938e85d7594c08742ad855a059c17542f3a5822752175c9e70b562752172c91721c62442156c16713f102ee305978d0a5e02ec15642e18c0641da16fcaa91866096464342dd89e22d3a16cc03905ce0aa2108c21108990ab604f966685531a84b1486a4854f3e8c7df841d1e790a963989099100a0e141cc82af15d50a86aae9098853751aca4c8ca8852b))) (q (ReplayFast.packedGroup 6 0x24c04880cb00be04fc103801e8197006c049809113b2032c40b87cd03fb4b044a140cb8036032a0cac19525561f148808e9f03d324cc2d58936832b000c1568093012207a447c401b80060ab40fe819511f2006cb298969002a263a00dc195055a07f43948985255a1aa4428801a840f4af474f4203821e25ca0fec00500060ab40498091032a23e44ca87630c024b244b481e9925a3a7c40b87cd03834b044c4419585d6000c15681c111ee25dc495870703d20fac0ca41e98e52024c04881e912e61aa47a6897483d3024c048897525821f1480196ea839f4b0400f41c1812602549748811226506f615593788267000c1568093012a23dc97488f881af025c048913481ab1804936401ba5ee24b2002c01b055a266400189070122025400289250d5607043fb87f50f9a4aac4fc805f1406275439492fe800b006c15689990006023c06a800505d61aa44be89bf063a13bcc0f88112266280a002c01b012e024400287cb0f8a1f3c42891010e620c74394897d1406594c02f89bf259e27e2002c003120e024c048800481ab1bf449f401b93e227540018907012602441998093012e1f14849831e800b0ccc4ea40038006258c001893f000600144928003003600b44be401b80060ab44cc86fd01261cb476183e32d9a309c4df400580060ab44cc8091012a541419e880080070ab419d80d700361d7400189ef139616fc14989a68007001400d90e30006024c04b872b037a1bf406a890f12a204cc4a941bd8e56024c04b890d126224cc35682f281ab001400d800321c61cac06a8919136e0366356956081ab1bf439583ab0126025c954887b10fe424445e95050d520b9200dc0d50006006c4ff892312be42d409f401b8006035406b80d91d16006a099c6ad28e1036648f895b127203641c18ae68037024404a801b0236249c4a186fd06b9006e049809712ca243c00d892882370fac049809725ae447cb2e40d992b60fac4fa40d7800a0f5c09980050006089c06a80d7003e27fc491895f0df62c3c1b494ee81af0364493890d122e1ca437e80d681b3025c048809501b21aac0e087f710a64b3c4e089310dfa3a3a06cc091012a0cf206ac003000a24544ca80d91326089c4c286ad125a1bf499c875d1336035495640d99292000c48a8093012e24b44c492a92b1e21ea01bc72b0251006e094887f25ad0016002801b0006025c0488095082200dc06c891112fe251c1f58f9b1c8a0da47d4834322ad0366001801b006e024c048809501b2249c4b283e3068e5b3206cc003003600dc049809525d2206446a80d912be42dc4ac40d981260254974881911aa20543fa8379124653e448e4037812625a44cd89951292229c40c88d5295e263a002c093000a183c01b80d912d2252445391431135036600180050c1e00dc06c801b02360d6a06cc093012a0dc44884061812a1fc40e040378006006c01b40058036000c01b8095000a018400d80d912d210444a383eb1f390366001801b00c2025406c8093037a1c1cafc81ce837b263c00d800300c2036408dc3e7037903660498095122a24441b8892680c3006c001811b01b20184491861512390186001801b0236036403080f90c2a25da030c01b00060184001801b023603643098093012a0ed440a8851037a264c27992ad130906f60498095076a20543fa8091038103660498091012a266c49380d912fd046e00d8003051e046c30a8060832b25241f389468237249c4bf8093012a50ac4a140d9868e0ed201bc091012a266c493897f06b2250a002c01b006e000c34e8ec1000a0364030811b032a05e4a794195840e082439c81fd0e3a3cfc3228fd08237000c34e800501b2024472f8e5b0d9a0ddc71c40d98d3a00dc2a380031d8206540bc8577023615fa002c003006e001406c81959baa472454641798e1e4dba06cc5470d3a3b046b0870f0d061a647d9937c800b001406c8003006e0ddc001801b00c2521c31f80911c6e0dbc723400581b2000c34e80370036081c10481fd25fa1ce403093050c8205e431f8f39032a1c743658004832b07f41019615037a5944a3481e882f307f4101863f1d023ce40bc81952c4228a20bcc8df06d2238a06cc0d9006d046e075946928f9036604880030036018434e80d91986330408d855b02f2185448e8e7b131d05e64cd8e7b124d046e34e80910c7e397206cc0030036018434e81fd25fa190431f8f58806f00dc34e80030126024406c8e091e4a4bf478f93050d9a3c2206cc0370006036408d834306e9046e08d92fd012602447068e0b0d9637ea08dc0930122046c97e8df30c8205e208dc5470d3250b206cc0030126024406c8e071e4605e49828f070d963c843208ee90236082c0188e731e2e16648688369131105e600d800300c10366001801b00c2190c2b2817901b2266c4c2861328d2264a0bcc917124e51a4309891e81b3024404a832e806f006c0018093012202549ad8f0125fa3bfc31f803680c3024c0488095006f26544ff80e312460d1c974401b8006023c0498095003654b401b8061291a479434e8f01241e05e476e935b0126025497e93051dfe3be4321899506d2248a030c0370036000c3ae806101b202540498efb26b649bc9828edd1df2107448a8969039f50ac49640d98036000c03087510d410186a96870d0d3a3b2c12697c52db5) (q (ReplayFast.packedGroup 6 0x23c138873b083600940488769267102461b58025011e09c402688ef144e110cbf494ec804b023c138804d14121ca439d8025149a5574c27408f87ce01341c28ae71422023c52391831412447441187fd2cd62932047c6a9009a1bf402940798df61cc2012c8ef0d561aa450891b3148d006e5ba8a73014e2b3a002c42f0515000e0028003003622b434796fb22422592002c0050006006c4568079012202543bb836b2df64e6c494890f0dce009203cc01b115a000c03c96fb128d01e600d88ad1012000c002809500f21c144ae90a7058e1c5203cc01b115a000c03c811b0e2901e6347800280c34f8cbcf803a80b7043c6e5401b9022023c00d805b00c226dc06b826b12e9018600d8097012621e4954805b1022018449889bb1d3e080a030c075011e09ac03c405b80c20aac099805b01a904ce3f880050122025448c83630609035648b890d012e024c43c92a9123e20443e380911d3e4b04488822711e1018643c88110f8e000c0498097012207fc0b9805b81220184002401b800613f400d81ff0ffa1fc4155815d0265006e27e805b0556006a02dc1ff0005006e27e88110ffa1f1c00d94bf1d3e03540168946803721e44088005011e0254494801b1ff6016c495415d81220254bc04005800600149cd80030e0a046e381895881af3a7c49940d58126024447a92c112a5006e0498097023500164568879109e20440028093012e035406b8761047201e400d8db11d3e046a03cc8110126025403c8929070e24aa06bc0d5115a22ac801884f011e057435781951252250c12e892b04d63094ba9893123f2035c0b5892e832b0354456884f10223a7c0ca802d0035065645680790ffa023c1358c2500b60aaca898dca80f3204474f87c70126024403c415d81aa22b440881bd115a204474f884f0f8e024c048819502ba4b0495d8974837b024c04a892912864aec1dc892a832b4aec00d415da57623da099c133121d03560498003115a21e440887c7012e024406a890f02ba07fc0b9c90d12323a7c96092a9122223c4113891e82bb22b43fe82ab026752fc48640d58d5622b43f892ca817f1be4bf1889280f323dc9608974803701d407a8973255a03e2002c92d1292000c0478093012e024404a8005122a1aac14387c90fe6204c43d830b017e0aac0ff868f0cd62cbc4c4815525824aa447188f900f2264a002c9490006023c0028287102602fc70f8985021e0a144c940058006024c04a802d00ea25a40de81fe8007000c156892d1292006c48a80912159000e001801b01aa001449192ab0f9a20a49814005800a1d8ca26800481ab001401f80d500060d8c0488095060a1fdc3e692ab0fea209c3f790930126025c09f89290cf2250c02f811b92724aa449940d58dfa0da4048809501a9032e40791448007006c00182ad0122025447888f911f61bec47980cb055e035625986eb06cd032e00182ad11f2006c1b188f0804b0abc259401b804a006c00182ad0126025c04880cb127224b4479813f1266161c12c81f48197032c012801b055a03544e5801f13120bec43b92aa81ab024c04892c101aa1f244ad90911fd90356049809701220cda065c02500060652012c093012e00943e487c52122424c065801b0006240449c89cb02b24ec44ad40258036000c049809101aa009448089392582272a06ac003055a024c04888f9038224b2012c0030126025c01288f311f623d4954887b1102424440c94bf1d3e0aac61288f6804b024c04b802501974aa42f285891389009643d888121222064012893312a652fc74f82ab184a25d2012c8811032424c39580250126024404a86fb258224a47fd892b07aa47c4b4f8930804b006c0018093012e024401289f51216276495488810f9e07f2012c0cb004a035400d801f13de024c04b8091255222043e792c1027d009606a801b055a024c04b8091004a264c08d92a911021f3c960892c82370ab44c4402581aa006c7458173026627140b981330126025c04a86fb2552161c440909302ba1f3c08d969f004905ce00287630036024c04889cb02e6181c4dd86a91e9a24e20b9c01b259225e449c815905fd04ce04980970bce21fc46986170b1202540ae8f3526761abc95d8946804b00140498091004a04cc96089308267001401289b682370f544bb40d581aa21fc08d40d58036000c06a89008237000c47a82ad11f2205c46981730265035604980970bce23fa065c01b00060ab406588f91216240408d88f481970ab400d8093012e024406589f5133609640fa858913d9032e00d8093012e032c95587c521264b5c49c89cb02b252a44ad40cb80360ab40498097012224b44c992d711021f3c0e0401b8036032c4a180cb00be07a409f40cb855a024c04882070412032c4c492c102b24cfa065c207039e001406a875d0412032c1568093012e4aac12c87c90f9a424441494bf1fda109421082ab06ae0f84a46897507aa4b2419585eb0bd2415477341cf81aa017c10482070126024410588030f9a073a105c05f1fda007a06ac209040e006c156899b041603544ff420ba5561f248488fed13b1082600d820901aa27fc4ec85ab13d90356065801b12fe0f5406a80048413017c4af89530b562562103c0030036242c02f81959206065447d40cb8036000c065890b00be240c47d8003032b16ac47f40cb832a) (ReplayFast.packedGroup 6 0x30ec0e686af0d420a8c0bc41cd84a630ec61a869b122630f412b8763003e513c61786a929aa073212bc253052630ea129c05d05562ea4347974716a908ee95d93db247508a6c0581fe84430f5c0ec8a4b0c0a374210ac6ab1625082e8ad852c84130ad49b481fe8343068437186eb21fd081e0bb8c5f16d631540ac86a92aa2061a101c5cb003d000e00191f683fb000c3cb41f580061e620f4c36506d62bea0e7c13f242603e207bc62b01ed04a68809093038e604c95741159642045435586fd0e6220ac8a4824f0f421fd41b481290d16471c3338c83055645440d193c9041e0c3455b8ca51826053c05097c882530da400e411580061aac1b48bd30dfa1cc4415914904561e843bc87f5025221fc4f18a9f039e1b7473e894d022a157c357834119061e5c350869f28d21e2c16b84e119423fd47319423255232420e7c691153d068e2b286ab1cf61e8404b86af0fea0aac0d141c18ee209f404b41bd8ab220720d3c7291cc10696951818c832b3f0422741898dfa1a442b3818882730abc09c418986ca5bba089d70d007901ae58b8a6700930564aed400d807a003403580491ea2513c34b8ce880ff0aacb1d404b8556012a024c07f2b721d7c3bb80490482017415595b90225012e38a88ad0ffa4464544804b181101265fb83850d1e4e6c46d88ad029e1ff44088393055607fc0248aa082e71704604413385564e9a089d3a715123024347804a80d7003401e807f2e1a31b4035963b192e044c190980c822708e460b82ab022501ae01e970d18da003403f8c492c760aac1b58c9700d6321435493c9182e00b4ba98abb2eae0e94b808159198d01ae4f9826b00ea0c8460b8abb176e32aa006c03d00fe5c34091806b18da31240068b2706d21aac99686a105ae04cc0ae868b0039057633382ab201d04961b49846801b2c9c62486ab0d5e0494352800d113e518c3458665238e5a82006d32d0ffa00344494125964e0b5c09281338dd60abc095c4931fe9049659382d70d5e0da4996984680d700f4091812500fe01ac34782af2e8e2ee2035c68f00d61aaca2781ff055642cc09586e3034104ae0ff82ab0d561c5445687f1060e0b5cbe34125807a01fc581868f289e07fc155974715bd048e003803c824356ec5ec410395be299c5978159162d01feb86807e811717045bc407f950a2e2a037c151271501ae1b2836b15e900f60278caf007a31bcae58c99195a16ac651404f993216bc651404b82b20e64adc938280870f5ca44403d993216b465140298d560964a6740099dca390409980e901da040c092812302423f4c7d38029007a063c03f8043034e05740018f411d8e08a403586451c82012c0f580af1b92417c2ed8fcf0a66140400487d30f2e0d846b24009908e1e2c27280092a51012e114921f009647ec7e34043826600f403f802902423d0409181251dca3a5c0b98ff11c823a5c7db878f0fae3f4c322909d045a3f5490d905f1f8e12c4282403d92ae00a609981211e82048c7d381251fa6040c7728e411f9a01bc29a80290116342c9f3965b007a3da474b8fc71b6e301c17e8ff10086013c1af8252805304cc0928fd30a6a04847a081231f4e040c772818f00fe19142528029034e3b1c2d283a90452069409540299e8219147d38e411d2e05cc7f88fb70f1e1f5c1b5802882e73e9c720815d85ea0bf49e091591ed104ce3cd977b0cd9046e3b385ce82273f946424045808a04fa06bc5590d3d024e235964681231bf4bb94025809a024c148809101ae0aacaae8397100a267c52c802501260a44026872d0dfa1ad450840d781ae29640898091009a024c14883850e5a0a82012c025146e1d9c0488a0901260a4402683d92f4629340468a568227009451b86a90d56291c8e58a1081af013404982910e5a1bf431e8097148e4dac7a34091809a024c148872d004a28dc37e80f514b2035c5238075202e284452e86ab025221fc52681130cce4dac34580430ace4e04357809082270134049829101ae291c03a8a110d56009451b90170dfa2974aea90912d4d035e0128a3701ea29640268093052203561c2872d0dfa1aa43b89091294e025e2b286a90cd6199c235868b21fa1f6c9c04093804a28dc80a8a5d0126291c354804d144e0e0c37e95d5212254141c981131421024e513809314ba1ca4477826b14221aacab0804c8127009451b88ef04d62844355804d144e1d8480b8d672aba270c52b4091a8d21a7c52b84e127a900960128a570e56013420d86fd0122291c04982710d525afc39890910ff2025c33382ab07260e046e58a1106d251647fa915107c20b5c0c48a08812f1a2c0128091009a1bf452b872b148e1aa4449889f012609c41b5801d0dae4a6c508409587020622049c0250122291c52b872b149a024c155866b0cce11ac34586a925fe21443bc8ca72c762902049c091148e3f94026409181220a4404a98030125025603a8a110d560244148804d27920aac9b58ecc8127009452b804d1412071caae8e6a812302441eb802514ae01345268093012a01d450840958e561bf49a1812907c221fc1e681c530424aa2049c02514ae02441eb872b009a1bf447782d705d228443558369201e4d0c15583e10cd6602c23f8b6e81232934504804d02b2009452b872b11de09acc288a10804b009452e805f0b9d023e0a78048804b))))) (q (q (q (ReplayFast.packedGroup 6 0x224c41193028033060438480370e1e0dac00c86af0d2a0732145c9b30d8e53b2143d43d0d5e0732130d70d006d081e1c0950e833f029c8564199a1f2452a0c8c2f10791061e9878bf3231500de0c880370332061a0c8c0370322061c38286f904121a3c38a88ad115622d445788112006081c0cf82711611067e01b8191030e08240cf868f0e0a1c5445a882b083630945f1911c833f106c155868f2df65d1c45a94050f65061e1048186832300dc0cf868f2df606640c88b5315de5d1c59782ab029e07fcb818a8f028d06464559003115a204445780370df2003c1039747055607fc335819104c22bfa0c8c037001e22ac80188ad10224e341ec8c25239601d40c887171aba0b5c1d89606840f2b0c5b68207168a0976420825c840f4e340bb826b25ce2d820cfc187001e2e920ccc6ab02ee4e8a01bc03716d5025637e817a806f081c5518199006e30ac0bb809507ba067c5fd960304bd067e1038aa3005a025601b819f160e0abc1038aa3033200dc61586fd02ee1cc49e49343201e20145fd83e105ae02541c94207840e0a1c01b8c2b0756524c88e88230ffa0b62143c207051631c402f82868517081c1d581eb006e30ac37e89b102ee00a4583828b052e31549b4813a852f1bf4176428b840e0a1e636808d18bd081e5fd8287040e19ac23580c318bd0a1e0bb820705565c0462f4207852e1aac583403796d600dc5518207160e317c0ac86ab050d081e01b828b18e20b845fd87771546472c10342e1851631c45b5803715461bf40bb8c5f2cd6424497391cb18a90a2e5b586fd02ee0a2c63a877717f60b8462a82ed8d52612404b42e1851631d43bb8bfb0ec22dac01b8aa305c231b438881b118bd0a2e39d803715462dac37e8a9f05161c1c00a8bfb052e4a6c7d842d9acd6317a01bc2d917f603d4638819916d61bf40bb802d177a2c1c0378c55044e405c6368c75006e1c2443f984b18bd0b665b580f505b231c418582ed22310c2e37e8177055601d404b8c5485db06645b586fd02ee418a16cd673160d0a5e4d886a904d63152143c1772aa22ef2104c7110d6e5c9434f90370d2e1a8a0e4c38d2f3d070604d83d703fe19ac14b847f05e20f149a2405580aa00b4388800f307e0f5c3328667017a5e9cafe91590d420f3ca6486bd052e503a02ac1c10e2201540e48b1f1d1a59ccbe641c9a71a18141ee8db100ea08240ff82b31d8a54d43a483910d421a7c472947725f1070614381c100ea0b6486b81c88383003c02a873b02de003439595a90d160bb438a90ef03820aac02e86ab16090bb602a8620838322b445987f10ffa1de414485c10382051a143c7110d7e4f6c35082ed0eb509fe09f921501f1080e35e974a82df1714101405580aa05bc3af824082df017c39d827f001a1714007805f04fe0a1cadc87150ebe05ba143c05f0e761a34006427f862e003c13f872b0616051c89386ab15b62ba414388252fc10c2e18b827f0e5616bc02a875f063a43bc35486ab16160c2cbb7431d8d1656a218bc27f001e1be438187052a3a2b745ce898d0d560da4af7427fb09a01520d0d3eb27e24f942a9926f1cf1015602a875f2016003c18b83df2e4a0eec4c6416f8e22051c2068b1680ab07fc155800f062e017c02a8f670d1e029439586e316b205bc565405583fe0aac18b805f0e7606842d785c5001a1cac13f97470d1601520d0c1ff05560c5c34781a0862f003caee430b8cee4cf4240936b23be27aa13fcad92e0229fa0b8cb7902e22b1a13ccbc902e22b6a0e0c1a100a22b1a0d0d74703421aac56d400b8016034a08bc6f325661d3c95d407184d6016a037c6a90381016663b8daa80171d84388840713a61adc3aa8405085e01bc07680592492002c80994968017323cbc9800a80b301bc13f800f00b20092037c76113a6101c08b40598e221d8435b8755085e10ac20295972a46274c20391a900e2183c127800f061609e402c813f16ea2d3c2b286a90e5a33d4850405980de0164641406f831e1aa48e6806f1d7216dcbfe43138d525a12037cc1300de2ada185c7110ec21adcacb89d3087e40ba02cc5b7190d003e3b0800720ee0c2c007864b13a5003e00390770616003c15991cb0ec20f6402c8d7b03910c2e02c8408860f3b9481996fc860b57045ff42ffa546558c85893b685fb0d2481842fb801212ba0dfd065080e10147549199037e2322179d48b06e60bca17cd065080e1c442b993eb05e718b49e7405980b2569c0ff405980be0bcc155866300b21a2cbe68c770d520682179c05f0e265f3494786670cca12041558c770d521a3c0d042e5a97e44645cc42e391ba083a15fd23503ba0f2a156d0b30ccd0a867508ff285234f245f4428fa87e2cda145ca9f0c2a31d2144c13f2232038a0c3c18716650a16b80814684fb5d4c17486a5299a4f72138c3eb070620ac402877b083e422ca5f4257ab7a54120bcc3d716dd051e12b8c3d028e30ec5d4870502f2308c34687151156400c4c5827116aa5d1c59782ab029e07fc612970305122f9c7878a91214a30da138cb5515e2051c61d8ba90e0a05e4611868d2fd9095e0a38c3b17521c140bc8c230d1a1c544558807115a20443fe8b550706095c1f095330572261c16b921517ce1ddca878af084af263410142538dea4c020a3c6950e1e05e43328147039b1f7c341417984a6) (q (ReplayFast.packedGroup 6 0x1ccc9a6908123d2005c08d80012bae038c08182c71fae3dd2081d3c32d8d038e0c894b680ab020cbcc86291a45012626e8a1f2d625a4a007c377143d00360248055001e003406f8c46801b012402a8147001a01ae2df80188093059c007400d801e059c02a8c3f028e00342d58c46801b0154007849b001a1ca402496bb175a2bd402a802f16b1015602a8b8100d60064007870f0d2a5aa42d9813e80d701545c08b79026e572c007405580aa0484007803f812a00fc1454055801e037c5e4805517b101761c183eb0ffd01562d58bd080a30f9c12f403d855e0d8c37e8b00801f01ac007803d175a5bec45687fd001e01ac0248b592a0a2bd403a802d03fe0aac02e403d80d601240288055007901461b5806b0d1e012489088ad116622d43f88779105645140718b9f005a2b7c02882af1675038e1b591bd00d501760078b5922322faa007c17f009203d4081806b001e00f4071912100ba22cc56f8bd90ef2072ca278bc280bb01745bc806b02fe012407a81030b82012459281d5046e513c357951480bb0174355806b001e4c9401e405d80d605fc02e8103055631a456f417f809203d4081806b003205fc2e58b2482ff01ac0078019007a1a348ed410380d6012403a81ff0556003c01e802d01ea038c89081031686300407c8afd08d64efc2e5801882bb1e2c0fe4103809201d409f8b7115fa11ac9df831081c71a3c03540e18d1e2d0a045d121115a20444d2406b80d6012401680e3190a1aa45c58c1713d24cb4035804907ba038c642829719561824af191d91892014c01e406ba65a022c024810301ea3124593836913d2038c6b88c8500d6158c00c816b0d2e0aa416b815c80d72c9c024810301ea31241b4806b007a022c60b80e31ae222941b48ffd0db21a2c161866528ca0382081c06b007a2c9c04589e901c635c46428cab265a3a3c04b88510ef244ac270889508d6199434581ca80d72e2c593808b182e01ac02480f517161cec0068b27011627a40c48caa8117022c003810282e70e947d24103964e312404580e3190a1cec006849b265a0124c268cab0aee068c1d285e28117357c5938bdb005e2e2a035cc4917b61aac1b483e3214e495c20f82d70556209c35093972225013e2b180188093022c394806b009e2aec0818049192e048e75780c281170034035808b009f037c027410380d6013c06f8b8a80971ca41424049809e012406f806b0d562c9a024c06b009e0124081875f0ec600f455d8c49171627cc3548c8504d6012c60b911b07ce1ff4b3b4103a89a01ac3548c8501c7513c00c808b994216b464b406b81c601240358a95028e2eb40ac868f165d01ae0718209007a1ca4045806b15022f2456f85c50d560064b8082ab00b901ae0718209007a02541c186ab0da201aa045c049271a082401e87292b72040c1f583e7293e2e7c2e28e1f0032022cbdc93ac82074e6c39486f9115a22ac45a8893200620ac8d897d681c7082401e95b900922d6459d83eb0611013e09080e3020601240278beb152a005461f410381c6013c0818a7116962e0400a85b30019040e02780e302062a24090817f15650486104803c8207040c01e800d0b9604842b389130d160964981836b104e20a43bc88910db655fc3234121982e012c12c836b0605040e12c8103024205cc60b4121870a0f9c73a87ff05564e5c897804a8207096408186a902420e141f38260824330048e480190b7e3022081c6fd0e520602071c13f0092013c0718c4715722f641c2872d0dfa082401e94ab11aa51e435786a105ae57ac85391010d8e22ea027c04f0242040c09f8123297e54141558c251649048e0248c470ffa208c88e970d28b5040e081803d2e1a013a081c72902060484027804902460a340178af500921a54b5c940d2c8605d2146c38304b20fac130c03f0ffd048e39d804916b22e2496641218206012459d8bad17b24c0c41187fd10c22f240ac811387325fcc911404f809e2f64add8bda809f044c0248121009e311a090c0490b82013c0a341138092040c6248b8b19560dac4628c968207012454a8a8102062aec027c705274220941b595d10412013a081c049152a2a045388ab902261ca4a65810305563094533410394e21bf40248a9503462a9c8e48189003101260b3804917162f6c9968103164e1aaca8290912baa048a081c1670092040c6428121001a2e2c5ed8abb192e11bca748a9a8243059c0248b8b1576012c0b38049020632143548729171655445ed410382ce01248e58cab192e16ac650404b82b2325a024c049001e00f4380872900962de408191cb2f11012e007803d0e021ca402581038d1e022a025c049001e00f48e5868f0e024e34135804b00ba3b3a045c1ff055643bc3548b712e8e2f0a024c68f001e00f439480490d56059c99693288093003c01e808b0e522b2c56f8a67162e0e0c2e497710092283c081868d2f5e0062045c7290d1e022a081c6ab0d522c32045c08b02061aac88281208117022c09f4197966a00420bbc377304e0e9471841278962006201bc1270519006601b80df006e059c00c814718520066130801918e62db416c8aa5032e098400c8bbf070600dc0bb93c52d71065e354819700ea315a16ccbbf07061bf44da841b006e05dc12c802916120b643548c572d7209ac1558be30ffd0b6637e931c8303) (ReplayFast.packedGroup 6 0x472c1ec827d27ba5664226869f0d4a0f8485c86af22b61714bbd84131a2a2ac2058c43904364f74bdf95fc8013006434985d100120c12045c00100321a4c0248713074a022c0048da1143d022e00080190d26171405888b5105622cc3f08713074a00cc1558663011602fc35086711aae196416a8ee501c25e5a05fc0190d26171405888b510561c4c1d2915b01c2456402b80be81c300642e2814704121c4cb878f8f2239022e331801906ee0c3caf996251b321962000c0e10d2e02f4104816b289e00cc024938d0e26022c9f1805b22b20adc9ae82a92dca176c3008f3706ee0e94ae78a1f00025e449a696c48117082409996d10d1e06ac0e085af01162ce20e0c08b166d06ae5a385af169104ce01982ab02660824a51939b115a1ff40d585af297e2e720d5d4bf173504ce1048033294604ca070c20900661a5ca2782ab271a06aca6697532f9a3b6c0708e8c8357082401994a30d2e02f48ac86a10d5e2fd458f4033ac7600ca0cdc3d71ba2421a06dc32301b60ca20c8c2e70689003e01084f32a4a003cc0780b709d506262fb800c83031a4400c417f88de00620b8c5ad00310536399973304bd04be09793f903f104de01c80eb040104be18094150f921f348488829073206ac21241219046208443c900329221782087c6fd1175032e0659638820b4fdcbb140f78dfa228202fcdad09b20062025c05f0c5a03da021cb5700862a4c0258991020a09ac5f4872d028e0564097410580862a4c57986ab055e0414620812105090416082810f2e1a3112087c1050096472400c87290311010e082804b2392006403a8af3021e010c1138c4121c65ed40c48b56821f2d5c025807515e60abc5f4804b00ea066c579404b820a30c43548b5700962a4c09b82ab021e31040218290821f30c45ab804b152604dc155810f188a053439486fd0d520a5c9c795d5041e2fa443f9091029e0e4c3738221001a612c0a3414d8d520532087c04b026e0aac5498b5718621aa4087814d805a0a42087c1050e1a012c09b8a93021e310402f80432ac61d6c85982a8821f30c4087889f020a318cbad4137ad720412025c1052d720aac09b8c3116ae1aa4025410f96ae043c62081210dfa59b4618410f8dfa213c3fe810518621aa42b28b6511262fa4394872b0dd6311400683930eba043c155933915e619ac549846b038504160828f2b0031023e88c911b0556023a082c105026f0824622410596ae053409b8a93020a051a09bc13715e6310c380872900ea21f4618414da64a310a09bc72916ae513c61886ad2ac22eaa097c1052aa22eaa090c7290e56311408dc05f001904164c886a90d5630c4579826b26d22fa4046966b001a1fec1a2910105ae0b9ca8892ae820704fc5398b4f28522e12071d5bd072902fe00c80330cc635fc32c40af9496003203dcdbf039d00ce0ff803300ea1a3c37c80190b8a02c445780af00f62b6c35595d480f702bc34780190b8a02c44559003115a20443fe803302de1c040ff82290cd6182c34780f5028e51e41f58f350d5e4b1c30786a10d3e093c16b85130a3619741d8807b0e6a053c10f93b103822d1a057c68f003217140ff803300ea02bc1048f9327462f3a058c20922424e9438a40af84121cac39786e3001a1c5411388ad017e5db2019c1ff0d1e4e343358667045211fc10480330e521cac39786e3001a1c54a348325115a22cc35780bf0ef254e436b403380321a3c10481ff0cd611fc1148667271a1be401991b327c602c405785c502de44843038f37116a22bc0a3827904e205c2058c34528d20bc4a928c5280ab29ac52f808b14c100ce02a820903fe006401994690d5e528c5fa96d2806700642e280550d1e1be400680af224222b4457881104f25fbc532803315d102be00c85c504123e4cb30405580321a3c10481ff0cd611fc1148667271a0c9400685c502de472c0a38f0f00aa577cb088bcf214a303a02ac68f0f85005e301800c802708b4001400f8c52076c15040018e6602f4333938d001a000400b96432a4a003c10984f3068a569c08292bf2bb2085c8ad980f0025003e00b938d017a590c332904b05d64224a928733300e00ec9f78c6b2e12117400c87350e66579c02a8013001e60e417d84a70d264a3200bd81b002d015639997830ece442a00bc01920961cd439980bd0cca199c97093dd22da323c34f86a50bee17f489586b9221e0f1c9ca800f3072194444c90331e560a9c25582fa801f408c8b340018cca11f400687350e6602f4333938d0d46012400084970992003c14f95250076005c29180af05420154a5b93952c6260e4a8b40af83be01569a88a1e802f1a7493881490bf9003e332800d0092000426495c5092e1a8c23e91c7209602f4333938d0d4a1a8435d867b015e1da400780550b2a17bcc1e95ed1669003e39980bd0cce4e3400b80b10dea23a400740b18e661bdc83093e307225ecca3b88cf0162365a057c00d20961d9c2e780bd0cce4e3402a86f50b2a23a4c1e8b352efe500c9f940558dee41849f18391147a5eb2024c2350fbd00069d786671ffe1a8c332847d238e412c39a8733017a4e3434286b90d760124814800101060154bcc8769057e09b40718447025e44b4a6681db030657d40a6814f1556016435481030d1e02ba081c19d2e865544c0a40e3889e09142fc40018e6a))) (q (ReplayFast.packedGroup 6 0x4ec1bc80e11cda208c09f930304c90de600782a904c21cb4070813b0236472c0e3826506f21cc203ec49b00f900662568018877712e400c43b9897a00621dbc56700310ed625b8018876712fc00c43b1898600621d7c5b300310eb62ed860c8743176c31d439d8bb6165a1c8c5db0c6d07962ed81e483cf176c0f3400d8bf200321c6c5fb00190e2e2fe800c871313cc006438789ee00320e9c1d3001907760ee800c86ff13e400641db83b600321bdc62500190dd62f4800c83b3076400643718b2600321b7c59500190cce302800c84c71804006423f87a608fa038d38d00e104de9c682628047008c09b40d185ea0342189c24527e908163b3820485d71c44a8d426ba71a09aa16fc72d23fd0b7612c831285531ddc00741738b620b12029d255046d003e0d5800f00a60a8409d82e905d60d2c16182a9001a519c0b5823d0d16006438485630b02185c162405382e609840d5813b26c6067430093e900a505ce9b1800d03561ca409d88bd10fe05cc357869f09c2177c162405380a609920b9c00d02764d8cbca82c4801f01d407081ab060e09ac130800f02e604fa007c075060e09ac130936901c206ac8e5800f04ca0dbc006413b860e0dcc0f583330d520a841359369027606ac16f8371001e04fa09dc6b70276099435482a106660c1c135826106e651a416e837511020de640c94fd04790dd635482a106660c1c135837328d21a7c27082dd001a17942c482c482771aa41508333060e09ac130936906e607ac8e5813f05be06ac09d8761001a08dc388823d06ea1d4c3aa860f2a190dd635482a10666472c09f82df0d6e06aa1b9c0e106661aa403a82a086e3003413086a906660a8416f8075027e03848e5826506df0f9c78582c4801f181c27984ef2bb2003a16fc333060e09ac130807505bd0d9e2b282a085bf03840b9c015058900de86180e10036099412c9555006e560470d412f8d2e15dc193831f02e5038e150828504f20a3416f812f0dd6038a0c8c5ab0521003e0c8800f00750d86028812c86bf075411683f503810d767d48f030bba3eb21adc3850706070a13ed38d04f90d6640887fd2232537490a41d783ae00321a4c259025d0d1e41186c722890006000972c820700040814177800205da1a2c00130390d0600098088037000400d411580020452056c0010159009600080248537000414d42df80020b7a152c00105490b7600082dc81a3000406840678002019a067c001019d02160008084867b0004b20433b80024d2a19bc001270d0cce00097d286630004bd0432f800260aa193c0011b190c96000981086470004ba1431f8002609a18ec0012ab90c560008314862f00044ee431180025e3a187c0012c090c2e00094ea86130004a7a430780022502182c00112790c0e00089608603000448242ff8002242217dc00113f50bb600089d685cb000464842e180022f5216cc00118250b560008ca4858b00045c242bf80022fba15dc00118f90ab60008bc4854f000458842a180022dd2148c00119050a360008c32850b0004643427980022aa2138c001157909b60008a6884cb00045ae426180022d3a11ec001167d08de0008b7c846b00045d8422d80022f32114c0011635089e0008b28844b000457c422180022cb210bc00117b908260008c4e8403000464541ff8002307a0fec001195107e60008cb083bf00045f041d58002327a0e7c0011809072e0008aea838700045d141c1800230320d5c001172505be0008ae28267000454b412d80022a2a084c001158103fe0008b2081d7000456740e1800229ca066c001156d02fe0008a828163000455740a582aa4e2a045d733223901b61e2948680bb3c547f185dd1fb9015e7cc800c80ab017432095a0808f52fc88c80cc806752fc88c8ad280570dac56a4013a71a03ac07d82ef2eb1002637b82810696567c1ea834b05d25322000c001003205bc00080330092022c07a80090cc6004cb12903321f600ac0589279269e40fc79b86013076017a015d0330cc61d9c8e59075061e1804350983b0576017a009c0330092000404580090cc61744141876701ea106c0c78209271a004c8e5907507b21804226983b008e1ae435d866f166a00ac19383072fb2017a015c2f50032456c17490b908321e6c2bd94e124b60894015404785ea00649c6869f0d424aec9ed915b221a42e420c84fb0f3615eca70925b044a4124015c49511ce00ac6c5804707f60b1468f40138066012400080190d26022c00486630ba20a0c07a820905564a8c85991ad0162456c8ac80570026181c0848f3703ce35fc79b8c191b4a02943558054802700cc14f86630ba20a0c3b3841b003218f40c78209271a02fc34f80131e6e4d3c3b580eb01f603fc32d857b24321254473802b1b16128c0c68f431a8604c48ca40138ece03d431e87370c021134c1d84fb1bc25abc132853111ce00ac6c584a9123601b47a18331002502fe14187670df21abc338866f1afa021ca188f3717fa0f84300812d200e00342ad8215047902c601990b30092000400c86930116002410482ab0d421a949ae86af0cde02c427d86011e6e528c38a88ad11661ff43bc93bb17ea0b9456240b18c0e042479b82fe8013174414187670cca02f400482ad2bfa121c2899678801303d42e88283017a002405886650ece082400c8693271a) (q (ReplayFast.packedGroup 6 0x346354814507ee0704ac581d4818f043404381af0c92050c06885190696050c07a828300e601fc98a814f02ce008c05883fb018e06945c6414381ea01cc0b38023046e1d9c141933d057602c40a181390451050e039816700465b3c086860f0e6e03d405693630ece0a0c99e82bb05da1aa40a1815783aa0d7cace414385061d9c388862b05e61bdca5c844c821b008c0398167046e1d9c141933d057603d4058813920ea0cf2043c07f00e61d9c141933d02ce008c07a80b105da053c9da97ab1ae62b940a196ff0eea081203fc07302ce008c03f81c10e5a03d43b38283267a02b406c802300e6059c176808703aa01fc0e080f501624d8c3b38283267a0aec354958b01a7098c9f4408781fa03a431683f680ff03d40398167004602c411b93630ece0a0c99e82bb010e02b41ab838301921ddc0ea86a92baa424403f8392819308dc11483fb2a0a02068e78d2a804703d40398167063a1d9c14180ad02fe0cf401180e12a0a424499e82790d5a1bec040971104c502060b382ff226257548c88108804701cc0b380f5063a0a0c06483d302fe1bec0ac830702ae008c12580d3021a44c40b980830289008e07a80730df605fc0b3831d019205640ab830705060f4c0a793ed01060204011913102e605141239087191905160a2810082e744c4131828302ce04ec3b3862b058a06ac8c295af089905161e9876708020512011c07302ce03d418e808101060564183817f0ece0a0c06483d30ade40f426681e30202008c17e8d7b0d09055e0b3830707a60a0c3b380670cbe196c0f183e120120516aa480a8821b01cc0b3817f01ea0c7406480c70ece0a0c1e9814f0496063498a8035254635ec16040d384960f4c3b3856f0aea402491a844d06864c541e640d1849644c402f82630aaa4c540c683a1028a3bb2063c76705064cf407a8e19018e5554b61865f01d203b406983a104c5032607a807302ce1d9c18e8283267a05fc0a780d121e6031caaa80c927da4ee40b980212fcd034607a80730df605fc0b3831d067a06fc0ac876705064cf40f680ad034e0984068814f021a055c9f641a782ce098409d81c503ea079408d81a7035507d63b382471a321cdc1894157829e166470090430992134c1318e030cbe3fa40e3860f1bc637ccadf83f10751043607a807302ce0c740bf876705064cf40df81ed015a0564130830505420cf40688157031e053c0d7928b1a1e1664700824302361c440e395e706ca37cc6fd810d230a10b403e8d111c2a1e0c70283f107e6138c0fa4243829e059c07a831d05064a2c2cc8e01035e02b40ac82610df61d9c0d583f500ce3854307842d1e9656fc68a826309a107b614180f5029e4ed4b8a928b15c906fe07a807302ce1d9c18e8283267a05fc19e80e104f204b4157942482ff1bec0b380f5020605fc0b380f52396056413c86a90df65754084811b0e221ddc1e3417fa12201cc0b380f500fe52fc0564139814e42b4056409b84c641d2039c0f5080a059c0c09363031e026c07080ad070601cc303826304f2013c09c812d07a21aa439581090e120fd4aea949527024bd416f880b066a1ac41b68d27073d04e607a8167013602c4039860704f205fc02786a9030204e495d82e90d5e1a9436a84e1113e213c286413980e6098c39580f502ce026c0df4073827201ca0dfc0e1015a00bc19e413981ea059c04d80e107a60f6409696730679026e07a84050506053c09c93b52f563b94572809b02864a2c12183d32dfe081209cc0f5080a059c141814f0ece02b40f68139037e09bc1ec93e90cd607ec13195451af6309484483d903ce0b0494f92f1023a4ffc64790b884df03d40b3818126c60cf4192836501a242b41f483de837f04e42028283029e1d9c303866b2cf24e3413785132bb24faa09cc40503da0a0c0a787670cc604e430391cb2caa196c951889727d904e615580f502ce02b49b184070272056408183fd0542006ca60817f1c9649f4719413981ea02b40c09363046e0aeca5f86a9009e200484887e10fea1de4aea82d302721b6c0ea82b9067a1abc3889065037e404c3444407a6c603d41b28407067907b607a8167015a4d8caf081ed2396101e9f4810304c60564a5f9221057507b620295e103da03d40b380ad03020a0c19e92a321660d9420380d1298248a472690ad0b3208da203c7670c0e086cb3c865b11460f4c18d96cb1c750f7e1fe92f483db10140c08283029e3ca40f681f31de2387477283de880b03d40b3831c87fb013c15043fb846e0abc11443dfa62a4fb21d3c20f00350c260ec83d72ad90be618481f90c2207f206cc237045a08a406c82ba82e70e9c224406787f20994033817305f20b140d5813b07bd0be618382f887bf1c1ca4a83df2d390fdea3683f682e7040c033801b0542156c1f4813b07f64f62033c3f904ca1d9c08180670c0e1974141802502e608da033c01b0cbe0a0c7a9806687f711ac1508237277e05fa1fcc10301d606741f49343033a0f841fb81ab07d608f21fbc7111b650fa6394872b023606aa1efc6af07121a7a081c103001e046c0ce4103801e0de4154810307a31c441e3d065191e0f167e28d1082070aa4130872d027622ec849810286f30aa4130872d001e038409d88bb21260de43b09077002e08dc38881c72692183c3ab823d07c20b7a1bcc2a904c2) (ReplayFast.packedGroup 6 0xe41b9808b013200f435086a50d7a1384971866b0556446418591ae81331aa4146403d8072007430587330e2200c40f58373064a0b5c009808b007a0f847c8408b8d52073a01ec71106661cac304860b0e6e426c90a8813102e2044848887f1046446420f842105560d5c127832b016600f402bc01f052e0aea01ec66b0cce053c39b873302aa498401284e10d3e60c4a6f81fb037500e600e86a90c160074018801303d6073c1b9838504020a341f3832504f60b5c90a94f710220d1a00ec609002600f402b801d04ca0afc62593c9055658ec035401d866618249b18031007200f4009801d065e1cac1f381f9052e06aa00ec72b0e6220ac39b801d083e07fc0d5836304be088202bd3630062004c19981c1028e07541f3801c807b1824199872b26c61cc441587a10ef21ccc388803d00ae051c045801e80af0ccc39593631176424c018926109c2323a01ec0390c120ccc39593631176424c018860b007a498427f805100ae01a401240578c161824199872b26c61e843fa88bb212600c401c803d24c21384280805709fe1a7c9c686bf0d7a1dc44319647029e0b6c0e287110e66500c10c809929be58ba02bc31f062e2484352405186ce04fa01ec565003d00e630483330e564d8c398882b0f421de445d91010026182c39b82a1039e0a3414293c9055600e41008711007a0534b1d8326807b182c1508013039e0cec9e44039a7920e1439b95eb228a014417b82a6803b1cac45d9003215e1b9400e403180621824199860b00720a14308829080731aa4399860f0e221d5c1f093630c120ccc39580130e6e00e401e8611189603e412f813e807b0ccc39580130e6e0b1416c825f008500e63958731100a22ec88080390c22312c13f8289044e0bdc80e4039858a010c07f836917a500c630482f90665007637f87db0e89004e00986ab007a03d401c860b0062040402b809f003902d60178216813f071417c82da8073015c39580130072027c156802f054100e6016938d00ae1a2c33380bd00720ada04fc02d064a015c00e86fb0e564e140098365007a03d402b872b1fde085c017813e813b060402786dc807b015c3958013007a1aac11a956104c900f600986ab00ae007437d872b00260f5c3988805013a08f4103803c813b00b418f801d0df653bc080801303be00b404380570e5655840d54039806a00e401d82f10d421a942a98d10811304540214013805a02741eb80b5054e027ca2783770c1202ec00980e903a2066c08683a5009202246c34013805a02d4153809d07ae027c8f88013082d02ee01680b5054e0f5c04e809f23e208841bb831f044a05bc1d283eb1f4102d6016809f044a0274354816f01d60254c268220813f03d404ec02d0689007604e8181005a08a41b280570e56007411b409d813a03d40a3802d04521aac02b872b271a0f5c0b593bf09064f8c01e8236813b08dc08081d500ae007c309802d04521aac39586fd1176400c04e84e10d3e1abc39f87090459027601682290d561bf408080570e561cc440281d5003e184c37f86ed2a1d015e0ec8056806300c49c683d70e72027435c869e813b03b401683d709da13d42a3854f27c210dc0bc956b21e2017a018c3d7005a4e340a18139043e374c04e92fd0062046402b80b51a22117c231805e80630f5c0e48031018a08fc1c780ba813b050c1eb938d027208746e9821f00ae027c08f811d0232027421380d702820e74230846500bd035e35283c10dee1a7c337867d143d02769c6814302721a941eb83cb071e00b46e9809d251d027e016938d018a08fc37a93e302da4a3a02bc1010666015c04f80e501de03c4079802701a203d469c405787ae0ccc39c810100ae03d406b81c9025e03f437a836f07960f3c01d834d2fe903f61eb8333025e0724016800d071619441c4821f1ba60314aeb934481af03d41eb8333020203f41bd82530019015e1eb83330e7204040a18057070e035c068414387ae0bbcba683cc80af0ccc09783d70392050c6e9934527c600ec1e780572aa653820a1c769027309a4abc412f86e20dfc1c5409d85e202749e590870cd5045608a82c4821b3744ab5866a820300b41eb976f2e4a0bbc35b8c8f202a1c44b8e8101025e5da4b834101a89e417a04cc0992c3103661b5828c81a30764199838c80230aac8d68011064a0e9a064c323041251749a140c784425ebc0d5819f0401029e0b780a7055902b6af180a9a6c6040a043c6ab044101fe1ad839480e706ac0ac8108804703d40b3831d00e6059c01182ed029e1d9c141933d00fe021c06393ed0106034408683d30202075439480a93032100410880d8815303d40a7807302ce02b401182ed050601fc06393ed0106034408683d302020754384860f0ece4cf46b980b1057604e422680a906ae1f0465b80c882734d8c1f093aa821b03443078073029e031c9f68083050603d40b380ad00fe008c05882ed03820434898873704c6071c080835f061656ca080c7670e2218aca3695f10201043603981670046034430780f5015a02c411b93630ece0a0c99e82bb0c921aa409c815720ee0cf2068c073029e031c9f6808301ea059c056807f26c6008c3b38283267a0aec05882ed0cbe196c2b780d104c5031e07a807302ce02b403f936300461d9c141933d057602c4176810d04c6031c519865f0ade)))) (q (q (ReplayFast.packedGroup 6 0x3161cc87fb017f424c2ef82d881734e34052869f0d5e02dc23597b10cd502de0ac85870b36217c4349003100a0e5416c86e72a0d02b623f97b12a8102a630393690712576434f86a505ce0264054902b06e200ea054c60706de076c0c4980f016e3a62052d3692cd602343fd838922021a9416b82e7255e071404cc12f07160dbc01d4081801207540a380b103820c3c1c2836b223a032c41181c710220e24b0d95ea80df001c388826b00de046c30391d906160c5404080a5028e0704094882101324472052c11b0ebe06c404ec17105b102661f0898c81030c849b5406f800e09ac00f827101f202341c48c8e80b3405c0034031800e181c3af92b480373b34a2780078062006c31e8059003603540034053ace609b201cc5ab008500c6029801b80de04fc01c803d000e4e2c0a7808105f6006c01880f1013a026405c8025014a007a04ec06f000e04fc01e800127150206003806f027e1bf401c828500361cb4b4f808105aa16240188129062a1ce2040c01b007201bc003872d189604fc37e82852d3e440401e93c905562d9441187352962085a037c75f00360904054801b007201bc18a800702361cb401e830b0252043a037c75f00621ce201cc01b000e00e4037963d003500e6056813e803700e400d8081000e01be011811b07561c4435b9065131a0f8484d82d7078a1a9a00dc13f004603d400d806e8073001c01e803901d609941b48377074a08f46719720807300e4040c227055e001c01e93c88073001cb3980070e5a00f4112803927920aac333868b01ed01be388889d032d002e37580810725001e037800700160cec15382a1013a1baca8788010fea1de40628186813b002c15082a7005e0ab2005d0150015025eab080be8017004c0058377074a339401e8ce30e62201441587a10ef2027407e817700360404a5f80968203019c1579551044a09b40f9842481fb4f34a60866880170d5c005831e800f01bc01e826103960abc1b286fd0d6e1a8400382d7057e04ac375900e81675544170406f81fa1cac03782a90dfa00f439888050165031634586a280df00f413080fd0e2201bc07c875f0482035c062406f84c21bf407e81cf0e5601bc0e140fd991e1ddc13086fd023603e40e78565038603f415f83a500de0dac67b982f19c903f63b0907706ea274a01ec6a9007902661ee809881e30e1cbff40b984e6099ca01983127b502665298aed0446075c0e9983101721a7cb95837f007500f615d803d0236026201ec13b0d5203c413c80fd007a022a07ec777064903ce354805881e31aa415d832507ba5dbc04cc19101dd01c60388099069503be354828481db005c83b40e1801203840ee840307aa59f2070c0091a8e0a04a4540db83fa16ac0ea409986fe4f8a004c00f07aa0ba406d82ab01320024116814705160752004c09903aa0aa437e87290ee24244135805b0de6002204cc02d05520264070807107021bcc59a82a9074a5ef204cc0990d5209ac1004099a71a0aa437e83d505d21a9413586a12ea6036c13e80990cde1abc15591f9001226cc1bf90912d7e0ab2074c1852c1103960ec800c81c7005c1c4852681c3042405f8095026502ee39481f8814f1ca4014407380e6075204fc3290a361a9204bc0a7017d01de1d28e3f1e1a07c474a4067855e05ba028cdbb0bba36f2025c7610ea61b049e74039800e1abc1d586a10ebe55ec388920f00961d4a01bc0eb033a1d7c303872d060e00dc30793630e221d4c3ab86af06aa0f8403380f503420994c0b8076806f067408d830b0e224d8c1d58d2f006e138474d9341006a0e7201bc11b02761bfa018c039003a027c0188133051a099462586fd00a21cc404b8037100a08940599849057d014639680ba806f1e8404b88510556143cc1186808063027c00e8031054204fc02880a9113a03ac00d803706d232e465d81a28063027c00e80e5042e02fc072801d013e00c401c82590e22038c0b7873306d2452407088290c1e4e42071c3170aca0aec0ac80e281cb007401c809f00622aac399871101ca1d4c3ab86af07c203a41b48227284e08a2074ca452c9e482a072c01d013e0eb41ba8c8e81c31d4c3ab86af07c21c62018c09f00720074070872d070a00c4bb8805681c3027c9c6801d075a0384ba98c2506960dfc8fc40e1813e0cba059c1170011027e131809f01760c2c05940bb803a1c4459a813306220a3415f8777113a5e7411240b38166027c3888263007202ec3959363003a1cc440280c50012035e0968159038100260049567184903169b1872b0ee2218c398880521320e641c082ab001219ac04981c0817702cc01c801d26c6098c3958731100a1c4459a873301761d5c1f09343003a09b41148fed02dd02ee00e889d04c61cac39b860f20461bfc27086a50d3e0b5c3578125054e09b411483311d46030a059c2630e564d8c01c801d020609941fc830b01d6006c30783691cc6608c37f409fa6c6098c01c801d013e038413283f9061639fa04fc2630e5600e400e8737013e04cc0588079279220ac40c80b304da0efc05f40b3a7920aaca5880be813f098c3959363007222ec185812880730074192809902765c94174808b0072098c3548279007b023415d403982761cbc01880572cd61ff441186a926060a12018c271052e09e200ec1eb0666182c0098031003a) (q (ReplayFast.packedGroup 6 0x543988805072a004c001802300010056025803500261cb41c280db002a16acbb880cc802b02c400a82e48097004c37e80350096183c001800700a603b431e830b23da2aaa029c01300a6004c37e80350e5a1cc44028385075601dcbb883fa8097000c009872d0dfa00d445d91010e22012c3988805070a0eac03b83fb2ee2015e04b826c80971d843ab83e1242a0b5c4fb800701da4c6c0e382ff0095004e00180590006004caf1802d0646020403a805700de07e42d581fc8103000c00995e3005a0cba037c0030102004caf1802d064600d49e4807500ae0554012827507b60aac37e8731100a22ec880814f00de0ccc11191e301420fd410b82ad0cd61594bf8406f8dfa00d445d910116ca233403786fd006a598c14b82ac8103000c00995e3005a007601a938b065d004e009801d0006008c1918081039600bc0e14081ace60d1200ec323003901be0fc825d042d00f604480b3058900769b1803505490046b1d93bf055611ac9794009a9820042001c003011600740998147006a0024104872902450026003804300121cac08d85ab18950026b80967f02e1000e00e808b0dfa00d4037808f000600241918731100a01da001c08f00de0234045801d006a000c084822101865c041b4846b0e56002c04082008007007404780350116023437e87290e625c04107882b0ff20c04136815522923fd401e8369268608ac16b830d07da0b8c16180a30006157473d408f806a007404582ab011e19ac23582af019d023e037808b003a00d40048323011e042418a8360811f022c37e803500de00241918731100a02340ac88bd10ce488c235866a80df0074037808f0e56046c555408f803a01bc045800709fa1cec04686fd006a1cc4415808f04da0da49a18079a2920abc37e8731100a4464a788078811f001c09b806f003a001c18a91f104e2022c37e80350e62201404680772cfe01aa037c08b011a00d40ac80c329f611ac03797e9041d01be0ac80070e56046c1c480170a5a0284a0a82d500de05c2046c08d011e0aac04c800708160fea04cc08f011a00241fd408f86d60234045801d01621bf401a808f03aa002439482290e62083c5e9802922a220ac3fc815107de0b8c212408f806a08b437e92ed297e1cac3fe811b1046534400f408d811607041b586fd006a5c84116408b846e099437d801d07f2183c01a808b03561ca4a7388cd1e6a08f2045c6fb003a040c0038711006e0984162819d000e0c1c3af86070b6205c419f919f004901e611587a10fea083c807830d02b60ce408380ab07fe206c3c4401d8026022c01a808f003a07540a380950459007601a808b06b60264047945d003a01e40468ae702dd0236a2e80790dfa0254064822080f31bf411a808d04110076047945d01321cb404586fd006a007411a82090e1201e4b4e88190d5e1dcc90a401d811e517404c808b003a027c0549183055902a61ee801d2311027e1ee80351d8602548c48200811f022c00380990e5a1bf401a88bb0e624404402809f0152023c11240a9813259cc045409f8132022c37e80350e5a1cc440287a10fea22ec8808893113e001c27e801d03d6027c18180a905ae3d3c90a81c504620f9405680b702de0da41588e632eea611c08580ab0a72057205bc0350dfa1cb43988805117644040478006815b0e5c7fa814f249605ba054c00727920aac6758066813f1bf41064099811600d404c809f0396001c0e18c8f07121cac017409f800e0f748f8832e81330afc0e1809503fd022e045801304c10236384872d2009022e132823d07c64d8c396803511760b7c88081c51ff60b5c045800f000e59c49e9824f0845022e132823d26c61cb41f1934301d500f601e85ab0199022639481fc810f09341c8408187121a7c352834f002e19ac071852d269e004c18d406f87121a9400b848104164daa01ec159069100d69c6803d0c7a01bc040826b00ea00d409d8085065e4a3c1858aab26d604a415587fb00ed02169b480170712026434f86a5015a00ec1b7814903b6062437b8e990e22554a040c03d0c7a03ca03bd11901ae0e6201ac07504d600d46ce82e7013e5d5c24086a507b20c5418c83b7071205a40f3807680df00f431e86ab064a1fa41a091c6807b1aac0378013007a0c941138d2f01ea04ec040801b0ebe080c13b933d20e20baa040c6ab044a072c04380811022208c18f914481031aac04281cb242a021c16b82c30d560214112831f13ca50f201ec0130d5201d401e80ef0402022caf1828d04f60f9c16b8081242a04ea040c28d102202da037d38d00de02041ec813b011204ec040806f0d520aec077827901a602340e7827d0d2e0cda044c26b0436031400f408180de1aac19282270c0e3cdc35581cb02760c94114826d01fe02341c4928502e101be355872f00de0c94114944f02e20222037c13b271a01bc00480b9010202a4062c271017f03e4052c0a5011a005a05cc0090d52080415d808b04f20a34b3587fd016f208c06c914481534e3400480a90102181c05b812d02660c540848385017e02e434f86a50d5e0b5ca7b8617019902fe1558eb681730f9c9b5866b25e20d64195882304b5027e6ce82b305ce027a05bc009271a02940ff80b90d4a0b0c2708159018a5fcc05b40b9a71a02940ac85870172138406282ab0cd611ac2cd80bf10bd) (ReplayFast.packedGroup 6 0x1401e804d256e1a6c00b80230c7a1cec7f08051010606dc7a2800306fa3eac16382cd0315001e00b8038800b003401b8005000e00b42d59315002e1cecaeb84111f8209249988023240209240c68a6f297200847f4907d0181001e00b8023000a1cecaeb92011a960d447e082492662574c208800d006e18f41eb80e9035e001c1e7821d0dea0ccc00a805a800f18f439d805e800b00dc0068007000a006400b81c507c21cec20881d92b562dda00cc017048a1cec03681c507c218f42d58019031e10447e084170756076419683510c26021c9c481211d4a3b5c7cb8f9f166205f4a98829903321eba00cc5c300990016003800d006e18f4011802d0b5600640268005004a29ba00cc0170e76091420b83510c7a575cbaf95d300d606ec537819500863a0c12c84d51e723cc41638f56800f00dc003802d003216ac00b863d0e76575cbaf84110756063c1f0805314de09642108ee91d6220a402b8891208d00660038019006d009612a81531d01006602685c30059001e01b8007009a16dc0c9804c800f005c0f5800d006e18f439d818f08223f041d580190c26021c7528ed71e3e04c47fb93330b56001c3de4019802e1cec20883d70c7a0ccca9393010dea0092006c017006e18f439d8019007a0134208805900c6012c0b1816507ae009c199806701a20034233806080cf005c0ca404b802e018c02c80190e76008c01e804d08220eac0d981b5035200dc01685ab0096093403386412f16015c774404b802e1cec20b95d306a229bc02182590095015e117805680c7005c02c80190e76008c01e804d08220eac7e081b3035200dc31e861300c600b42d5808700cf005c76b8f551e3e3fdc12c804280c7005c01b861300321cec7e095d700ce0a8c031933080cf005c00c873b004600f4026841107ae07ac01b861300b20eac7e081b3035218f41e786f50de65c4c031841707220cb476b8eeb1e3e3e5c7cf813505321efa031c0170032008c01e804d036a093489e829480b3005c39d8019004600f40268fc12bae10440da80370c7a0ef41e1824525a2574c1a8805900bf0764309805b87220a5202cc001004600f4026813d036a00dc016943700d61a6426f4057a5b604d469e403d802e00f2029c0170085006600b8019007b063c1d1802280330004011804d003200c401b806b007a06d439d869b002e137c26e806308ba014c013817880a7000426f84dd08ba018c94893d10e6a0a4a00cc001009a00f401181b5006e369c0288fe10e3a014c0358019077600b47ed8fd902ca501c8b640538d36000201ec017004606cc01b80351e8a183c0da8da700a23f840298f6b007a0b2c035828f028d014e000871d0e360004331805f22820942028cda707620b44164803d1f56448c7c5404f802e49ea025cf310372358a01ec03d1b4d00fe00b97d0807b00047b582cf0d323f8201bc01d027d00d600b954b12d900c600b814707d62cda016c01b14d90096006838b0aa2113a011d4c30001002e000800b08d65032005c0170046009400f8c4d027e1bf49758069029e00c42bb85b91912002c395872d19f60ccc07c802d061100c652d8a010c1600c4395872d01f20f5c0ec821d0286084ca014031802e313403a8b2b06d213f401281eb0dfa1cc49a1882b00f1009635586a9165601d46444023827e2afc00d802314021aac3548b2b191209ac05f4023802e008c3bc815925d64e2caa180f9024e0ed436e826b2ab5008e0ac880110ca044a00dc017028e006c00e801f004648dc59b801f075e005c0008147003e48dc37e86150e520b748e48bc0804700040119585003600741d7801e8047007400f801b075e005c5bf8bcf028e007400f8259002e051ca2a80010ffa52fc15581f6803b037c000400b83021aa4005401b8002005c0a3836b178e2ddc00d8c9301be5614ac9801f076e09649818257104e2c543bc97170475006e01f8000802f059c00040158c1e184c19980e480274a8c14e93cb277d0046a058000801f01446a9400b809e4c8a004cae1012a2caa003c7a702c1000e07d90aa8003002c000800703561ca411b9363000600d4162858500265754008800f0b62218c01180250b365ebc23580090cd1004e00180f5001d00460008171046d001e00580010006001c01b826100620672007c0010339002e000800f0002000c003907726c6182c1bc40018026000400a800b01ae0072005c011002a004c37e80350e622014005801f04e23fb410b400b80261bf401a801111262334001800b04720ba49c6829b01b60b0ca238fb105ca0334309815901220382005c00b002a0d12008c00307a6002c394872b0022088400b80068023002c00d86e90e5200540098003047207e4039801100d5006e39482290eee0752005c0010026000c17a801b016207041fd83d306ca00f4394872b0016075415d80178ec2005c39c403d803600bc116401b8002006c16c801b0026000c01a80cd02b2405401e401b802a0004001801b0b56405407c401b802a16ac05d80b4802b000c00a801b0ece1cac04d401b800600543b380230dfa00d4398880500fe037484c838100b5005600a80030002001c00d80312f5e02740e04015802a000c02581d503be07f42d88025018e4a72025c7290006008c01a820f2aa2019a00ac013006a0424394805680031bf401a872d070a))) (q (ReplayFast.packedGroup 6 0x2600c80030dfa001433382ab0e521a8c0238803100a1ff4433873110461aa43558009015202040468097013e4c0c0ac96430022021404986648013001439480030dfa199c1558047100a1cc4355880310ce01bc006800f0012561c03f81590dee11aca5d400d8cce0aac0018047000a1ca437e88050e621aa43fe88230ff6400c3518057001a005c3a0400d8e12003488e806d004a018c02f80a4802f1abc36286c71f5e00fc350400f80b2532c52f40038006006409f4003800a005c00186df015a0dac03782868007006c3338021271a000ca27800a8007199402486a3001e015c00b8005076e000c04c90291af1006e00b8667000a42cc00d8f67289e02fa00dc7291126208c466911d0e86014a007c01b002e0014394805b005a4d0c1eb800f158d006e00280170e5216acacd805326860dac564929b2879005e33386a3006a000400ac3d5001d00061f080010e6a561c05e91590791003e333802100fe008c048400b856a01fc048845d090e007c8fc400580421a8c005805106d62dfc37d8945001e19943338065000a42cc56886ab002a2d4400e813f203a00a41f0817914e900565bf86fb00a25c845a040058cce0aac332805106d62d04b2180b316a2030c02b90a72fc20b5c41180870d4a1ff4002801d14ea53140228259003e06047a4400f80161a8c3968b510e562514332866700ca01c4bd382b722b20004b7287350141002e00b801b0016008400780150085003e1b58cf30cce01241558cdd24160b241cd8cb3001e333200bc00b0dd21cb4397872b00361a8c02d803700d21994333846b00ca2a6c975807100ce053c00b80ae8017002c00ac02100020054048807f0e6a008e22e80ab23f202c400fc06f28ee001411981bb03060412005c01b0dfa1a8c00e8667055652fc4028731042a513c00d86a3001601ac0178b1c80371a8c00c8bdf179e16ac5eb401980de02d200bc3892bf900460448060801f06bc011400980362992002c04b00de01dc39a8073000a002403c809d0136003cb8782e9293a4a92007c0230d46015c037807700e600840048079000a1cd405581b70e660244b21801500fe0ad40e6804922820aac01d80c500225714a2781bd1b360b5cbfd807b001e0e32008c09d23f500260248008801f00441ae805d05a2003c31f8da880231a8c0084009804600840d9800500de01dc39a80ab035a099c399951f0011004604585ab014500260379766800b01bc03b80730d46093c00280b9009e5f040048011002e00642db8c92803300642db8b1480331ca402d86ab06d2540437e803119cd005e02d804d1dbe288c5278083141500463518005001200442e180170b56295200bc6fb0e52005c2d583eb2686283200bc5ab14490046003800980de01dc03980050d460044127801f027e002402a8039007a009c35581ee801304fc37d801700320024a278b0e80331aac8a480951046296c3fe947a802f2b845ef86ab06d2540a002c06f00ee01cc351824f000a007c09f80170df6004c21288230ffa0064a5f839315c21bac3559500802700e401e81e1004d0016011806f00ee06cc02080730d4606dc00880c709ba125c40e81ad049e004c002404180e61cd43999521011d004e01186a3036e004406384df08d60104127801303d6006c06085ab00a6109441187fd10c252845c380a71591004e01186a300de01dc03981b70022031c26e8041092e20740d981ad031e093c0094041817616ac1b5805a8027010c35180130c7e01046c98fbd19de2f5c5c382cf0d9e53c2020c5ab0c7e2f3c58e8b7f19de00ba009c0130c2a364c75f8e910b560444020813102be1e9403e401380a618fc6c98ebf1d220444020807d0efe1eb4771817c800b010c35180b7000a16ac05d8fbb1b220b241678f7900263d9205bc043016e3af47dc85a117ae014c5c382571645031e00895c501210046037807700e6031ca16854d0a920042063c06f004601dc039804322be031c06483b7002d03263518043018e02dc002806b002d031e0638fbb07623642063c3b307723652010c0210045020e355817a80570d94015404f8106013a062c14b02921bda01ac0350187551c02840c18df61bf401640bf8162199a00bc0172ab500ae00b802a80f7005c03d40bb802e318a05cc01727bd0006a268000816f005c0f440b5ad520002059c01702e902c61a98000815b005ca6a40ab802e3b82054c0171b7d028e00b8c148143005cae7409f802e2f9204ec0172f49026e00b90348133005cb494097802e2a1a048d25d0001023e00b8dcc811b005c51c408b802e3c3a044c01712cd021e00b827a8107005caeb4081802e3a7203fd40d000101e600b88c280ef1c7c00040738ec60002037c70f000101b600b8a7880d3005c5f84067802e2a62031c017174d018600b896a80bf005c4a5405b802e051a02cc01714c5015e00b841080ab005c51a4051802e2d7a025c6950001010e00b8376807b005c57b4039802e2eba01bc0171339009e00b8c4c804b005c5ca4021802e0e8a002c005003a007a002c0170006051c002805500330aac00ad6b90001001600b8001001a25540a386fd0e520dac0028823083e0f8474e83d70d2a199c92e940d017a11747ef829f2689003600d8a7c800b224c35486ab178201d456d4003806e000c01880170b564d9a001c001006e) (q (ReplayFast.packedGroup 2 0x6400180050cce0aac35194cb00b6001c009400b802a0026004800b0006001433382ab0e52003435580330ff6400c03780bd056e0a7434186af2b461d02006c6fd0e624f2440294bf00664d0c012400b8032000c00287290d4602a40408009011a00bcb3985ab1739002601080090cce01d41ee80ab0015) (ReplayFast.packedGroup 1 0x4b001200640018667000a002c006802b00024e4c951806f0556561c03f82bd0d061abc003911d287a039c411400780b6001c01c400d8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41971 : (runProg 6 (evenMask 217) (s41971,get4 s41971 0) p41971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h84 h90 h91 h106 h107 h114 h115 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u51 := (R u115 Z2613 115)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u115 (R u114 Z2535 114) 115) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z682,Z4672,Z682,Z682⟩,⟨Z1581,Z5534,Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z6924,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z182,Z3741,Z182,Z182⟩,⟨Z802,(R Z4958 u91 91),Z802,Z802⟩,⟨(R u114 Z1750 114),(R Z5718 u107 107),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u115 (R Z2660 u113 113) 115),Z7077,(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩⟩,⟨⟨(R u71 Z333 71),Z4091,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1092,(R Z5249 u107 107),Z1092,Z1092⟩,⟨Z1928,Z6653,Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z7340,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,Z4422,Z519,Z519⟩,⟨Z1235,(R (R Z5382 u90 90) u107 107),Z1235,Z1235⟩,⟨(R Z2082 u120 120),Z6815,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z703,(R Z4801 u91 91),Z703,Z703⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5587,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2426,(R Z6961 u28 28),Z2426,Z2426⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u65 Z845 65),Z4994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5794 u107 107),Z1821,Z1821⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7156,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4226,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1119,(R Z5283 u107 107),Z1119,Z1119⟩,⟨Z1963,Z6726,Z1963,Z1963⟩,⟨(R Z3119 u122 122),Z7390,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4473 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1439,(R Z5424 u91 91),Z1439,Z1439⟩,⟨(R u44 Z2196 44),(R Z6846 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3405,(R Z7688 u28 28),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z740 71),Z4847,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1650,(R Z5618 u107 107),Z1650,Z1650⟩,⟨(R u44 Z2461 44),(R Z6999 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z294,Z3876,Z294,Z294⟩,⟨(R u20 Z973 20),Z5056,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1837,Z6097,Z1837,Z1837⟩,⟨(R u115 Z2868 115),(R Z7250 u28 28),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z6754 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3233 u64 64),(R Z7451 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z597 u108 108),Z4551,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1484,(R (R Z5454 u91 91) u106 106),Z1484,Z1484⟩,⟨(R u44 Z2254 44),Z6881,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3447,(R Z7736 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z782,Z4923,Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z5671 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u108 108),(R Z7043 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3995,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1049 u53 53),(R Z5215 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1871,(R Z6411 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z7298,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z463,(R Z4361 u91 91),Z463,Z463⟩,⟨(R u56 Z1191 56),(R Z5352 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2038 56),Z6786,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3294 126),(R Z7512 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z646,(R Z4596 u107 107),Z646,Z646⟩,⟨Z1553,(R Z5508 u91 91),Z1553,Z1553⟩,⟨(R Z2318 u46 46),Z6900,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3512,Z7789,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z687,Z4749,Z687,Z687⟩,⟨Z1589,(R Z5543 u106 106),Z1589,Z1589⟩,⟨(R u126 Z2390 126),Z6929,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3754,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z806,Z4971,Z806,Z806⟩,⟨Z1765,Z5737,Z1765,Z1765⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7097 u28 28),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩⟩,⟨⟨(R u7 Z337 7),Z4116,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1100 u30 30),Z5257,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1940,Z6705,Z1940,Z1940⟩,⟨(R u57 Z3031 57),Z7350,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4431 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u57 Z1253 57),(R Z5390 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z6830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z710 7),(R Z4812 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,Z5591,Z1634,Z1634⟩,⟨Z2431,Z6975,Z2431,Z2431⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨(R Z859 u113 113),Z5010,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1825,(R Z5816 u107 107),Z1825,Z1825⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7181,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4255 u90 90) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z5296,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1973 u118 118),Z6733,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7409,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z575,Z4484,Z575,Z575⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5433 u91 91) u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2215,Z6853,Z2215,Z2215⟩,⟨Z3417,Z7699,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z748 71),(R (R Z4859 u106 106) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1654,Z5630,Z1654,Z1654⟩,⟨Z2482,Z7006,Z2482,Z2482⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨(R u20 Z980 20),(R (R Z5199 u90 90) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1848,Z6145,Z1848,Z1848⟩,⟨(R u56 Z2884 56),(R Z7256 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4319 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z6761,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3245,Z7459,Z3245,Z3245⟩⟩,⟨⟨Z620,(R Z4557 u106 106),Z620,Z620⟩,⟨(R Z1495 u125 125),(R (R Z5465 u91 91) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2258 44),Z6887,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3454,(R Z7749 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z787,Z4935,Z787,Z787⟩,⟨(R Z1706 u113 113),(R Z5679 u107 107),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7055,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4014 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1058 117),(R Z5225 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),Z6507,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2943 57),Z7302,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u106 106),Z4371,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u56 Z1197 56),(R Z5356 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2050 56),Z6794,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3315 u120 120),(R Z7529 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z651,(R Z4616 u107 107),Z651,Z651⟩,⟨Z1558,(R Z5512 u107 107),Z1558,Z1558⟩,⟨Z2323,Z6910,Z2323,Z2323⟩,⟨Z3522,Z7809,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z692,Z4782,Z692,Z692⟩,⟨(R Z1601 u91 91),(R Z5552 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2402,Z6933,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3762,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z810,(R Z4981 u106 106),Z810,Z810⟩,⟨(R Z1790 u51 51),(R (R Z5759 u106 106) u107 107),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7125,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4199,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨(R Z1950 u46 46),Z6716,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7360 u28 28),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨Z547,(R Z4436 u107 107),Z547,Z547⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5402 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2102 57),Z6834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,Z7607,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z719 7),Z4824,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,(R Z5599 u107 107),Z1639,Z1639⟩,⟨(R Z2448 u107 107),(R Z6982 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨Z881,(R Z5020 u106 106),Z881,Z881⟩,⟨(R u44 Z1829 44),Z5852,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2833 56),Z7197,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7418,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z583,Z4508,Z583,Z583⟩,⟨(R Z1469 u30 30),(R Z5441 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2246 44),Z6860,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3425,Z7705,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z762,(R Z4869 u107 107),Z762,Z762⟩,⟨Z1658,(R Z5653 u106 106),Z1658,Z1658⟩,⟨Z2490,Z7017,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z989 20),(R Z5207 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1856,Z6213,Z1856,Z1856⟩,⟨(R u56 Z2891 56),Z7273,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z452,(R Z4327 u91 91),Z452,Z452⟩,⟨(R u71 Z1172 71),(R Z5339 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,Z7469,Z3257,Z3257⟩⟩,⟨⟨Z628,(R Z4564 u106 106),Z628,Z628⟩,⟨(R Z1499 u125 125),(R (R Z5473 u91 91) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2262 44),(R Z6891 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3469,(R Z7760 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3727,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z794,(R Z4944 u90 90),Z794,Z794⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨(R u115 Z2645 115),Z7061,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R u71 Z325 71),Z4055,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1067 117),(R Z5237 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6525,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2956 121),Z7318,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4376,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1210,(R Z5365 u90 90),Z1210,Z1210⟩,⟨Z2067,Z6801,Z2067,Z2067⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z657,Z4643,Z657,Z657⟩,⟨Z1564,Z5520,Z1564,Z1564⟩,⟨Z2334,Z6916,Z2334,Z2334⟩,⟨Z3528,Z7846,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z699,(R Z4792 u90 90),Z699,Z699⟩,⟨(R Z1605 u91 91),Z5565,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2415,Z6939,Z2415,Z2415⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z823 1),Z4990,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R Z5767 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u115 Z2700 115),Z7145,(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4215 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,(R Z5270 u106 106),Z1110,Z1110⟩,⟨Z1955,Z6720,Z1955,Z1955⟩,⟨Z3104,Z7378,Z3104,Z3104⟩⟩,⟨⟨(R u44 Z553 44),Z4463,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5420 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),(R Z6840 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3385,(R Z7650 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z725 7),Z4837,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z5610 u106 106),Z1643,Z1643⟩,⟨(R Z2452 u107 107),Z6989,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨Z917,Z5029,Z917,Z917⟩,⟨(R u44 Z1833 44),Z6057,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u117 (R u115 Z2863 115) 117),(R Z7238 u28 28),(R u117 (R u115 Z2863 115) 117),(R u117 (R u115 Z2863 115) 117)⟩⟩,⟨⟨Z410,(R Z4283 u90 90),Z410,Z410⟩,⟨(R u7 Z1143 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6746,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7439,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z593,(R Z4519 u107 107),Z593,Z593⟩,⟨Z1473,(R Z5446 u91 91),Z1473,Z1473⟩,⟨(R u44 Z2250 44),Z6867,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3441,Z7724,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z774,Z4887,Z774,Z774⟩,⟨(R u1 Z1672 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2502 u108 108),Z7026,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3907,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1024,(R Z5211 u91 91),Z1024,Z1024⟩,⟨(R Z1866 u108 108),Z6329,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7293,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4335 u91 91) u107 107),Z459,Z459⟩,⟨(R u20 Z1183 20),(R Z5344 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2023 71),Z6780,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3261 u125 125),Z7482,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z635,(R Z4587 u106 106),Z635,Z635⟩,⟨(R u126 Z1541 126),(R Z5481 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2268 44),Z6895,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3475,Z7771,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z798,(R Z4953 u91 91),Z798,Z798⟩,⟨(R Z1738 u50 50),(R Z5709 u106 106),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u115 Z2649 115),(R Z7072 u28 28),(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u71 Z329 71),Z4071,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z6581,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7332,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,Z4391,Z514,Z514⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5374 u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2078,Z6809,Z2078,Z2078⟩,⟨Z3335,Z7583,Z3335,Z3335⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4667,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1571,Z5525,Z1571,Z1571⟩,⟨(R Z2344 u125 125),Z6920,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z683,Z4731,Z683,Z683⟩,⟨Z1582,Z5535,Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6925,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z185,Z3750,Z185,Z185⟩,⟨Z803,(R Z4964 u91 91),Z803,Z803⟩,⟨(R u114 Z1754 114),(R Z5723 u107 107),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u115 (R Z2661 u113 113) 115),Z7079,(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,⟨Z1095,Z5250,Z1095,Z1095⟩,⟨Z1931,Z6661,Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z7344,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z520,Z4423,Z520,Z520⟩,⟨(R u57 Z1239 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6818,Z2083,Z2083⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z704,(R (R Z4803 u91 91) u106 106),Z704,Z704⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5588 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2427,Z6964,Z2427,Z2427⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5795 u107 107),Z1822,Z1822⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7158,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u118 118),(R Z5284 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1965,Z6729,Z1965,Z1965⟩,⟨(R (R Z3120 u108 108) u122 122),Z7391,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4478 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5429 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2197 44),Z6848,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z742 71),(R Z4849 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,(R Z5623 u107 107),Z1651,Z1651⟩,⟨Z2463,Z7002,Z2463,Z2463⟩⟩,⟨⟨Z295,Z3877,Z295,Z295⟩,⟨(R u20 Z974 20),(R Z5196 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u44 Z1838 44),Z6099,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u115 Z2869 115),(R Z7252 u28 28),(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z5327 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3234 u64 64),Z7454,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4554 u106 106) u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1485,(R Z5456 u91 91),Z1485,Z1485⟩,⟨(R u44 Z2255 44),Z6884,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3449,(R Z7739 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z783,Z4924,Z783,Z783⟩,⟨(R u65 Z1698 65),(R Z5672 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2602 114),Z7046,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z317 7),Z3999,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1053 117),(R Z5220 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1873,(R Z6493 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2938 57),Z7299,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z467,(R Z4363 u91 91),Z467,Z467⟩,⟨(R u20 Z1193 20),(R (R Z5353 u90 90) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2042 56),Z6788,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3302 126),Z7515,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,(R Z4613 u107 107),Z647,Z647⟩,⟨Z1554,Z5509,Z1554,Z1554⟩,⟨(R Z2319 u46 46),Z6901,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3517,Z7794,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z689,(R Z4774 u106 106),Z689,Z689⟩,⟨Z1594,(R Z5544 u106 106),Z1594,Z1594⟩,⟨(R u126 Z2394 126),Z6930,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z191 u84 84),Z3756,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z807,Z4977,Z807,Z807⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨Z2666,Z7100,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),Z4119,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1101 u30 30),(R Z5259 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1943,Z6713,Z1943,Z1943⟩,⟨(R u57 Z3034 57),Z7351,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4432 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u57 Z1254 57),(R Z5395 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2097 57),Z6831,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,Z7600,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z713 7),Z4813,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,Z5596,Z1635,Z1635⟩,⟨Z2435,Z6976,Z2435,Z2435⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨Z864,(R (R Z5012 u106 106) u107 107),Z864,Z864⟩,⟨(R u44 Z1826 44),Z5821,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7183,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4259 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),Z5297,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1974 u118 118),Z6735,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7412,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z577,Z4486,Z577,Z577⟩,⟨Z1447,(R (R Z5434 u91 91) u107 107),Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z6854,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3420,Z7700,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z749 71),(R Z4861 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1655,Z5636,Z1655,Z1655⟩,⟨Z2484,Z7011,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z982 20),(R Z5200 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1850,Z6149,Z1850,Z1850⟩,⟨(R u56 Z2885 56),Z7258,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4320 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5332 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z6762,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3246,Z7461,Z3246,Z3246⟩⟩,⟨⟨Z621,(R Z4559 u106 106),Z621,Z621⟩,⟨(R Z1496 u125 125),(R (R Z5466 u91 91) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2259 44),Z6888,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3455,(R Z7751 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z788,Z4936,Z788,Z788⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7058 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4022,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,Z5233,Z1060,Z1060⟩,⟨Z1899,Z6511,Z1899,Z1899⟩,⟨(R u57 Z2944 57),Z7304,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4372,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5361 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2052,(R Z6796 u28 28),Z2052,Z2052⟩,⟨Z3317,Z7534,Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4618 u107 107),Z652,Z652⟩,⟨Z1560,Z5513,Z1560,Z1560⟩,⟨Z2325,Z6911,Z2325,Z2325⟩,⟨Z3524,Z7818,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z693,(R Z4787 u90 90),Z693,Z693⟩,⟨(R Z1602 u91 91),(R Z5557 u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2404,(R Z6936 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z811,(R Z4982 u107 107),Z811,Z811⟩,⟨(R Z1791 u51 51),(R (R Z5760 u106 106) u107 107),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u20 Z2686 20),Z7126,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z342 7),Z4202,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5267,Z1105,Z1105⟩,⟨Z1951,Z6717,Z1951,Z1951⟩,⟨Z3071,Z7365,Z3071,Z3071⟩⟩,⟨⟨Z548,Z4439,Z548,Z548⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5417 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z6836,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z7613,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z720 7),Z4825,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5606,Z1640,Z1640⟩,⟨(R Z2449 u107 107),Z6984,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u114 Z897 114),(R Z5021 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1830,Z5987,Z1830,Z1830⟩,⟨(R u56 Z2834 56),Z7199,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4275 u90 90) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3202 126),Z7421,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z584,Z4510,Z584,Z584⟩,⟨(R Z1470 u30 30),(R Z5443 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2247 44),Z6863,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3427,Z7707,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z765,(R Z4874 u107 107),Z765,Z765⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨Z2495,Z7019,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5208 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1857,Z6245,Z1857,Z1857⟩,⟨(R u56 Z2897 56),Z7275,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z453,(R (R Z4331 u91 91) u106 106),Z453,Z453⟩,⟨(R u71 Z1174 71),(R Z5340 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z6774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3258 u125 125),Z7472,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z629,(R Z4582 u106 106),Z629,Z629⟩,⟨(R u126 Z1530 126),(R (R Z5474 u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2264 44),Z6892,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3470,(R Z7761 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3729,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z795,(R Z4950 u90 90),Z795,Z795⟩,⟨(R Z1735 u50 50),Z5692,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u115 Z2646 115),Z7063,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4059 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R Z5238 u107 107),Z1070,Z1070⟩,⟨(R u117 Z1905 117),Z6527,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4379,Z493,Z493⟩,⟨Z1222,(R Z5366 u90 90),Z1222,Z1222⟩,⟨Z2071,Z6806,Z2071,Z2071⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨Z1565,(R Z5522 u106 106),Z1565,Z1565⟩,⟨Z2336,Z6917,Z2336,Z2336⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z700,(R Z4797 u90 90),Z700,Z700⟩,⟨Z1606,Z5570,Z1606,Z1606⟩,⟨Z2420,Z6941,Z2420,Z2420⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z828 1),Z4991,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,(R Z5772 u106 106),Z1818,Z1818⟩,⟨(R u114 Z2706 114),Z7147,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4218 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1113,(R Z5275 u106 106),Z1113,Z1113⟩,⟨Z1957,(R Z6721 u28 28),Z1957,Z1957⟩,⟨Z3106,Z7380,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z555 44),Z4467,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1358,(R (R Z5421 u91 91) u106 106),Z1358,Z1358⟩,⟨(R Z2161 u46 46),(R Z6841 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3386,Z7654,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z733 71),(R Z4839 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1644,(R Z5615 u106 106),Z1644,Z1644⟩,⟨(R Z2453 u107 107),Z6990,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨(R Z943 u51 51),Z5034,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1834,Z6059,Z1834,Z1834⟩,⟨(R u117 (R u115 Z2864 115) 117),Z7241,(R u117 (R u115 Z2864 115) 117),(R u117 (R u115 Z2864 115) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩,⟨⟨(R Z594 u108 108),Z4523,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1475,(R Z5447 u91 91),Z1475,Z1475⟩,⟨(R u44 Z2251 44),Z6869,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3443,Z7725,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z779,Z4888,Z779,Z779⟩,⟨(R u1 Z1675 1),(R Z5664 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2503 u108 108),Z7028,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3939 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1044,(R (R Z5212 u91 91) u106 106),Z1044,Z1044⟩,⟨(R Z1868 u108 108),Z6337,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7294,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4339 u91 91),Z460,Z460⟩,⟨Z1184,(R Z5345 u90 90),Z1184,Z1184⟩,⟨Z2030,Z6782,Z2030,Z2030⟩,⟨(R Z3263 u125 125),Z7486,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z638,(R Z4591 u107 107),Z638,Z638⟩,⟨(R u126 Z1542 126),(R Z5486 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3737,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z799,(R Z4954 u91 91),Z799,Z799⟩,⟨Z1739,(R Z5710 u106 106),Z1739,Z1739⟩,⟨(R u115 Z2656 115),Z7073,(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4083 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨Z1919,Z6611,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7334,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z515,Z4394,Z515,Z515⟩,⟨(R Z1232 u120 120),(R (R Z5375 u90 90) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2079 u120 120),Z6810,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z679,Z4668,Z679,Z679⟩,⟨Z1574,Z5530,Z1574,Z1574⟩,⟨(R Z2345 u125 125),Z6921,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z684,(R Z4741 u106 106),Z684,Z684⟩,⟨Z1583,Z5540,Z1583,Z1583⟩,⟨(R u126 Z2384 126),Z6926,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z188 u84 84),Z3752,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z804,(R Z4965 u91 91),Z804,Z804⟩,⟨(R u114 Z1757 114),Z5730,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u115 (R Z2662 u113 113) 115),Z7088,(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩⟩,⟨⟨(R u7 Z335 7),Z4113,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1097 u30 30),Z5251,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1934,Z6677,Z1934,Z1934⟩,⟨(R u57 Z3022 57),Z7347,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4427,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1242 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6822,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z705,(R (R Z4804 u91 91) u107 107),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6969,Z2429,Z2429⟩⟩,⟨⟨Z265,Z3832,Z265,Z265⟩,⟨(R u65 Z851 65),Z5001,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1823 44),(R Z5800 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7164,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1125 u118 118),Z5285,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1968,Z6731,Z1968,Z1968⟩,⟨(R (R Z3121 u108 108) u122 122),Z7396,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z573,Z4481,Z573,Z573⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5431 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2198 44),Z6849,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3413,(R Z7692 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z745 71),Z4852,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R Z5624 u107 107),Z1652,Z1652⟩,⟨(R u44 Z2472 44),Z7003,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨(R u20 Z976 20),(R Z5197 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1845,Z6127,Z1845,Z1845⟩,⟨(R u56 Z2879 56),(R Z7254 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4312 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z5328 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3235 u64 64),Z7456,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4555 u106 106) u107 107),Z599,Z599⟩,⟨Z1487,(R Z5462 u91 91),Z1487,Z1487⟩,⟨(R u44 Z2256 44),Z6885,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3451,(R Z7741 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z784,(R Z4927 u106 106),Z784,Z784⟩,⟨(R u65 Z1700 65),(R Z5673 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7048,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4002,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R Z5221 u91 91),Z1054,Z1054⟩,⟨Z1893,(R Z6495 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7300,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z477,(R Z4367 u91 91),Z477,Z477⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5354 u90 90) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2044 56),Z6790,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3303 126),Z7517,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z649,(R Z4614 u107 107),Z649,Z649⟩,⟨Z1555,Z5510,Z1555,Z1555⟩,⟨(R Z2320 u46 46),Z6905,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z690,(R Z4775 u107 107),Z690,Z690⟩,⟨Z1595,(R Z5549 u106 106),Z1595,Z1595⟩,⟨(R Z2396 u106 106),Z6931,(R Z2396 u106 106),(R Z2396 u106 106)⟩⟩,⟨⟨(R Z192 u84 84),Z3757,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z808,Z4978,Z808,Z808⟩,⟨(R Z1788 u51 51),(R (R Z5753 u106 106) u107 107),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u56 Z2683 56),Z7105,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4191 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1102 u30 30),Z5260,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1945 u46 46),Z6714,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z3045 121),(R Z7357 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4434 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u121 Z1279 121),(R Z5396 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z6832,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,Z7603,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z714 7),(R Z4816 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,Z5597,Z1637,Z1637⟩,⟨Z2437,Z6979,Z2437,Z2437⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨Z869,(R Z5014 u106 106),Z869,Z869⟩,⟨(R u44 Z1827 44),Z5822,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 Z2792 62),(R Z7192 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z386,(R Z4263 u90 90),Z386,Z386⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R Z1975 u118 118),Z6737,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z578,Z4487,Z578,Z578⟩,⟨Z1459,(R Z5435 u91 91),Z1459,Z1459⟩,⟨(R u44 Z2244 44),Z6856,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3422,Z7702,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z751 71),(R Z4866 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1656,Z5637,Z1656,Z1656⟩,⟨Z2488,Z7014,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z303 7),Z3882,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u20 Z983 20),(R Z5201 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1851,Z6191,Z1851,Z1851⟩,⟨(R u56 Z2888 56),Z7265,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z436,(R Z4322 u91 91),Z436,Z436⟩,⟨(R u71 Z1169 71),(R Z5333 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6764,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3254,Z7463,Z3254,Z3254⟩⟩,⟨⟨Z625,(R Z4562 u106 106),Z625,Z625⟩,⟨(R Z1497 u125 125),(R (R Z5471 u91 91) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2260 44),Z6889,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3456,(R Z7752 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3725,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z790,(R (R Z4942 u90 90) u106 106),Z790,Z790⟩,⟨Z1713,Z5685,Z1713,Z1713⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7059,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1062 117),Z5234,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6521,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2947 57),Z7313,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4374,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5362 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2058,Z6799,Z2058,Z2058⟩,⟨Z3319,Z7547,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4619 u107 107),Z653,Z653⟩,⟨Z1562,Z5514,Z1562,Z1562⟩,⟨Z2330,Z6912,Z2330,Z2330⟩,⟨Z3525,Z7824,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z695,(R (R Z4789 u90 90) u106 106),Z695,Z695⟩,⟨Z1603,(R Z5558 u107 107),Z1603,Z1603⟩,⟨Z2407,Z6937,Z2407,Z2407⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z814 1),Z4983,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u115 Z1794 115),(R Z5761 u106 106),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u115 (R u114 Z2694 114) 115),(R Z7132 u28 28),(R u115 (R u114 Z2694 114) 115),(R u115 (R u114 Z2694 114) 115)⟩⟩,⟨⟨(R u7 Z343 7),Z4203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1107,(R (R Z5268 u106 106) u107 107),Z1107,Z1107⟩,⟨Z1952,Z6718,Z1952,Z1952⟩,⟨(R (R Z3093 u28 28) u64 64),Z7368,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u44 Z550 44),Z4443,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5418 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z6837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7616,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z722 7),Z4831,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R (R Z5608 u106 106) u107 107),Z1641,Z1641⟩,⟨(R Z2450 u107 107),Z6985,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨(R u114 Z909 114),(R Z5022 u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1831,Z6017,Z1831,Z1831⟩,⟨(R (R Z2851 u51 51) u53 53),(R Z7217 u28 28),(R (R Z2851 u51 51) u53 53),(R (R Z2851 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4278 u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z5316 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6743,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),Z7427,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z586,Z4512,Z586,Z586⟩,⟨(R Z1471 u30 30),(R (R Z5444 u91 91) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2248 44),Z6864,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3428,Z7713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z771,(R Z4875 u107 107),Z771,Z771⟩,⟨(R u1 Z1663 1),Z5661,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z7021,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z307 7),Z3886,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5209 u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1860,Z6273,Z1860,Z1860⟩,⟨(R (R u56 Z2899 56) u64 64),Z7278,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4332 u91 91) u106 106),Z456,Z456⟩,⟨(R u71 Z1175 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6776,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3259 u125 125),Z7480,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z631,(R Z4583 u106 106),Z631,Z631⟩,⟨(R u126 Z1535 126),(R (R Z5479 u91 91) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2266 44),Z6893,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3471,(R Z7766 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3732,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z796,(R Z4951 u90 90),Z796,Z796⟩,⟨(R Z1736 u50 50),Z5707,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u115 Z2647 115),Z7068,(R u115 Z2647 115),(R u115 Z2647 115)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4063 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,Z5239,Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R Z6549 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),Z7325,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,(R Z4383 u106 106),Z503,Z503⟩,⟨(R Z1229 u84 84),(R Z5371 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2074,Z6807,Z2074,Z2074⟩,⟨Z3328,Z7579,Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4647,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1566,(R Z5523 u107 107),Z1566,Z1566⟩,⟨Z2339,Z6918,Z2339,Z2339⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3611,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z701,(R Z4799 u91 91),Z701,Z701⟩,⟨Z1614,Z5571,Z1614,Z1614⟩,⟨Z2423,Z6957,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3826,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z840 65),(R Z4992 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z5773 u106 106),Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z7153,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4219 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z5276 u106 106),Z1114,Z1114⟩,⟨Z1959,Z6723,Z1959,Z1959⟩,⟨Z3115,Z7383,Z3115,Z3115⟩⟩,⟨⟨Z557,Z4468,Z557,Z557⟩,⟨(R Z1363 u28 28),(R (R Z5422 u91 91) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2191 44),(R Z6843 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3388,Z7657,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u71 Z736 71),(R Z4840 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,(R Z5616 u106 106),Z1646,Z1646⟩,⟨Z2454,(R Z6994 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R (R Z964 u84 84) u91 91),Z5040,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z1835 44),Z6081,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u117 Z2865 117),Z7243,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4305 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6751,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,(R Z7446 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z595 u108 108),Z4527,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1476,(R Z5452 u91 91),Z1476,Z1476⟩,⟨(R u44 Z2252 44),Z6875,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3445,Z7730,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z780,Z4903,Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z5665 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2504,Z7030,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z314 7),Z3974,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1046 u53 53),(R (R Z5213 u91 91) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1869 u108 108),Z6407,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7295,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z461,(R Z4342 u91 91),Z461,Z461⟩,⟨(R u20 Z1187 20),(R Z5350 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2033 56),(R Z6783 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3291 126),(R Z7491 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z641,(R Z4594 u107 107),Z641,Z641⟩,⟨(R u126 Z1546 126),(R Z5492 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,⟨Z3503,Z7785,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3738,Z163,Z163⟩,⟨Z800,(R (R Z4956 u91 91) u106 106),Z800,Z800⟩,⟨(R u114 Z1741 114),(R Z5715 u106 106),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u115 Z2657 115),Z7074,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4086 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5247,Z1088,Z1088⟩,⟨Z1924,Z6633,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7337,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z517,Z4415,Z517,Z517⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5380 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),Z6811,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z680,Z4670,Z680,Z680⟩,⟨Z1577,Z5531,Z1577,Z1577⟩,⟨(R Z2346 u125 125),(R Z6922 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z686,Z4744,Z686,Z686⟩,⟨Z1588,(R (R Z5542 u106 106) u107 107),Z1588,Z1588⟩,⟨(R u126 Z2388 126),Z6927,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z189,Z3753,Z189,Z189⟩,⟨Z805,Z4966,Z805,Z805⟩,⟨(R Z1760 u106 106),Z5736,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u115 (R Z2663 u113 113) 115),Z7096,(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩⟩,⟨⟨(R u7 Z336 7),Z4115,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1098 u30 30),Z5256,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,Z6685,Z1937,Z1937⟩,⟨(R u57 Z3030 57),Z7348,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4430 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1248 57),(R (R Z5389 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7595 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z707 7),(R Z4811 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,Z5590,Z1633,Z1633⟩,⟨Z2430,Z6973,Z2430,Z2430⟩⟩,⟨⟨Z267,Z3833,Z267,Z267⟩,⟨(R u65 Z854 65),Z5004,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z5801 u107 107),Z1824,Z1824⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7178 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4251,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),Z5290,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1971 u118 118),Z6732,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7404,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z574,Z4483,Z574,Z574⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5432 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2207,Z6851,Z2207,Z2207⟩,⟨Z3415,(R Z7695 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1653,Z5625,Z1653,Z1653⟩,⟨(R (R Z2478 u46 46) u64 64),Z7004,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z297,Z3879,Z297,Z297⟩,⟨(R u20 Z977 20),(R (R Z5198 u90 90) u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1847,(R Z6131 u28 28),Z1847,Z1847⟩,⟨(R u56 Z2882 56),(R Z7255 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R (R Z5330 u90 90) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z6759,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3242,Z7458,Z3242,Z3242⟩⟩,⟨⟨Z609,(R (R Z4556 u106 106) u107 107),Z609,Z609⟩,⟨Z1490,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1490,Z1490⟩,⟨(R u44 Z2257 44),Z6886,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3452,(R Z7746 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨Z785,Z4929,Z785,Z785⟩,⟨(R u65 Z1703 65),(R Z5678 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7054,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4010 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1056 117),Z5222,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1894 u53 53),Z6497,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2941 57),Z7301,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4368 u91 91),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1196,(R Z5355 u90 90),Z1196,Z1196⟩,⟨(R u56 Z2047 56),Z6791,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3306 126),(R Z7522 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z650,(R Z4615 u107 107),Z650,Z650⟩,⟨Z1557,(R Z5511 u106 106),Z1557,Z1557⟩,⟨Z2321,Z6908,Z2321,Z2321⟩,⟨Z3521,Z7800,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z691,Z4776,Z691,Z691⟩,⟨(R Z1600 u91 91),(R Z5550 u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,Z6932,Z2401,Z2401⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z809,Z4979,Z809,Z809⟩,⟨(R Z1789 u51 51),(R (R Z5754 u106 106) u107 107),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7121,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4195 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5261,Z1103,Z1103⟩,⟨(R Z1948 u46 46),Z6715,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7359 u28 28),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z546,(R Z4435 u107 107),Z546,Z546⟩,⟨(R u121 Z1280 121),(R Z5401 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,Z7605,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z716 7),(R Z4817 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z5598 u106 106),Z1638,Z1638⟩,⟨Z2441,Z6981,Z2441,Z2441⟩⟩,⟨⟨Z271,Z3860,Z271,Z271⟩,⟨(R u20 Z875 20),(R Z5019 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1828,Z5837,Z1828,Z1828⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4267 u90 90),Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u118 118),(R Z6738 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 Z3181 62),Z7416,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z580,Z4506,Z580,Z580⟩,⟨Z1461,(R Z5436 u91 91),Z1461,Z1461⟩,⟨(R u44 Z2245 44),Z6858,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3424,Z7703,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z758,(R Z4867 u106 106),Z758,Z758⟩,⟨Z1657,Z5652,Z1657,Z1657⟩,⟨Z2489,Z7016,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z986 20),(R Z5206 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1854,Z6209,Z1854,Z1854⟩,⟨(R u56 Z2890 56),Z7267,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z440,(R Z4324 u91 91),Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z5338 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3255,Z7465,Z3255,Z3255⟩⟩,⟨⟨Z626,(R Z4563 u106 106),Z626,Z626⟩,⟨(R Z1498 u125 125),(R (R Z5472 u91 91) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2261 44),Z6890,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3458,(R Z7757 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z791,(R (R Z4943 u90 90) u107 107),Z791,Z791⟩,⟨Z1723,Z5686,Z1723,Z1723⟩,⟨(R u115 Z2644 115),Z7060,(R u115 Z2644 115),(R u115 Z2644 115)⟩⟩,⟨⟨(R u71 Z324 71),Z4044,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1064 117),Z5235,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,Z6523,Z1902,Z1902⟩,⟨(R u57 Z2948 57),Z7314,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4375,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 Z1202 56),(R (R Z5363 u90 90) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2061,Z6800,Z2061,Z2061⟩,⟨Z3321,Z7550,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4623,Z654,Z654⟩,⟨Z1563,Z5519,Z1563,Z1563⟩,⟨Z2332,Z6914,Z2332,Z2332⟩,⟨Z3527,Z7825,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z696,(R (R Z4790 u90 90) u107 107),Z696,Z696⟩,⟨(R Z1604 u91 91),Z5564,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2413,Z6938,Z2413,Z2413⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u115 Z1797 115),(R Z5766 u106 106),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 (R u114 Z2695 114) 115),(R Z7135 u28 28),(R u115 (R u114 Z2695 114) 115),(R u115 (R u114 Z2695 114) 115)⟩⟩,⟨⟨(R u7 Z344 7),Z4211,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R Z5269 u106 106),Z1108,Z1108⟩,⟨Z1954,Z6719,Z1954,Z1954⟩,⟨Z3102,Z7372,Z3102,Z3102⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨(R Z1312 u28 28),(R Z5419 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6839 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3384,Z7624,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z723 7),Z4836,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,(R Z5609 u106 106),Z1642,Z1642⟩,⟨Z2451,Z6987,Z2451,Z2451⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5027 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1832 44),Z6031,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u117 (R u115 Z2862 115) 117),Z7220,(R u117 (R u115 Z2862 115) 117),(R u117 (R u115 Z2862 115) 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4279 u90 90) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),Z7437,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z589,(R Z4515 u106 106),Z589,Z589⟩,⟨(R Z1472 u30 30),(R (R Z5445 u91 91) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2249 44),Z6866,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3430,Z7716,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z773,Z4881,Z773,Z773⟩,⟨(R u1 Z1666 1),Z5662,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u108 108),Z7024,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z308 7),Z3898,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,(R Z5210 u91 91),Z1023,Z1023⟩,⟨Z1863,Z6325,Z1863,Z1863⟩,⟨(R (R u56 Z2900 56) u64 64),Z7284,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4334 u91 91) u107 107),Z458,Z458⟩,⟨Z1182,(R (R Z5343 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6779,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3260 u125 125),Z7481,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z632,(R Z4584 u106 106),Z632,Z632⟩,⟨(R u126 Z1536 126),(R (R Z5480 u91 91) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2267 44),Z6894,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3472,Z7769,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z797,(R Z4952 u91 91),Z797,Z797⟩,⟨(R Z1737 u50 50),(R (R Z5708 u106 106) u107 107),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u115 Z2648 115),Z7069,(R u115 Z2648 115),(R u115 Z2648 115)⟩⟩,⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5240,Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R Z6551 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7326,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,(R Z4387 u107 107),Z512,Z512⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z6808 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4666,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1569,Z5524,Z1569,Z1569⟩,⟨(R Z2342 u125 125),Z6919,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z702,(R Z4800 u91 91),Z702,Z702⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6960,Z2425,Z2425⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3827,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z843 65),(R Z4993 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1820 44),(R Z5788 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7155,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1116,(R Z5278 u107 107),Z1116,Z1116⟩,⟨Z1961,Z6724,Z1961,Z1961⟩,⟨(R (R Z3118 u108 108) u122 122),Z7389,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z559 44),Z4469,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1364 u28 28),(R Z5423 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2194 44),(R Z6845 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3390,Z7679,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z739 71),Z4842,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z5617 u107 107),Z1649,Z1649⟩,⟨(R u44 Z2459 44),(R Z6996 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u20 Z971 20),Z5041,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u44 Z1836 44),Z6089,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u117 Z2866 117),Z7245,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3232 u64 64),(R Z7450 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4547,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1481,(R Z5453 u91 91),Z1481,Z1481⟩,⟨(R u44 Z2253 44),Z6876,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3446,(R Z7734 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z781,(R Z4922 u91 91),Z781,Z781⟩,⟨(R u65 Z1692 65),(R Z5670 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u108 108),Z7035,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3983,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1047 u53 53),(R Z5214 u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1870 u108 108),(R Z6409 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2933 57),(R Z7297 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z462,(R Z4343 u91 91),Z462,Z462⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5351 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2036 56),Z6785,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3293 126),Z7494,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z644,(R Z4595 u107 107),Z644,Z644⟩,⟨(R Z1547 u90 90),(R Z5493 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2316 u46 46),Z6899,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3505,Z7788,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z178,Z3739,Z178,Z178⟩,⟨Z801,(R (R Z4957 u91 91) u107 107),Z801,Z801⟩,⟨(R u114 Z1744 114),(R Z5716 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u115 Z2658 115),Z7075,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4087 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1089,(R Z5248 u106 106),Z1089,Z1089⟩,⟨Z1925,Z6641,Z1925,Z1925⟩,⟨Z3018,Z7338,Z3018,Z3018⟩⟩,⟨⟨Z518,Z4419,Z518,Z518⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5381 u90 90) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z6813,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z681,Z4671,Z681,Z681⟩,⟨Z1579,(R Z5532 u106 106),Z1579,Z1579⟩,⟨(R Z2347 u125 125),Z6923,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41971 ok41971)
